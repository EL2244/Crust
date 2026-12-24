import Model.Lighter.StUniqA
import Model.Lighter.StDef
import Model.Lighter.Apart
import Model.PF.FilterB
/-! Two late shifts give one candidate for few matrices only. -/
set_option exponentiation.threshold 3000
namespace Lighter.StU
open Lean.Grind Sig Sm Sm.MeanAux Skel Classical Lighter.Sm2 E2E
open Sig.Assemble (Rq coef ofInts)
attribute [local irreducible] Sm.ones Level.matLaw sumTo

def xo (k n : Nat) : Int := if n < 256 then coef (NP.X ^ (k % 512)) n else if n < 512 then coef (NP.X ^ (k / 512)) (n - 256) else 0
def gOf (x : Nat × Nat × (Nat → Int)) (n : Nat) : Int := if n < 512 then xo x.1 n - xo x.2.1 n else x.2.2 (n - 512)
def gList : List (Nat × Nat × (Nat → Int)) :=
  (List.range (2 ^ 15)).flatMap fun k => (List.range (2 ^ 15)).flatMap fun k' => (boxes (fun _ => [-1, 0, 1]) 512).map fun d => (k, k', d)
theorem gList_length : gList.length = 2 ^ 30 * 3 ^ 512 := by
  have c : cnt (fun _ => true) 512 = 512 := by decide +kernel
  have b := length_boxes (V := fun _ => [-1, 0, 1]) (N := 3) (c := fun _ => true) (fun _ => rfl) 512
  rw [c] at b
  unfold gList
  generalize boxes (fun _ => [-1, 0, 1]) 512 = L at b
  simp only [List.length_flatMap, List.length_map, b, List.map_const', List.sum_replicate_nat, List.length_range]

theorem dvec_range (y : Y) (n : Nat) : 0 ≤ dvec y n ∧ dvec y n ≤ 1 := by unfold dvec; split <;> omega
theorem dvec_out (y : Y) {n : Nat} (h : ¬ (512 ≤ n ∧ n < 1024)) : dvec y n = 0 := if_neg fun c => h ⟨c.1, c.2.1⟩
theorem dvec_inj {y y' : Y} (h : ∀ m, m < 512 → dvec y (512 + m) = dvec y' (512 + m)) : y = y' := by
  funext i
  refine Fin.ext (Nat.eq_of_testBit_eq fun b => ?_)
  by_cases hb : b < 8
  · have := h (8 * i + b) (by omega)
    unfold dvec at this
    rw [show (512 + (8 * i.val + b) - 512) / 8 = i by omega, show (512 + (8 * i.val + b)) % 8 = b by omega,
      PF.bytesOf_getD y i.isLt, PF.bytesOf_getD y' i.isLt] at this
    have r : 512 ≤ 512 + (8 * i.val + b) ∧ 512 + (8 * i.val + b) < 1024 := by omega
    simp only [r, true_and] at this
    cases c : (y i).val.testBit b <;> cases c' : (y' i).val.testBit b <;> simp_all
  · have p : 256 ≤ 2 ^ b := Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (y i).isLt p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (y' i).isLt p)]

theorem poly_g (k k' : Nat) (y y' : Y) (l : Nat) :
    Sm.polyQ (gOf (k, k', cut 512 fun m => dvec y (512 + m) - dvec y' (512 + m))) l =
      Sm.polyQ (xo k) l - Sm.polyQ (xo k') l + (polysQ (dvec y) l - polysQ (dvec y') l) := by
  have a := polyQ_sub (xo k) (xo k') l
  have b := polyQ_sub (dvec y) (dvec y') l
  have c := polyQ_sub (gOf (k, k', cut 512 fun m => dvec y (512 + m) - dvec y' (512 + m))) (fun n => dvec y n - dvec y' n) l
  have d : (fun n => gOf (k, k', cut 512 fun m => dvec y (512 + m) - dvec y' (512 + m)) n - (dvec y n - dvec y' n))
      = fun n => xo k n - xo k' n := by
    funext n; unfold gOf; split
    · rw [dvec_out y (by omega), dvec_out y' (by omega)]; dsimp only; omega
    · have x : ∀ k, xo k n = 0 := fun k => by unfold xo; rw [if_neg (by omega), if_neg (by omega)]
      rw [x, x]; unfold cut; dsimp only; split
      · rw [show 512 + (n - 512) = n by omega]; omega
      · rw [dvec_out y (by omega), dvec_out y' (by omega)]; omega
  rw [d, a, b] at c
  show _ = _ + (Sm.polyQ (dvec y) l - Sm.polyQ (dvec y') l)
  grind
theorem sum_two {f : Nat → Rq} (h : ∀ c, 2 ≤ c → f c = 0) : ∀ n, sumTo (n + 2) f = f 0 + f 1
  | 0 => by rw [sumTo_succ, sumTo_succ, sumTo_zero]; grind
  | n + 1 => by rw [show n + 1 + 2 = (n + 2) + 1 from rfl, sumTo_succ, sum_two h n, h (n + 2) (by omega)]; grind
theorem mat_xo {l : Nat} (hl : 2 ≤ l) (A : Mat) (k i : Nat) :
    mv l A (Sm.polyQ (xo k)) i = NP.X ^ (k % 512) * A i 0 + NP.X ^ (k / 512) * A i 1 := by
  have z : ∀ l, 2 ≤ l → Sm.polyQ (xo k) l = 0 := fun l hl => NP.ext_coeff fun j hj => by
    unfold Sm.polyQ ofInts; rw [NP.coeff_ofCoeffs _ hj, coeff_zero]; unfold xo; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; rfl
  have e0 : Sm.polyQ (xo k) 0 = NP.X ^ (k % 512) :=
    (Assemble.ofInts_congr fun j hj => by unfold xo; rw [if_pos (by omega), show 256 * 0 + j = j by omega]).trans (Assemble.ofInts_coef _)
  have e1 : Sm.polyQ (xo k) 1 = NP.X ^ (k / 512) :=
    (Assemble.ofInts_congr fun j hj => by
      unfold xo; rw [if_neg (by omega), if_pos (by omega), show 256 * 1 + j - 256 = j by omega]).trans (Assemble.ofInts_coef _)
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 2 := ⟨l - 2, by omega⟩
  unfold mv
  rw [sum_two (fun c hc => by rw [z c hc, Semiring.mul_zero]), e0, e1]
  grind
theorem mat_g (l : Nat) (A : Mat) (k k' : Nat) (y y' : Y) (i : Nat) :
    mv l A (Sm.polyQ (gOf (k, k', cut 512 fun m => dvec y (512 + m) - dvec y' (512 + m)))) i =
      (mv l A (Sm.polyQ (xo k)) i - mv l A (Sm.polyQ (xo k')) i) + (mv l A (polysQ (dvec y)) i - mv l A (polysQ (dvec y')) i) := by
  unfold mv
  rw [← sumTo_sub, ← sumTo_sub, ← sumTo_add]
  exact sumTo_congr fun c _ => by rw [poly_g]; grind

theorem near16 (r r' a a' b b' : Nat) (h : (r + (a % 16384 + b % 16384) % 16384 + 512) % 16384 / 1024
    = (r' + (a' % 16384 + b' % 16384) % 16384 + 512) % 16384 / 1024) :
    ∃ z : Int, -1023 ≤ (r : Int) - r' + (a - a') + (b - b') - 16384 * z ∧ (r : Int) - r' + (a - a') + (b - b') - 16384 * z ≤ 1023 :=
  ⟨((r + a + b + 512) / 16384 : Nat) - ((r' + a' + b' + 512) / 16384 : Nat), by omega⟩
theorem near44 (r r' a a' b b' : Nat) (h : (r + (a % 45056 + b % 45056) % 45056 + 512) % 45056 / 1024
    = (r' + (a' % 45056 + b' % 45056) % 45056 + 512) % 45056 / 1024) :
    ∃ z : Int, -1023 ≤ (r : Int) - r' + (a - a') + (b - b') - 45056 * z ∧ (r : Int) - r' + (a - a') + (b - b') - 45056 * z ≤ 1023 :=
  ⟨((r + a + b + 512) / 45056 : Nat) - ((r' + a' + b' + 512) / 45056 : Nat), by omega⟩
theorem arc16 {E y : Int} (h1 : -1023 ≤ E ∧ E ≤ 1023) (h2 : -(6 * 𝐪) ≤ 2 * 𝐪 * E - 32768 * y ∧ 2 * 𝐪 * E - 32768 * y ≤ 6 * 𝐪) :
    -524799 ≤ y ∧ y ≤ 524799 := by omega
theorem arc44 {E y : Int} (h1 : -1023 ≤ E ∧ E ≤ 1023) (h2 : -(6 * 𝐪) ≤ 2 * 𝐪 * E - 90112 * y ∧ 2 * 𝐪 * E - 90112 * y ≤ 6 * 𝐪) :
    -190836 ≤ y ∧ y ≤ 190836 := by omega
theorem wrap {W W' x x' y y' w u u' c z : Int} (h : W = (w + u) % 𝐪) (h' : W' = (w + u') % 𝐪)
    (g : c = (((x + y) % 𝐪 - (x' + y') % 𝐪) % 𝐪 + (u - u') % 𝐪) % 𝐪) : (c + -(W - W' + (x - x') + (y - y') - 𝐪 * z) % 𝐪) % 𝐪 = 0 := by omega

/-- Equal candidates at one place put the difference of the offsets on a short arc. -/
theorem arc (K : Layer) (ho : K.off = K.toLevel.offs) {T : Nat} (hm : (K.m = 16 ∧ T = 524799) ∨ (K.m = 44 ∧ T = 190836))
    (A : Mat) (w U U' : Vq) (ν ν' n : Nat) (h : K.cand A (fun i => w i + U i) ν n = K.cand A (fun i => w i + U' i) ν' n) :
    ∃ e : Int, (-(T : Int) ≤ e ∧ e ≤ T) ∧ (coef (((NP.X ^ (ν % 512) * A (n / 256) 0 + NP.X ^ (ν / 512) * A (n / 256) 1)
      - (NP.X ^ (ν' % 512) * A (n / 256) 0 + NP.X ^ (ν' / 512) * A (n / 256) 1)) + (U (n / 256) - U' (n / 256))) (n % 256) + e % 𝐪) % 𝐪 = 0 := by
  unfold Layer.cand at h
  rw [ho] at h
  unfold Level.offs Level.rd at h
  dsimp only at h
  generalize NP.X ^ (ν % 512) * A (n / 256) 0 = u at *
  generalize NP.X ^ (ν' % 512) * A (n / 256) 0 = u' at *
  generalize NP.X ^ (ν / 512) * A (n / 256) 1 = v at *
  generalize NP.X ^ (ν' / 512) * A (n / 256) 1 = v' at *
  have g := Assemble.coef_add (u + v - (u' + v')) (U (n / 256) - U' (n / 256)) (n % 256)
  rw [Assemble.coef_sub, Assemble.coef_sub, Assemble.coef_add u, Assemble.coef_add u'] at g
  have p := Assemble.coef_add (w (n / 256)) (U (n / 256)) (n % 256)
  have p' := Assemble.coef_add (w (n / 256)) (U' (n / 256)) (n % 256)
  have r : ∀ z : Rq, ((coef z (n % 256)).toNat : Int) = coef z (n % 256) := fun z => Int.toNat_of_nonneg (Assemble.coef_range _ _).1
  rw [← r u, ← r u', ← r v, ← r v'] at g
  rw [← r (w (n / 256) + U (n / 256))] at p
  rw [← r (w (n / 256) + U' (n / 256))] at p'
  generalize (coef u (n % 256)).toNat = x at *
  generalize (coef u' (n % 256)).toNat = x' at *
  generalize (coef v (n % 256)).toNat = y at *
  generalize (coef v' (n % 256)).toNat = y' at *
  generalize (coef (w (n / 256) + U (n / 256)) (n % 256)).toNat = W at *
  generalize (coef (w (n / 256) + U' (n / 256)) (n % 256)).toNat = W' at *
  have a1 := rd_err (2 * 1024 * K.m) x
  have a2 := rd_err (2 * 1024 * K.m) x'
  have a3 := rd_err (2 * 1024 * K.m) y
  have a4 := rd_err (2 * 1024 * K.m) y'
  have a5 := rd_err (2 * 1024 * K.m) W
  have a6 := rd_err (2 * 1024 * K.m) W'
  generalize (2 * 1024 * K.m * x + 𝐪ₙ) / (2 * 𝐪ₙ) = a at *
  generalize (2 * 1024 * K.m * x' + 𝐪ₙ) / (2 * 𝐪ₙ) = a' at *
  generalize (2 * 1024 * K.m * y + 𝐪ₙ) / (2 * 𝐪ₙ) = b at *
  generalize (2 * 1024 * K.m * y' + 𝐪ₙ) / (2 * 𝐪ₙ) = b' at *
  generalize (2 * 1024 * K.m * W + 𝐪ₙ) / (2 * 𝐪ₙ) = c at *
  generalize (2 * 1024 * K.m * W' + 𝐪ₙ) / (2 * 𝐪ₙ) = c' at *
  clear r
  rcases hm with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rw [m] at h a1 a2 a3 a4 a5 a6
  · obtain ⟨z, hz⟩ := near16 c c' a a' b b' h
    have := arc16 (y := (W : Int) - W' + (x - x') + (y - y') - 𝐪 * z) hz (by clear g p p' h; omega)
    exact ⟨-((W : Int) - W' + (x - x') + (y - y') - 𝐪 * z), by clear g p p' h a1 a2 a3 a4 a5 a6 hz; omega, wrap p p' g⟩
  · obtain ⟨z, hz⟩ := near44 c c' a a' b b' h
    have := arc44 (y := (W : Int) - W' + (x - x') + (y - y') - 𝐪 * z) hz (by clear g p p' h; omega)
    exact ⟨-((W : Int) - W' + (x - x') + (y - y') - 𝐪 * z), by clear g p p' h a1 a2 a3 a4 a5 a6 hz; omega, wrap p p' g⟩

theorem exc_near (K : Layer) (ho : K.off = K.toLevel.offs) (hl : 4 ≤ K.l) {T : Nat} (hm : (K.m = 16 ∧ T = 524799) ∨ (K.m = 44 ∧ T = 190836))
    {A : Mat} (h : ¬ K.Uniq A) : ∃ x ∈ gList, Sm.ones 256 (zs K.l (gOf x)) ≤ 44 ∧ Near K.k K.l T (gOf x) A := by
  unfold Layer.Uniq at h
  simp only [Classical.not_forall] at h
  obtain ⟨w, y, y', k, k', hk, hk', eq, ne⟩ := h
  let δ := cut 512 fun m => dvec y (512 + m) - dvec y' (512 + m)
  have rg : ∀ m, -1 ≤ δ m ∧ δ m ≤ 1 := fun m => by
    have := dvec_range y (512 + m); have := dvec_range y' (512 + m)
    simp only [δ, cut]; split <;> omega
  refine ⟨(k, k', δ), List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_flatMap.2 ⟨k', List.mem_range.2 hk', List.mem_map.2
    ⟨δ, mem_boxes (supp_cut _ _) fun i _ => ?_, rfl⟩⟩⟩, ?_, ?_⟩
  · have := rg i; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · obtain ⟨m, hm, c⟩ : ∃ m, m < 512 ∧ dvec y (512 + m) ≠ dvec y' (512 + m) :=
      Classical.byContradiction fun n => ne (dvec_inj fun m hm => Classical.byContradiction fun c => n ⟨m, hm, c⟩)
    refine few_zeros (l := 2 + m / 256) (j := m % 256) (by omega) (by omega) ?_ fun j _ => ?_
    · unfold gOf
      rw [if_neg (by omega), show 256 * (2 + m / 256) + m % 256 - 512 = m by omega]
      have d : δ m = dvec y (512 + m) - dvec y' (512 + m) := cut_lt _ hm
      dsimp only
      omega
    · unfold gOf; rw [if_neg (by omega)]; dsimp only; generalize 256 * (2 + m / 256) + j - 512 = u; exact rg u
  · obtain ⟨e, he⟩ := Classical.axiomOfChoice (r := fun (n : Nat) (e : Int) => n < K.k * 256 → (-(T : Int) ≤ e ∧ e ≤ T) ∧
        (coef (mv K.l A (Sm.polyQ (gOf (k, k', δ))) (n / 256)) (n % 256) + e % 𝐪) % 𝐪 = 0) fun n => by
      by_cases hn : n < K.k * 256
      · obtain ⟨e, h1, h2⟩ := arc K ho hm A w _ _ k k' n (eq n (by unfold Level.d2; omega))
        refine ⟨e, fun _ => ⟨h1, ?_⟩⟩
        rw [mat_g, mat_xo (by omega), mat_xo (by omega)]
        rw [if_pos (by omega), if_pos (by omega)] at h2
        exact h2
      · exact ⟨0, fun c => absurd c hn⟩
    refine ⟨cut (K.k * 256) e, ⟨supp_cut _ _, fun m => ?_⟩, (phiG_zero_iff _ _).2 fun i hi => ?_⟩
    · unfold cut; split
      · next c => exact (he m c).1
      · omega
    · have l : mv K.l A (Sm.polyQ (join K.l (gOf (k, k', δ)) (cut (K.k * 256) e))) i = mv K.l A (Sm.polyQ (gOf (k, k', δ))) i := by
        unfold mv
        exact sumTo_congr fun l hl => congrArg _ (Assemble.ofInts_congr fun j hj => by unfold join; rw [if_pos (by omega)])
      rw [l, ← Assemble.ofInts_coef (_ + _), ← Assemble.ofInts_coef 0]
      refine Assemble.ofInts_congr fun j hj => ?_
      have a := (he (256 * i + j) (by omega)).2
      rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at a
      have z : coef 0 j = 0 := by unfold coef; rw [coeff_zero]; rfl
      have p : coef (Sm.polyQ (join K.l (gOf (k, k', δ)) (cut (K.k * 256) e)) (K.l + i)) j = e (256 * i + j) % 8380417 := by
        unfold Sm.polyQ; rw [Assemble.coef_ofInts _ hj]; unfold join
        rw [if_neg (by omega), show 256 * (K.l + i) + j - K.l * 256 = 256 * i + j by omega, cut_lt _ (by omega)]
      rw [Assemble.coef_add, p, z]
      exact congrArg (· % 8380417) a

theorem rare_of (K : Layer) (ho : K.off = K.toLevel.offs) (hl : 4 ≤ K.l) {T : Nat} (hm : (K.m = 16 ∧ T = 524799) ∨ (K.m = 44 ∧ T = 190836))
    (fig : ∀ κ, κ < 45 → (2 * T + 1) ^ (K.k * (256 - κ)) * 8380417 ^ (K.k * κ) * (2 ^ 30 * 3 ^ 512 * 2 ^ 2800) ≤ 8380417 ^ (K.k * 256)) :
    K.matLaw.Pr (fun A => decide (¬ K.Uniq A)) ≤ 1 / 2 ^ 2800 := by
  refine Rat.le_trans (Skel.le_of_eq' (congrArg K.matLaw.Pr (funext fun A => decide_eq_decide.2 Iff.rfl))) (Rat.le_trans (union K.matLaw gList (fun x A => Sm.ones 256 (zs K.l (gOf x)) ≤ 44 ∧ Near K.k K.l T (gOf x) A)
    (c := 1 / ((2 ^ 30 * 3 ^ 512 * 2 ^ 2800 : Nat) : Rat)) (P := fun A => ¬ K.Uniq A) (fun A h => exc_near K ho hl hm h) fun x _ => ?_) ?_)
  · by_cases c : Sm.ones 256 (zs K.l (gOf x)) ≤ 44
    · simp only [c, true_and]
      exact near_le K.toLevel (by omega) (by omega) (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))) fig c
    · simp only [c, false_and, decide_false]
      exact Rat.le_trans (le_of_eq' (Dist.E_zero _)) (Skel.div_nonneg' zero_le_one' Rat.natCast_nonneg)
  · rw [gList_length]; decide +kernel
end Lighter.StU
