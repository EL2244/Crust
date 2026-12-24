import Model.Smooth.PD
import Model.Smooth.Ring
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum th G exp

noncomputable def nsq (n : Nat) (v : Nat → ℝ) : ℝ := sumTo n (fun i => v i * v i)
noncomputable def comb (k : Nat) (b : Nat → Nat → ℝ) (a : Nat → ℝ) : Nat → ℝ := fun i => sumTo k (fun j => a j * b j i)

section ordered
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem term_le_sumTo {n k : Nat} {f : Nat → R} (h0 : ∀ i, i < n → 0 ≤ f i) (hk : k < n) : f k ≤ sumTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumTo_succ]
    by_cases e : k = n
    · subst e
      have := sumTo_nonneg (n := k) (f := f) (fun i hi => h0 i (by omega))
      grind
    · have := ih (fun i hi => h0 i (by omega)) (by omega)
      have := h0 n (by omega)
      grind

theorem gs_mul_self_nonneg (a : R) : 0 ≤ a * a := by
  rw [← Semiring.pow_two]; exact OrderedRing.sq_nonneg

theorem eq_zero_of_mul_self_le {a : R} (h : a * a ≤ 0) : a = 0 := by
  apply Classical.byContradiction; intro h0
  have := OrderedRing.sq_pos h0
  rw [Semiring.pow_two] at this
  grind
end ordered

noncomputable def ipr (n : Nat) (v w : Nat → ℝ) : ℝ := sumTo n (fun i => v i * w i)
noncomputable def proj (n : Nat) (u : Nat → ℝ) (b : Nat → Nat → ℝ) : Nat → Nat → ℝ :=
  fun j i => b j i - ipr n (b j) u / nsq n u * u i
noncomputable def lamb (n k : Nat) (u : Nat → ℝ) (b : Nat → Nat → ℝ) (a : Nat → ℝ) : ℝ :=
  sumTo k (fun j => a j * (ipr n (b j) u / nsq n u))

theorem nsq_nonneg (n : Nat) (v : Nat → ℝ) : 0 ≤ nsq n v := sumTo_nonneg (fun _ _ => gs_mul_self_nonneg _)

theorem nsq_congr {n : Nat} {v w : Nat → ℝ} (h : ∀ i, i < n → v i = w i) : nsq n v = nsq n w :=
  sumTo_congr (fun i hi => by rw [h i hi])

theorem nsq_add_orth (n : Nat) (v u : Nat → ℝ) (r : ℝ) (h : ipr n v u = 0) :
    nsq n (fun i => v i + r * u i) = nsq n v + r * r * nsq n u := by
  unfold ipr at h
  unfold nsq
  have e : sumTo n (fun i => (v i + r * u i) * (v i + r * u i))
      = sumTo n (fun i => (v i * v i + (r * r) * (u i * u i)) + (2 * r) * (v i * u i)) :=
    sumTo_congr (fun i _ => by grind)
  rw [e, sumTo_add n (fun i => v i * v i + (r * r) * (u i * u i)) (fun i => (2 * r) * (v i * u i)),
    sumTo_add n (fun i => v i * v i) (fun i => (r * r) * (u i * u i)),
    sumTo_mul_left n (r * r) (fun i => u i * u i), sumTo_mul_left n (2 * r) (fun i => v i * u i), h]
  grind

theorem proj_orth {n : Nat} {u : Nat → ℝ} (b : Nat → Nat → ℝ) (hN : nsq n u ≠ 0) (j : Nat) :
    ipr n (proj n u b j) u = 0 := by
  have e : ∀ μ : ℝ, ipr n (fun i => b j i - μ * u i) u = ipr n (b j) u - μ * nsq n u := by
    intro μ
    unfold ipr nsq
    rw [← sumTo_mul_left n μ (fun i => u i * u i), ← sumTo_sub]
    exact sumTo_congr (fun i _ => by grind)
  have m := Field.mul_inv_cancel hN
  show ipr n (fun i => b j i - ipr n (b j) u / nsq n u * u i) u = 0
  rw [e, Field.div_eq_mul_inv]
  generalize (nsq n u)⁻¹ = w at *
  generalize nsq n u = N at *
  generalize ipr n (b j) u = p at *
  grind

theorem comb_orth {n : Nat} {u : Nat → ℝ} (k : Nat) (b : Nat → Nat → ℝ) (a : Nat → ℝ) (hN : nsq n u ≠ 0) :
    ipr n (comb k (proj n u b) a) u = 0 := by
  have e : ipr n (comb k (proj n u b) a) u
      = sumTo n (fun i => sumTo k (fun j => a j * (proj n u b j i * u i))) := by
    unfold ipr comb
    exact sumTo_congr (fun i _ => by
      rw [← sumTo_mul_right]; exact sumTo_congr (fun j _ => by grind))
  rw [e, sumTo_comm]
  apply sumTo_eq_zero
  intro j _
  rw [sumTo_mul_left n (a j) (fun i => proj n u b j i * u i)]
  have := proj_orth b hN j
  unfold ipr at this
  rw [this]; grind

theorem comb_succ (n k : Nat) (b : Nat → Nat → ℝ) (a : Nat → ℝ) (i : Nat) :
    comb (k + 1) b a i = comb k (proj n (b k) b) a i + (a k + lamb n k (b k) b a) * b k i := by
  have e : comb k (proj n (b k) b) a i = comb k b a i - lamb n k (b k) b a * b k i := by
    unfold comb lamb proj
    rw [← sumTo_mul_right, ← sumTo_sub]
    exact sumTo_congr (fun j _ => by grind)
  have e2 : comb (k + 1) b a i = comb k b a i + a k * b k i := sumTo_succ _ _
  rw [e, e2]; grind

theorem comb_congr (k : Nat) (b : Nat → Nat → ℝ) {a a' : Nat → ℝ} (h : ∀ j, j < k → a j = a' j) :
    comb k b a = comb k b a' := funext fun _ => sumTo_congr (fun j hj => by rw [h j hj])

theorem lamb_congr (n k : Nat) (u : Nat → ℝ) (b : Nat → Nat → ℝ) {a a' : Nat → ℝ} (h : ∀ j, j < k → a j = a' j) :
    lamb n k u b a = lamb n k u b a' := sumTo_congr (fun j hj => by rw [h j hj])

theorem nsq_proj_le {n : Nat} {u : Nat → ℝ} (b : Nat → Nat → ℝ) (hN : nsq n u ≠ 0) (j : Nat) :
    nsq n (proj n u b j) ≤ nsq n (b j) := by
  have e := nsq_add_orth n (proj n u b j) u (ipr n (b j) u / nsq n u) (proj_orth b hN j)
  have e2 : nsq n (fun i => proj n u b j i + ipr n (b j) u / nsq n u * u i) = nsq n (b j) :=
    nsq_congr (fun i _ => by unfold proj; grind)
  have := Noise.mul_nonneg' (gs_mul_self_nonneg (ipr n (b j) u / nsq n u)) (nsq_nonneg n u)
  grind

theorem div_le_div_of_le {t N M : ℝ} (ht : 0 < t) (hN : 0 < N) (h : N ≤ M) : t / M ≤ t / N := by
  have hM : 0 < M := by grind
  have m1 := Field.mul_inv_cancel (a := N) (by grind)
  have m2 := Field.mul_inv_cancel (a := M) (by grind)
  have p := Noise.mul_le_right (c := t) (by grind) h
  apply Noise.le_of_mul_le (Noise.mul_pos' hN hM)
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  have e1 : N * M * (t * M⁻¹) = N * t * (M * M⁻¹) := by grind
  have e2 : N * M * (t * N⁻¹) = M * t * (N * N⁻¹) := by grind
  rw [e1, e2, m1, m2]; grind

theorem exp_split {t N : ℝ} (A r : ℝ) :
    exp (-((A + r * r * N) / (2 * t))) = exp (-(A / (2 * t))) * rho (t / N) r := by
  unfold rho
  rw [← exp_add]; congr 1
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv]
  generalize t⁻¹ = j
  generalize (2 : ℝ)⁻¹ = h
  grind

theorem gs_flat (n k : Nat) (b : Nat → Nat → ℝ) {M t : ℝ} (ht : 0 < t) (hM0 : 0 < M)
    (hind : ∀ a : Nat → ℝ, (∀ i, i < n → comb k b a i = 0) → ∀ j, j < k → a j = 0)
    (hM : ∀ j, j < k → nsq n (b j) ≤ M) (he : eps (t / M) ≤ 1) :
    ∃ D : ℝ, G (t / M) ^ k ≤ D ∧ ∀ c : Nat → ℝ, ∃ s,
      HasSum (Supp k) (fun z : Nat → Int => exp (-(nsq n (comb k b (fun j => (z j : ℝ) + c j)) / (2 * t)))) s ∧
      D * (1 - eps (t / M)) ^ k ≤ s ∧ s ≤ D * (1 + eps (t / M)) ^ k := by
  induction k generalizing b with
  | zero =>
    refine ⟨1, by rw [Semiring.pow_zero]; exact Std.le_refl _, fun c => ⟨1, ?_, ?_, ?_⟩⟩
    · have e : ∀ z : Nat → Int, exp (-(nsq n (comb 0 b (fun j => (z j : ℝ) + c j)) / (2 * t))) = 1 := by
        intro z
        have : nsq n (comb 0 b (fun j => (z j : ℝ) + c j)) = 0 := by
          unfold nsq comb
          exact sumTo_eq_zero (fun i _ => by rw [sumTo_zero]; grind)
        rw [this, Field.div_eq_mul_inv, show -((0 : ℝ) * (2 * t)⁻¹) = 0 by grind, exp_zero]
      have h := hasSum_supp_zero (α := Int) (P := All) (F := fun _ => (1 : ℝ)) trivial (by grind)
      exact h.congr (fun a => ⟨fun x => x.1, fun x => ⟨x, trivial⟩⟩) (fun a _ => (e a).symm)
    · rw [Semiring.pow_zero]; grind
    · rw [Semiring.pow_zero]; grind
  | succ k ih =>
    have hN : nsq n (b k) ≠ 0 := by
      intro h0
      have h1 := hind (fun j => if j = k then 1 else 0) (fun i hi => by
        have z : b k i = 0 := by
          apply eq_zero_of_mul_self_le
          have := term_le_sumTo (n := n) (f := fun i => b k i * b k i) (fun _ _ => gs_mul_self_nonneg _) hi
          unfold nsq at h0
          rw [h0] at this; exact this
        unfold comb
        apply sumTo_eq_zero
        intro j _
        show (if j = k then (1 : ℝ) else 0) * b j i = 0
        by_cases e : j = k
        · rw [e, z]; grind
        · rw [if_neg e]; grind) k (by omega)
      rw [if_pos rfl] at h1
      grind
    have hNp : 0 < nsq n (b k) := by have := nsq_nonneg n (b k); grind
    have hNM := hM k (by omega)
    have tM := div_pos' ht hM0
    have tN := div_pos' ht hNp
    have hle := div_le_div_of_le ht hNp hNM
    obtain ⟨D', hD', hc'⟩ := ih (proj n (b k) b) (fun a ha j hj => by
        have h1 := hind (upd a k (-(lamb n k (b k) b a))) (fun i hi => by
          have ag : ∀ j, j < k → upd a k (-(lamb n k (b k) b a)) j = a j := fun j hj => if_neg (by omega)
          rw [comb_succ n, comb_congr k _ ag, lamb_congr n k _ _ ag, ha i hi]
          have : upd a k (-(lamb n k (b k) b a)) k = -(lamb n k (b k) b a) := if_pos rfl
          rw [this]; grind) j (by omega)
        rwa [show upd a k (-(lamb n k (b k) b a)) j = a j from if_neg (by omega)] at h1)
      (fun j hj => Std.le_trans (nsq_proj_le b hN j) (hM j (by omega)))
    have g1 := G_pos tM
    have g2 := G_pos tN
    have g3 := G_mono tM hle
    have e0 := eps_nonneg tM
    have e1 := eps_anti tM hle
    have gk := pow_nonneg' (Std.le_of_lt g1) k
    refine ⟨D' * G (t / nsq n (b k)), ?_, fun c => ?_⟩
    · rw [Semiring.pow_succ]; exact Noise.mul_le_mul4 gk hD' (Std.le_of_lt g1) g3
    obtain ⟨s', hs', lo, hi⟩ := hc' c
    let E' : (Nat → Int) → ℝ := fun z =>
      exp (-(nsq n (comb k (proj n (b k) b) (fun j => (z j : ℝ) + c j)) / (2 * t)))
    let c0 : (Nat → Int) → ℝ := fun z => -(c k + lamb n k (b k) b (fun j => (z j : ℝ) + c j))
    have Ep : ∀ z, 0 ≤ E' z := fun z => Std.le_of_lt (exp_pos _)
    have up : ∀ z, E' z * th (t / nsq n (b k)) (c0 z) ≤ (G (t / nsq n (b k)) * (1 + eps (t / M))) * E' z := fun z => by
      have a := th_le tN (c0 z)
      have b := Noise.mul_le_left (Std.le_of_lt g2) (show 1 + eps (t / nsq n (b k)) ≤ 1 + eps (t / M) by grind)
      have := Noise.mul_le_left (Ep z) (Std.le_trans a b)
      grind
    have dn : ∀ z, (G (t / nsq n (b k)) * (1 - eps (t / M))) * E' z ≤ E' z * th (t / nsq n (b k)) (c0 z) := fun z => by
      have a := le_th tN (c0 z)
      have b := Noise.mul_le_left (Std.le_of_lt g2) (show 1 - eps (t / M) ≤ 1 - eps (t / nsq n (b k)) by grind)
      have := Noise.mul_le_left (Ep z) (Std.le_trans b a)
      grind
    have cu : 0 ≤ G (t / nsq n (b k)) * (1 + eps (t / M)) := Noise.mul_nonneg' (Std.le_of_lt g2) (by grind)
    have cd : 0 ≤ G (t / nsq n (b k)) * (1 - eps (t / M)) := Noise.mul_nonneg' (Std.le_of_lt g2) (by grind)
    have hu := hs'.mul_left cu
    have hd := hs'.mul_left cd
    have hg : HasSum (Supp k) (fun z => E' z * th (t / nsq n (b k)) (c0 z)) _ :=
      hu.sub (fun _ h => h) (fun z _ => Noise.mul_nonneg' (Ep z) (Std.le_of_lt (th_pos tN _))) (fun z _ => up z)
    have s1 := hg.le hu.ub (fun _ h => h) (fun z _ => up z)
    have s2 := hd.le hg.ub (fun _ h => h) (fun z _ => dn z)
    have pair := (hasSum_sigma (S := Supp k) (T := fun _ => (All : Int → Prop))
      (F := fun z x => E' z * rho (t / nsq n (b k)) ((x : ℝ) - c0 z))
      (fun z _ => (th_hasSum tN (c0 z)).mul_left (Ep z))).2 hg
    have pair2 := pair.congr (S' := fun p : (Nat → Int) × Int => Supp k p.1 ∧ All (upd p.1 k p.2))
      (g := fun p => exp (-(nsq n (comb (k + 1) b (fun j => ((upd p.1 k p.2 j : Int) : ℝ) + c j)) / (2 * t))))
      (fun _ => Iff.rfl) (fun p _ => by
        have ag : ∀ j, j < k → ((upd p.1 k p.2 j : Int) : ℝ) + c j = (p.1 j : ℝ) + c j := fun j hj => by
          rw [show upd p.1 k p.2 j = p.1 j from if_neg (by omega)]
        have ak : upd p.1 k p.2 k = p.2 := if_pos rfl
        rw [nsq_congr (fun i _ => comb_succ n k b _ i), nsq_add_orth n _ _ _ (comb_orth k b _ hN), exp_split,
          comb_congr k _ ag, lamb_congr n k _ _ ag, ak]
        show E' p.1 * rho _ ((p.2 : ℝ) - -(c k + _)) = E' p.1 * rho _ _
        congr 2; grind)
    have fin := (hasSum_snoc k (P := All)
      (F := fun z : Nat → Int => exp (-(nsq n (comb (k + 1) b (fun j => (z j : ℝ) + c j)) / (2 * t))))).1 pair2
    refine ⟨_, fin.congr (fun a => ⟨fun x => x.1, fun x => ⟨x, trivial⟩⟩) (fun _ _ => rfl), ?_, ?_⟩
    · have := Noise.mul_le_left cd lo
      rw [Semiring.pow_succ]
      refine Std.le_trans ?_ (Std.le_trans this s2)
      grind
    · have := Noise.mul_le_left cu hi
      rw [Semiring.pow_succ]
      refine Std.le_trans (Std.le_trans s1 this) ?_
      grind

def addMul (x : NP Int) (v z : Nat → Int) : Nat → Int := cut 256 (fun i => v i + (x * NP.ofCoeffs z).coeff i)

theorem ip_pos (x : NP Int) (hx : x ≠ 0) : 0 < NP.ip x x := by
  apply Classical.byContradiction; intro h
  apply hx
  apply NP.ext_coeff
  intro i hi
  have a := term_le_sumTo (n := 256) (f := fun i => x.coeff i * x.coeff i) (fun _ _ => gs_mul_self_nonneg _) hi
  have z : x.coeff i = 0 := eq_zero_of_mul_self_le (by unfold NP.ip at h; omega)
  rw [z]; exact (NP.zero_f _).symm

noncomputable def toR (x : NP Int) : NP ℝ := NP.map NP.isHom_intCast x
noncomputable def basis (x : NP Int) : Nat → Nat → ℝ := fun j i => ((x.f ((i : Int) - (j : Int)) : Int) : ℝ)

theorem comb_basis (x : NP Int) (a : Nat → ℝ) (i : Nat) :
    comb 256 (basis x) a i = (NP.ofCoeffs a * toR x).coeff i := by
  unfold comb NP.coeff
  rw [NP.mul_f]
  exact sumTo_congr (fun j hj => by
    rw [show (NP.ofCoeffs a).f j = a j from NP.coeff_ofCoeffs a hj]; rfl)

theorem toR_ofCoeffs (z : Nat → Int) : toR (NP.ofCoeffs z) = NP.ofCoeffs (fun j => (z j : ℝ)) :=
  NP.ext_coeff (fun i hi => by
    rw [NP.coeff_ofCoeffs _ hi]
    show (((NP.ofCoeffs z).coeff i : Int) : ℝ) = _
    rw [NP.coeff_ofCoeffs _ hi])

theorem toR_mul (x y : NP Int) : toR (x * y) = toR x * toR y := (NP.isHom_map NP.isHom_intCast).map_mul x y

theorem nsq_basis (x : NP Int) (j : Nat) : nsq 256 (basis x j) = ((NP.ip x x : Int) : ℝ) := by
  have e := sumTo_shift 256 (fun i => x.f i * x.f i) (fun i => by
    rw [show i + ((256 : Nat) : Int) = i + 256 from rfl, x.anti]; grind) (-(j : Int))
  have e2 : NP.ip x x = sumTo 256 (fun i => x.f ((i : Int) + -(j : Int)) * x.f ((i : Int) + -(j : Int))) := e.symm
  rw [e2, intCast_sumTo]
  unfold nsq basis
  exact sumTo_congr (fun i _ => by rw [Ring.intCast_mul, Int.sub_eq_add_neg])

theorem rhoV_eq_exp (n : Nat) (t : ℝ) (y : Nat → Int) (w : Nat → ℝ) (h : ∀ i, i < n → (y i : ℝ) = w i) :
    rhoV n (fun _ => t) (fun _ => 0) y = exp (-(nsq n w / (2 * t))) := by
  unfold rhoV rho
  rw [prodTo_exp n (fun i => -(((y i : ℝ) - 0) * ((y i : ℝ) - 0) / (2 * t)))]
  congr 1
  unfold nsq
  rw [Field.div_eq_mul_inv, ← sumTo_mul_right, ← sumTo_neg]
  exact sumTo_congr (fun i hi => by rw [h i hi, Field.div_eq_mul_inv]; grind)

theorem mul_flat (x : NP Int) (hx : x ≠ 0) {M t : ℝ} (ht : 0 < t) (hM : ((NP.ip x x : Int) : ℝ) ≤ M)
    (he : eps (t / M) ≤ 1) :
    ∃ D : ℝ, G (t / M) ^ 256 ≤ D ∧ ∀ v : Nat → Int, ∃ s,
      HasSum (Supp 256) (fun z : Nat → Int => rhoV 256 (fun _ => t) (fun _ => 0) (addMul x v z)) s ∧
      D * (1 - eps (t / M)) ^ 256 ≤ s ∧ s ≤ D * (1 + eps (t / M)) ^ 256 := by
  obtain ⟨y, N, hN, hxy⟩ := exists_norm x hx
  have hM0 : 0 < M := by
    have := OrderedRing.pos_intCast_of_pos (R := ℝ) _ (ip_pos x hx); grind
  have hNr : (N : ℝ) ≠ 0 := by
    intro h
    rcases Int.lt_or_gt_of_ne hN with l | l
    · have := OrderedRing.neg_intCast_of_neg (R := ℝ) _ l; grind
    · have := OrderedRing.pos_intCast_of_pos (R := ℝ) _ l; grind
  have h1 : toR x * toR y = NP.C (N : ℝ) := by
    rw [← toR_mul, hxy]; exact NP.map_C _ _
  have h2 : NP.C ((N : ℝ)⁻¹) * NP.C (N : ℝ) = 1 := by
    rw [← NP.C_mul, CommSemiring.mul_comm, Field.mul_inv_cancel hNr]; rfl
  have back : ∀ w : NP ℝ, NP.C ((N : ℝ)⁻¹) * (w * toR x) * toR y = w := fun w => by
    have : NP.C ((N : ℝ)⁻¹) * (w * toR x) * toR y = NP.C ((N : ℝ)⁻¹) * (toR x * toR y) * w := by grind
    rw [this, h1, h2, Semiring.one_mul]
  obtain ⟨D, hD, hc⟩ := gs_flat 256 256 (basis x) ht hM0 (fun a ha j hj => by
      have z : NP.ofCoeffs a * toR x = 0 := NP.ext_coeff (fun i hi => by
        rw [← comb_basis, ha i hi]; exact (NP.zero_f _).symm)
      have := back (NP.ofCoeffs a)
      rw [z, Semiring.mul_zero, Semiring.zero_mul] at this
      rw [← NP.coeff_ofCoeffs a hj, ← this]; exact NP.zero_f _)
    (fun j _ => by rw [nsq_basis]; exact hM) he
  refine ⟨D, hD, fun v => ?_⟩
  obtain ⟨s, hs, b⟩ := hc (NP.C ((N : ℝ)⁻¹) * toR (NP.ofCoeffs v) * toR y).coeff
  refine ⟨s, hs.congr (fun _ => Iff.rfl) (fun z _ => (rhoV_eq_exp 256 t _ _ (fun i hi => ?_)).symm), b⟩
  have c1 : NP.C ((N : ℝ)⁻¹) * toR (NP.ofCoeffs v) * toR y * toR x = toR (NP.ofCoeffs v) := by
    refine Eq.trans ?_ (back (toR (NP.ofCoeffs v))); grind
  have c2 : NP.ofCoeffs (fun j => (z j : ℝ) + (NP.C ((N : ℝ)⁻¹) * toR (NP.ofCoeffs v) * toR y).coeff j)
      = toR (NP.ofCoeffs z) + NP.C ((N : ℝ)⁻¹) * toR (NP.ofCoeffs v) * toR y := NP.ext_coeff (fun j hj => by
    rw [NP.coeff_ofCoeffs _ hj, toR_ofCoeffs z]
    show _ = (NP.ofCoeffs (fun j => (z j : ℝ))).coeff j + _
    rw [NP.coeff_ofCoeffs _ hj]; rfl)
  rw [comb_basis, c2, Semiring.right_distrib, c1, ← toR_mul, CommSemiring.mul_comm (NP.ofCoeffs z) x]
  unfold addMul
  rw [cut_lt _ hi, Ring.intCast_add]
  show _ = (((x * NP.ofCoeffs z).coeff i : Int) : ℝ) + (((NP.ofCoeffs v).coeff i : Int) : ℝ)
  rw [NP.coeff_ofCoeffs _ hi]; grind

end Sm
