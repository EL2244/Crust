import Pins.Laws
import Signer.Stmt
import Lang.Eval
/-! The three problems against their forms over the integers. -/
namespace MlDsa.Pins
open Lean.Grind Sig.Polys Problems Lattice Params Skel Skel.Dist Classical
open Sig hiding q
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] List.range

theorem mass_draws {α : Type} {d : Dist α} (h : d.mass = 1) (a : α) (n : Nat) : (draws d a n).mass = 1 := prodF_mass _ (fun _ => h) _
theorem mass_nat {n : Nat} (h : 0 < n) : (unifNat n).mass = 1 :=
  mass_unif fun e => by have := congrArg List.length e; rw [List.length_range] at this; simp at this; omega
theorem mass_map {α β : Type} (d : Dist α) (f : α → β) : (d.map f).mass = d.mass := E_map ..
theorem mass_mat : matLaw.mass = 1 := (mass_map ..).trans (mass_draws (mass_nat (by decide)) ..)
theorem mass_flat : flatT.mass = 1 := (mass_map ..).trans (mass_draws (mass_nat (by decide)) ..)
theorem mass_key : keyLaw.mass = 1 := mass_draws ((mass_map ..).trans (mass_nat (by decide))) ..
theorem one {α : Type} {d : Dist α} (h : d.mass = 1) (c : Rat) : d.E (fun _ => c) = c := by rw [E_const, h, Rat.one_mul]
theorem key_small {s : Nat → Int} (h : keyLaw.Supp s) : Small η (256 * (l + k)) s := fun n hn => by
  obtain ⟨x, ⟨w, hw, -⟩, e⟩ := supp_map (prodF_supp h n (List.mem_range.2 hn))
  obtain ⟨y, hy, z⟩ := List.mem_map.1 hw
  cases z
  have := List.mem_range.1 hy
  simp only [η]; omega
theorem sample_congr (A : Mat) {s s' : Nat → Int} (h : ∀ n < 256 * (l + k), s n = s' n) : sample A s = sample A s' := by
  refine List.map_congr_left fun n hn => ?_
  have := List.mem_range.1 hn
  rw [h _ (by omega), show times A s (n / 256) (n % 256) = times A s' (n / 256) (n % 256) from
    congrArg List.sum (List.map_congr_left fun m hm => congrArg List.sum (List.map_congr_left fun i hi => by
      have a := List.mem_range.1 hm
      have b := List.mem_range.1 hi
      dsimp only
      split
      · rw [h _ (by omega)]
      · rw [h (256 * m + _) (by omega)]))]
/-- Few vectors t are samples. -/
theorem few (A : Mat) : flatT.Pr (fun t => ∃ s, Small η (256 * (l + k)) s ∧ t = sample A s) ≤
    ((2 * η + 1 : Nat) : Rat) ^ (256 * (l + k)) * (1 / (q : Rat) ^ (256 * k)) := by
  have p : (0 : Rat) < ((2 * η + 1 : Nat) : Rat) ^ (256 * (l + k)) := Rat.pow_pos (by decide)
  have key := key_point
  generalize ((2 * η + 1 : Nat) : Rat) ^ (256 * (l + k)) = c at p key
  have a : ∀ t, ind (decide (∃ s, Small η (256 * (l + k)) s ∧ t = sample A s)) ≤ c * keyLaw.E fun s => ind (t = sample A s) := fun t => by
    by_cases e : ∃ s, Small η (256 * (l + k)) s ∧ t = sample A s
    · obtain ⟨s₀, x, rfl⟩ := e
      have b : 1 / c ≤ keyLaw.E fun s => ind (sample A s₀ = sample A s) := key s₀ x ▸ E_mono _ fun s => by
        dsimp only
        by_cases z : ∀ n < 256 * (l + k), s n = s₀ n
        · rw [decide_eq_true (sample_congr A z).symm]; exact ind_le_one _
        · rw [decide_eq_false z]; exact ind_nonneg _
      refine Rat.le_trans (ind_le_one _) (Rat.le_trans (le_of_eq' ?_) (Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt p)))
      rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt p)]
    · rw [decide_eq_false e]; exact Rat.mul_nonneg (Rat.le_of_lt p) (E_nonneg _ fun _ => ind_nonneg _)
  refine Rat.le_trans (E_mono _ a) (le_of_eq' ?_)
  rw [E_mul_left, E_comm, E_congr (f := fun s => flatT.E fun t => ind (t = sample A s)) _ fun s => flat_point (sample A s) (by rw [sample, List.length_map, List.length_range]), one mass_key]

theorem learning :
    (∀ D, advMLWE D = matLaw.E fun A => keyLaw.E (fun s => (D A (sample A s)).Pr id) - flatT.E fun t => (D A t).Pr id) ∧
    (∀ D : Mat → Dist Bool, advMLWE (fun A _ => D A) = 0) ∧
    1 - 1 / 2 ^ 256 ≤ advMLWE fun A t => .pure (∃ s, Small η (256 * (l + k)) s ∧ t = sample A s) := by
  have a : ∀ D, advMLWE D = matLaw.E fun A => keyLaw.E (fun s => (D A (sample A s)).Pr id) - flatT.E fun t => (D A t).Pr id := fun D => by
    rw [E_sub, advMLWE]; simp only [tOf_eq]
  refine ⟨a, fun D => ?_, ?_⟩
  · rw [a, E_congr _ fun A => by rw [one mass_key, one mass_flat, Rat.sub_self], E_zero]
  · rw [a, ← one mass_mat (1 - 1 / 2 ^ 256)]
    refine E_mono _ fun A => ?_
    have b := Rat.le_trans (few A) (show _ ≤ (1 : Rat) / 2 ^ 256 by decide +kernel)
    simp only [Pr, E_pure, id] at b ⊢
    rw [E_congr_supp (d := keyLaw) (g := fun _ => 1) fun s hs => by rw [decide_eq_true ⟨s, key_small hs, rfl⟩]; rfl, one mass_key]
    generalize flatT.E _ = x at b ⊢
    grind

theorem shortVector :
    (∀ B, Signer.succMSIS B = matLaw.E fun A => (B A).Pr fun x => (∃ n < 256 * (l + k), x n ≠ 0) ∧ Small ζstar (256 * (l + k)) x ∧
      ∀ i < k, ∀ j < 256, (times A x i j + x (256 * (l + i) + j)) % q = 0) ∧ 4 * ζstar < q ∧
    (∀ B : Signer.Red, B.adv false = advMLWE B.dist + succSTM B.solve ∧ B.adv true = B.adv false + Signer.succMSIS B.short) ∧
    ∀ a b n, Signer.all a b n = a + perCall * (b + n + 1) := by
  refine ⟨fun B => E_congr _ fun A => E_congr _ fun x => congrArg ind (decide_eq_decide.2 (and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun i => forall_congr' fun _ => ?_)))), by decide, fun B => by simp [Signer.Red.adv], fun _ _ _ => rfl⟩
  rw [eq_iff]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [← cast_zero, cast_abar A x i hj, show (0 : Rq).coeff j = 0 from NP.zero_f _]

theorem selfTarget :
    (∀ A t c (x : Sol), x.Ok A t c ↔ (∀ i j, 0 ≤ x.w1 i j ∧ x.w1 i j * (2 * γ₂) < q - 1) ∧ Small ζ (256 * l) x.z ∧ Small ζ (256 * k) x.e ∧
      ∀ i < k, ∀ j < 256, (times A x.z i j - conv c.coeff (fun n => (t.getD (256 * i + n) 0).val) j + x.e (256 * i + j) - 2 * γ₂ * x.w1 i j) % q = 0) ∧
    (∀ B, succSTM B = (unifT Sb).E fun sb => matLaw.E fun A => flatT.E fun t => ((B sb A t).run (lazy (FinSum.univ Y)) []).E fun (x, T) =>
      (lazy (FinSum.univ Y) T (x.μ ++ Encode.w1Encode x.w1)).Pr fun (y, _) => x.Ok A t (Env.chal ⟨fun _ => A, sb⟩ y)) ∧
    ∀ O (E : Env) (y : Y), let c := (bytesOf y).take hashBytes
      Gives O (hash .shake256 c ballBytes) (bytesOf (E.sb fun i => y (.ofNat 64 i))) → Gives O ((Fips.sampleInBall c).map (.ofCoeffs ·.1)) (E.chal y) := by
  refine ⟨fun A t c x => and_congr (forall_congr' fun i => forall_congr' fun j => by simp only [γ₂, q]; omega) (and_congr
    (forall_congr' fun n => forall_congr' fun _ => by simp only [ζ, γ₁, γ₂, τ, η, q]; omega) (and_congr
    (forall_congr' fun n => forall_congr' fun _ => by simp only [ζ, γ₁, γ₂, τ, η, q]; omega) (forall_congr' fun i => forall_congr' fun _ => ?_))), fun B => ?_, fun O E y h => ?_⟩
  · rw [eq_iff]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    have a : toq c = ofInts c.coeff := NP.ext_coeff fun n hn => by unfold ofInts; rw [NP.coeff_ofCoeffs _ hn]; rfl
    have b : polyQ (t.getD · 0) 0 i = ofInts fun n => (t.getD (256 * i + n) 0).val := by
      unfold polyQ ofInts; congr 1; funext n; rw [Nat.zero_add]; exact (ZP.intCast_val _).symm
    rw [← cast_zero, Ring.intCast_sub, Ring.intCast_add, Ring.intCast_sub, cast_times A _ i hj, cast_conv _ _ hj, ← a, ← b, ← coeff_poly _ i hj]
    unfold ofInts
    rw [NP.coeff_ofCoeffs _ hj]
    exact (by grind : ∀ a b c d : Sig.Fq, a - b + c = d ↔ a - b + c - d = 0) _ _ _ _
  · simp only [succSTM, Prog.out, sysH, askH, Prog.map, Pr, E_map, E_bind, E_pure, id, Prog.E_run_bind, Prog.run, Prog.bind]
  · have e : (fun i => Fin.ofNat 256 (((bytesOf y).take hashBytes).getD i.val 0)) = fun i : Fin hashBytes => y (.ofNat 64 i) := funext fun i => by
      have a : i.val < hashBytes := i.isLt
      have b : i.val < 64 := Nat.lt_of_lt_of_le a (by decide)
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt a, bytesOf, List.getElem?_map, List.getElem?_eq_getElem (by simpa using b)]
      simp only [List.getElem_finRange, Option.map_some, Option.getD_some, Fin.ofNat_val_eq_self]
      exact congrArg y (Fin.ext (Nat.mod_eq_of_lt b).symm)
    refine Gives.bind (Gives.bind h (show Gives O (.ret _) _ from rfl)) ?_
    exact congrArg (fun z => let s := bytesOf (E.sb z); sampleInBall (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8)) e
end MlDsa.Pins
