import Pins.Problems
import Target.Test
import Problems.Polys
/-! SelfTargetMSIS is not won without a query: the solution fixes c t, and two challenges rarely give the same c t. -/
namespace MlDsa.Pins
open Lean.Grind Sig.Polys Problems Lattice Params Skel Skel.Dist Classical
open Sig hiding q
open Target (Ball Fills chal cut)
open Quant.Cnt (Str)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] List.range FinSum.card unifT unifNat

theorem ind_mono {p r : Prop} {i : Decidable p} {j : Decidable r} (h : p → r) : ind (@decide p i) ≤ ind (@decide r j) := by
  by_cases z : p
  · rw [decide_eq_true (h z)]; exact ind_le_one _
  · rw [decide_eq_false z]; exact ind_nonneg _
theorem inv_le {a b : Rat} (h : 0 < a) (l : a ≤ b) : b⁻¹ ≤ 1 / a := by
  have p : 0 < b := by grind
  have := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt (Rat.mul_pos (Rat.inv_pos.2 h) (Rat.inv_pos.2 p)))
  have x := Rat.inv_mul_cancel a (Rat.ne_of_gt h)
  have y := Rat.inv_mul_cancel b (Rat.ne_of_gt p)
  rw [Rat.mul_assoc, Rat.mul_comm b⁻¹, ← Rat.mul_assoc, x, Rat.mul_assoc, y, Rat.one_mul, Rat.mul_one] at this
  rwa [Rat.div_def, Rat.one_mul]
theorem resample {α : Type} {d : Dist α} (hd : d.mass = 1) (a : α) {n j : Nat} (hj : j < n) (G : (Nat → α) → Rat) :
    (draws d a n).E G = (draws d a n).E fun e => d.E fun x => G (setAt e j x) := by
  have x := fun G => prodF_extract (fun _ => d) (fun _ => a) (List.nodup_range (n := n)) (List.mem_range.2 hj) a G
  unfold draws
  rw [x G, x fun e => d.E fun x => G (setAt e j x)]
  simp only [setAt_setAt]
  rw [one hd, E_comm]
theorem places {α : Type} {d : Dist α} (hd : d.mass = 1) (a : α) (n : Nat) (p : Nat → (Nat → α) → Prop) {c : Rat} (hc : 0 ≤ c) {S : List Nat}
    (hS : S.Nodup) (hn : ∀ i ∈ S, i < n) (h : ∀ i ∈ S, ∀ e, d.E (fun x => ind (p i (setAt e i x))) ≤ c)
    (far : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ e x, p i (setAt e j x) ↔ p i e) : (draws d a n).E (fun e => ind (∀ i ∈ S, p i e)) ≤ c ^ S.length := by
  induction S with
  | nil => exact E_le_const _ (Rat.pow_nonneg hc) fun _ _ => by rw [List.length_nil, Rat.pow_zero]; exact ind_le_one _
  | cons j S ih =>
    have m := List.nodup_cons.1 hS
    have ih := ih m.2 (fun i hi => hn i (.tail _ hi)) (fun i hi => h i (.tail _ hi)) fun i hi j hj => far i (.tail _ hi) j (.tail _ hj)
    rw [resample hd a (hn j (.head _)), List.length_cons, Rat.pow_succ]
    refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right ih hc)
    rw [← E_mul_right]
    refine E_mono _ fun e => ?_
    by_cases z : ∀ i ∈ S, p i e
    · rw [decide_eq_true z, ind_true, Rat.one_mul]
      exact Rat.le_trans (E_mono _ fun x => ind_mono fun y => y j (.head _)) (h j (.head _) e)
    · rw [decide_eq_false z, ind_false, Rat.zero_mul]
      exact E_le_const _ Rat.le_refl fun x _ => by
        rw [decide_eq_false fun y => z fun i hi => (far i (.tail _ hi) j (.head _) (fun r => m.1 (r ▸ hi)) e x).1 (y i (.tail _ hi))]; exact Rat.le_refl
theorem nat_le {n : Nat} (p : Nat → Prop) (h : ∀ x < n, ∀ y < n, p x → p y → x = y) : (unifNat n).E (fun x => ind (p x)) ≤ 1 / (n : Rat) := by
  by_cases e : ∃ a < n, p a
  · obtain ⟨a, ha, z⟩ := e
    exact le_of_eq' (nat_point ha p fun x hx => ⟨fun y => h x hx a ha y z, fun y => y ▸ z⟩)
  · exact E_le_const _ (div_nonneg' (by decide) Rat.natCast_nonneg) fun x hx => by
      rw [decide_eq_false fun y => e ⟨x, PF.unifNat_supp hx, y⟩]; exact div_nonneg' (by decide) Rat.natCast_nonneg
/-- The 256 values of e from place n on, as a polynomial. -/
def row (e : Nat → Nat) (n : Nat) : Rq := .ofCoeffs fun j => FinSum.nat (e (n + j))
theorem row_set (e : Nat → Nat) (n x : Nat) : row (setAt e n x) n = row (setAt e n 0) n + NP.C (FinSum.nat x) := NP.ext_coeff fun j hj => by
  unfold NP.coeff
  rw [NP.add_f, NP.C_f]
  show NP.coeff _ j = NP.coeff _ j + _
  unfold row
  rw [NP.coeff_ofCoeffs _ hj, NP.coeff_ofCoeffs _ hj, NP.delta]
  by_cases z : j = 0
  · subst z
    rw [Nat.add_zero, setAt_self, setAt_self, if_pos (by decide), show (FinSum.nat 0 : Modular.Fq) = 0 from rfl]; grind
  · rw [setAt_ne _ _ (by omega), setAt_ne _ _ (by omega), if_neg (by omega), if_neg (by omega)]; grind
/-- A polynomial that is not zero rarely kills all rows of t. -/
theorem kills {δ : Rq} (h : δ ≠ 0) : flatT.E (fun t => ind (∀ i < k, δ * polyQ (t.getD · 0) 0 i = 0)) ≤ (1 / (q : Rat)) ^ k := by
  obtain ⟨a, ha⟩ : ∃ a, δ.f a ≠ 0 := byContradiction fun n => h (NP.ext' fun i => by
    rw [NP.zero_f]; exact byContradiction fun z => n ⟨i, z⟩)
  have := places (mass_nat (n := q) (by decide)) 0 (256 * k) (fun n e => (δ * row e n).f a = 0) (c := 1 / (q : Rat)) (by decide +kernel)
    (S := (List.range k).map (256 * ·)) (FinSum.nodup_map_of_injOn _ List.nodup_range fun _ _ _ _ e => by omega)
    (fun i hi => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi; have := List.mem_range.1 hj; omega)
    (fun n _ e => nat_le _ fun x hx y hy u v => by
      rw [row_set, Semiring.left_distrib, NP.add_f, NP.mul_comm δ (NP.C _), NP.C_mul_f] at u v
      refine FinSum.nat_inj (p := Modular.q) hx hy ?_
      generalize (FinSum.nat x : Modular.Fq) = x at u ⊢
      generalize (FinSum.nat y : Modular.Fq) = y at v ⊢
      have : (x - y) * δ.f a = 0 := by grind
      have := (Field.of_mul_eq_zero this).resolve_right ha
      grind)
    (fun i hi j hj ne e x => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hi
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hj
      rw [show row (setAt e (256 * j) x) (256 * i) = row e (256 * i) from NP.ext_coeff fun n hn => by
        unfold row; rw [NP.coeff_ofCoeffs _ hn, NP.coeff_ofCoeffs _ hn, setAt_ne _ _ (by omega)]])
  rw [List.length_map, List.length_range] at this
  rw [show flatT = (draws (unifNat q) 0 (256 * k)).map fun v => tab (256 * k) fun n => FinSum.nat (v n) by unfold flatT k q; rfl, E_map]
  refine Rat.le_trans (E_mono _ fun e => ?_) this
  apply ind_mono
  intro y n hn
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
  have hi := List.mem_range.1 hi
  rw [← NP.zero_f a, ← y i hi]
  refine congrArg (fun r => (δ * r).f a) (NP.ext_coeff fun j hj => ?_)
  unfold row polyQ
  rw [NP.coeff_ofCoeffs _ hj, NP.coeff_ofCoeffs _ hj, tab]
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Nat.zero_add]; rfl

theorem poly_inj {a b : Ball} (h : toq a.poly = toq b.poly) : a = b := Target.Pin.coef_inj fun j => by
  have e := congrArg (coef · j) h
  have x := Target.coef_le a j
  have y := Target.coef_le b j
  simp only [coef_toq, Ball.poly, NP.coeff_ofCoeffs _ j.isLt, Fin.ofNat_val_eq_self] at e
  omega
theorem add_le {α : Type} (d : Dist α) {f g : α → Rat} {c c' : Rat} (hc : 0 ≤ c) (h : ∀ x, f x ≤ g x + c) (hg : d.E g ≤ c') : d.E f ≤ c' + c := by
  have := Target.E_add_le d hc fun x _ => h x
  grind
theorem chal_le (c : Rq) : (unifT Str).E (fun s => ind (toq (chal s) = c)) ≤ 1 / 2 ^ 400 + 1 / 2 ^ 192 := by
  rw [← Target.replant_law]
  refine add_le _ (g := fun s => ind (¬ Fills s)) (by decide +kernel) (fun s => ?_) (Rat.le_trans Target.out_rare (by decide +kernel))
  by_cases f : Fills s
  · simp only [Target.replant_chal f]
    rw [decide_eq_false (not_not_intro f), ind_false, Rat.zero_add]
    refine Rat.le_trans (Target.Test.at_most_one _ fun a b u v => poly_inj ((decide_eq_true_iff.1 u).trans (decide_eq_true_iff.1 v).symm)) ?_
    have a : 2 ^ 192 ≤ FinSum.card Ball := Nat.le_trans (by decide +kernel) Target.Test.card_large
    exact inv_le (by decide +kernel) (Rat.le_trans (by decide +kernel) (Rat.natCast_le_natCast.2 a))
  · rw [decide_eq_true f]
    exact Rat.le_trans (E_test_le_one _ (test_ind _)) (by decide +kernel)
theorem key_le (κ : Quant.Cnt.Key) : (unifT Y).E (fun y => ind (cut y = κ)) ≤ 1 / 2 ^ 256 := by
  rw [← Target.Pl.join_law]
  simp only [Target.Pl.cut_join]
  rw [E_congr _ fun x => Target.Test.unif_const (α := Y) (fun _ => 0) _]
  refine Rat.le_trans (Target.Test.at_most_one _ fun a b u v => (decide_eq_true_iff.1 u).trans (decide_eq_true_iff.1 v).symm) ?_
  rw [Target.card_key]; decide +kernel
/-- Two values of H rarely give the same challenge. -/
theorem same_le (y : Y) : ((unifT Y).E fun y' => (unifT Sb).E fun sb => ind (toq (chal (sb (cut y))) = toq (chal (sb (cut y'))))) ≤
    1 / 2 ^ 256 + (1 / 2 ^ 400 + 1 / 2 ^ 192) := by
  refine add_le _ (g := fun y' => ind (cut y' = cut y)) (by decide +kernel) (fun y' => ?_) (key_le _)
  by_cases e : cut y' = cut y
  · rw [decide_eq_true e]
    exact Rat.le_trans (E_test_le_one _ (test_ind _)) (by decide +kernel)
  rw [decide_eq_false e, ind_false, Rat.zero_add, ← Target.Rep.law (A := Sb) (B := Str) (fun p => (setAt p.1 (cut y') p.2, p.1 (cut y')))
    fun p => Prod.ext (funext fun z => by dsimp only; unfold setAt; split <;> simp_all) (by dsimp only; rw [setAt_self])]
  refine E_le_const _ (by decide +kernel) fun sb _ => ?_
  simp only [setAt_self, setAt_ne _ _ (Ne.symm e)]
  exact Rat.le_trans (E_mono _ fun s => ind_mono Eq.symm) (chal_le _)
noncomputable def clash (sb : Sb) (t : List Modular.Fq) : Rat := (unifT Y).E fun y => (unifT Y).E fun y' =>
  ind (∀ i < k, (toq (chal (sb (cut y))) - toq (chal (sb (cut y')))) * polyQ (t.getD · 0) 0 i = 0)
theorem clash_le : ((unifT Sb).E fun sb => flatT.E (clash sb)) ≤ 1 / 2 ^ (22 * k + 2) := by
  have : ((unifT Sb).E fun sb => flatT.E (clash sb)) ≤ (1 / 2 ^ 256 + (1 / 2 ^ 400 + 1 / 2 ^ 192)) + (1 / (q : Rat)) ^ k := by
    refine add_le _ (g := fun sb => (unifT Y).E fun y => (unifT Y).E fun y' => ind (toq (chal (sb (cut y))) = toq (chal (sb (cut y')))))
      (by decide +kernel) (fun sb => ?_) ?_
    · unfold clash
      rw [E_comm]
      refine Target.E_add_le _ (by decide +kernel) fun y _ => ?_
      rw [E_comm]
      refine Target.E_add_le _ (by decide +kernel) fun y' _ => ?_
      generalize toq _ = a
      generalize toq _ = b
      by_cases e : a = b
      · rw [decide_eq_true e]
        exact Rat.le_trans (E_test_le_one _ (test_ind _)) (by decide +kernel)
      · rw [decide_eq_false e, ind_false, Rat.zero_add]
        exact kills fun z => e (by grind)
    · rw [E_comm]
      refine E_le_const _ (by decide +kernel) fun y _ => ?_
      rw [E_comm]; exact same_le y
  exact Rat.le_trans this (by decide +kernel)
theorem split {w c e : Rat} (he : 0 < e) (h0 : 0 ≤ c) (h : w * w ≤ c) : w ≤ e⁻¹ * c + e := by
  have i := Rat.inv_pos.2 he
  have n := Rat.mul_nonneg (Rat.le_of_lt i) h0
  by_cases z : w ≤ e
  · grind
  · have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.not_le.1 z)) (show 0 ≤ w by grind)) h)
      (Rat.le_of_lt i)
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt he), Rat.one_mul] at a
    grind

theorem blind : ∀ B, (∀ sb A t, (B sb A t).Budget (fun _ => 1) 0) → succSTM B ≤ 1 / 2 ^ (11 * k) := fun B h => by
  have p : (0 : Rat) < 1 / 2 ^ (11 * k + 1) := by decide +kernel
  have c0 : ∀ sb t, 0 ≤ clash sb t := fun _ _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  have i := Rat.le_of_lt (Rat.inv_pos.2 p)
  have m := Rat.mul_le_mul_of_nonneg_left clash_le i
  rw [selfTarget.2.1]
  refine Rat.le_trans (add_le _ (Rat.le_of_lt p) (fun sb => ?_) (Rat.le_trans (le_of_eq' (E_mul_left ..)) m)) (by decide +kernel)
  refine E_le_const _ (Rat.add_nonneg (Rat.mul_nonneg i (E_nonneg _ (c0 sb))) (Rat.le_of_lt p)) fun A _ => ?_
  rw [← E_mul_left]
  refine Target.E_add_le _ (Rat.le_of_lt p) fun t _ => ?_
  refine Target.Test.run_quiet (h sb A t) _ _ (Rat.add_nonneg (Rat.mul_nonneg i (c0 sb t)) (Rat.le_of_lt p)) fun x => split p (c0 sb t) ?_
  simp only [Pr, E_lazy_none (show look [] _ = none from rfl), Target.chal_eq]
  rw [← E_mul_right]
  unfold clash unifT
  refine E_mono _ fun y => ?_
  rw [← E_mul_left]
  refine E_mono _ fun y' => ?_
  by_cases u : x.Ok A t (chal (sb (cut y)))
  · rw [decide_eq_true u, ind_true, Rat.one_mul]
    refine ind_mono fun v i hi => ?_
    have a := u.2.2.2 i hi
    have b := v.2.2.2 i hi
    grind
  · rw [decide_eq_false u, ind_false, Rat.zero_mul]; exact ind_nonneg _

/-- The key gives a solution for each challenge. -/
theorem keyed (A : Mat) (s : Nat → Int) (E : Env) (y : Y) (μ : Bytes) (h : Small η (256 * (l + k)) s) :
    let cs := fun n => conv (E.chal y).coeff (fun j => s (256 * (n / 256) + j)) (n % 256)
    Sol.Ok A (sample A s) (E.chal y) ⟨μ, fun _ _ => 0, cs, fun n => cs (256 * l + n)⟩ := by
  obtain ⟨w, hw, hc⟩ := PK.sib_challenge E ((bytesOf y).take hashBytes)
  change IsChallenge w (E.chal y) at hc
  generalize E.chal y = c at *
  intro cs
  have g : ∀ i j : Nat, j < 256 → (polys s i).f j = s (256 * i + j) := fun i j hj => by
    unfold polys; rw [← NP.coeff, NP.coeff_ofCoeffs _ hj]
  have e : ∀ n, cs n = (c * polys s (n / 256)).coeff (n % 256) := fun n => by
    have := Nat.mod_lt n (show 0 < 256 by decide)
    simp only [cs]
    rw [conv, sum_range, NP.coeff, NP.mul_f]
    refine sumTo_congr fun i hi => ?_
    split
    · rw [show ((n % 256 : Nat) : Int) - i = (n % 256 - i : Nat) by omega]
      rw [g _ _ (by omega)]; rfl
    · rw [show ((n % 256 : Nat) : Int) - i = (256 + n % 256 - i : Nat) - 256 by omega, NP.anti', Int.mul_neg]
      rw [g _ _ (by omega)]; rfl
  have b : ∀ n < 256 * (l + k), (cs n).natAbs ≤ ζ := fun n hn => by
    have := challenge_mul_abs_le (b := η) (s := polys s (n / 256)) hc (fun j hj => by
      have := h (256 * (n / 256) + j) (by omega)
      rw [polys, NP.coeff_ofCoeffs _ hj]; omega) (n % 256)
    rw [e]
    simp only [ζ, γ₁, γ₂, τ, η, q] at this ⊢
    omega
  have p : ∀ o i, polysQ (fun n => cs (256 * o + n)) i = toq c * polysQ s (o + i) := fun o i => by
    rw [← _root_.Problems.toq_polys s, toq, toq, ← (NP.isHom_map NP.isHom_intCast).map_mul]
    refine NP.ext_coeff fun j hj => ?_
    rw [coeff_poly _ _ hj, e, NP.map_coeff, show (256 * o + (256 * i + j)) / 256 = o + i by omega, show (256 * o + (256 * i + j)) % 256 = j by omega]
  have p0 : polysQ cs = fun i => toq c * polysQ s i := funext fun i => by simpa using p 0 i
  refine ⟨fun _ _ => ⟨Int.le_refl 0, show (0 : Int) < _ by decide⟩, fun n hn => ?_, fun n hn => ?_, fun i hi => ?_⟩
  · have := b n (by simp only [l, k]; omega)
    simp only [ζ, γ₁, γ₂, τ, η, q] at this
    dsimp only; omega
  · have := b (256 * l + n) (by simp only [l, k]; omega)
    simp only [ζ, γ₁, γ₂, τ, η, q] at this
    dsimp only; omega
  · have r : polyQ ((tOf A s).getD · 0) 0 i = abar A (polysQ s) i := NP.ext_coeff fun j hj => by
      unfold polyQ tOf tab
      rw [NP.coeff_ofCoeffs _ hj]
      dsimp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some,
        show (0 + 256 * i + j) / 256 = i by omega, show (0 + 256 * i + j) % 256 = j by omega]
    dsimp only
    rw [← tOf_eq, r, p, p0, show (ofInts fun _ => _ * 0) = 0 from Target.Test.zero_poly, abar,
      show matVec A (fun i => toq c * polysQ s i) i = toq c * matVec A (polysQ s) i from by
        unfold matVec; rw [← sumTo_mul_left]; exact sumTo_congr fun _ _ => by grind]
    show _ - _ * (_ + polysQ s (l + i)) + _ = _
    grind

theorem selfTargetEnds :
    (∀ B, (∀ sb A t, (B sb A t).Budget (fun _ => 1) 0) → succSTM B ≤ 1 / 2 ^ (11 * k)) ∧
    ∀ A s (E : Env) y μ, Small η (256 * (l + k)) s → let cs := fun n => conv (E.chal y).coeff (fun j => s (256 * (n / 256) + j)) (n % 256)
      Sol.Ok A (sample A s) (E.chal y) ⟨μ, fun _ _ => 0, cs, fun n => cs (256 * l + n)⟩ := ⟨blind, keyed⟩
end MlDsa.Pins
