import SigningProofs.ClassDefinitions
import RerandomisableKeys.FiniteProbability
/-! The class as a Sig: trials on raw 20-bit mask fields; a rejection may show any function of WHICH places failed (rejection is per polynomial). -/
namespace EitherOrderSigning.OneMessageSigner
open RoundingExtraction Finset DecisionTreeGames
abbrev Raw := Vec 7 (ZMod 1048576)
/-- (the FIPS 204 mask coefficient 2^19 - b, plus 1) >> 1 -/
def yOf (b : Raw) : Vec 7 ℤ := fun p => (2 ^ 19 - (b p).val + 1) / 2
def skOf (k : Vec 7 (Fin 5) × Vec 8 (Fin 5)) : X := (fun p => 2 - (k.1 p).val, fun p => 2 - (k.2 p).val)
variable (A : Mat) {Rj T : Type} (cap : Rj) (xz : Vec 7 Bool → Rj) (xl : Vec 8 Bool → Rj) (sib : T → Option Ch)
def tests (z : Vec 7 ℤ) (v : Vec 8 Fq) (w : Vec 8 (Fin 16)) : Oc Rj (Vec 7 ℤ) (Vec 8 (Fin 16)) :=
  if Le z (2 ^ 18 - 120 - 1) then
    if Le (Lo v) (261888 - 120 - 1) then .ok z w else .rej (xl fun p => |Lo v p| ≤ 261888 - 120 - 1)
  else .rej (xz fun p => |z p| ≤ 2 ^ 18 - 120 - 1)
def trialS (s : X) (ct : T) (b : Raw) : Oc Rj (Vec 7 ℤ) (Vec 8 (Fin 16)) := match sib ct with
  | none => .rej cap
  | some c => tests xz xl (yOf b + cz c s.1) (Av A (yOf b) - mq (cz c s.2)) (Hi (Av A (yOf b)))
def simS (t : Vec 8 Fq) (ct : T) (b : Raw) : Oc Rj (Vec 7 ℤ) (Vec 8 (Fin 16)) := match sib ct with
  | none => .rej cap
  | some c => tests xz xl (yOf b) (Av A (yOf b) - cq c t) (Hi (Av A (yOf b) - cq c t))
theorem skOf_sh (k) : Sh 2 (skOf k) := ⟨fun p => by simp only [skOf, abs_le]; omega, fun p => by simp only [skOf, abs_le]; omega⟩
theorem wrap1 (b : Raw) (d : Vec 7 ℤ) (h : Le d 120) (p) : let y' := yOf (b + fun p => ((-2 * d p : ℤ) : ZMod 1048576)) p
    (|y'| ≤ 2 ^ 18 - 120 - 1 ↔ |(yOf b + d) p| ≤ 2 ^ 18 - 120 - 1) ∧ (|y'| ≤ 2 ^ 18 - 120 - 1 → y' = (yOf b + d) p) := by
  have e : (((b p + ((-2 * d p : ℤ) : ZMod 1048576)).val : ℤ)) = ((b p).val + -2 * d p) % 1048576 := by
    have := ZMod.val_intCast (n := 1048576) ((b p).val + -2 * d p); simpa using this
  have := (b p).val_lt; have := h p
  simp only [yOf, Pi.add_apply, e, abs_le] at *; omega
/-- g1, pointwise: a cyclic shift of the mask fields turns the trial into the simulator -/
theorem trialS_simS (s : X) (h : Sh 2 s) (ct : T) : ∃ e : Raw ≃ Raw, ∀ b, trialS A cap xz xl sib s ct b = simS A cap xz xl sib (key A s) ct (e b) := by
  unfold trialS simS
  cases sib ct with
  | none => exact ⟨.refl _, fun _ => rfl⟩
  | some c =>
    refine ⟨.addRight fun p => ((-2 * cz c s.1 p : ℤ) : ZMod 1048576), fun b => ?_⟩
    have w := wrap1 b _ (cz_le c h.1)
    simp only [Equiv.coe_addRight]
    generalize yOf (b + _) = y' at *
    by_cases a : Le (yOf b + cz c s.1) (2 ^ 18 - 120 - 1)
    · obtain rfl : y' = yOf b + cz c s.1 := funext fun p => (w p).2 ((w p).1.2 (a p))
      simp only [tests, ← pub, if_pos a]
      split_ifs with a1
      · rw [← hi_shift _ _ 120 a1 (cz_le c h.2), sub_add_cancel]
      · rfl
    · simp only [tests, if_neg a, if_neg fun u : Le y' _ => a fun p => (w p).1.1 (u p), (w _).1]
theorem trialS_ok {s ct b z w} (h : trialS A cap xz xl sib s ct b = .ok z w) :
    ∃ c, sib ct = some c ∧ trial A (2 ^ 18) s c (yOf b) = .ok z w ∧ w = Hi (Av A (yOf b)) := by
  unfold trialS tests at h
  split at h; · cases h
  split_ifs at h with a a1; cases h
  next c e => exact ⟨c, e, by
    rw [trial, if_pos (show _ ∈ RoundingExtraction.box _ from Fintype.mem_piFinset.2 fun p => mem_Ioo.2 (by have := abs_le.1 (a p); omega)), if_pos a1], rfl⟩
/-- p(A), the largest point mass of Hi(A y) -/
noncomputable def mass : ℝ := univ.sup' univ_nonempty fun w => Pr fun b : Raw => Hi (Av A (yOf b)) = w
@[reducible] noncomputable def sig (Mu : Type) [Fintype Rj] [Fintype T] [Nonempty T] : Sig := {
  toLin := clsOne A, Mu, Kl := Unit, Nn := Raw, Ct := T, Sk := Vec 7 (Fin 5) × Vec 8 (Fin 5), Rj, Rz := Vec 7 ℤ, Wp := Vec 8 (Fin 16)
  wp := id, hide := id, γ := 1, γ1 := le_rfl
  sk := skOf, skS := skOf_sh, sib := fun c _ => sib c, pt := fun _ _ b => Hi (Av A (yOf b))
  trial := fun _ k => trialS A cap xz xl sib (skOf k), sim := fun _ t c b => (simS A cap xz xl sib t c b, c)
  g1 := fun _ k F _ => by
    have v : ∀ (o : Oc Rj (Vec 7 ℤ) (Vec 8 (Fin 16))) (c : T), o.vis id c = c := fun o c => by cases o <;> rfl
    rw [one_mul]; refine avg_mono fun c => le_of_eq ?_
    obtain ⟨e, h⟩ := trialS_simS A cap xz xl sib _ (skOf_sh k) c
    simp only [h, v]; exact avg_equiv e fun b => F (simS A cap xz xl sib (key A (skOf k)) c b, c)
  g1pt := fun _ _ _ _ _ _ h => (trialS_ok A cap xz xl sib h).choose_spec.2.2
  p := mass A
  p0 := (avg_nonneg fun _ => ind_nonneg _).trans (le_sup' (fun w => Pr fun b : Raw => Hi (Av A (yOf b)) = w) (mem_univ 0))
  g2 := fun _ _ w => le_sup' (fun w => Pr fun b : Raw => Hi (Av A (yOf b)) = w) (mem_univ w) }
end EitherOrderSigning.OneMessageSigner
#print axioms EitherOrderSigning.OneMessageSigner.trialS_simS
#print axioms EitherOrderSigning.OneMessageSigner.trialS_ok
#print axioms EitherOrderSigning.OneMessageSigner.sig
