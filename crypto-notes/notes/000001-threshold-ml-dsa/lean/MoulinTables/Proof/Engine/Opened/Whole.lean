import MoulinTables.Proof.Engine.Opened.Plan
import Common.Tools.Calls

/-! # The steps joined -/
noncomputable section
namespace MoulinTables.Opened
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Look)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α B : Type} {RB : B → Type}

theorem opens_of (a : TrueForm) (b : LateForm) (c : HostsNear) (d : InOrder) (e : InCounts) : Opens := by
  intro G _ Y S P T X M z k h pages I B RB opens Z A N p m n count fn
  have w := e G Y S P T X M I B RB opens Z Prop A z.most k N p m n pages count fn
  have := c G Y S P X z.δ z.most k h.reads.pos h.reads.near h.most pages _ _ _ (d G Y S P T X M I B RB opens Z Prop A) w.1 w.2
  refine (a G Y S P T X M I B RB opens Z A).trans (this.trans ?_)
  rw [cost, add_assoc]
  exact add_le_add (b G Y S P T X M I B RB opens Z A) le_rfl

theorem calls_at {A : Caller S P B RB α} (o : (B ⊕ P.Look) ⊕ Top S P → Bool) {n : ℕ} (h : A.Calls (Sum.elim o fun _ => false) n) (F) :
    (A.at F).Calls o n := by
  refine (one_mul n) ▸ Prog.Calls.via (k := 1) ?_ h
  rintro (c | y)
  exacts [(Prog.Calls.call c).mono (by simp), trivial]
theorem few_at {A : Caller S P B RB α} {n : ℕ} {W : Finset G.Name}
    (h : Few (fun | .inl c, a => Top.taken c a | .inr _, _ => none) n A W) (F) : Few Top.taken n (A.at F) W := by
  induction A generalizing W with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    rcases c with c | y
    · exact fun r => ih r (h r)
    · exact ih _ (by simpa using h _)
/-- The counts hold at each `F`. -/
theorem Tallied.counted {A : Caller S P B RB α} {N p m} (h : Tallied A N p m) (F) : Counted (A.at F) N p m :=
  ⟨⟨calls_at _ h.1.1 F, calls_at _ h.1.2.1 F, calls_at _ h.1.2.2.1 F, calls_at _ h.1.2.2.2.1 F, few_at h.1.2.2.2.2 F⟩,
    calls_at _ h.2.1 F, calls_at _ h.2.2 F⟩

theorem overF_add (f g : (P.Dg → S.short.Fn) → ℝ) : overF S P (fun F => f F + g F) = overF S P f + overF S P g := by
  simp only [overF, sum_add_distrib, add_div]
theorem overF_const (c : ℝ) : overF S P (fun _ => c) = c := by
  rw [overF, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

theorem toLate_of (h : WholeOracle) (o : Opens) : ToLate := by
  rintro G _ ⟨Y, S, P, T, I, beside, O⟩ ok X M z b pre pages A N p m n d e count fn setup
  have within : ∀ U ∈ ({G.plus} : Finset G.Sets), G.corrupt ⊆ U.1 := fun U hU => mem_singleton.1 hU ▸ pre.setting.within
  have w := h G Y S P ok T X M _ z pre within I N p m n
  have l := o G Y S P T X M z b pre pages I _ _ O.opens O.simulator A N p m n count fn
  cases O with
  | kem W D =>
    have := w.1 W D A d e count.counted fn ((setup false).of_le ?_) ((setup true).of_le ?_)
    · simp only [Build.chance, Build.terms, Origin.real, Origin.terms, Origin.opens, Origin.simulator, overF_add, overF_const] at this l ⊢
      linarith
    · rintro ((((c | _) | _) | _) | _) h <;> first | cases h | (cases c <;> first | rfl | cases h)
    · rintro ((((_ | _) | _) | _) | _) h <;> first | rfl | cases h
  | dealer D =>
    have := w.2 D A d e count.counted fn ((setup false).of_le ?_) ((setup true).of_le ?_)
    · simp only [Build.chance, Build.terms, Origin.real, Origin.terms, Origin.opens, Origin.simulator, overF_add, overF_const] at this l ⊢
      linarith
    all_goals rintro (((_ | _) | _) | _) h <;> exact h

end MoulinTables.Opened
