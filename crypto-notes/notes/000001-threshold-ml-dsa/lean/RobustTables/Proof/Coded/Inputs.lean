import RobustTables.Proof.Coded.Keys
import RobustTables.Statement.Coded.Sworn.Game

/-! # Equal inputs are equal data -/
noncomputable section
namespace RobustTables
namespace Coded.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open Cost (Data Val Faithful code_inj)
open Cost.Data (code)
open RobustTools (Mask)
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
set_option synthInstance.maxSize 2048

scoped instance : Faithful (Brief Y C) := ⟨fun a b e => by
  cases a; cases b
  have h := Val.pair.inj e
  cases code_inj h.1; cases code_inj h.2; rfl⟩
scoped instance : Faithful (More Y C) := ⟨fun a b e => by
  cases a <;> cases b <;> first | rfl | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done) | (cases code_inj (Val.pair.inj e).2; rfl)⟩
scoped instance : Faithful (Names Y C) := ⟨fun a b e => by
  cases a; cases b
  have h := Val.pair.inj e
  cases code_inj h.1; cases code_inj h.2; rfl⟩
scoped instance : Faithful (Deed Y C) := ⟨fun a b e => by
  cases a <;> cases b <;> first
    | rfl
    | (have h := Val.num.inj (Val.pair.inj e).1; simp at h; done)
    | (cases code_inj (Val.pair.inj e).2; rfl)
    | (rename_i ha _ hb; cases move_inj ha hb (Val.pair.inj e).2; rfl)⟩

theorem talk_inj (forms : CodedForms) {G : RobustTools.Checks} {t t' : Talk G} (h : ∀ y ∈ t, ∀ c, trim (y.1 c) = y.1 c) (h' : ∀ y ∈ t', ∀ c, trim (y.1 c) = y.1 c)
    (e : t.read = t'.read) : t = t' := by
  induction t generalizing t' with
  | nil => cases t' with | nil => rfl | cons => cases e
  | cons a l ih => cases t' with
    | nil => cases e
    | cons b l' =>
      obtain ⟨e₁, e₂⟩ := List.cons.inj e
      obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₁
      have : a.1 = b.1 := (forms.2 G).1 (by rw [(forms.2 G).2 _ (h a (by simp)), (forms.2 G).2 _ (h' b (by simp)), e₃])
      rw [Prod.ext this e₄, ih (fun y hy => h y (by simp [hy])) (fun y hy => h' y (by simp [hy])) e₂]
theorem brief_inj (forms : CodedForms) : Injective (Brief.read (Y := Y) (C := C)) := fun a b e => by
  have more := congrFun (congrArg Ledger.Summary.more e) .key
  simp only [Brief.read] at more
  by_cases ha : a.Plain <;> by_cases hb : b.Plain
  · obtain ⟨a₁, a₂, a₃⟩ := ha; obtain ⟨b₁, b₂, b₃⟩ := hb
    have claim : a.claim = b.claim := by
      rw [← a₁, ← b₁]
      funext c
      exact (forms.1 _ _ rank (a.claim c) (b.claim c)).2.2 rank_inj (congrFun (congrArg Ledger.Summary.claim e) c)
    have talk : a.talk = b.talk := talk_inj forms a₂ b₂ (congrArg Ledger.Summary.talk e)
    have h₁ : a.prover = b.prover := congrArg Ledger.Summary.prover e
    have h₂ : a.sources = b.sources := congrArg Ledger.Summary.sources e
    have h₃ : a.st = b.st := congrArg Ledger.Summary.st e
    have h₄ : a.more = b.more := funext fun c => (a₃ c).1.trans (b₃ c).1.symm
    have h₅ : a.free = b.free := funext fun c => (a₃ c).2.trans (b₃ c).2.symm
    cases a; cases b; cases claim; cases talk; cases h₁; cases h₂; cases h₃; cases h₄; cases h₅; rfl
  · rw [if_pos ha, if_neg hb, (ha.2.2 _).1] at more; cases more
  · rw [if_neg ha, if_pos hb, (hb.2.2 _).1] at more; cases more
  · rw [if_neg ha, if_neg hb] at more
    have := (List.cons.inj more).1
    simp only [Prod.mk.injEq, Mask.input.injEq] at this
    exact code_inj (number_inj this.2.2.2)
theorem more_inj (forms : CodedForms) : Injective (More.read (Y := Y) (C := C)) := fun a b e => by
  cases a <;> cases b <;> simp only [More.read, reduceCtorEq] at e <;> injection e
  · subst_vars; rfl
  · rename_i e₁ e₂ e₃; cases e₁; cases e₂; cases (forms.2 _).1 e₃; rfl
  · rename_i e₁; cases brief_inj forms e₁; rfl
  · subst_vars; rfl
  · subst_vars; rfl
theorem length_le_size {α : Type} [Data α] (l : List α) : l.length + 1 ≤ (code l).size := by
  induction l with
  | nil => exact Nat.le_add_left 1 _
  | cons a l ih => show _ ≤ (code a).size + (code l).size + 1; simp only [List.length_cons]; omega
theorem labels_le (s : Brief Y C) : s.labels.length ≤ (code s).size := by
  have h (c : Ring) := length_le_size (s.more c)
  have h₁ := h .key; have h₂ := h .wide; have h₃ := h .lane; have h₄ := h .word
  have e : (code s.more).size = (code (s.more .key)).size + ((code (s.more .wide)).size + ((code (s.more .lane)).size + (code (s.more .word)).size + 1) + 1) + 1 := rfl
  have e' : (code s).size = (code s.prover).size + ((code s.sources).size + ((code s.st).size + ((code s.claim).size + ((code s.talk).size +
    ((code s.more).size + (code s.free).size + 1) + 1) + 1) + 1) + 1) + 1 := rfl
  simp only [Brief.labels, List.length_cons, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_map, List.length_nil]
  omega
end Coded.Sworn
open Coded Coded.Sworn
open Cost (Faithful)

set_option synthInstance.maxSize 2048 in
theorem codedInputs_of (forms : CodedForms) : CodedInputs := fun _ _ _ _ _ _ =>
  ⟨Faithful.inj, Faithful.inj, Faithful.inj, more_inj forms, labels_le⟩

end RobustTables
