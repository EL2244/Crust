import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Witness
import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Maps
/-! # The controls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions

theorem asks_iff {G : Setup} {V : Type} (D : Form G V) (i : Party G) (key) : let t : Task G := .batch ∅ key ⟨0, 0, 0⟩
    ((⟨[], fun _ => some { t := t, source := 0, nonce := 0 }⟩ : Desk G V).step i D [] (.inr (.feed 0 (.reply []))) matches .ask ..) = (D.wire.nonces t []).isSome := by
  intro t
  have r : Proc.reads { t := t, source := 0, nonce := 0 } i D [] (.reply []) =
      pure ((D.wire.nonces t []).elim .drop fun u => .first u ⟨fun _ => 0, [], []⟩) := by
    have e : taggers t 0 = ∅ := rfl
    rw [Proc.reads]
    cases c : D.wire.nonces t [] <;> simp [Proc.depth, ready, e, unframe, c]
  simp only [Desk.step, Option.elim_some, r]
  cases D.wire.nonces t [] <;> rfl
theorem otherNonces_holds : OtherNonces := fun G C V D D' i h => by
  let t : MoulinMajority.Task (G.static C) := .batch ∅ ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0⟩
  refine ⟨fun _ _ => if (D'.wire.nonces t.up []).isSome then none else some 0, [], ⟨[], fun _ => some { t := t, source := 0, nonce := 0 }⟩, .inr (.feed 0 (.reply [])), fun e => ?_⟩
  rw [← (desk_same h i _ _ _).out] at e
  have := (asks_iff _ i _).symm.trans ((congrArg (· matches .ask ..) e).trans (asks_iff D' i _))
  change (if (D'.wire.nonces t.up []).isSome then none else some 0 : Option (Party G → Dig)).isSome = (D'.wire.nonces t.up []).isSome at this
  cases c : D'.wire.nonces t.up [] <;> simp [c] at this
theorem otherHome_holds : OtherHome := fun G C V N driver ⟨i, m⟩ home n => ⟨.seeds 0 0 i, fun h => by
  have := h fun | .inl z => (Moulin.Proof.Box.Ora.law z).support_nonempty.some | .inr (.inl f) => ofBytes f 0 | .inr (.inr x) => x.cut 1
  have c : N.Names [i] := ⟨by simpa using m, by simp⟩
  have c' : ¬ ({ N.static C driver with home := home } : MoulinMajority.Sealed.OnBytes.Setting (G.static C) V).Names [i] := fun u =>
    n ((Finset.mem_filter.1 (u.1 i (.head _))).2.symm.trans (Finset.mem_filter.1 m).2)
  simp only [MoulinMajority.Sealed.OnBytes.Point.up, Setting.value, MoulinMajority.Sealed.OnBytes.Setting.value, Setting.input, MoulinMajority.Sealed.OnBytes.Setting.input, if_pos c, if_neg c'] at this
  have one {α : Type} {a b : α} (e : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  have e : (Moulin.Engine.nth (fun _ : Fin (2 ^ 25) => (0 : Fin 256)) 0 : Fin 256) = 1 := congrFun₂ (one (this.trans (PMF.pure_map ..))) 0 0
  simp [Moulin.Engine.nth] at e⟩
end MoulinMajority.Adaptive.Sealed.OnBytes
