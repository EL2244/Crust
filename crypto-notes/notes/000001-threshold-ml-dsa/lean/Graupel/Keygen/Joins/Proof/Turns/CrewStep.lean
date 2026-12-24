import Graupel.Keygen.Joins.Statement.Turns
import Graupel.Keygen.Links.Proof.Spare
import Graupel.Proof.IdealKeygen.Seeds
/-! # Form 0: a step reads neither the seed of the table nor a key of a place outside the committee -/
noncomputable section
namespace Graupel.Keygen.Joins.Turning
open Classical Finset Function Common Common.Threshold
open Links.Trim (Near Calm Low Inside Below ite_map seq_map map_map calm_hash calm_digest calm_shake)
open IdealKeygen (Blind seeded)
open IdealKeygen.Seeding (Plain step_seed plain_step)
open Out (seat step_keys)
open Turns
variable {E : Evaluator} {α β : Type}

/-- The record p with the seed s and the keys k. -/
def again (s : Key) (k : Party → Key) (p : Secrets) : Secrets := { p with table := seeded s p.table, keys := k }
theorem base_again (blind : Blind E) (s k) (p : Secrets) (run batch r x) :
    step (E := E) ⟨again s k p, run, batch⟩ r x = seat (again s k p) <$> step ⟨p, run, batch⟩ r x := by
  have a := step_keys (E := E) k { p with table := seeded s p.table } run batch r x
  rw [step_seed blind, Functor.map_map] at a
  exact a
section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {G' : Q' → Prop} {P : α → Prop}
theorem near_via {p : Prog Q R α} (hp : Near G P p) {h : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, G x → Calm G' (h x)) :
    Near G' P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask x _ ih => exact Near.seq (e x hp.1) fun r => ih r (hp.2 r)
theorem near_map {P' : β → Prop} {p : Prog Q R α} {f : α → β} (hp : Near G P p) (hf : ∀ a, P a → P' (f a)) : Near G P' (f <$> p) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask x _ ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem near_both {G₂ : Q → Prop} {p : Prog Q R α} (h : Near G P p) (h' : Calm G₂ p) : Near (fun x => G x ∧ G₂ x) P p := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask x _ ih => exact ⟨⟨h.1, h'.1⟩, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem calm_elim {γ : Type} {o : Option γ} {a : α} {f : γ → Prog Q R α} (h : ∀ k, Calm G (f k)) : Calm G (o.elim (pure a) f) := by
  cases o; exacts [trivial, h _]
theorem near_imp {G₂ : Q → Prop} {p : Prog Q R α} (h : Near G P p) (e : ∀ x, G x → G₂ x) : Near G₂ P p := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact ⟨e x h.1, fun r => ih r (h.2 r)⟩
end
theorem calm_only {G : Graupel.Call E → Prop} {p : Code E α} (h : Luck.Some.Only G p) : Calm G p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable (N : ℕ)
/-- A call of signing that names a place in the committee and is none for the halves c1. -/
def Tame (x : Graupel.Call E) : Prop := Low N x ∧ Plain x
variable {N}
theorem base_near {i} {s : State E} (h : Inside N i s) (hi : i.val < N) (r x) : Near (Tame N) (fun y => Inside N i y.2) (step s r x) :=
  near_both (Links.Trim.step_near h hi r x) (calm_only (plain_step s r x))
theorem tame_shake (z) : Calm (Tame N) (shake (E := E) z) := Near.call ⟨trivial, trivial⟩
theorem tame_hash (z) : Calm (Tame N) (hash (E := E) z) := Near.call ⟨trivial, trivial⟩
theorem tame_digest (k m) : Calm (Tame N) (digest (shake (E := E)) k m) := by
  unfold digest
  repeat' first | with_reducible refine Near.seq (tame_shake _) fun _ => ?_ | trivial

namespace Crews
variable (Z : Crew.Sizes)
theorem step_again (blind : Blind E) (s k) (p : Secrets) (run batch r x) : Crew.step (E := E) Z ⟨again s k p, run, batch⟩ r x =
    (fun y => (y.1, { y.2 with secrets := again s k p })) <$> Crew.step Z ⟨p, run, batch⟩ r x := by
  have e₀ : Crew.maskKeys (E := E) (again s k p) = Crew.maskKeys p := rfl
  have e₁ : Crew.gateValue (E := E) (again s k p) = Crew.gateValue p := rfl
  have e₂ : Crew.approvalValue (E := E) (again s k p) = Crew.approvalValue p := rfl
  have e₃ : (again s k p).table.pk = p.table.pk := rfl
  have e₄ : (again s k p).id = p.id := rfl
  cases x with
  | other x => 
    unfold Crew.step Crew.old
    dsimp only
    rw [base_again blind, via_map, Functor.map_map, Functor.map_map]; rfl
  | approval S rid D msg =>
    unfold Crew.step
    simp only [e₂, e₃, e₄]
    exact ite_map (seq_map fun _ => map_map fun _ => rfl) rfl
  | opening S rid I msg =>
    unfold Crew.step
    simp only [e₀, e₁, e₃, e₄]
    split
    · exact ite_map (seq_map fun _ => seq_map fun _ => seq_map fun _ => seq_map fun _ => seq_map fun _ => rfl) rfl
    · rfl
variable (N) in
def Good : Graupel.Call E ⊕ Crew.Extra → Prop | .inl x => Tame N x | .inr (.approval j _) => j.val < N | .inr (.mask _) => True
theorem good_old {P : α → Prop} {p : Code E α} (h : Near (Tame N) P p) : Near (Good N) P (Crew.old p) := near_via h fun _ u => Near.call u
theorem good_among {D : Finset Party} {f : Party → Crew.Code E Key} (h : ∀ j ∈ D, Calm (Good N) (f j)) : Calm (Good N) (Crew.among D f) :=
  Near.each fun j => Near.ite (fun m => Near.map (h j m) fun _ => trivial) fun _ => trivial
theorem step_near {i} {s : State E} (h : Inside Z.N i s) (hi : i.val < Z.N) (r x) :
    Near (Good Z.N) (fun y => Inside Z.N i y.2) (Crew.step Z s r x) := by
  cases x with
  | other x => exact near_map (good_old (base_near h hi r x)) fun _ u => u
  | approval S rid D msg =>
    exact Near.ite (fun c => Near.seq (good_old (tame_digest ..)) fun _ =>
      Near.map (good_among fun j m => Near.call (c.2.2.2.2 j m)) fun _ => h) fun _ => h
  | opening S rid I msg =>
    unfold Crew.step
    dsimp only
    split
    swap; · exact h
    have ht := h.batch _ _ ‹_›
    refine Near.ite (fun c => Near.seq (good_old (tame_digest ..)) fun _ => Near.seq (good_old (tame_hash _)) fun _ =>
      Near.seq (Near.seq (good_among fun j m => Near.call ⟨ht j (mem_of_mem_erase m), trivial⟩) fun _ =>
        Near.map (good_among fun j m => Near.call (c.1.2 j (mem_sdiff.1 m).1)) fun _ => trivial) fun _ =>
      Near.seq (good_among fun j m => Near.call ⟨ht j (mem_of_mem_erase m), trivial⟩) fun _ => Near.seq (Near.each fun a => ?_) fun _ =>
      Near.pure ((h.put r (x := .opened ..) ht).store _ ht)) fun _ => h
    exact calm_elim fun _ => Near.map (Near.call trivial) fun _ => trivial
end Crews
end Graupel.Keygen.Joins.Turning
