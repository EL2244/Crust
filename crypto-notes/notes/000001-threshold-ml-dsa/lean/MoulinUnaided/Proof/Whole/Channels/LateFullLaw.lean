import MoulinUnaided.Proof.Whole.Channels.LateFullHost
open Moulin.Engine MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.BaseView
open Classical Finset MoulinUnaided.Whole.DigestLayer
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
open MoulinUnaided.Whole.LatticeCommit (Tell)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] {V : Keyed F α} {S : Side F It Pad Share Long V.K.σ} {ρ : Rules G}
  {Good : V.K.σ → Prop} {view : V.K.σ → Sighted G It} {quiet : F.Q → Bool}
attribute [local irreducible] answer crs comKeys

def digs (w : World G) : List (Party G × Digest G) := w.runs.map fun a => (a.party, a.dg)
def Has (w : World G) (i : Party G) (d : Digest G) : Prop := d.2 ≠ [] ∧ (w.nearTag .one d i).isSome
def seals (w : World G) (d : Digest G) (i j : Party G) : Dealt := (w.nearTag .one d i).elim 0 (·.dealing (some j))
def Holds (w w' : World G) : Prop := ∀ i d, Has w i d → Has w' i d ∧ seals w' d i = seals w d i
theorem Holds.trans {w w' w'' : World G} (h : Holds w w') (h' : Holds w' w'') : Holds w w'' := fun i d a =>
  ⟨(h' i d (h i d a).1).1, (h' i d (h i d a).1).2.trans (h i d a).2⟩
theorem digs_set {w : World G} {c a b} (ha : w.runs[c]? = some a) (hs : b.party = a.party) (hd : b.dg = a.dg) :
    (w.runs.set c b).map (fun a => (a.party, a.dg)) = digs w := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  rw [List.map_set, hs, hd, ← List.map_set (f := fun a : Run G => (a.party, a.dg)), List.set_getElem_self]; rfl
def Is {F : Face G} : Deed G It Empty → Move F → Prop
  | .start j t, y => y = .start j t | .reply c r h o, y => y = .reply c r h o | _, _ => False
theorem digs_moves {F : Face G} {s μ} {y : Move F} {w w' : World G} (h : Moves ρ s μ y w w') :
    ((y matches .start .. | .reply ..) = false → digs w' = digs w) ∧ ∀ x : Deed G It Empty, Is x y → Shifts (digs w) (digs w') x := by
  have same {x : Deed G It Empty} (hx : Is x y) (e : digs w' = digs w) : Shifts (digs w) (digs w') x := by
    cases x <;> first | exact .inl e | exact hx.elim
  cases h with
  | stay | four _ _ _ h => first | exact ⟨fun _ => rfl, fun _ h => same h rfl⟩ | exact
      have e : digs w' = digs w := congrArg (List.map _) h.frame.1; ⟨fun _ => e, fun _ h => same h e⟩
  | pass => exact ⟨fun _ => rfl, fun _ h => same h rfl⟩
  | refuse ha | audit ha => exact ⟨fun _ => digs_set ha rfl rfl, fun _ h => same h (digs_set ha rfl rfl)⟩
  | @start _ j t x y =>
    refine ⟨nofun, fun d hd => ?_⟩
    cases d <;> cases hd
    obtain ⟨b, τ, e, h1, h2, -⟩ := after_spec μ (w.push (.fresh j t x)) w.runs.length (.fresh j t x) y
    refine .inr ?_
    rw [e]
    exact (digs_set (w := w.push (.fresh j t x)) (by simp [World.push]) h1 h2).trans (List.map_append ..)
  | @reply _ c a e k r held off g w₁ y ha _ _ hf =>
    refine ⟨nofun, fun d hd => ?_⟩
    cases d <;> cases hd
    obtain ⟨b, τ, e, h1, h2, -⟩ := after_spec μ w₁ c (w₁.heard μ a e r off) y
    refine .inr ⟨(a.party, a.dg), by simp [digs, ha], ?_⟩
    rw [e, digs, List.map_set, h1, h2, (fourth_if hf).1]; rfl

variable (hS : S.Lawful V Good view quiet)
include hS

variable (V view) in
def sees (z : St V) : View G It :=
  ⟨(world V z).runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), (view (post V z)).1, (view (post V z)).2⟩
end MoulinUnaided.Whole.BaseView
