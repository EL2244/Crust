import Refine.Nunatak.Proof.Keygen.Bound.Step
import Nunatak.Engine.Keygen.Main
/-! # Keys come after the check, on the code -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Wire (world)
open Game (Twin tabled)

section Ends
variable {Q Q' : Type} {S : Q → Type} {S' : Q' → Type} {α β : Type}
theorem twin_leaves {R : α → β → Prop} {p : Prog Q S α} {q : Prog Q S β} (h : Twin R p q) {P : β → Prop} (l : Leaves P q) :
    Leaves (fun a => ∃ b, R a b ∧ P b) p := by
  induction h with
  | ret r => exact ⟨_, r, l⟩
  | draw _ _ ih => exact fun x => ih x (l x)
  | right d _ ih => obtain ⟨x, -⟩ := d.support_nonempty; exact ih x (l x)
theorem leaves_via {P : α → Prop} {p : Prog Q S α} (l : Leaves P p) (g : (x : Q) → Prog Q' S' (S x)) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact l
  | draw d k ih => exact fun x => ih x (l x)
  | ask x k ih =>
    have any (q : Prog Q' S' (S x)) : Leaves (fun _ => True) q := by
      induction q with
      | ret => trivial
      | draw _ _ ih => exact ih
      | ask _ _ ih => exact ih
    exact Game.leaves_bind (any _) fun a _ => ih a (l a)
theorem leaves_of_map {P : β → Prop} {f : α → β} {p : Prog Q S α} (l : Leaves P (f <$> p)) : Leaves (fun a => P (f a)) p := by
  induction p with
  | ret a => exact l
  | draw d k ih => exact fun x => ih x (l x)
  | ask x k ih => exact fun y => ih y (l y)
end Ends

theorem gated_of (G : Generates) (D : Keygen.Bound) : Gated := fun W B C T Yb α _ _ F c keys A P K E ks => by
  have twin := twin_run Game.coded C T F c keys (matched (fun n cs => (@G W (C.X T n cs) _ (C.runs T n cs P)).2.1)
    (fun n cs => (@D W (C.X T n cs) _ (C.runs T n cs P)).1) P K E ks) A (w := ⟨[], false⟩) (N := []) (rs := [])
    ⟨rfl, rfl, fun _ _ _ _ a => nomatch a⟩
  have model := leaves_via (bindGated field (kem B) Yb Game.padLength (Game.code Game.coded) (Game.padName B) (Game.linkMac B) F
    expandA c (Engine.Keygen.Bind.byFunction (digest B keys)) α (toBind c A)) (tabled T)
  unfold Engine.Keygen.Bind.play toBind at model
  rw [Common.via_serve, Common.serve_map] at model
  refine (Game.world_pr _ _).trans ((congrArg ENNReal.toReal (Game.fixed_never (S := world.R) _ ?_)).trans ENNReal.toReal_zero)
  refine Game.leaves_mono (twin_leaves twin (leaves_of_map model)) ?_
  rintro a ⟨b, ⟨-, I⟩, g⟩ ⟨t, ht, i, z, none', ph⟩
  obtain ⟨k, e⟩ := List.getElem?_of_mem ht
  rcases I.cases k with ⟨e', -, -⟩ | ⟨t', n, r, e', -, d, M⟩ <;> cases e.symm.trans e'
  have p : Game.PhaseAt _ _ _ (t.phase i) := M.game.phase i z
  have := g r (List.mem_of_getElem? d) i <| by
    rcases live : t.phase i with x | y | _ <;> rw [live] at p ph
    · exact .inl (p.1.place.2.1 ▸ ph)
    · obtain ⟨⟨sh, m, -⟩, -⟩ := p
      exact .inr (by rw [show (r.run.party i).kept = some sh from m]; rfl)
    · exact ph.elim
  rw [← M.note, none'] at this
  cases this

end Refine.Nunatak.Keygen.Bound
