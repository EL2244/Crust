import Graupel.Keygen.Links.Proof.Own.Net
/-! # How reads and tests change the table with its sides -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Common.Channels Moulin.Engine Classical Finset Function
open Suite (lookup)
open Graupel.Keygen.Links (Broad)
open Graupel.Keygen.Links.Cut (session)
open Apart (leaves_map leaves_mono leaves_bind leaves_all link_same)
variable {G : Setup} {J : Joint G} {Z : Type} {V : Z → Type} {v v' v'' : Store J} {P P' : TagIn G → Prop} {M M' : Crossed.Sides J.plan}

theorem cell_congr (h : M'.cut = M.cut) (y) : cell M' y = cell M y := by rw [cell, cell, h]
theorem mark_read (M : Crossed.Sides J.plan) (i) (z : TagIn G) : (mark M (byParty i z)).read (sideOf i z) := .inr ⟨(_, false), rfl, rfl⟩
/-- The cell of a tag names the side if it is cut. -/
theorem cell_tag (M : Crossed.Sides J.plan) (i) (z : TagIn G) :
    cell M (byParty i z) = (if M.cut (sideOf i z) then some (sideOf (J := J) i z).2 else none, .inl (.inl (.inl z))) :=
  Prod.ext (if_congr ⟨fun ⟨_, e, c⟩ => by cases e; exact c, fun c => ⟨(_, false), rfl, c⟩⟩ rfl rfl) rfl
theorem Grow.refl (v : Store J) : Grow v v := ⟨rfl, .rfl, fun _ => id, fun _ _ => id⟩
theorem Grow.trans (a : Grow v v') (b : Grow v' v'') : Grow v v'' :=
  ⟨b.cut.trans a.cut, b.late.trans a.late, fun t h => b.read t (a.read t h), fun c y h => b.table c y (a.table c y h)⟩
theorem Grow.mark (v : Store J) (y) : Grow v (mark v.1 y, v.2) := ⟨rfl, .rfl, fun _ => .inl, fun _ _ => id⟩
theorem Grow.filled (h : Grow v v') {c} (e : v.2 c ≠ none) : v'.2 c ≠ none := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e
  rw [h.table c y e]; nofun
theorem Grow.tagAt (h : Grow v v') {i z t} (e : tagAt v i z = some t) : tagAt v' i z = some t := by
  obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [Probed.tagAt, cell_congr h.cut, h.table _ y q]; rfl
theorem Grow.tagAt_ne (h : Grow v v') {i z} (e : Probed.tagAt v i z ≠ none) : Probed.tagAt v' i z ≠ none := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 e
  rw [h.tagAt e]; nofun
theorem Adds.of (h : Grow v v') (e : v'.2 = v.2) : Adds P v v' := ⟨h, fun _ _ n => .inl (e ▸ n)⟩
theorem Adds.refl (v : Store J) : Adds P v v := .of (.refl v) rfl
theorem Adds.trans (a : Adds P v v') (b : Adds P v' v'') : Adds P v v'' := ⟨a.1.trans b.1, fun o z n => (b.2 o z n).elim
  (fun n => (a.2 o z n).imp_right fun ⟨p, q, r, s⟩ => ⟨p, q, r, b.1.read _ s⟩)
  fun ⟨p, q, r, s⟩ => .inr ⟨p, q, r.trans (congrArg Prod.fst (cell_congr a.1.cut _)), s⟩⟩
theorem Adds.mono (h : Adds P v v') (i : ∀ z, P z → P' z) : Adds P' v v' := ⟨h.1, fun o z n => (h.2 o z n).imp_right (And.imp_left (i z))⟩
/-- A read fills its cell and no other. -/
theorem leaves_read (y) (v : Store J) : Leaves (fun r => Grow v r.2 ∧ r.2.1 = mark v.1 y ∧ r.2.2 (cell v.1 y) = some r.1 ∧
    ∀ c, r.2.2 c ≠ none → v.2 c ≠ none ∨ c = cell v.1 y) (look y v : Prog Z V _) := by
  unfold look lookup
  split
  · exact ⟨.mark .., rfl, ‹_›, fun _ => .inl⟩
  · rename_i e
    refine fun x => ⟨⟨rfl, .rfl, fun _ => .inl, fun c y h => ?_⟩, rfl, by simp, fun c n => ?_⟩
    · have : c ≠ cell v.1 _ := fun q => by rw [q, e] at h; cases h
      simpa [this] using h
    · exact (Classical.em _).symm.imp_left fun q => by simpa [q] using n
theorem leaves_look (y) (v : Store J) (h : ∀ z, y.2 = .inl (.inl (.inl z)) → P z ∧ z.2.1 ≠ z.2.2.1 ∧ y = byParty z.2.1 z) :
    Leaves (fun r => Adds P v r.2 ∧ r.2.1 = mark v.1 y ∧ r.2.2 (cell v.1 y) = some r.1) (look y v : Prog Z V _) :=
  leaves_mono (leaves_read y v) fun r ⟨a, b, c, d⟩ => ⟨⟨a, fun o z n => (d _ n).imp_right fun e => by
    obtain ⟨p, q, rfl⟩ := h z (congrArg Prod.snd e).symm
    exact ⟨p, q, congrArg Prod.fst e, b ▸ mark_read ..⟩⟩, b, c⟩
theorem Fewer.refl (v : Store J) : Fewer v v := ⟨rfl, rfl, fun _ => id, id⟩
theorem Fewer.mark (h : Fewer v v') (y T) : Fewer (mark v.1 y, T) (mark v'.1 y, T) :=
  ⟨rfl, h.2.1, fun t => Or.imp_left (h.2.2.1 t), h.2.2.2⟩
theorem Fewer.tagAt (h : Fewer v v') (i z) : tagAt v' i z = tagAt v i z := by rw [Probed.tagAt, Probed.tagAt, h.1, cell_congr h.2.1]
theorem link_look (h : Fewer v v') (y) : Link (fun r r' => r.1 = r'.1 ∧ Fewer r.2 r'.2) (look y v : Prog Z V _) (look y v') := by
  rw [look, look, h.1, cell_congr h.2.1]
  exact link_same _ fun r => ⟨rfl, h.mark ..⟩
theorem link_probe (h : Fewer v v') (y) : Link (fun r r' => r.1 = r'.1 ∧ Fewer r.2 r'.2) (probe y v : Prog Z V _) (probe y v') := by
  rcases y with y | y
  · exact .map ((link_look h _).mono fun _ _ e => ⟨congrArg (fun y : Broad => y.1) e.1, e.2⟩)
  · exact .pure ⟨by rw [h.1, cell_congr h.2.1], h.1 ▸ h.mark ..⟩
theorem leaves_probe (y) (v : Store J) : Leaves (Grow v ·.2) (probe y v : Prog Z V _) := by
  rcases y with y | y
  exacts [leaves_map (leaves_mono (leaves_read _ v) fun _ h => h.1), Grow.mark ..]
/-- A link with a property of the first program's results. -/
theorem _root_.MoulinUnaided.EngineWire.Link.and_leaves {α β : Type} {R : α → β → Prop} {A : α → Prop} {p : Prog Z V α} {p' : Prog Z V β}
    (h : Link R p p') (l : Leaves A p) : Link (fun a b => R a b ∧ A a) p p' := fun σ g s => by
  simpa using ((Apart.Link.leaves l σ g s).trans (h σ g s)).mono (Rel' := fun r r' => (R r.1 r'.1 ∧ A r.1) ∧ r.2 = r'.2)
    (fun ⟨_, _⟩ _ ⟨⟨_, _⟩, ⟨⟨rfl, a⟩, rfl⟩, b⟩ => ⟨⟨b.1, a⟩, b.2⟩) le_rfl le_rfl
theorem _root_.MoulinUnaided.EngineWire.Link.trans {α β γ : Type} {R : α → β → Prop} {R' : β → γ → Prop} {p : Prog Z V α} {p' : Prog Z V β}
    {p'' : Prog Z V γ} (h : Link R p p') (h' : Link R' p' p'') : Link (fun a c => ∃ b, R a b ∧ R' b c) p p'' := fun σ g s => by
  simpa using ((h σ g s).trans (h' σ g s)).mono (Rel' := fun r r' => (∃ b, R r.1 b ∧ R' b r'.1) ∧ r.2 = r'.2)
    (fun _ _ ⟨b, x, y⟩ => ⟨⟨b.1, x.1, y.1⟩, x.2.trans y.2⟩) le_rfl le_rfl
end MoulinUnaided.EngineWire.Probed
