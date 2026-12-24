import Refine.SeedEngine.Proof.Program.Finish.Fine
import Refine.SeedEngine.Proof.Program.Finish.LinkStages
import Refine.SeedEngine.Statement.Spread
/-! # What no call of Build changes: the two switches, places with no part, and checks with no claims by slot -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c d : Program} {n : ℕ} {a b : Bool} {z y : Prop}

structure Evenly (a b : Bool) (z y : Prop) (c : Program) : Prop where
  hides : c.hides = a
  covered : c.plan.covered = b
  steps : ∀ s ∈ c.plan.steps.val, s.unseen = 0#u32 ∧ s.part = 0#usize ∧ (z → s.form = none → s.slot = 0#usize)
  folds : ∀ F ∈ c.plan.folds.val, F.alone = false ∧ (z → F.by_slot.val = [])
  flat : y → c.plan.terms.slots.val = 1 ∨ c.plan.parties.folds = false
abbrev Even (a b : Bool) (z : Prop) := Evenly a b z z
namespace Evenly
variable (h : Evenly a b z y c)
include h
theorem need (p : Prop) : Evenly a b z y (need c p) := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem addNode (x : Node) : Evenly a b z y (addNode x c).2 := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem addShown (r k t v) : Evenly a b z y (addShown r k t v c).2 := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem addStep {s : Step} (hs : s.unseen = 0#u32 ∧ s.part = 0#usize ∧ (z → s.form = none → s.slot = 0#usize) := by
      first | exact ⟨rfl, rfl, fun _ _ => rfl⟩ | exact ⟨rfl, rfl, nofun⟩ | exact ⟨rfl, rfl, fun _ => nofun⟩) : Evenly a b z y (addStep s c).2 :=
  ⟨h.1, h.2, fun t ht => (mem_snoc ht).elim (h.3 t) fun e => e ▸ hs, h.4, h.5⟩
theorem addLine (r k f w u s i) : Evenly a b z y (addLine r k f w u s i c) := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem drawnAs (u v r k t s x) : Evenly a b z y (drawnAs u v r k t s x c).2 := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem drawn (u v r k x) : Evenly a b z y (drawn u v r k x c).2 := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem apartAs (u r k s o t x) : Evenly a b z y (apartAs u r k s o t x c).2 := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem apart (u r k s o) : Evenly a b z y (apart u r k s o c).2 := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem given (r k t U) : Evenly a b z y (given r k t U c).2 := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem second (w r x) : Evenly a b z y (second w r x c).2 := by
  unfold Build.second; split
  exacts [h.addNode _, h]
theorem told {s : Step} (hs : s.unseen = 0#u32 ∧ s.part = 0#usize ∧ (z → s.form = none → s.slot = 0#usize) := by
      first | exact ⟨rfl, rfl, fun _ _ => rfl⟩ | exact ⟨rfl, rfl, nofun⟩ | exact ⟨rfl, rfl, fun _ => nofun⟩) : Evenly a b z y (told s c).2 := (h.addShown ..).addStep hs
theorem masked {s : Step} (v k) (hs : s.unseen = 0#u32 ∧ s.part = 0#usize ∧ (z → s.form = none → s.slot = 0#usize) := by
      first | exact ⟨rfl, rfl, fun _ _ => rfl⟩ | exact ⟨rfl, rfl, nofun⟩ | exact ⟨rfl, rfl, fun _ => nofun⟩) : Evenly a b z y (masked s v k c).2 := by
  rw [Build.masked_eq]; exact (((h.drawn ..).addShown ..).addNode _).addStep hs
theorem mapM {α β : Type} (f : α → Makes β) (hf : ∀ x d, Evenly a b z y d → Evenly a b z y (f x d).2) (l : List α) : Evenly a b z y (l.mapM f c).2 := by
  induction l generalizing c with
  | nil => exact h
  | cons x l ih => rw [List.mapM_cons]; exact ih (hf x c h)
theorem inSlotsAs (r k t x) (i : ℕ) : Evenly a b z y (inSlotsAs c r k t x i).2 := h.mapM _ (fun _ _ e => e.apartAs ..) _
theorem input (j r k t) : Evenly a b z y (input j r k t c).2 := (h.need _).masked ..
theorem opened (f U t i) : Evenly a b z y (opened f U t i c).2 := (h.need _).told.addLine ..
theorem call (x : Call) : Evenly a b z y (x.next c) := by
  cases x <;> simp only [Call.next]
  case paired =>
    unfold Build.paired; dsimp only; split
    exacts [h.apart .., (h.apart ..).apart ..]
  case input => exact h.input ..
  case keep f U t => exact ((h.need _).masked ..).addLine ..
  case «open» f U t => exact h.opened ..
  case keepUnder f U t w => exact (((((h.need _).need _).addNode _).addShown ..).addNode _).addStep.addLine ..
  case loose => exact ((h.need _).drawn ..).addStep
  case sum => exact h.told
  case cut => exact (((h.need _).addShown ..).addShown ..).addStep
  case note => exact (h.need _).told
  case sourceInAll => exact h.inSlotsAs ..
  case sourceUp => exact (h.drawnAs ..).second ..
  case sourceDown => exact (h.drawnAs ..).second ..
  case sourceSmall => exact ((h.inSlotsAs ..).second ..).second ..
  all_goals exact ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem coin (t : ℕ) : Evenly a b z y (coin t c).2 := ((h.need _).drawn ..).opened ..
theorem link : Evenly a b z y (link c).2 := by
  rw [link_eq]
  have e := ((((h.mapM nuStep (fun _ _ e => ((e.need _).drawn ..).input ..) (ownersOf c.plan)).coin (afterOf c.plan)).mapM
    (sumStep (afterOf c.plan)) (fun _ _ e => e.told.input ..) ((ownersOf c.plan).mapM nuStep c).1).coin (afterOf c.plan + 2)).mapM
    (fun x : ℕ × Sums => dealer (afterOf c.plan) x.1 x.2) (fun _ _ e => by
      rw [dealer_eq]; exact (((((((e.need _).masked ..).given ..).given ..).given ..).given ..).addLine ..).addLine ..)
  exact ⟨(e _).1, (e _).2, (e _).3, (e _).4, (e _).5⟩
theorem weighed : Evenly a b z y (weigh (linked (opening c))) := by
  have o : Evenly a b z y (opening c) := ⟨h.1, h.2, h.3, h.4, h.5⟩
  have l : Evenly a b z y (linked (opening c)) := by unfold linked; split; exacts [o.link, o]
  exact ⟨l.1, l.2, l.3, l.4, l.5⟩
theorem levels (whole : Ring) (l : List ℕ) : Evenly a b z y (l.zipIdx.mapM (fun x => level whole x.1 x.2) c).2 :=
  h.mapM _ (fun x d e => by unfold level; exact e.masked _ _) _
theorem checkWith (small whole l s k) : Evenly a b z y (checkWith small whole l s k c) := by
  have e1 := h.levels whole l
  simp only [Build.checkWith]
  generalize l.zipIdx.mapM (fun x => level whole x.1 x.2) c = p at *
  have e2 : Evenly a b z y (if l = [] then (none, p.2) else (some (lastMask whole k p.2).1, (lastMask whole k p.2).2)).2 := by
    split
    exacts [e1, (e1.drawn ..).told]
  generalize (if l = [] then (none, p.2) else (some (lastMask whole k p.2).1, (lastMask whole k p.2).2)) = q at *
  have e3 (x v) : Evenly a b z y (blinded whole x v q.2).2 := (e2.drawn ..).mapM _ (fun _ _ e => e.apart ..) _
  generalize (if l ≠ [] then 2 else if linesIn c.plan small ++ linesIn c.plan whole = [] then 0 else 1) = rows
  generalize (rows + if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) = tested
  split
  · exact e2
  · exact ⟨(e3 ..).1, (e3 ..).2, (e3 ..).3, fun F hF => (mem_snoc hF).elim ((e3 ..).4 F) fun e => e ▸ ⟨rfl, fun _ => vec_nil⟩,
      (e3 ..).5⟩
theorem settle : Evenly a b z y (settle c) := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem checked : Evenly a b z y (checked c) := ((((h.checkWith ..).checkWith ..).checkWith ..).checkWith ..).checkWith ..
theorem closed : Evenly a b z y (closed c) := h.weighed.checked.settle
omit h in
theorem spread (h : Evenly a b False y c) (small whole l s k) : Evenly a b False y (Spread.spread small whole l s k c) := by
  have e (x y' u v) := ((((h.levels whole l).need (whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n)).mapM (Spread.opening' whole x)
    (fun _ _ e => (e.apart ..).told) y').mapM (fun s => Build.apart .Blind whole u (word s) none) (fun _ _ e => e.apart ..) y').mapM
    (fun s => Build.apart .Blind whole u (word s) (if 0 < s then some v else none)) (fun _ _ e => e.apart ..) y'
  exact ⟨(e ..).1, (e ..).2, (e ..).3, fun F hF => (mem_snoc hF).elim ((e ..).4 F) fun e => e ▸ ⟨rfl, False.elim⟩, (e ..).5⟩
omit h in
theorem check (h : Evenly a b False y c) (small whole k l) : Evenly a b False y (Spread.check small whole k l c) := by
  unfold Spread.check; dsimp only
  generalize Spread.blocks c.plan small whole k (if Binary small then l else 0) = B
  split
  exacts [h.spread .., h.checkWith ..]
theorem weaken : Evenly a b False y c := ⟨h.1, h.2, fun s hs => ⟨(h.3 s hs).1, (h.3 s hs).2.1, nofun⟩, fun F hF => ⟨(h.4 F hF).1, nofun⟩, h.5⟩
end Evenly
theorem even_new (t p) (hf : y → t.slots.val = 1 ∨ p.folds = false) : Evenly false false z y (Build.new t p) :=
  ⟨rfl, rfl, by simp [Build.new], by simp [Build.new], hf⟩
theorem even_of (h : Built c n) : Even false false True c := by
  induction h with
  | new t p _ _ hf => exact even_new t p fun _ => hf
  | call x _ _ _ _ ih => exact ih.call x
  | pack _ _ ih => exact ⟨ih.1, ih.2, ih.3, ih.4, ih.5⟩

end Refine.SeedEngine.Batch.Build.Code
