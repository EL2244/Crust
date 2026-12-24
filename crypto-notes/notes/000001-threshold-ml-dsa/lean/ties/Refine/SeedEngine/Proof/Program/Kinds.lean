import Refine.SeedEngine.Proof.Program.Even
import Refine.SeedEngine.Proof.Program.Effects
/-! # Only guard names guards, and the guards of a program that is not refused prepare -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Code (link_eq dealer_eq nuStep sumStep)
variable {c d : Program} {n : ℕ} {k : Option firm.Firm → Option sealed.Seals → Prop}

/-- A fact on the two fields holds of c, and a further place keeps it. -/
def OfKind (k : Option firm.Firm → Option sealed.Seals → Prop) (c : Program) : Prop :=
  (∀ P : Plan, k P.firm P.seals → k P.firm (enrolled P)) ∧ k c.plan.firm c.plan.seals
namespace OfKind
theorem refl (c : Program) : OfKind (fun a b => (a, b.map fun S => (S.guards, S.lean)) = kindOf c.plan) c :=
  ⟨fun P e => (kindOf_enrolled (P := P) (Q := { P with seals := enrolled P }) rfl rfl).trans e, rfl⟩
/-- While a program seals nothing by its word, the list of such places stands. -/
theorem off (o : ∀ S ∈ c.plan.seals, S.on = false) : OfKind (fun _ b => b = c.plan.seals) c := ⟨fun P e => by
  rw [enrolled, e]
  cases a : c.plan.seals with
  | none => rfl
  | some S => simp [o S a], rfl⟩
variable (h : OfKind k c)
include h
theorem need (p : Prop) : OfKind k (need c p) := h
theorem addNode (x : Node) : OfKind k (addNode x c).2 := h
theorem addShown (r i t v) : OfKind k (addShown r i t v c).2 := h
theorem addStep (s : Step) : OfKind k (addStep s c).2 := ⟨h.1, h.1 _ h.2⟩
theorem addLine (r i f w u s j) : OfKind k (addLine r i f w u s j c) := h
theorem drawnAs (u v r i t s x) : OfKind k (drawnAs u v r i t s x c).2 := h
theorem drawn (u v r i x) : OfKind k (drawn u v r i x c).2 := h
theorem apartAs (u r i s o t x) : OfKind k (apartAs u r i s o t x c).2 := h
theorem apart (u r i s o) : OfKind k (apart u r i s o c).2 := h
theorem given (r i t U) : OfKind k (given r i t U c).2 := h
theorem second (w r x) : OfKind k (second w r x c).2 := by
  unfold Build.second; split
  exacts [h.addNode _, h]
theorem told (s : Step) : OfKind k (told s c).2 := (h.addShown ..).addStep _
theorem masked (s : Step) (v i) : OfKind k (masked s v i c).2 := by
  rw [Build.masked_eq]; exact (((h.drawn ..).addShown ..).addNode _).addStep _
theorem mapM {α β : Type} (f : α → Makes β) (hf : ∀ x d, OfKind k d → OfKind k (f x d).2) (l : List α) : OfKind k (l.mapM f c).2 := by
  induction l generalizing c with
  | nil => exact h
  | cons x l ih => rw [List.mapM_cons]; exact ih (hf x c h)
theorem inSlotsAs (r i t x) (j : ℕ) : OfKind k (inSlotsAs c r i t x j).2 := h.mapM _ (fun _ _ e => e.apartAs ..) _
theorem input (j r i t) : OfKind k (input j r i t c).2 := (h.need _).masked ..
theorem opened (f U t i) : OfKind k (opened f U t i c).2 := ((h.need _).told _).addLine ..
theorem call (x : Call) (hx : ∀ U b, x ≠ .guard U b) (hs : ∀ b, x ≠ .seal b) : OfKind k (x.next c) := by
  cases x <;> simp only [Call.next]
  case paired =>
    unfold Build.paired; dsimp only; split
    exacts [h.apart .., (h.apart ..).apart ..]
  case input => exact h.input ..
  case keep f U t => exact ((h.need _).masked ..).addLine ..
  case «open» f U t => exact h.opened ..
  case keepUnder f U t w => exact ((((((h.need _).need _).addNode _).addShown ..).addNode _).addStep _).addLine ..
  case loose => exact ((h.need _).drawn ..).addStep _
  case sum => exact h.told _
  case cut => exact (((h.need _).addShown ..).addShown ..).addStep _
  case note => exact (h.need _).told _
  case sourceInAll => exact h.inSlotsAs ..
  case sourceUp => exact (h.drawnAs ..).second ..
  case sourceDown => exact (h.drawnAs ..).second ..
  case sourceSmall => exact ((h.inSlotsAs ..).second ..).second ..
  case guard => exact absurd rfl (hx _ _)
  case «seal» => exact absurd rfl (hs _)
  all_goals exact h
theorem coin (t : ℕ) : OfKind k (coin t c).2 := ((h.need _).drawn ..).opened ..
theorem link : OfKind k (link c).2 := by
  rw [link_eq]
  exact ((((h.mapM nuStep (fun _ _ e => ((e.need _).drawn ..).input ..) (ownersOf c.plan)).coin (afterOf c.plan)).mapM
    (sumStep (afterOf c.plan)) (fun _ _ e => (e.told _).input ..) ((ownersOf c.plan).mapM nuStep c).1).coin (afterOf c.plan + 2)).mapM
    (fun x : ℕ × Sums => dealer (afterOf c.plan) x.1 x.2) (fun _ _ e => by
      rw [dealer_eq]; exact (((((((e.need _).masked ..).given ..).given ..).given ..).given ..).addLine ..).addLine ..) _
theorem weighed : OfKind k (weigh (linked (opening c))) := by
  have o : OfKind k (opening c) := h
  show OfKind k (linked (opening c))
  unfold linked; split; exacts [o.link, o]
theorem levels (whole : Ring) (l : List ℕ) : OfKind k (l.zipIdx.mapM (fun x => level whole x.1 x.2) c).2 :=
  h.mapM _ (fun x d e => by unfold level; exact e.masked ..) _
theorem checkWith (small whole l s i) : OfKind k (checkWith small whole l s i c) := by
  have e1 := h.levels whole l
  simp only [Build.checkWith]
  generalize l.zipIdx.mapM (fun x => level whole x.1 x.2) c = p at *
  have e2 : OfKind k (if l = [] then (none, p.2) else (some (lastMask whole i p.2).1, (lastMask whole i p.2).2)).2 := by
    split
    exacts [e1, (e1.drawn ..).told _]
  generalize (if l = [] then (none, p.2) else (some (lastMask whole i p.2).1, (lastMask whole i p.2).2)) = q at *
  have e3 (x v) : OfKind k (blinded whole x v q.2).2 := (e2.drawn ..).mapM _ (fun _ _ e => e.apart ..) _
  generalize (if l ≠ [] then 2 else if linesIn c.plan small ++ linesIn c.plan whole = [] then 0 else 1) = rows
  generalize (rows + if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) = tested
  split
  exacts [e2, e3 ..]
theorem checked : OfKind k (checked c) := ((((h.checkWith ..).checkWith ..).checkWith ..).checkWith ..).checkWith ..
theorem spread (small whole l s i) : OfKind k (Spread.spread small whole l s i c) := by
  have e (x y' u v) := ((((h.levels whole l).need (whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n)).mapM (Spread.opening' whole x)
    (fun _ _ e => (e.apart ..).told _) y').mapM (fun s => Build.apart .Blind whole u (word s) none) (fun _ _ e => e.apart ..) y').mapM
    (fun s => Build.apart .Blind whole u (word s) (if 0 < s then some v else none)) (fun _ _ e => e.apart ..) y'
  exact e ..
theorem check (small whole i l) : OfKind k (Spread.check small whole i l c) := by
  unfold Spread.check; dsimp only
  generalize Spread.blocks c.plan small whole i (if Binary small then l else 0) = B
  split
  exacts [h.spread .., h.checkWith ..]
theorem checked' : OfKind k (Spread.checked c) := ((((h.check ..).check ..).check ..).check ..).check ..
end OfKind

/-- All guards prepare. -/
def Watched (P : Plan) : Prop := guards P &&& preparers P = guards P
theorem Watched.of {P Q : Plan} (h : Watched P) (e : kindOf Q = kindOf P) (p : Q.parties = P.parties) : Watched Q := by
  unfold Watched preparers at *; rwa [guards_of_kind e, p]
theorem Watched.call (x : Call) (e : Extends c (x.next c)) (h : c.refused = false → Watched c.plan) (ok : (x.next c).refused = false) :
    Watched (x.next c).plan := by
  by_cases g : ∃ U b, x = .guard U b
  · obtain ⟨U, b, rfl⟩ := g
    exact ((need_refused ..).1 ok).2.2.2.1
  refine (h (e.refused ok)).of ?_ e.fixed.2
  by_cases s : ∃ b, x = .seal b
  · obtain ⟨b, rfl⟩ := s
    exact kindOf_seal ..
  · exact ((OfKind.refl c).call x (fun U b a => g ⟨U, b, a⟩) fun b a => s ⟨b, a⟩).2
theorem Built.watched (h : Built c n) : c.refused = false → Watched c.plan := by
  induction h with
  | new => exact fun _ => Nat.zero_and _
  | call x b hx h1 h2 ih => exact .call x (May.extends ⟨_, b, hx, h1.trans_lt h2⟩) ih
  | pack _ _ ih => exact ih

/-- Only pack changes the switch for packing. -/
theorem mapM_packs {α β : Type} (f : α → Makes β) (hf : ∀ x d, (f x d).2.packs = d.packs) (l : List α) : (l.mapM f c).2.packs = c.packs := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => rw [List.mapM_cons]; exact ih.trans (hf x c)
theorem second_packs (w r x) : (second w r x c).2.packs = c.packs := by
  unfold second; split <;> rfl
theorem Call.next_packs (x : Call) (c : Program) : (x.next c).packs = c.packs := by
  cases x <;> simp only [Call.next]
  case paired => unfold Build.paired; dsimp only; split <;> rfl
  case input => simp only [Build.input, listed', masked_packs, need_packs]
  case keep => simp only [Build.keep, addLine_packs, masked_packs, need_packs]
  case «open» => simp only [Build.open, opened, addLine_packs, told_packs, need_packs]
  case keepUnder => simp only [Build.keepUnder, Build.low, newNode, addLine_packs, addStep_packs, addNode_packs, addShown_packs, need_packs]
  case loose => simp only [Build.loose, addStep_packs, drawn_packs, need_packs]
  case cut => simp only [Build.cut, addStep_packs, addShown_packs, need_packs]
  case sum | note => simp only [Build.sum, Build.note, told_packs, need_packs]
  case sourceInAll => exact mapM_packs _ (fun _ _ => rfl) _
  case sourceUp | sourceDown => exact second_packs ..
  case sourceSmall => exact (second_packs ..).trans ((second_packs ..).trans (mapM_packs _ (fun _ _ => rfl) _))
  all_goals rfl
/-- With packing on, a form that all preparers send on slots is packed. -/
theorem sends_packed {kind f U after} (hp : c.packs = true) (hs : 1 < c.plan.terms.slots.val)
    (hr : (head c f).ring = .Bit ∨ (head c f).ring = .Residue ∧ kind = .Open ∨ Binary (head c f).ring) (hU : U = c.plan.parties.preparers) :
    (sends c kind f U after).packed.isSome := by
  simp only [sends]
  rw [if_pos ⟨hs, hp, hr, hU⟩]; rfl

end Refine.SeedEngine.Batch.Build
