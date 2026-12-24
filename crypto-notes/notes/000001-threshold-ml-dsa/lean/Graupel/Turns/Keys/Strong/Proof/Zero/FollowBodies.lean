import Graupel.Turns.Keys.Proof.FormZero.FollowGames
import Graupel.Turns.Keys.Proof.FormZero.FollowKept
import Graupel.Turns.Keys.Strong.Proof.Zero.Values
/-! # After key generation, the strong forms of form 0 by turns: both logs show the same bodies -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero.Wrap
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew hiding Primitives placed late tabled Aim goal chance wrapped
open Graupel.Turns.Crew.Follow hiding act_other
open Graupel.Turns.Crew.Pass (Both Farther avg_within)
open FormZero.Wrap (leftAt rightAt right_kept sim_kept calm_answer)
open Graupel.Proof.Text (serve_then map_twice map_then then_map leaves_then)
open scoped ENNReal
variable {E : Evaluator} (F : Crew.Primitives E) (Z : Sizes) (C : Finset Party) {α β γ' Q σ : Type} {R : Q → Type}

/-! ## Bodies -/
/-- A party commits to a batch in a run, or it accepts bodies in a run. -/
abbrev Trace := Party × ℕ × (Digest ⊕ Bodies)
def traceOf (c : Party) (r : ℕ) : Option Graupel.Input → Graupel.Output → Option Trace
  | _, .commitments rid _ => some (c, r, .inl rid)
  | some (.bodies x), .done => some (c, r, .inr x)
  | _, _ => none
def highTrace : Event (Crew.scheme F Z) → Option Trace | .step c r x (.other y) _ => traceOf c r x.getRight? y | _ => none
def lowTrace : Event (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) → Option Trace
  | .step c r x y _ => traceOf c r x.getRight? y | _ => none
def look (l : List Trace) (c : Party) (rid : Digest) : Option Bodies :=
  (l.findSome? fun | (c', run, .inl rid') => if c' = c ∧ rid' = rid then some run else none | _ => none).bind fun run =>
    l.findSome? fun | (c', run', .inr x) => if c' = c ∧ run' = run then some x else none | _ => none
theorem findSome_filterMap (f : α → Option β) (g : β → Option γ') (l : List α) :
    (l.filterMap f).findSome? g = l.findSome? fun a => (f a).bind g := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : f a <;> simp [List.findSome?_cons, e, ih]
theorem filterMap_toList (f : α → Option β) (a l) : (a :: l).filterMap f = (f a).toList ++ l.filterMap f := by
  rw [List.filterMap_cons]; cases f a <;> rfl
theorem high_look (w c rid) : Zero.bodiesOf F Z w c rid = look (w.events.filterMap (highTrace F Z)) c rid := by
  simp only [look, findSome_filterMap]
  refine congrArg₂ _ (congrArg (List.findSome? · _) (funext ?_)) (funext fun run => congrArg (List.findSome? · _) (funext ?_)) <;>
    rintro (⟨i, r, _ | (_ | _ | _ | _ | _ | _ | _), _ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _), n⟩ | _) <;> rfl
theorem low_look (w c rid) : Graupel.bodiesOf F.toPrimitives (Z.f + 1) Z.N w c rid = look (w.events.filterMap (lowTrace F Z)) c rid := by
  simp only [look, findSome_filterMap]
  refine congrArg₂ _ (congrArg (List.findSome? · _) (funext ?_)) (funext fun run => congrArg (List.findSome? · _) (funext ?_)) <;>
    rintro (⟨i, r, _ | (_ | _ | _ | _ | _ | _ | _), _ | _ | _ | _ | _ | _ | _ | _ | _, n⟩ | _) <;> rfl

/-! ## The log by turns -/
variable {F Z C}
/-- The event that a move adds. -/
def added : (x : Move (Crew.scheme F Z)) → x.Reply → List (Event (Crew.scheme F Z))
  | .step i r x, some y => [.step i r x y.1 y.2] | _, _ => []
/-- Each run has one command. -/
def Once (w : Log (Crew.scheme F Z)) : Prop := ∀ i r t t' y y' n n',
  .step i r (.inl t) y n ∈ w.events → .step i r (.inl t') y' n' ∈ w.events → t = t' ∧ y = y'
theorem hosting_adds (ora act) (x) (c : Conf F Z × σ) : Leaves (fun y => y.2.1.log.events = added x y.1 ++ c.1.log.events ∧
    (Once c.1.log → Once y.2.1.log)) (Crew.hosting (R := R) F Z ora act x c) := by
  obtain ⟨g, u⟩ := c
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact leaves_map _ fun _ => ⟨rfl, id⟩
  · rw [Crew.hosting_step]
    split_ifs with a
    swap; · exact ⟨rfl, id⟩
    refine leaves_map _ fun y => ⟨rfl, fun o j r t t' v v' m m' p q => ?_⟩
    rcases List.mem_cons.1 p with p' | p' <;> rcases List.mem_cons.1 q with q' | q'
    · cases p'; cases q'; exact ⟨rfl, rfl⟩
    · cases p'; exact (a.2.2 rfl _ ⟨_, _, q'⟩).elim
    · cases q'; exact (a.2.2 rfl _ ⟨_, _, p'⟩).elim
    · exact o _ _ _ _ _ _ _ _ p' q'
  · exact ⟨rfl, id⟩
  · exact x.elim
theorem openedAt_eq {w : Log (Crew.scheme F Z)} (once : Once w) {c run cmd view A m k n S msg rid I}
    (ev : .step c run (.inl cmd) (Crew.Output.openers view A m k) n ∈ w.events) (ask : Crew.asked cmd = some (S, msg, rid, I)) :
    openedAt F Z w c run = some (S, msg, rid, view, A) := by
  cases h : openedAt F Z w c run with
  | none => simpa [ask] using List.findSome?_eq_none_iff.1 h _ ev
  | some q =>
    obtain ⟨e, m, u⟩ := List.exists_of_findSome?_eq_some h
    split at u
    swap; · cases u
    obtain ⟨⟨rfl, rfl⟩, v⟩ := Option.ite_none_right_eq_some.1 u
    obtain ⟨rfl, e⟩ := once _ _ _ _ _ _ _ _ m ev
    cases e
    rw [ask] at v
    exact v.symm

/-! ## Graupel's log -/
/-- A call that is calm or a request to sign. -/
def Still : Move (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) ⊕ Private → Prop | .inl (.step _ _ (.inl (.sign _))) => True | x => Calm x
theorem calm_still {p : Crew.Below F Z α} (h : Only Calm p) : Only Still p := h.mono fun x u => by
  rcases x with (_ | _ | _ | _) | _ <;> first | exact u | exact u.elim
abbrev traces (t : Under F Z) := t.1.log.events.filterMap (lowTrace F Z)
theorem low_step (i r m) (t : Under F Z) : Leaves (fun y => traces y.2 = (y.1.bind fun o => traceOf i r m.getRight? o.1).toList ++ traces t ∧
    ∀ o ∈ y.1, ∀ q, m = .inl (.sign q) → traceOf i r none o.1 = none) (lowHost F Z C (.inl (.step i r m)) t) := by
  refine (congrArg (Leaves _) (Out.hosting_step _ _ _ oraCell ..)).mpr (leaves_ite ?_ ⟨rfl, nofun⟩)
  refine leaves_then (P := fun y => ∀ q, m = .inl (.sign q) → traceOf i r none y.1.1 = none) (Proof.Text.leaves_serve
    (P := fun y : Graupel.Output × State E => ∀ q, m = .inl (.sign q) → traceOf i r none y.1 = none) ?_ _ _) fun y u => ⟨?_, fun _ e => Option.some.inj e ▸ u⟩
  swap
  · exact filterMap_toList ..
  rcases m with (_ | _ | ⟨h, S, msg, _ | ⟨rid, I⟩⟩ | _ | _) | _ <;> try (refine leaves_imp (leaves_true _) fun _ _ _ e => ?_; cases e; done)
  · exact fun _ _ => rfl
  simp only [Out.moved, Graupel.input]
  split_ifs
  swap; · exact fun _ _ => rfl
  show Leaves _ (Graupel.step _ _ _)
  unfold Graupel.step
  dsimp only
  split <;> try contradiction
  · split
    exacts [leaves_ite (leaves_next _ fun _ => leaves_next _ fun _ => leaves_next _ fun _ _ _ => rfl) fun _ _ => rfl, fun _ _ => rfl]
  · exact fun _ _ => rfl
theorem still_traces {p : Crew.Below F Z α} (h : Only Still p) (t) : Leaves (fun y => traces y.2 = traces t) (p.serve (lowHost F Z C) t) := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact fun b => ih b (h b) t
  | ask x k ih =>
    refine leaves_bind (p := lowHost F Z C x t) (P := fun y => traces y.2 = traces t) ?_
      fun r v => leaves_imp (ih r.1 (h.2 _) r.2) fun _ v' => v'.trans v
    rcases x with (_ | ⟨i, r, (_ | _ | q | _ | _) | _⟩ | _ | _) | _ <;> first | exact h.1.elim | exact leaves_map _ fun _ => rfl | skip
    refine leaves_imp (low_step i r _ t) fun ⟨y, _⟩ v => v.1.trans ?_
    cases y
    exacts [rfl, congrArg (·.toList ++ _) (v.2 _ rfl q rfl)]
theorem calm_valued (p) (c : Crew.Code E α) : Only Calm (valued (F := F) (Z := Z) C p c) := (only_true c).via fun x _ => by
  rcases x with (z | x | ⟨j, x⟩) | (q | ⟨j, x⟩)
  · exact calm_ask z
  · trivial
  · refine Only.ite trivial ?_
    cases x <;> first | exact calm_read _ | trivial
  · exact calm_read _
  · exact Only.ite trivial (calm_read _)
/-- The traces of a step of the wrapper, for the input y that the command or message x gives. -/
theorem act_traces {x y} {s : State E} (e : Crew.input Z s.secrets x = some y) (r u t) : Leaves (fun a => traces a.2 =
    (highTrace F Z (.step s.secrets.id r x a.1.1.1 [])).toList ++ traces t) ((act C r y s u).serve (lowHost F Z C) t) := by
  have quiet {p : Crew.Below F Z ((Crew.Output × State E) × Side E)} (m : Only Still p)
      (v : Leaves (fun a => highTrace F Z (.step s.secrets.id r x a.1.1 []) = none) p) : Leaves (fun a => traces a.2 =
        (highTrace F Z (.step s.secrets.id r x a.1.1.1 [])).toList ++ traces t) (p.serve (lowHost F Z C) t) :=
    leaves_imp ((still_traces m t).and (Proof.Text.leaves_serve v _ _)) fun _ k => by rw [k.2]; exact k.1
  have refused : highTrace F Z (.step s.secrets.id r x (Crew.Output.other .refused) []) = none := by
    rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
  rcases y with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | y
  · rw [act]
    split
    swap; · exact quiet trivial refused
    refine quiet (Only.ite ((only_digest (fun _ => calm_still (calm_ask _)) ..).bind fun _ => Only.bind (Only.map (only_call trivial))
      fun _ => calm_still ((calm_valued ..).bind fun _ => Only.bind (only_each fun _ => Only.ite trivial ((calm_read _).bind fun _ =>
        Only.map (Only.ite (calm_ask _).map trivial))) fun _ => trivial)) trivial) (leaves_ite ?_ refused)
    exact leaves_next _ fun _ => leaves_next _ fun _ => leaves_next _ fun _ => leaves_next _ fun _ => rfl
  · exact quiet (calm_still (Only.ite ((only_digest (fun _ => calm_ask _) ..).bind fun _ => (calm_valued ..).bind fun _ => trivial) trivial))
      (leaves_ite (leaves_next _ fun _ => leaves_next _ fun _ => rfl) refused)
  have same (o) : traceOf s.secrets.id r (moveOf (guardOf C s u r y)).getRight? o = traceOf s.secrets.id r x.getRight? o := by
    have : guardOf C s u r y = y ∨ ∃ o o', y = .openers o ∧ guardOf C s u r y = .openers o' := by
      unfold guardOf; dsimp only
      split
      · split_ifs; exacts [.inl rfl, .inr ⟨_, _, rfl, rfl⟩]
      · exact .inl rfl
    obtain ⟨t', rfl, rfl⟩ | ⟨rfl, a, -⟩ := input_other e <;> obtain v | ⟨_, _, v, v'⟩ := this
    · rw [v]; rfl
    · cases v
    · rw [v]; cases y <;> first | rfl | exact (a _ rfl).elim
    · rw [v', v]; cases o <;> rfl
  rw [Follow.act_other]
  dsimp only
  generalize guardOf C s u r y = y' at same
  rw [Crew.pass, map_then, serve_then, serve_call]
  refine leaves_bind (low_step _ r _ t) fun ⟨b, t'⟩ v => ?_
  have calm (o) : Only Calm (follow (F := F) (Z := Z) C r y' s u o) := by
    cases o <;> first | trivial | exact (calm_copied ..).bind fun _ => (calm_copied ..).bind fun _ => trivial
  have out (o) : Leaves (fun a => highTrace F Z (.step s.secrets.id r x a.1.1 []) = traceOf s.secrets.id r x.getRight? o)
      (follow (F := F) (Z := Z) C r y' s u o) := by
    have mended (a b) : traceOf s.secrets.id r x.getRight? (mend o a b) = traceOf s.secrets.id r x.getRight? o := by
      cases o <;> first | rfl | (cases a <;> cases b <;> rfl)
    cases o <;> first | exact rfl | exact leaves_next _ fun a => leaves_next _ fun b => mended a.1.1 b.1.1
  refine leaves_imp ((still_traces (calm_still (calm _)) t').and (Proof.Text.leaves_serve (out _) _ _)) fun a k => ?_
  rw [k.1, k.2, v.1]
  cases b
  exacts [congrArg (·.toList ++ _) refused.symm, congrArg (·.toList ++ _) (same _)]
theorem right_traces (x : Move (Crew.scheme F Z)) (w : Conf F Z) (u t) (id : ∀ i, ¬ w.log.Corrupt i → (w.state i : State E).secrets.id = i) :
    Leaves (fun y => traces y.2.2 = (added x y.1).filterMap (highTrace F Z) ++ traces t) (rightHost F Z C x ((w, u), t)) := by
  refine leaves_then (P := fun y => traces y.2 = (added x y.1.1).filterMap (highTrace F Z) ++ traces t) ?_ fun _ => _root_.id
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact still_traces (calm_still (calm_answer F Z C ..).map) t
  · dsimp only
    rw [Crew.hosting_step]
    split_ifs with ok
    swap; · rfl
    rcases e : Crew.input Z (w.state i : State E).secrets x with _ | y
    · rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
    have v := act_traces (F := F) (C := C) e r u t
    rw [id i ok.1] at v
    refine (congrArg (Leaves _) (serve_map ..)).mpr (leaves_then v fun a k => k.trans ?_)
    exact congrArg (· ++ _) ((List.append_nil _).symm.trans (filterMap_toList _ _ []).symm)
  · rfl
  · exact x.elim

/-! ## The relation -/
variable {g : (c : Cells) → c.Ans} {table : Table} {handle : Digest} {k : Keys}
variable (C g table handle) in
structure More (s : Left F Z × Pass.Noted) (t : Farther F Z) : Prop where
  both : Both C g table handle s t
  once : Once s.1.1.log
  same : s.1.1.log.events.filterMap (highTrace F Z) = traces t.2.1
theorem sim_more {x} (sim : Sim F Z C g table handle x) (s t) (X X' : _ → ℝ≥0∞) (h : More C g table handle s t)
    (le : ∀ r s' t', More C g table handle s' t' → X (r, s') ≤ X' (r, t')) (top : ∀ y, X y ≤ 1)
    (broken : ∀ r (t' : Farther F Z), ¬ Apart F.toPrimitives t'.1.2.hashed → 1 ≤ X' (r, t')) :
    avg (fixed g (leftAt F Z C k x s)) X ≤ avg (fixed g (rightAt F Z C k x t)) X' := by
  obtain ⟨⟨w, side⟩, d, l'⟩ := t
  have rel := h.both.tied
  have id (i) (n : ¬ w.log.Corrupt i) : (w.state i : State E).secrets.id = i := by
    have hi : i ∉ C := fun m => n (rel.log ▸ (rel.logs.corrupt.1 i).2 m)
    rw [rel.copies i hi, rel.lowered i hi]; exact (rel.sound.secrets i hi).1
  have one : Leaves (fun y => y.2.1.1.log.events = added x y.1 ++ s.1.1.log.events ∧ (Once s.1.1.log → Once y.2.1.1.log))
    (leftAt F Z C k x s) := leaves_then (hosting_adds _ _ x s.1) fun _ => _root_.id
  have two : Leaves (fun y => traces y.2.2.1 = (added x y.1).filterMap (highTrace F Z) ++ traces d)
      (rightAt F Z C k x ((w, side), d, l')) :=
    (congrArg (Leaves _) (right_kept x w side d l' id)).mpr (leaves_then (right_traces x w side d id) fun _ => _root_.id)
  refine avg_within (mem_fixed one g) (mem_fixed two g) (sim_kept sim s _ _ _ h.both (fun r s' t' both => ?_) (fun y => ?_)
    fun r t' no => ?_)
  · split_ifs with a b
    exacts [le _ _ _ ⟨both, a.2 h.once, by rw [a.1, b, List.filterMap_append, h.same]⟩, le_top, zero_le, zero_le]
  · split_ifs; exacts [top _, zero_le]
  · split_ifs; exacts [broken _ _ no, le_top]
end Graupel.Turns.Keys.Strong.Zero.Wrap
