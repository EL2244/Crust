import Graupel.Proof.Release.Outer
import Graupel.Turns.Crew.Proof.FollowJoin
import Graupel.Turns.Crew.Proof.FollowOthers
import Graupel.Turns.Crew.Proof.Pass.Base
/-! # Graupel by turns, the count at a pass: the wrapper over Graupel's game with its record -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Function Common Common.Threshold Common.Hop Follow
open Graupel.Proof.Text (serve_then map_twice map_then then_map leaves_then)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α β : Type}

abbrev Lower := Under F Z × Noted
/-- Graupel's game on random functions, with its record, answers the wrapper's moves. -/
def lowKept : (y : Move (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) ⊕ Private) → Lower F Z →
    Here (Two Move.Reply Private.Ans y × Lower F Z)
  | .inl m, s => Release.Up.keeping F.toPrimitives (Z.f + 1) Z.N oraCell (listing F.toPrimitives C oraCell prfCell) m s
  | .inr z, s => (·, s) <$> ownCell z
abbrev Farther := (Config (scheme F Z) × Side E) × Lower F Z
def rightKept (x : Move (scheme F Z)) (s : Farther F Z) : Here (x.Reply × Farther F Z) := (fun y => (y.1.1, y.1.2, y.2)) <$>
  (hosting F Z (Crew.answer C) (fun r x s _ => act C r x s) x s.1).serve (lowKept F Z C) s.2
variable {F Z C}
/-- A call that sends no message to a party. -/
def Mute : Move (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) ⊕ Private → Prop | .inl (.step _ _ (.inr _)) => False | _ => True
theorem mute_serve {p : Below F Z α} (h : Only Mute p) (t l) :
    p.serve (lowKept F Z C) (t, l) = (fun r => (r.1, r.2, l)) <$> p.serve (lowHost F Z C) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b) t)
  | ask x k ih =>
    have e : lowKept F Z C x (t, l) = (fun r => (r.1, r.2, l)) <$> lowHost F Z C x t := by
      rcases x with (_ | ⟨_, _, _ | _⟩ | _ | _) | _ <;> first | rfl | exact h.1.elim
    show lowKept F Z C x (t, l) >>= _ = _ <$> (lowHost F Z C x t >>= _)
    rw [e, map_then, then_map]
    exact congrArg _ (funext fun r => ih r.1 (h.2 _) r.2)
theorem calm_mute {p : Below F Z α} (h : Only Calm p) : Only Mute p := h.mono fun x u => by
  rcases x with (_ | _ | _ | _) | _ <;> trivial
theorem mute_ask (z) : Only Mute (ask (F := F) (Z := Z) z) := only_call trivial
theorem mute_read (z) : Only Mute (read (F := F) (Z := Z) z) := only_call trivial
theorem mute_valued (p) (c : Code E α) : Only Mute (valued (F := F) (Z := Z) C p c) := (only_true c).via fun x _ => by
  rcases x with (z | x | ⟨j, x⟩) | (q | ⟨j, x⟩)
  · exact mute_ask z
  · trivial
  · refine Only.ite trivial ?_
    cases x <;> first | exact mute_read _ | trivial
  · exact mute_read _
  · exact Only.ite trivial (mute_read _)
theorem mute_answer (z s u) : Only Mute (Crew.answer (F := F) (Z := Z) C z s u) := by
  rcases z with z | q
  · exact (mute_ask z).map
  refine Only.ite ((mute_valued ..).bind fun _ => Only.ite ((mute_read _).bind fun _ => ?_) (mute_read _).map) (mute_read _).map
  dsimp only
  split_ifs
  exacts [(mute_ask _).map.bind fun _ => trivial, trivial]
theorem mute_opening (r S rid I msg s u) : Only Mute (act (F := F) (Z := Z) C r (.opening S rid I msg) s u) := by
  rw [act]
  split
  swap; · trivial
  refine Only.ite ((only_digest (fun _ => mute_ask _) ..).bind fun _ => Only.bind (Only.map (only_call trivial)) fun _ =>
    (mute_valued ..).bind fun _ => Only.bind (only_each fun _ => Only.ite trivial ((mute_read _).bind fun _ => ?_)) fun _ => trivial) trivial
  exact Only.map (Only.ite (mute_ask _).map trivial)
theorem mute_approval (r S rid D msg s u) : Only Mute (act (F := F) (Z := Z) C r (.approval S rid D msg) s u) :=
  Only.ite ((only_digest (fun _ => mute_ask _) ..).bind fun _ => (mute_valued ..).bind fun _ => trivial) trivial
theorem mute_follow (r x s u y) : Only Mute (follow (F := F) (Z := Z) C r x s u y) := by
  cases y <;> first | trivial | exact (calm_mute (calm_copied ..)).bind fun _ => (calm_mute (calm_copied ..)).bind fun _ => trivial
def Closing : Graupel.Output → Prop | .responseShares _ => True | _ => False
theorem closing_follow (r x s u y) : Leaves (fun a => ∃ o, a.1.1 = .other o ∧ (Closing o ↔ Closing y))
    (follow (F := F) (Z := Z) C r x s u y) := by
  have mended (a b) : Closing (mend y a b) ↔ Closing y := by
    cases y <;> first | rfl | (cases a <;> cases b <;> rfl)
  cases y <;> first | exact ⟨_, rfl, .rfl⟩ | exact leaves_next _ fun _ => leaves_next _ fun _ => ⟨_, rfl, mended ..⟩
theorem entries_low (d : Low F Z) (i r) {y y' : Graupel.Input} (same : y' = y ∨ ∃ o o', y = .openers o ∧ y' = .openers o') {o}
    (a : Option (Graupel.Output × List (Note Graupel.types))) (h : Closing o ↔ Closing ((a.map (·.1)).getD .refused)) :
    Release.entries F.toPrimitives (Z.f + 1) Z.N d (.step i r (.inr y')) a =
      entries F Z d.state (.step i r (.inr y)) (some (.other o, [])) := by
  obtain rfl | ⟨_, _, rfl, rfl⟩ := same
  swap; · rfl
  cases y'
  case values v => rcases a with _ | ⟨a, n⟩ <;> (try cases a) <;> cases o <;>
    first | rfl | exact (h.1 trivial).elim | exact (h.2 trivial).elim
  all_goals rfl
theorem map_leaves {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) {f f' : α → β}
    (e : ∀ a, P a → f a = f' a) : f <$> p = f' <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret (e a h)
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg _ (funext fun b => ih b (h b))
theorem mute_start (r t) (s : State E) (u) : Only Mute (act (F := F) (Z := Z) C r (.other (.start t)) s u) := by
  have same : guardOf C s u r (.start t) = .start t := by unfold guardOf; dsimp only; split <;> simp_all
  rw [Follow.act_other]
  dsimp only
  rw [same]
  exact Only.bind (Only.map (only_call trivial)) fun _ => mute_follow ..
theorem act_kept (r) {x : Graupel.Input} (a : ∀ t, x ≠ .start t) (s : State E) (u t l) :
    (act C r (.other x) s u).serve (lowKept F Z C) (t, l) = (fun y => (y.1, y.2,
      entries F Z t.1.state (.step s.secrets.id r (.inr x)) (some (y.1.1.1, [])) ++ l)) <$> (act C r (.other x) s u).serve (lowHost F Z C) t := by
  have same : guardOf C s u r x = x ∨ ∃ o o', x = .openers o ∧ guardOf C s u r x = .openers o' := by
    unfold guardOf; dsimp only
    split
    · split_ifs; exacts [.inl rfl, .inr ⟨_, _, rfl, rfl⟩]
    · exact .inl rfl
  rw [Follow.act_other]
  dsimp only
  generalize guardOf C s u r x = x' at same
  have move : moveOf x' = .inr x' := by
    obtain rfl | ⟨_, _, -, rfl⟩ := same
    · cases x' <;> first | rfl | exact (a _ rfl).elim
    · rfl
  rw [move, pass, map_then, serve_then, serve_then, serve_call, serve_call, then_map]
  refine (map_then ..).trans (congrArg _ (funext fun b => ?_))
  dsimp only
  rw [mute_serve (mute_follow ..)]
  exact map_leaves (Proof.Text.leaves_serve (closing_follow ..) _ _) fun y ⟨o, v, k⟩ =>
    congrArg (fun n => (y.1, y.2, n ++ l)) (v ▸ entries_low t.1 _ r same b.1 k)
/-- Graupel's record grows by the entries that its states give for the move by turns. -/
theorem right_kept (x : Move (scheme F Z)) (w : Config (scheme F Z)) (u t l)
    (id : ∀ i, ¬ w.log.Corrupt i → (w.state i : State E).secrets.id = i) : rightKept F Z C x ((w, u), t, l) =
      (fun y => (y.1, y.2.1, y.2.2, entries F Z t.1.state x y.1 ++ l)) <$> rightHost F Z C x ((w, u), t) := by
  rw [rightKept, rightHost, map_twice]
  have quiet {p : Below F Z (x.Reply × Config (scheme F Z) × Side E)} (m : Only Mute p)
      (e : Leaves (fun y => entries F Z t.1.state x y.1 = []) p) :
      (fun y => (y.1.1, y.1.2, y.2)) <$> p.serve (lowKept F Z C) (t, l) =
        (fun y => (y.1.1, y.1.2, y.2, entries F Z t.1.state x y.1.1 ++ l)) <$> p.serve (lowHost F Z C) t := by
    rw [mute_serve m, map_twice]
    exact map_leaves (Proof.Text.leaves_serve e _ _) fun y v => by rw [v]; rfl
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact quiet (mute_answer ..).map (leaves_map _ fun _ => rfl)
  · have none : entries F Z t.1.state (.step i r x) none = [] := by
      rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
    have refused : entries F Z t.1.state (.step i r x) (some (.other .refused, [])) = [] := by
      rcases x with _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
    dsimp only
    rw [hosting_step]
    split_ifs with ok
    swap; · exact quiet trivial none
    rcases e : input Z (w.state i : State E).secrets x with _ | y
    · exact quiet trivial refused
    rcases x with c | x
    · refine quiet (Only.map ?_) (leaves_map _ fun _ => rfl)
      rcases y with _ | _ | y
      · exact mute_opening ..
      · exact mute_approval r ..
      obtain ⟨t', -, rfl⟩ | ⟨e', -⟩ := input_other e
      exacts [mute_start .., nomatch e']
    obtain rfl : y = .other x := by cases x <;> first | exact (Option.some.inj e).symm | cases e
    obtain ⟨_, e', -⟩ | ⟨-, a, -⟩ := input_other e
    · cases e'
    have k := act_kept (F := F) (Z := Z) (C := C) r a (w.state i) u t l
    rw [id i ok.1] at k
    refine (congrArg _ ((serve_map ..).trans (congrArg _ k))).trans ((map_twice ..).trans ((map_twice ..).trans (Eq.symm ?_)))
    exact (congrArg _ (serve_map ..)).trans (map_twice ..)
  · rfl
  · exact x.elim
end Graupel.Turns.Crew.Pass
