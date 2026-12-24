import MoulinMajority.Sealed.Adaptive.Moves.Proof.Eval
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Nodes
import Common.Hops.Proof.Logged
import Common.Hops.Proof.ToolsHold
/-! # Calls that keep the log of the service -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
namespace Log

abbrev Spot (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
def watched : Spot G → Bool
  | .inl (.inl (.base (.hash _))) | .inl (.inl (.nonce ..)) => true | _ => false
/-- Code that keeps the log, and makes at most n watched calls. -/
structure Keeps (s : Mid G) (p : Low G (α × Mid G)) (n : ℕ) : Prop where
  (seen : Leaves (fun r => r.2.seen = s.seen) p) (few : Law.Calls watched p n)
structure Dark (p : Low G α) : Prop where out : Law.Calls watched p 0
theorem Dark.ret (a : α) : Dark (pure a : Low G α) := ⟨trivial⟩
theorem Dark.bind {p : Low G α} {f : α → Low G β} (h : Dark p) (h' : ∀ a, Dark (f a)) : Dark (p >>= f) := ⟨calls_add (m := 0) h.1 fun a => (h' a).1⟩
theorem Dark.map {p : Low G α} (f : α → β) (h : Dark p) : Dark (f <$> p) := h.bind fun _ => .ret _
theorem Dark.ite {c : Prop} {_ : Decidable c} {p q : Low G α} (h : Dark p) (h' : Dark q) : Dark (if c then p else q) := by split <;> assumption
theorem dark_look {c : Cell G} (h : watched (.inl (.inl c)) = false) : Dark (look c) := ⟨by simp [h], fun _ => trivial⟩
theorem dark_peek {c : Extra G} (h : watched (.inl (.inr c)) = false) : Dark (peek c) := ⟨by simp [h], fun _ => trivial⟩
theorem Dark.mapM {f : α → Low G β} (h : ∀ a, Dark (f a)) (l : List α) : Dark (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .ret _
theorem dark_value (z : Named G) : Dark (Chest.value peek z) := by
  have : ∀ x, Dark (Chest.read (G := G) peek x) := fun x => by obtain ⟨k | n, y⟩ := x <;> exact dark_peek rfl
  exact (this _).bind fun _ => (this _).bind fun _ => .ret _
variable (W : Gear G) (s : Mid G) (k : Chest G) (hid : Bool)
theorem dark_own (o R u) : Dark (k.own look peek hid o R u) := by
  cases u
  exacts [.ite (dark_look rfl) (dark_peek rfl), dark_peek rfl, dark_peek rfl]
theorem dark_ownAt (o p u) : Dark (k.ownAt look peek hid o p u) := by
  cases u
  exacts [.ite (dark_look rfl) (dark_peek rfl), dark_peek (c := .echo ..) rfl, dark_peek (c := .mark ..) rfl]
theorem dark_using (i j o R u) : Dark (s.using W hid i j o R u) := by
  rw [Mid.using, Chest.under_eq]; cases s.toChest.found W i j o
  · exact dark_own ..
  refine .ite (dark_own ..) ((dark_value _).bind fun y => locked_ind (m := Low G) (fun _ p => Dark p) (fun v => ?_) ..)
  show Dark ((s.toChest.route y).elim _ _)
  cases s.toChest.route y
  exacts [dark_look (c := .base (.keyed ..)) rfl, dark_ownAt ..]
theorem dark_more (x) : Dark (k.more peek x) := k.more_ind (m := Low G) (fun _ p => Dark p) (fun _ => dark_peek rfl) (fun _ _ => .ret _) x
theorem dark_padded (i j o R rid x) : Dark (k.padded W peek i j o R rid x) := by
  have late := k.late_ind (m := Low G) (fun _ p => Dark p) (fun _ => dark_peek rfl) (fun _ _ => .ret _)
  rw [Chest.padded_eq]; cases k.found W i j o
  exacts [late .., .ite (late ..) ((dark_value _).bind fun _ => dark_more _ (.pad ..))]
theorem dark_mark (i κ l j out v) : Dark (s.mark W i κ l j out v) := dark_using W s true i j _ _ (.mark ..)
theorem dark_echo (i κ j out v e) : Dark (s.echo W i κ j out v e) := dark_using W s true i j _ _ (.echo ..)
theorem dark_send (i u t j) : Dark (k.send W peek i u t j) := by
  unfold Chest.send; cases k.sends.lookup _
  exacts [(dark_peek rfl).map _, .ret _]
theorem dark_fell (j) {ref : Dig → Party G → Low G _} {wide : Source → Dig → Low G _} (h : ∀ rid a, Dark (ref rid a)) (h' : ∀ u th, Dark (wide u th)) :
    Dark (k.fell look peek hid j ref wide) := by
  have v : Dark (k.vault.fell look j) := Dark.bind (.mapM (fun _ => (dark_look rfl).bind fun _ => (dark_look rfl).bind fun _ => .ret _) _) fun _ => .ret _
  refine (Dark.mapM (fun _ => (dark_value _).map _) _).bind fun _ => Dark.bind (.mapM (fun ⟨_, _, _, b⟩ =>
    (dark_peek rfl).bind fun _ => (h ..).bind fun _ => by
      cases b
      · exact (dark_peek rfl).bind fun _ => (dark_peek rfl).bind fun _ => Dark.bind (.ret _) fun _ => .mapM (fun _ => (dark_peek rfl).map _) _
      · exact Dark.bind (.ret _) fun _ => .mapM (fun _ => (dark_peek rfl).map _) _) _) fun _ => ?_
  cases hid
  · exact (Dark.ret []).bind fun _ => v.bind fun _ => .ret _
  · exact Dark.bind (.mapM (fun _ => (dark_look rfl).bind fun _ => (dark_peek rfl).bind fun _ => (h' ..).bind fun _ => by exact .ret _) _) fun _ => v.bind fun _ => .ret _
/-- At most one read of a private oracle. -/
def Once (γ : Type) (p : Low G γ) : Prop := (∃ a, p = pure a) ∨ ∃ (c : Cell G ⊕ Extra G) (f : Below G (.inl c) → γ), p = .ask (.inl c) fun y => .ret (f y)
theorem Once.calls {p : Low G α} (h : Once α p) : Law.Calls watched p 1 := by
  obtain ⟨a, rfl⟩ | ⟨c, f, rfl⟩ := h
  exacts [trivial, ⟨Bool.toNat_le _, fun _ => trivial⟩]
theorem more_once (x) : Once _ (k.more peek x) := k.more_ind (m := Low G) Once (fun c => .inr ⟨.inr c, id, rfl⟩) (fun _ a => .inl ⟨a, rfl⟩) x
theorem Keeps.map {p : Low G α} {n} (h : Law.Calls watched p n) {f : α → β × Mid G} (e : ∀ a, (f a).2.seen = s.seen) : Keeps s (f <$> p) n :=
  ⟨Rule.leaves_bind (Rule.leaves_true p) fun a _ => e a, Law.calls_map.2 h⟩
theorem Dark.one {p : Low G α} (h : Dark p) : Law.Calls watched p 1 := Law.calls_mono h.1 zero_le_one
def costly : Svc G → Bool | .wish _ (.old _ (.ora _)) => false | .wish .. => true | _ => false
theorem one_look (c : Cell G) : Law.Calls watched (look c) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem one_peek (c : Extra G) : Law.Calls watched (peek c) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
section
variable [Bad]
theorem ask_once (x : Moves.Spot G) : Once _ (s.answer W hid false x) := by
  refine s.toChest.ask_ind (m := Low G) Once (fun c => .inr ⟨.inl c, id, rfl⟩) (fun c => .inr ⟨.inr c, id, rfl⟩) (fun _ a => .inl ⟨a, rfl⟩) hid x
    (.inr ⟨.inl (.base x), id, ?_⟩)
  split
  · split
    exacts [if_neg (by simp), rfl]
  · split
    exacts [if_neg (by simp), rfl]
  · rfl
theorem keeps_close (ideal i κ l v S last m) : Keeps s (s.close W ideal i κ l v S last m) 0 := by
  constructor
  · unfold Mid.close
    refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
    dsimp only
    split_ifs
    all_goals simp only [pure_bind]
    all_goals repeat' first | exact rfl | refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
  · refine Dark.out ?_
    unfold Mid.close
    refine (Dark.mapM (fun _ => dark_mark _ _ _ _ _ _ _ _) _).bind fun _ => (Dark.mapM (fun _ => dark_mark _ _ _ _ _ _ _ _) _).bind fun due => ?_
    have pd (s : Mid G) : Dark ((s.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l (total due) v (number κ.new i)))) (pure ·.2)) := by
      cases s.held.lookup (l, v, i); exacts [dark_look rfl, .ret _]
    dsimp only
    split_ifs
    all_goals repeat' first
      | exact .ret _ | exact .mapM (fun y => by split <;> exact dark_look rfl) _ | exact pd _ | exact (dark_look rfl).map _ | refine Dark.bind ?_ fun _ => ?_
/-- Each call but those of hashes and nonces keeps the log. -/
theorem wish_keeps (i) (x : Wish G) : (∃ κ y, x = .old κ (.hash y)) ∨ (∃ κ u, x = .old κ (.nonce u)) ∨ (∃ c, x = .cts c) ∨
    Keeps s (s.wish W false false false i x) (costly (.wish i x)).toNat := by
  cases x with
  | cts c => exact .inr (.inr (.inl ⟨_, rfl⟩))
  | send u t j =>
    refine .inr (.inr (.inr ⟨Rule.leaves_bind (P := fun r : Ct × Chest G => r.2.seen = s.seen) ?_ fun _ e => e, Law.calls_map.2 (dark_send ..).one⟩))
    unfold Chest.send; cases s.sends.lookup _
    exacts [fun _ => by dsimp only [Leaves]; split <;> rfl, rfl]
  | context => exact .inr (.inr (.inr (Keeps.map s (one_peek _) fun _ => rfl)))
  | flow j h rid out R =>
    refine .inr (.inr (.inr ?_))
    simp only [Mid.wish, Bool.false_eq_true, false_and, if_false]
    obtain ⟨a, b, e⟩ := s.toChest.enter_eq W i j h
    exact ⟨Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => (congrArg Chest.seen e :),
      calls_add (n := 0) (m := 1) (dark_using ..).1 fun _ => calls_add (n := 1) (m := 0) (ask_once ..).calls fun _ => calls_add (n := 0) (m := 0) (dark_padded ..).1 fun _ => trivial⟩
  | wide =>
    refine .inr (.inr (.inr ?_))
    simp only [Mid.wish, Bool.false_eq_true, false_and, if_false]
    refine Keeps.map s (Dark.one ?_) fun _ => ?_
    exacts [(dark_look (c := .seeds ..) rfl).bind fun _ => (dark_peek (c := .base (.source _)) rfl).bind fun _ => dark_peek (c := .base (.wide _)) rfl, rfl]
  | old κ x =>
    cases x with
    | hash y => exact .inl ⟨_, _, rfl⟩
    | nonce u => exact .inr (.inl ⟨_, _, rfl⟩)
    | ora z => exact .inr (.inr (.inr ⟨fun _ => rfl, le_rfl, fun _ => trivial⟩))
    | pub x => exact .inr (.inr (.inr (Keeps.map s (ask_once ..).calls fun _ => rfl)))
    | tag => exact .inr (.inr (.inr (Keeps.map s (dark_echo ..).one fun _ => rfl)))
    | seeds =>
      refine .inr (.inr (.inr ?_)); simp only [Mid.wish, Mid.want, Bool.false_eq_true, false_and, if_false]
      exact Keeps.map s (one_look _) fun _ => rfl
    | runKey =>
      refine .inr (.inr (.inr ?_)); simp only [Mid.wish, Mid.want, Bool.false_eq_true, false_and, if_false]
      exact Keeps.map s (dark_using ..).one fun _ => by split <;> rfl
    | check =>
      refine .inr (.inr (.inr ?_)); simp only [Mid.wish, Mid.want]; split
      exacts [Keeps.map s (dark_echo ..).one fun _ => rfl, ⟨rfl, trivial⟩]
    | close =>
      refine .inr (.inr (.inr ?_)); simp only [Mid.wish, Mid.want]; split
      exacts [⟨rfl, trivial⟩, ⟨(keeps_close ..).1, Law.calls_mono (keeps_close ..).2 zero_le_one⟩]
    | due =>
      refine .inr (.inr (.inr ?_)); simp only [Mid.wish, Mid.want]; split
      exacts [⟨rfl, trivial⟩, Keeps.map s (Dark.mapM (fun _ => dark_mark _ _ _ _ _ _ _ _) _).one fun _ => rfl]
    | expects =>
      refine .inr (.inr (.inr ?_)); simp only [Mid.wish, Mid.want]; split
      exacts [⟨rfl, trivial⟩, Keeps.map s (dark_mark ..).one fun _ => rfl]
end
theorem keeps_fall (guard ideal j) : Keeps s (mid W guard hid ideal (.fall j) s) 0 := by
  rw [mid]; split
  · exact ⟨rfl, trivial⟩
  refine ⟨Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (P := fun k : Chest G => k.seen = s.seen) ?_ fun _ e => e,
    (Dark.bind (.mapM dark_value _) fun _ => Dark.bind (.mapM (fun _ => (dark_peek rfl).map _) _) fun _ => Dark.map _ (dark_fell _ _ _ (fun _ _ => ?_) fun _ _ => dark_peek rfl)).1⟩
  · refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
    cases hid <;> exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => rfl
  · exact (dark_peek rfl).bind fun _ => (dark_peek rfl).bind fun _ => .ret _
end Log
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
