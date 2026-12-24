import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreBase
/-! # The books read their log of hashes for identifiers and nonces alone

Before the key of a message is out, the shadow of a process may read a private part otherwise than the process does. Both drop the reply, but they log other entries. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {W : Gear G}
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The two logs hold the same identifiers and nonces. -/
def Akin (l l' : Seen G) : Prop := (∀ t n v, (.inl (.rid t n), v) ∈ l ↔ (.inl (.rid t n), v) ∈ l') ∧ ∀ y v, (.inr (.inl y), v) ∈ l ↔ (.inr (.inl y), v) ∈ l'
theorem Akin.refl (l : Seen G) : Akin l l := ⟨fun _ _ _ => .rfl, fun _ _ => .rfl⟩
theorem Akin.trans {l l' l'' : Seen G} (h : Akin l l') (h' : Akin l' l'') : Akin l l'' := ⟨fun _ _ _ => (h.1 ..).trans (h'.1 ..), fun _ _ => (h.2 ..).trans (h'.2 ..)⟩
theorem Akin.symm {l l' : Seen G} (h : Akin l l') : Akin l' l := ⟨fun _ _ _ => (h.1 ..).symm, fun _ _ => (h.2 ..).symm⟩
/-- The log s with l in place of its old part l₀. -/
def shift' (l₀ l s : Seen G) : Seen G := if l₀ <:+ s then s.take (s.length - l₀.length) ++ l else s
theorem shift_append (l₀ l n : Seen G) : shift' l₀ l (n ++ l₀) = n ++ l := by simp [shift']
theorem shift_akin {l₀ l : Seen G} (h : Akin l l₀) (s) : Akin (shift' l₀ l s) s := by
  by_cases c : l₀ <:+ s
  · obtain ⟨n, rfl⟩ := c
    rw [shift_append]; exact ⟨fun _ _ _ => by simp only [List.mem_append, h.1], fun _ _ => by simp only [List.mem_append, h.2]⟩
  · rw [shift', if_neg c]; exact .refl _
variable {φ : Seen G → Seen G}
/-- The chest and the books with another log. -/
def rewrite (φ : Seen G → Seen G) (c : Chest G) : Chest G := { c with seen := φ c.seen }
def relog (φ : Seen G → Seen G) (b : Books W) : Books W := { b with chest := rewrite φ b.chest }
section
variable {c : Chest G} {b : Books W}
theorem re_enter (i j o) : (rewrite φ c).enter W i j o = rewrite φ (c.enter W i j o) := by
  cases o
  · rfl
  · rw [Chest.enter, Chest.enter, apply_ite (rewrite φ)]; rfl
theorem re_found (i j o) : (rewrite φ c).found W i j o = c.found W i j o := by rw [Chest.found, re_enter]; rfl
theorem re_under (i j o R u) : (relog φ b).under i j o R u = b.under i j o R u := by
  rw [Books.under, Books.under, Chest.under_eq, Chest.under_eq, show (relog φ b).chest = rewrite φ b.chest from rfl, re_found]; rfl
theorem re_padded (i j o R rid x) : (rewrite φ c).padded W extra i j o R rid x = c.padded W extra i j o R rid x := by
  rw [Chest.padded_eq, Chest.padded_eq, re_found]; rfl
theorem re_ask : (relog φ b).ask = b.ask := rfl
theorem re_mark : (relog φ b).mark = b.mark := by funext; exact re_under ..
theorem re_echo : (relog φ b).echo = b.echo := by funext; exact re_under ..
theorem re_flow : (relog φ b).flow = b.flow := by
  funext; rw [Books.flow, Books.flow, re_under, show (relog φ b).chest = rewrite φ b.chest from rfl, re_padded]; rfl
theorem re_sum : (relog φ b).sum = b.sum := by funext; rw [Books.sum, re_mark]; rfl
theorem re_runKey [Bad] : (relog φ b).runKey = b.runKey := by funext; rw [Books.runKey, re_under]; rfl
theorem re_pad [Bad] : (relog φ b).pad = b.pad := by funext; rw [Books.pad, re_sum]; rfl
theorem re_early [Bad] : (relog φ b).early = b.early := rfl
theorem re_truth : truth (relog φ b) = truth b := by
  funext; unfold truth; simp only [re_under, re_ask, re_flow, re_echo]; rfl
theorem re_judge (A : Akin (φ c.seen) c.seen) (i j h rid) : (rewrite φ c).judge i j h rid = ((c.judge i j h rid).1, rewrite φ (c.judge i j h rid).2) := by
  have : (rewrite φ c).Hint i j h rid ↔ c.Hint i j h rid := by
    simp only [Chest.Hint, show (rewrite φ c).seen = φ c.seen from rfl, A.1, A.2]; rfl
  unfold Chest.judge; simp only [this]
  by_cases k : c.truth.lookup (rid, pairOf i j) = some h ∨ c.truth.lookup (rid, pairOf i j) = none ∧ (rid, pairOf i j, h) ∉ c.offs ∧ c.Hint i j h rid
  exacts [by rw [if_pos k, if_pos (by exact k)]; rfl, by rw [if_neg k, if_neg (by exact k)]; rfl]
theorem re_fell (j ref wide) : (rewrite φ c).fell shelved extra true j ref wide = rewrite φ <$> c.fell shelved extra true j ref wide := by
  simp only [Chest.fell, if_true, _root_.map_bind, map_pure]; rfl
end

/-! ## Code that leaves the log alone -/
/-- The code q on the books with another log does what p does. -/
def Par (φ : Seen G → Seen G) (p q : Work W α) : Prop := ∀ b, q.run (relog φ b) = (fun r => (r.1, relog φ r.2)) <$> p.run b
theorem Par.ret (a : α) : Par (W := W) φ (pure a) (pure a) := fun _ => rfl
theorem Par.bind {p q : Work W α} {f f' : α → Work W β} (h : Par φ p q) (h' : ∀ a, Par φ (f a) (f' a)) : Par φ (p >>= f) (q >>= f') := fun b => by
  rw [StateT.run_bind, StateT.run_bind, h b, bind_map_left, _root_.map_bind]
  exact congrArg _ (funext fun r => h' r.1 r.2)
theorem Par.map {p q : Work W α} (f : α → β) (h : Par φ p q) : Par φ (f <$> p) (f <$> q) := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ => .ret _
theorem Par.got {f f' : Books W → Work W β} (h : ∀ b, Par φ (f b) (f' (relog φ b))) : Par φ (get >>= f) (get >>= f') := fun b => h b b
theorem Par.lift (p : Deeds G α) : Par (W := W) φ (liftM p) (liftM p) := fun b => by
  show p >>= _ = _ <$> (p >>= _)
  rw [_root_.map_bind]; rfl
theorem Par.lift' {p q : Deeds G α} (h : q = p) : Par (W := W) φ (liftM p) (liftM q) := by subst h; exact .lift _
theorem Par.set {b b' : Books W} (h : b' = relog φ b) : Par φ (set b : Work W _) (set b') := fun _ => h ▸ rfl
theorem Par.modify {f f' : Books W → Books W} (h : ∀ b, f' (relog φ b) = relog φ (f b)) : Par φ (modify f : Work W _) (modify f') := fun b =>
  congrArg (fun x => Prog.ret (PUnit.unit, x)) (h b)
theorem Par.forIn {A : Type} {f f' : A → PUnit → Work W (ForInStep PUnit)} (h : ∀ a u, Par φ (f a u) (f' a u)) (l : List A) (u) : Par φ (forIn l u f) (forIn l u f') := by
  induction l generalizing u with
  | nil => exact .ret _
  | cons a l ih => rw [List.forIn_cons, List.forIn_cons]; exact (h a u).bind fun | .done _ => .ret _ | .yield _ => ih _
theorem Par.mapM {A : Type} {f f' : A → Work W α} (h : ∀ a, Par φ (f a) (f' a)) (l : List A) : Par φ (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .ret _
theorem Par.ite {c c' : Prop} {d : Decidable c} {d' : Decidable c'} {p q p' q' : Work W α} (e : c = c') (h : Par φ p q) (h' : Par φ p' q') :
    Par φ (@_root_.ite _ c d p p') (@_root_.ite _ c' d' q q') := by
  subst e; by_cases u : c
  exacts [by rwa [if_pos u, if_pos u], by rwa [if_neg u, if_neg u]]
theorem Par.elim {o : Option β} {p q : Work W α} {f f' : β → Work W α} (h : Par φ p q) (h' : ∀ a, Par φ (f a) (f' a)) : Par φ (o.elim p f) (o.elim q f') := by
  cases o; exacts [h, h' _]
theorem par_setBase (rid j p) : Par φ (setBase (W := W) rid j p) (setBase rid j p) := .modify fun _ => rfl
theorem par_tagged (i κ v f y) : Par φ (tagged (W := W) i κ v f y) (tagged i κ v f y) := .got fun b => by
  simp only [re_echo]
  exact .ite rfl ((Par.lift _).bind fun _ => (Par.set rfl).bind fun _ => .ret _) ((Par.ret _).bind fun _ => (Par.set rfl).bind fun _ => .ret _)
theorem par_opening (l v S j κ m) : Par φ (opening (W := W) l v S j κ m) (opening l v S j κ m) := .got fun b => by
  simp only [re_sum]
  exact (Par.lift _).bind fun _ => (Par.lift _).bind fun _ => .set rfl
variable [Bad]
theorem par_starting (a) : Par φ (starting (W := W) a) (starting a) := .got fun _ =>
  .ite rfl ((Par.lift _).bind fun _ => (Par.mapM (fun _ => .lift _) _).bind fun _ => .set rfl) (.ret _)
theorem par_first (i a named) : Par φ (firstReply (W := W) i a named) (firstReply i a named) := by
  unfold firstReply; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_dealing (i a) : Par φ (dealing (W := W) i a) (dealing i a) := by
  unfold dealing; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _ | exact par_starting .. | exact par_first ..
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_greeting (i p d) : Par φ (greeting (W := W) i p d) (greeting i p d) := by
  unfold greeting; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _ | exact par_starting .. | exact par_first ..
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_marking (i l v s last x) : Par φ (marking (W := W) i l v s last x) (marking i l v s last x) := by
  unfold marking; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_keyMessage (j x) : Par φ (keyMessage (W := W) j x) (keyMessage j x) := by
  unfold keyMessage; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _ | exact par_first .. | exact par_setBase ..
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_message (j x) : Par φ (message (W := W) j x) (message j x) := by
  unfold message; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _ | exact par_keyMessage .. | exact par_setBase ..
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_plain (j x) : Par φ (plain (W := W) j x) (plain j x) := by
  unfold plain; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _ | exact par_message .. | exact par_tagged ..
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_storing (a key) : Par φ (storing (W := W) a key) (storing a key) := by
  unfold storing; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_sealing (i x) : Par φ (sealing (W := W) i x) (sealing i x) := by
  unfold sealing; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _ | exact par_marking .. | exact par_plain .. | exact par_opening ..
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_shownBy (j x) : Par φ (shownBy (W := W) j x) (shownBy j x) := by
  unfold shownBy; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_ending (rid j) : Par φ (ending (W := W) rid j) (ending rid j) := by
  unfold ending; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_stopping (i x) : Par φ (stopping (W := W) i x) (stopping i x) := by
  unfold stopping; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _ | exact par_marking .. | exact par_ending .. | exact par_opening .. | exact par_shownBy ..
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_beginning (a v request) : Par φ (beginning (W := W) a v request) (beginning a v request) := by
  unfold beginning; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _ | exact par_setBase ..
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_speaking (i x k y) : Par φ (speaking (W := W) i x k y) (speaking i x k y) := by
  unfold speaking; try dsimp only
  repeat' first
    | with_reducible first | exact .ret _ | exact par_beginning .. | exact par_tagged ..
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split
theorem par_truly (i a a' key x w) : Par φ (truly (W := W) i a a' key x w) (truly i a a' key x w) := by
  unfold truly
  repeat' first
    | with_reducible first | exact .ret _ | exact par_greeting .. | exact par_dealing .. | exact par_storing .. | exact par_sealing .. | exact par_stopping .. | exact par_tagged .. | exact par_speaking ..
    | (with_reducible refine .got fun _ => ?_); (try simp only [re_mark, re_runKey, re_ask, re_pad, re_early]); try dsimp only [relog]
    | with_reducible first | refine .bind ?_ fun _ => ?_ | refine .map _ ?_ | refine .forIn (fun _ _ => ?_) _ _ | refine .mapM (fun _ => ?_) _ | refine .elim ?_ fun _ => ?_
    | exact .lift _ | exact .set rfl | exact .modify fun _ => rfl | refine .ite rfl ?_ ?_ | split

/-! ## The shadows, and whole moves -/
omit [Bad] in
theorem bind_leaves {P : α → Prop} {p : Deeds G α} {f f' : α → Deeds G β} (l : Leaves P p) (h : ∀ a, P a → f a = f' a) : p >>= f = p >>= f' := by
  induction p with
  | ret a => exact h a l
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (l b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (l b))
omit [Bad] in
theorem run_lift (p : Deeds G α) (f : α → Work W β) (c : Books W) : ((liftM p : Work W α) >>= f).run c = p >>= fun a => (f a).run c :=
  (StateT.run_bind ..).trans (LawfulMonad.bind_assoc p (fun a => pure (a, c)) _)
omit [Bad] in
theorem run_got (f : Books W → Work W β) (c : Books W) : (get >>= f).run c = (f c).run c := rfl
variable {l₀ l : Seen G} {b : Books W} {c : Chest G}
/-- The shadow q on another log does what p does, and the log only grows. -/
def Paired' (l₀ l : Seen G) (p q : Deeds G (α × Chest G)) : Prop := q = (fun r => (r.1, rewrite (shift' l₀ l) r.2)) <$> p ∧ Leaves (l₀ <:+ ·.2.seen) p
omit [Bad] in
theorem Paired'.of {p : Deeds G β} {f f' : β → α × Chest G} (h : ∀ y, f' y = ((f y).1, rewrite (shift' l₀ l) (f y).2) ∧ l₀ <:+ (f y).2.seen) : Paired' l₀ l (f <$> p) (f' <$> p) :=
  ⟨by rw [Functor.map_map]; exact congrArg (· <$> p) (funext fun y => (h y).1), Rule.leaves_bind (Rule.leaves_true p) fun y _ => (h y).2⟩
theorem paired_mock (A : Akin l l₀) (u : l₀ <:+ c.seen) (i x) : Paired' l₀ l (b.mock i x c) ((relog φ b).mock i x (rewrite (shift' l₀ l) c)) := by
  have cons (y) : shift' l₀ l (y :: c.seen) = y :: shift' l₀ l c.seen := by
    obtain ⟨n, e⟩ := u; rw [← e, shift_append, ← List.cons_append, shift_append]; rfl
  have more (y) : l₀ <:+ y :: c.seen := u.trans (List.suffix_cons ..)
  cases x with
  | old κ x =>
    cases x with
    | hash | nonce => exact .of fun y => ⟨by simp only [rewrite, cons], more _⟩
    | check | due | expects => simp only [Books.mock, re_echo, re_sum, re_mark]; exact .of fun y => ⟨rfl, u⟩
    | runKey => rw [Books.mock, Books.mock]; split <;> exact ⟨rfl, u⟩
    | pub x => cases x <;> first | exact ⟨rfl, u⟩ | exact .of fun y => ⟨rfl, u⟩
    | ora => exact .of fun y => ⟨rfl, u⟩
    | _ => exact ⟨rfl, u⟩
  | cts => exact .of fun y => ⟨by simp only [rewrite, cons], more _⟩
  | wide => exact ⟨rfl, u⟩
  | context => exact .of fun y => ⟨rfl, u⟩
  | send s t j =>
    rw [Books.mock, Books.mock, Chest.send, Chest.send, show (rewrite (shift' l₀ l) c).sends = c.sends from rfl]
    cases c.sends.lookup _
    · refine .of fun y => ?_
      by_cases k : j ∈ c.vault.fallen <;> simp only [rewrite, k, ite_true, ite_false, true_and] <;> exact u
    · exact ⟨rfl, u⟩
  | flow j h rid out R =>
    rw [Books.mock, Books.mock, re_enter, re_flow, show (rewrite (shift' l₀ l) (c.enter W i j h)).cast rid R = rewrite (shift' l₀ l) ((c.enter W i j h).cast rid R) from rfl]
    have u' : l₀ <:+ ((c.enter W i j h).cast rid R).seen := by obtain ⟨_, _, e⟩ := c.enter_eq W i j h; rw [e]; exact u
    generalize (c.enter W i j h).cast rid R = c' at u' ⊢
    dsimp only; rw [re_judge (shift_akin A _)]
    by_cases k : j ∈ G.corrupt ∧ ¬ c'.Noted i j h rid
    · rw [if_pos k, if_pos (show j ∈ G.corrupt ∧ ¬ (rewrite (shift' l₀ l) c').Noted i j h rid from k)]; exact .of fun y => ⟨rfl, u'⟩
    · rw [if_neg k, if_neg (show ¬ (j ∈ G.corrupt ∧ ¬ (rewrite (shift' l₀ l) c').Noted i j h rid) from k)]
      obtain ⟨_, _, e⟩ := c'.judge_eq i j h rid
      have v : l₀ <:+ (c'.judge i j h rid).2.seen := by rw [e]; exact u'
      exact .of fun y => ⟨rfl, v⟩
theorem paired_serve (A : Akin l l₀) (i) (p : Acts G α) : ∀ c : Chest G, l₀ <:+ c.seen → Paired' l₀ l (p.serve (b.mock i) c) (p.serve ((relog φ b).mock i) (rewrite (shift' l₀ l) c)) := by
  induction p with
  | ret a => exact fun c u => ⟨rfl, u⟩
  | draw q k ih => exact fun c u => ⟨congrArg (Prog.draw q) (funext fun y => (ih y c u).1), fun y => (ih y c u).2⟩
  | ask x k ih =>
    intro c u
    obtain ⟨e, v⟩ := paired_mock (φ := φ) (b := b) A u i x
    refine ⟨?_, Rule.leaves_bind v fun r u => (ih r.1 r.2 u).2⟩
    show (relog φ b).mock i x _ >>= _ = _ <$> (b.mock i x c >>= _)
    rw [e, bind_map_left, _root_.map_bind]
    exact bind_leaves v fun r u => (ih r.1 r.2 u).1
theorem re_giving (A : Akin l b.chest.seen) (i x) : let φ := shift' b.chest.seen l
    (giving i x).run (relog φ b) = (fun r => (r.1, relog φ r.2)) <$> (giving i x).run b := by
  intro φ
  unfold giving; rw [run_got, run_got]; dsimp only
  rw [run_lift, run_lift, show (relog φ b).chest = rewrite φ b.chest from rfl, (paired_serve A i _ _ List.suffix_rfl).1, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun ⟨⟨y, d⟩, s⟩ => ?_)
  refine (?_ : Par φ _ _) b
  refine (Par.set rfl).bind fun _ => ?_
  rw [show (relog φ b).mended = b.mended from rfl]; dsimp only [relog]
  split
  · split
    exacts [.map _ (par_truly _ _ _ _ _ _), .ret _]
  · exact .ret _
theorem re_stepping (A : Akin l b.chest.seen) (i x) : let φ := shift' b.chest.seen l
    (stepping i x).run (relog φ b) = (fun r => (r.1, relog φ r.2)) <$> (stepping i x).run b := by
  intro φ
  unfold stepping; split
  swap; · exact re_giving A ..
  rw [run_got, run_got]
  rw [run_lift, run_lift, show (relog φ b).chest = rewrite φ b.chest from rfl, (paired_serve A i _ _ List.suffix_rfl).1, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun ⟨x, _⟩ => ?_)
  dsimp only
  rw [StateT.run_bind, StateT.run_bind, re_giving A, bind_map_left, _root_.map_bind]; rfl
omit [Bad] in
theorem par_falling (j) : Par φ (falling (W := W) j) (falling j) := by
  refine .got fun b => (Par.lift _).bind fun y => ?_
  split
  swap; · exact .ret _
  refine (Par.lift _).bind fun _ => (Par.lift _).bind fun _ => (Par.lift _).bind fun refs c => ?_
  rw [run_lift, run_lift, show (relog φ b).chest = rewrite φ b.chest from rfl, re_fell, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun s => (?_ : Par φ _ _) c)
  dsimp only
  refine (Par.lift' ?_).bind fun _ => (Par.set rfl).bind fun _ => (Par.forIn (fun z _ => (Par.lift' ?_).bind fun _ => (par_opening _ _ _ _ _ _).bind fun _ => .ret _) _ _).bind fun _ =>
    (Par.forIn (fun _ _ => (@par_ending G W φ (Bad.of _) _ _).bind fun _ => .ret _) _ _).bind fun _ => (Par.forIn (fun z _ => ?_) _ _).bind fun _ => .ret _
  · conv_rhs => rw [← re_mark (φ := φ)]
    rfl
  · conv_rhs => rw [← re_truth (φ := φ)]
    rfl
  · split
    exacts [(@par_plain G W φ (Bad.of _) _ _).bind fun _ => (par_opening _ _ _ _ _ _).bind fun _ => .ret _, (@par_shownBy G W φ (Bad.of _) _ _).bind fun _ => (par_opening _ _ _ _ _ _).bind fun _ => .ret _]
omit [Bad] in
/-- The books read their log of hashes for identifiers and nonces alone. -/
theorem re_front (A : Akin l b.chest.seen) (x) : let φ := shift' b.chest.seen l
    inFront x (relog φ b) = (fun r => (r.1, relog φ r.2)) <$> inFront x b := by
  intro φ
  rcases x with ((z | z) | z) | ⟨i, run, x⟩ | j | ⟨c, j⟩
  · rw [inFront, inFront, Functor.map_map]
  · rw [inFront, inFront, Functor.map_map]; rfl
  · rw [inFront, inFront, Functor.map_map]; rfl
  · rw [inFront, inFront, show (relog φ b).log = b.log from rfl]; split
    · rw [show (relog φ b).chest.vault = b.chest.vault from rfl, @re_stepping G W (Bad.of _) l b A, Functor.map_map, Functor.map_map]; rfl
    · rfl
  · rw [inFront, inFront, show (relog φ b).log = b.log from rfl]; split
    · rfl
    · rw [par_falling j b, Functor.map_map, Functor.map_map]; rfl
  · rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
