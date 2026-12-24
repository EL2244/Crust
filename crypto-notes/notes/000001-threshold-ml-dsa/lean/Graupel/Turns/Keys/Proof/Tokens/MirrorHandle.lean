import Graupel.Proof.Tamper.Late
import Graupel.Turns.Whole.Proof.Pass.Mirror
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: a handle that the adversary picks

No step of a party hashes the group key. So the parties act in the same way under a hash that sends the group key to the
picked handle. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror.Picked
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Hops.Tool
open Graupel.Tamper (mm)
variable {E : Evaluator} {F : Primitives E} (F' : Primitives E) {Z : Sizes} {C : Finset Party} {h : Digest} {α : Type}

/-! ## The same moves and logs under other primitives -/
def move : Move (scheme F Z) → Move (scheme F' Z)
  | .oracle z => .oracle z | .step i r x => .step i r x | .corrupt i => .corrupt i | .ideal c x => .ideal c x
def reply : (x : Move (scheme F Z)) → x.Reply → (move F' x).Reply | .oracle _, r | .step .., r | .corrupt _, r | .ideal .., r => r
def back : (x : Move (scheme F Z)) → (move F' x).Reply → x.Reply | .oracle _, r | .step .., r | .corrupt _, r | .ideal .., r => r
def event : Event (scheme F Z) → Event (scheme F' Z) | .step i r x o n => .step i r x o n | .corrupt i => .corrupt i
def log (w : Log (scheme F Z)) : Log (scheme F' Z) := ⟨w.pub, w.events.map (event F')⟩
def conf (c : Config (scheme F Z)) : Config (scheme F' Z) := ⟨log F' c.log, c.state, ()⟩
def hold (H : Holding F Z) : Holding F' Z := ⟨log F' H.log, H.state, H.numbers⟩
variable {F'}
theorem back_reply (x : Move (scheme F Z)) (r) : back F' x (reply F' x r) = r := by cases x <;> rfl
theorem event_event (e : Event (scheme F Z)) : event F (event F' e) = e := by cases e <;> rfl
theorem log_log : ∀ w : Log (scheme F Z), log F (log F' w) = w
  | ⟨p, l⟩ => congrArg (Log.mk p) (List.map_map.trans (List.map_id'' (f := event F ∘ event F') event_event l))
theorem conf_conf : ∀ c : Config (scheme F Z), conf F (conf F' c) = c | ⟨w, s, _⟩ => congrArg (Config.mk · s ()) (log_log w)
theorem hold_hold : ∀ H : Holding F Z, hold F (hold F' H) = H | ⟨w, s, n⟩ => congrArg (Holding.mk · s n) (log_log w)
theorem mem_log {w : Log (scheme F Z)} (e) : event F' e ∈ (log F' w).events ↔ e ∈ w.events :=
  List.mem_map_of_injective (LeftInverse.injective (g := event F) event_event)
theorem allowed (w : Log (scheme F Z)) (i r x) : Allowed F' Z (log F' w) i r x ↔ Allowed F Z w i r x := by
  have started (w : Log (scheme F Z)) (i r t) : (log F' w).Started i r t ↔ w.Started i r t :=
    exists₂_congr fun o n => mem_log (F' := F') (w := w) (.step i r (.inl t) o n)
  have count (w : Log (scheme F Z)) : blocks F' Z (log F' w) = blocks F Z w :=
    congrArg List.sum (List.map_map.trans (List.map_congr_left fun e _ => by
      rcases e with ⟨_, _, (_ | _ | _ | _ | a) | _, _, _⟩ | _ <;> first | rfl | (cases a <;> rfl)))
  have tries (w : Log (scheme F Z)) : attempts F' Z (log F' w) = attempts F Z w := by simp only [attempts, started]
  let v := w.add (.step i r x Output.refused [])
  exact and_congr (not_congr (mem_log (w := w) (.corrupt i))) (and_congr (and_congr (iff_of_eq (congrArg (· ≤ 2 ^ 64) (count v)))
    (iff_of_eq (congrArg (Set.ncard · ≤ 2 ^ 60) (tries v)))) (by simp only [started]))
theorem hosting_move {Q σ : Type} {R : Q → Type} (ora act) (x : Move (scheme F Z)) (c) (u : σ) :
    hosting (R := R) F' Z ora act (move F' x) (conf F' c, u) =
      (fun r => (reply F' x r.1, conf F' r.2.1, r.2.2)) <$> hosting F Z ora act x (c, u) := by
  obtain ⟨w, s, _⟩ := c
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · refine Eq.symm ?_; exact mm _ _ (ora z s u)
  · refine (hosting_step F' Z ora act i r x ⟨log F' w, s, ()⟩ u).trans ?_
    rw [hosting_step]
    dsimp only
    by_cases a : Allowed F Z w i r x
    · rw [if_pos a]; refine (if_pos ((allowed w i r x).2 a)).trans (Eq.symm ?_); exact mm ..
    · rw [if_neg a]; exact if_neg (mt (allowed w i r x).1 a)
  · rfl
  · exact x.elim

/-! ## No step hashes the group key -/
def Keyless : Call E ⊕ Extra → Prop | .inr (.hash (.key ..)) => False | _ => True
theorem keyless_old (p : Graupel.Code E α) : Only Keyless (old p) := only_old ((only_true p).mono fun _ _ => trivial)
theorem keyless_masks (p x) : Only Keyless (maskKeys (E := E) p x) :=
  (only_among fun _ _ => only_call trivial).bind fun _ => (only_among fun _ _ => only_new trivial).map
theorem keyless_step (s : State E) (r x) : Only Keyless (step Z s r x) := by
  have pads (q D g x) : Only Keyless (padResponse (E := E) q D g x) := only_padResponse fun _ _ => trivial
  have lock (q D rid view a k) : Only Keyless (shareLock (E := E) q D rid view a k) := by
    unfold shareLock
    repeat first | exact trivial | refine Only.bind (by first | exact keyless_old _ | exact only_new trivial) fun _ => ?_
  have response (q D s1 view a k) : Only Keyless (shareResponse (E := E) Z q D s1 view a k) := by
    unfold shareResponse
    exact Only.ite ((only_new trivial).bind fun _ => (pads ..).map) ((keyless_old _).bind fun _ => (keyless_old _).bind fun _ => (pads ..).map)
  unfold step
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine Only.ite ?_ ?_
    | with_reducible exact keyless_old _
    | with_reducible exact keyless_masks ..
    | with_reducible exact lock ..
    | with_reducible exact response ..
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_elim fun _ => ?_
    | with_reducible refine only_among fun _ _ => ?_
    | exact Option.rec trivial (fun _ => Only.map (only_new trivial)) (ite ..)
    | split
    | exact trivial
    | exact only_call trivial
theorem keyless_thin (s : State E) (g r x) : Only (Sum.elim Keyless fun _ => True) (thin (Z := Z) (C := C) F s g r x) := by
  have mine {α : Type} {p : Code E α} (u : Only Keyless p) : Only (Sum.elim Keyless fun _ => True) (own (Z := Z) (C := C) p) :=
    u.via fun _ v => only_call v
  have each {β γ : Type} (L : ByAttempt β) {f : Attempt → β → Mixed (E := E) Z C (Option γ)}
      (u : ∀ a v, Only (Sum.elim Keyless fun _ => True) (f a v)) : Only (Sum.elim Keyless fun _ => True) (along L f) :=
    only_each fun a => by cases L a; exacts [trivial, u ..]
  have masks (o : Option Opener) (f : Opener → Opener → Option Opener) (q) :
      Only Keyless (o.elim (pure none) fun y => f y <$> new (E := E) (.mask q)) := by
    cases o; exacts [trivial, (only_new trivial).map]
  unfold thin
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine Only.ite ?_ ?_
    | with_reducible refine mine ?_
    | with_reducible exact keyless_old _
    | with_reducible exact keyless_masks ..
    | with_reducible refine Only.bind ?_ fun _ => ?_
    | with_reducible refine Only.map ?_
    | with_reducible refine each _ fun _ _ => ?_
    | with_reducible refine only_each fun _ => ?_
    | with_reducible refine only_among fun _ _ => ?_
    | exact masks ..
    | split
    | exact trivial
    | exact only_call trivial

/-! ## The hash that gives the picked handle -/
/-- The primitives F, with a hash that sends each group key to h. -/
def pick (F : Primitives E) (h : Digest) : Primitives E :=
  { F with hash := Sum.elim (fun x => F.hash (.inl x)) fun | .key .. => h | x => F.hash (.inr x) }
theorem links_pick : links (pick F h) Z C = links F Z C :=
  congrArg (Two.Whole.Wide.Tokens.Links.mk · coinPrefix fun _ => []) (funext fun x => by cases x <;> rfl)
theorem routed_pick {Q : Type} {R : Q → Type} (ora hidden p x) (u : Keyless x) :
    routed (R := R) (pick F h) C ora hidden (approving (pick F h) hidden) p x = routed F C ora hidden (approving F hidden) p x := by
  rcases x with (_ | _ | _) | (_ | x | _ | _)
  case inr.hash => cases x <;> first | rfl | exact u.elim
  all_goals rfl
theorem thinning_pick (x : Move (scheme F Z)) (H) : thinning (pick F h) Z C (move _ x) (hold _ H) =
    (fun r => (reply _ x r.1, hold _ r.2)) <$> thinning F Z C x H := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · refine Eq.symm ?_; exact mm _ _ (relay Z C z)
  · by_cases a : Allowed F Z H.log i r x
    swap; · refine (if_neg (mt (allowed H.log i r x).1 a)).trans (Eq.symm ?_); exact congrArg (_ <$> ·) (if_neg a)
    refine (if_pos ((allowed H.log i r x).2 a)).trans (Eq.symm ((congrArg (_ <$> ·) (if_pos a)).trans ((mm ..).trans (Eq.symm ?_))))
    refine congrArg (fun f => _ <$> Option.elim _ _ f) (funext fun y => (keyless_thin ..).via_eq ?_)
    rintro (z | z) u
    exacts [routed_pick _ _ _ _ u, rfl]
  · rfl
  · exact x.elim
variable (F h) in
/-- Both hashes agree on the listed inputs. -/
def Agrees (l : Seen E) : Prop := ∀ x ∈ l, (pick F h).hash x = F.hash x
theorem Agrees.apart {l} (a : Agrees F h l) : Apart (pick F h) l ↔ Apart F l :=
  forall₂_congr fun x u => forall₂_congr fun y v => by rw [a x u, a y v]
variable (g : (c : Cell) → c.Ans) (x : Move (scheme F Z)) (c : Config (scheme F Z)) (l : Seen E)
theorem ideal_pick : ((ideal (pick F h) Z C true).fix g).host (move _ x) (conf _ c, l) =
    (((ideal F Z C true).fix g).host x (c, l)).map fun r => (reply _ x r.1, conf _ r.2.1, r.2.2) := by
  refine (Up.host_on ..).trans (Eq.symm ((congrArg (PMF.map _) (Up.host_on ..)).trans ((fixed_map ..).symm.trans (congrArg (fixed g) (Eq.symm ?_)))))
  refine Eq.trans (congrArg (hosting (pick F h) Z _ · (move _ x) (conf _ c, l)) ?_) (hosting_move _ _ x c l)
  funext r y s _ u
  exact (keyless_step ..).serve_eq (fun z v k => congrArg _ (routed_pick _ _ _ z k)) u
theorem Agrees.move {l} (a : Agrees F h l) : ∀ r ∈ (((ideal F Z C true).fix g).host x (c, l)).support, Agrees F h r.2.2 := by
  have own {α : Type} {p : Code E α} (u : Only Keyless p) (q l) (a : Agrees F h l) : Leaves (Agrees F h ·.2)
      (p.serve (listing F C (fun z => call (Sum.inl z)) freshly q) l) := by
    induction p generalizing l with
    | ret _ => exact a
    | draw _ k ih => exact fun b => ih b (u b) l a
    | ask y k ih =>
      refine leaves_bind (P := (Agrees F h ·.2)) (leaves_map _ fun _ => ?_) fun r b => ih _ (u.2 _) _ b
      rcases y with (_ | _ | _) | (_ | y | _ | _) <;> first | exact a | refine List.forall_mem_cons.2 ⟨?_, a⟩
      · rfl
      · cases y <;> first | rfl | exact u.1.elim
  refine fun r m => mem_fixed (P := (Agrees F h ·.2.2)) ?_ g r ((congrArg (r ∈ PMF.support ·) (Up.host_on ..)).mp m)
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact fun _ => a
  · rw [hosting_step]
    split_ifs
    swap; · exact a
    refine Proof.Text.leaves_then (P := (Agrees F h ·.2)) ?_ fun _ b => b
    cases input Z (c.state i : State E).secrets x
    exacts [a, own (keyless_step ..) _ _ a]
  · exact a
  · exact x.elim
end Graupel.Turns.Whole.Mirror.Picked
