-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkEngineFlow`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyFlow
import MoulinMajority.Adaptive.Static.Proof.Packed.FlowSteps
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgSolveAll
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeCoins
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeProg
import MoulinMajority.Adaptive.Static.Proof.Packed.StopChainAll
open MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Engine
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinMajority.Adaptive.Code.Early MoulinMajority.Adaptive.Packed MoulinMajority.Adaptive.Packed.Frame
variable {G : Setup} {α γ : Type} (t : Task G) (i : Party G)

def trio (r r' r'' : Broadcast G) (n : ℕ) : Broadcast G := if n = 3 then r else if n = 7 then r' else r''
def Drawn (r : Broadcast G) : Prop := #r.audited = t.audits ∧ r.audited ⊆ range t.candidates
def Ended (y : ℕ → Broadcast G) : Prop := ∀ s < t.slots, (ends t y s).isSome
def middle (r : Broadcast G) (S : ℕ → Outgoing G (PartyState G)) (q : (ℕ → Broadcast G) → PreCommit G γ) : PreCommit G γ :=
  .send (S 4) fun _ _ => .send (S 5) fun _ _ => .send (S 6) fun _ _ => .send (S 7) fun r' _ => .send (S 8) fun _ _ =>
    .send (S 9) fun _ _ => .send (S 10) fun _ _ => .send (S 11) fun r'' _ =>
      (require (Ended t (trio r r' r''))).bind fun _ => q (trio r r' r'')
def steps (s s' : Outgoing G (PartyState G)) (S : Broadcast G → ℕ → Outgoing G (PartyState G)) (q : (ℕ → Broadcast G) → PreCommit G γ) : PreCommit G γ :=
  .send {} fun _ _ => .send s fun _ _ => .send s' fun r _ => (require (Drawn t r)).bind fun _ => middle t r (S r) q
def closed (y : ℕ → Broadcast G) : PreCommit G (PrepResult G) := from12 t i (locking t i (Packed.ended t y)) (course t y)
variable {t i}
theorem shows_step {r : Broadcast G} {m : ℕ} (F : Facts t) (h : m < 7) (seen : List SlotRelation) (u : Vals) :
    openings t i r (prog t m) (m + 4) seen u = .send (sentAt t (fun _ => r) i (m + 4)) fun r' _ =>
      openings t i r (prog t (m + 1)) (m + 1 + 4) (seen ++ checkedAt t (fun _ => r) (m + 4)) (if m + 4 = 7 then r'.sum else u) := by
  obtain ⟨k, hk, -⟩ := claims_prof F coins_prof (n := m + 4) (by simp; omega)
  rw [Nat.add_sub_cancel] at hk
  rw [prog_succ hk, hk, openings, if_pos (by omega), sentAt_show (by omega) (by omega), showsAt, if_neg (by omega), if_pos (by omega),
    checkedAt, if_neg (by omega), if_pos (by omega)]
  rfl
theorem shows_last {r r' : Broadcast G} (F : Facts t) (seen : List SlotRelation) (f : _ → PreCommit G γ) :
    (openings t i r (prog t 7) 11 seen r'.sum).bind f = .send (sentAt t (fun _ => r) i 11) fun r'' _ =>
      (require (Ended t (trio r r' r''))).bind fun _ => f (ends t (trio r r' r''), seen ++ checkedAt t (trio r r' r'') 11, r'.sum) := by
  obtain ⟨k, hk, -⟩ := claims_prof F coins_prof (n := 11) (by simp)
  change prog t 7 = _ at hk
  rw [hk, openings, if_neg (by omega), sentAt_eleven]
  refine congrArg (PartySteps.send _) (funext fun r'' => funext fun _ => ?_)
  have e (f : ℕ → Option Packed.Coins) (hf : ∀ s x, f s = some x ↔
      k ((List.range (claimsAt t 11).length).map (got t (trio r r' r'') s)) = .done x) : f = ends t (trio r r' r'') := by
    funext s
    refine Option.ext fun x => (hf s x).trans ?_
    rw [ends, hk]
    dsimp only
    cases k ((List.range (claimsAt t 11).length).map (got t (trio r r' r'') s)) <;> simp
  refine (ite_bind _ _ _).trans ?_
  generalize hf : (fun s : ℕ => (_ : Option Packed.Coins)) = g
  rw [e g fun s x => ?_]
  · exact Eq.symm (require_bind (p := Ended t (trio r r' r'')) (q := ∀ s < t.slots, (ends t (trio r r' r'') s).isSome) Iff.rfl
      fun _ => f (ends t (trio r r' r''), seen ++ checkedAt t (trio r r' r'') 11, r'.sum))
  subst hf
  dsimp only
  split
  · next y h => rw [show k ((List.range (claimsAt t 11).length).map (got t (trio r r' r'') s)) = .done y from h]; simp
  · next h => exact ⟨nofun, fun e => (h x e).elim⟩
theorem member_steps (F : Facts t) : t.plan.party t i =
    steps t (sentAt t (fun _ => {}) i 2) (sentAt t (fun _ => {}) i 3) (fun r => sentAt t (fun _ => r) i) (closed t i) := by
  rw [member_packed t i (by have := F.k2; omega), engine_eq]
  refine congrArg (PartySteps.send _) (funext fun _ => funext fun _ => congrArg (PartySteps.send _) (funext fun _ => funext fun _ =>
    congrArg (PartySteps.send _) (funext fun r => funext fun _ => congrArg (PartySteps.bind _) (funext fun _ => ?_))))
  have step {m seen u f S k} (h : m < 7) (e : S = sentAt t (fun _ => r) i (m + 4)) (H : ∀ r' l, (openings t i r (prog t (m + 1)) (m + 1 + 4)
      (seen ++ checkedAt t (fun _ => r) (m + 4)) (if m + 4 = 7 then r'.sum else u)).bind f = k r' l) :
      (openings t i r (prog t m) (m + 4) seen u).bind f = (.send S k : PreCommit G (PrepResult G)) := by
    rw [shows_step F h, e]; exact congrArg (PartySteps.send _) (funext fun r' => funext (H r'))
  refine step (m := 0) (by omega) rfl fun _ _ => step (m := 1) (by omega) rfl fun _ _ => step (m := 2) (by omega) rfl fun _ _ =>
    step (m := 3) (by omega) rfl fun r' _ => step (m := 4) (by omega) rfl fun _ _ => step (m := 5) (by omega) rfl fun _ _ =>
    step (m := 6) (by omega) rfl fun _ _ => ?_
  simp only [Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false]
  refine (shows_last F _ _).trans (congrArg (PartySteps.send _) (funext fun r'' => funext fun _ => congrArg (PartySteps.bind _) (funext fun _ => ?_)))
  have e (n) (h : n < 11) : checkedAt t (fun _ => r) n = checkedAt t (trio r r' r'') n := by
    simp only [checkedAt, if_pos h]; rfl
  rw [closed, ← check_eq, ← keptOf_eq, e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega), e 8 (by omega),
    e 9 (by omega), e 10 (by omega)]
  refine congrArg (fun l => closing t i r (ends t (trio r r' r''), l, r'.sum)) (?_ : _ = Packed.checked t (trio r r' r''))
  simp only [Packed.checked, List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
theorem fly_done {s s' : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G α} {k' : Broadcast G → (Party G → Vals) → PreCommit G α} {x}
    (H : ∀ r l h, (playE h (k r l)).1 = .done x → (playE h (k' r l)).1 = .done x) :
    ∀ h, (playE h (.send s k)).1 = .done x → (playE h (.send s' k')).1 = .done x
  | [], e => by cases e
  | .answer y :: _, _ => y.elim
  | .reply r l :: h, e => H r l h e
theorem bind_done {p : PreCommit G α} {f f' : α → PreCommit G γ} {x} (H : ∀ a h, (playE h (f a)).1 = .done x → (playE h (f' a)).1 = .done x)
    (h) (e : (playE h (p.bind f)).1 = .done x) : (playE h (p.bind f')).1 = .done x := by
  obtain ⟨a, h', e₁, e₂⟩ := done_of_bind e
  rw [playE, play_bind, show play _ h _ = _ from e₁]; exact H a h' e₂
def Gives (x : α) : PreCommit G α → Prop
  | .done y => y = x | .send _ k => ∀ r l, Gives x (k r l) | _ => True
theorem Gives.play {x y : α} : ∀ (h : List (Event G Empty)) {p : PreCommit G α}, Gives x p → (playE h p).1 = .done y → y = x
  | h, .done _, g, e => by rw [playE, play_done] at e; cases e; exact g
  | h, .fail, _, e => by rw [playE, play_fail] at e; cases e
  | _, .ask z _, _, _ => z.elim
  | [], .send .., _, e => by cases e
  | .answer z :: _, .send .., _, _ => z.elim
  | .reply r l :: h, .send _ k, g, e => Gives.play h (g r l) e
theorem Gives.guard {x : α} {P : Prop} {p : PreCommit G α} (h : Gives x p) : Gives x (require P >>= fun _ => p) := by
  unfold require; split_ifs; exacts [h, trivial]
theorem Gives.elim {x : α} {o : Option γ} {f : γ → PreCommit G α} (h : ∀ a, Gives x (f a)) : Gives x (o.elim .fail f) := by
  cases o; exacts [trivial, h _]
theorem closed_gives (y : ℕ → Broadcast G) : Gives (Packed.ended t y) (closed t i y) :=
  fun _ _ => .elim fun _ => .guard fun _ _ _ _ => .elim fun _ _ _ _ _ => .elim fun _ => .guard fun _ _ => .elim fun _ => .elim fun _ =>
    .guard fun _ _ => .guard rfl
theorem steps_done {κ s s' S} {h : List (Event G Empty)} (F : Facts t) (e : (playE h (t.plan.party t i)).1 = .done κ) :
    (playE h (steps t s s' S fun y => .done (Packed.ended t y))).1 = .done κ := by
  rw [member_steps F] at e
  refine fly_done (fun _ _ => fly_done fun _ _ => fly_done fun _ _ => bind_done fun _ => fly_done fun _ _ => fly_done fun _ _ =>
    fly_done fun _ _ => fly_done fun _ _ => fly_done fun _ _ => fly_done fun _ _ => fly_done fun _ _ => fly_done fun _ _ =>
    bind_done fun _ h g => ?_) h e
  rw [playE, play_done, (closed_gives _).play h g]

theorem within_shows {β : Type} (r : Broadcast G) : ∀ (p : Program Affine β) (n seen u), Within (openings t i r p n seen u) (11 - n + 1)
  | .done _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .step _ k, n, _, _ => by
    rw [openings]; split
    · exact ⟨by omega, fun _ _ => (within_shows r (k _) _ _ _).mono (by omega)⟩
    · exact ⟨by omega, fun _ _ => by dsimp only; split <;> trivial⟩
theorem within_guard {P : Prop} {p : PreCommit G α} {n} (h : Within p n) : Within (require P >>= fun _ => p) n := by
  unfold require; split_ifs; exacts [h, trivial]
theorem within_elim {o : Option γ} {f : γ → PreCommit G α} {n} (h : ∀ a, Within (f a) n) : Within (o.elim .fail f) n := by
  cases o; exacts [trivial, h _]
theorem within_closing (r x) : Within (closing t i r x) 7 := by
  rw [closing, check_eq t i _ ⟨_, _, 0, 0, 0, 0, 0, 0⟩]
  exact ⟨by omega, fun _ _ => within_elim fun _ => within_guard ⟨by omega, fun _ _ => ⟨by omega, fun _ _ => within_elim fun _ =>
    ⟨by omega, fun _ _ => ⟨by omega, fun _ _ => within_elim fun _ => within_guard ⟨by omega, fun _ _ => within_elim fun _ =>
    within_elim fun _ => within_guard ⟨by omega, fun _ _ => within_guard trivial⟩⟩⟩⟩⟩⟩⟩
theorem within (t : Task G) (i : Party G) : Within (t.plan.party t i) 23 := by
  by_cases hk : t.slots = 0
  · exact within_plain hk
  · rw [member_packed t i hk, engine_eq]
    exact ⟨by omega, fun _ _ => ⟨by omega, fun _ _ => ⟨by omega, fun r _ => within_guard
      (Within.then 8 (within_shows r _ _ _ _) fun x => (within_closing r x).mono (by omega))⟩⟩⟩
end MoulinMajority.Adaptive.Code.Engine
