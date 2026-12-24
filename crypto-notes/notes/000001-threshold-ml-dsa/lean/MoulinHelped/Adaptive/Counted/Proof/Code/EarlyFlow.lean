-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.EarlyFlow`.
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyParts
import MoulinHelped.Adaptive.Counted.Proof.Code.Play
import MoulinHelped.Adaptive.Counted.Proof.Code.ProgDeep
import MoulinHelped.Adaptive.Static.Proof.Soundness.SameBase
open MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {α γ : Type} {c c' c'' d g : _root_.Cost.Code} {a b j k m m' m'' n s N : ℕ}
variable (t : Task G) (i : Party G)

abbrev playE (h : List (Event G Empty)) (p : PreCommit G γ) := play (fun x _ => x.elim) h p
def ended (r : Broadcast G) (out : Outputs Affine) : PrepResult G := ⟨out.revealed, fun i o x k => (t.plan.eval t i o (out.shared x k), match x with
  | .tieMask => if t.attempts = 0 ∧ k < 1301 then (t.plan.points t i o true k).2 else 0
  | .macKeys => let n := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
    if k < n.2 then (t.plan.points t i o true (n.1 + k)).2 else 0
  | .tagTest => if t.attempts = 0 ∧ k < 112 then (t.plan.points t i o true (2629 + k)).2 else 0
  | .nonce τ => if (out.revealed τ).isSome ∧ k < 2816 then (t.plan.points t i o true (2816 * candidateOf t r τ + k)).2 else 0
  | _ => 0)⟩
def handed : PrepResult G := ⟨fun _ => none, fun i o => fun
  | .keyMask => t.plan.points t i o true
  | .part => if i ∈ t.parties then t.plan.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩
def squaring : Outgoing G (PartyState G) := { echo := t.parties, body := fun o =>
  { sum := o.padded t i 3 t.plan.signs fun n => t.plan.eval t i o (cell false n) ^ 2, toCoordinator := t.plan.roundingMessage t i o } }
def audits (r : Broadcast G) (o : PartyState G) : Message G := if t.attempts = 0 then {} else t.plan.audit t i o r
def dealing : Outgoing G (PartyState G) := { body := fun o => { deal := fun b => t.plan.entry t i o b } }
def steps (s s' : Outgoing G (PartyState G)) (b : Broadcast G → PartyState G → Message G) (q : PrepResult G → List OpenedRelation → ℕ → PreCommit G (PrepResult G)) : PreCommit G (PrepResult G) :=
  .send {} fun _ _ => .send s fun _ _ =>
    if t.receivers = ∅ then .send s' fun r _ => (require (Squared t r)).bind fun _ =>
      (showing t i r (b r)).bind fun y => q (ended t r y.1) y.2.1 y.2.2
    else .send { echo := t.parties ∪ t.receivers, step := .commit } fun _ _ => .done (handed t)
def checked (κ : PrepResult G) (l : List OpenedRelation) (n : ℕ) : PreCommit G (PrepResult G) :=
  (t.plan.check t i l n).bind fun _ => .send { echo := t.parties, step := .commit } fun _ _ => .done κ
theorem member_eq (h : t.slots = 0) : t.plan.party t i = steps t i (dealing t i) (squaring t i) (audits t i) (checked t i) := by
  unfold Plan.party steps; simp only [if_neg (not_not.2 h)]; rfl
theorem member_packed (h : t.slots ≠ 0) : t.plan.party t i = .send {} fun _ _ => Packed.engine t i := by
  unfold Plan.party; simp only [if_pos h]; rfl

variable {t i}
theorem done_of_bind {p : PreCommit G α} {f : α → PreCommit G γ} {h : List (Event G Empty)} {y : γ} (e : (playE h (p.bind f)).1 = .done y) :
    ∃ x h', playE h p = (.done x, h') ∧ (playE h' (f x)).1 = .done y := by
  unfold playE at e ⊢; rw [play_bind] at e
  generalize play (fun x _ => x.elim) h p = z at e ⊢
  obtain ⟨_ | _ | _ | _, h'⟩ := z
  · exact ⟨_, _, rfl, e⟩
  all_goals cases e
theorem checked_done {κ κ' l n} {h : List (Event G Empty)} (e : (playE h (checked t i κ l n)).1 = .done κ') : κ = κ' := by
  obtain ⟨_, h', -, e⟩ := done_of_bind e
  rcases h' with _ | ⟨_ | x, h'⟩
  · cases e
  · simp only [playE, play, play_done] at e; cases e; rfl
  · exact x.elim
theorem shows_mute {j : Party G} {b b'} (P : Plan) : ∀ (p : Program Affine γ) {n seen a} {h : List (Event G Empty)} {y h'},
    playE h (P.openings t i p n seen a b) = (.done y, h') → playE h (P.openings t j p n seen a b') = (.done y, h')
  | .done _, _, _, _, _, _, _, e => by simpa only [Plan.openings] using e
  | .fail, _, _, _, _, _, _, e => by simpa only [Plan.openings] using e
  | .step .., _, _, _, [], _, _, e => by cases e
  | .step .., _, _, _, .answer x :: _, _, _, _ => x.elim
  | .step _ k, _, _, _, .reply .. :: _, _, _, e => shows_mute P (k _) e
theorem steps_done {j : Party G} {κ s s' b} {h : List (Event G Empty)} (hk : t.slots = 0) (e : (playE h (t.plan.party t i)).1 = .done κ) :
    (playE h (steps t j s s' b fun κ _ _ => .done κ)).1 = .done κ := by
  rw [member_eq t i hk] at e
  rcases h with _ | ⟨_ | x, _ | ⟨_ | y, h⟩⟩ <;> first | cases e | exact x.elim | exact y.elim | skip
  simp only [playE, steps, play] at e ⊢
  split_ifs at e ⊢
  · rcases h with _ | ⟨⟨r, _⟩ | x, h⟩ <;> first | cases e | exact x.elim | skip
    simp only [play] at e ⊢
    obtain ⟨_, h₁, e₁, e⟩ := done_of_bind e
    obtain ⟨y, h₂, e₂, e⟩ := done_of_bind e
    rw [play_bind, show play _ h _ = _ from e₁]; simp only
    rw [play_bind, show play _ h₁ (showing t j r (b r)) = _ from shows_mute _ _ e₂]; simp only
    rw [play_done, checked_done e]
  · exact e

theorem Within.then {p : PreCommit G α} {f : α → PreCommit G γ} (m : ℕ) (h : Within p m) (h' : ∀ x, Within (f x) (n - m)) (e : m ≤ n := by omega) :
    Within (p >>= f) n := (Within.bind h' h).mono (by omega)
theorem within_require (p : Prop) : Within (require p : PreCommit G Unit) 0 := by unfold require; split <;> trivial
theorem within_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : Within (fitted s f l : PreCommit G _) 0 := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem within_listing (s e : Finset (Party G)) (x : PartyState G → Vals) (st : Step) : Within (listing i s e x st : PreCommit G _) 1 :=
  ⟨Nat.one_pos, fun _ _ => trivial⟩
theorem within_coin (x : PartyState G → Vals) : Within (openCoin t i x) 1 :=
  Within.then 1 (within_listing ..) fun _ => Within.then 0 (within_fitted ..) fun _ => trivial
theorem within_check (P : Plan) (l : List OpenedRelation) (n : ℕ) : Within (P.check t i l n) 6 :=
  Within.then 1 (within_coin _) fun _ => Within.then (p := foldRound ..) 1 ⟨Nat.one_pos, fun _ _ => trivial⟩ fun _ =>
    Within.then 1 (within_coin _) fun _ => Within.then (p := foldRound ..) 1 ⟨Nat.one_pos, fun _ _ => trivial⟩ fun _ =>
    Within.then 1 (within_coin _) fun _ => Within.then 0 (within_require _) fun _ => Within.then 1 (within_listing ..) fun _ =>
    Within.then 0 (within_fitted ..) fun _ => Within.then 0 (within_require _) fun _ => Within.then 0 (within_fitted ..) fun _ => trivial
theorem within_shows (P : Plan) : ∀ (p : Program Affine γ) {d n seen a b}, Deep d p → Within (P.openings t i p n seen a b) d
  | .done _, _, _, _, _, _, _ => by simp only [Plan.openings]; trivial
  | .fail, _, _, _, _, _, _ => by simp only [Plan.openings]; trivial
  | .step .., 0, _, _, _, _, h => h.elim
  | .step _ k, _ + 1, _, _, _, _, h => by simp only [Plan.openings]; exact ⟨Nat.succ_pos _, fun _ _ => within_shows P (k _) (h _)⟩
attribute [local irreducible] Deep in
theorem deep_run (e l) : Deep 13 (t.plan.program e l) := by
  have h := deep_making t.row (cell true) e
  have h' := (deep_batching t.row (cell true) e t.attempts l).mono (by omega : 7 ≤ 13)
  rcases t with _ | ⟨_, _, _, _, _, _⟩ | _ <;> simp only [Task.plan, Task.attempts] at h' ⊢
  exacts [h, h', h]
theorem within_plain (hk : t.slots = 0) : Within (t.plan.party t i) 23 := by
  rw [member_eq t i hk]
  refine ⟨by omega, fun _ _ => ⟨by omega, fun _ _ => ?_⟩⟩
  split_ifs
  · exact ⟨by omega, fun r _ => Within.then 0 (within_require _) fun _ => Within.then 13 (within_shows _ _ (deep_run _ _)) fun y =>
      Within.then 6 (within_check ..) fun _ => ⟨by omega, fun _ _ => trivial⟩⟩
  · exact ⟨by omega, fun _ _ => trivial⟩
end MoulinHelped.Adaptive.Code.Early
