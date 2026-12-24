import Sylvanite.Proof.Math.Tokens.Once
/-! Every token that is made has its own random nonce. -/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W : Type} [DecidableEq N]
set_option linter.unusedSectionVars false

def World.drawn (w : World L N A W) : List N :=
  w.log.flatMap fun r => match r.2.1 with | .got (.nonces l) => l | _ => []

/-- The nonces of the session under way. -/
def At.spare : At L N A → List N
  | .blind _ _ ns _ | .post _ _ ns | .finalize _ _ ns .. => ns
  | _ => []

def Event.drawn : Event N A W → List N | .nonces l => l | _ => []

def Plain (x : Next L N A W) : Prop := x.2.1.spare = [] ∧ ∀ p g, x.2.1 ≠ .addRead p g

@[simp] theorem plain_mk {m} {a : At L N A} {b : Action N A W} :
    Plain (m, a, b) ↔ a.spare = [] ∧ ∀ p g, a ≠ .addRead p g := Iff.rfl
@[simp] theorem plain_stop (m e) : Plain (stop m e : Next L N A W) := by simp [stop, At.spare]
@[simp] theorem plain_finish (m e) : Plain (finish m e : Next L N A W) := by cases e <;> simp [finish, At.spare]
@[simp] theorem plain_refund (m t e) : Plain (refund m t e : Next L N A W) := by simp [refund, At.spare]
@[simp] theorem plain_ite (c : Prop) [Decidable c] (a b : Next L N A W) :
    Plain (if c then a else b) ↔ (c → Plain a) ∧ (¬ c → Plain b) := by split <;> simp [*]
@[simp] theorem plain_haveKey (m p e) : Plain (haveKey m p e : Next L N A W) := by simp [haveKey, At.spare]
@[simp] theorem plain_needKey (c : Config L) (m p) : Plain (needKey c m p : Next L N A W) := by
  unfold needKey; split <;> simp [At.spare]
@[simp] theorem plain_listed (c : Config L) (m q a b t) : Plain (listed c m q a b t : Next L N A W) := by
  unfold listed; (repeat' split) <;> simp [At.spare]
@[simp] theorem plain_keyGet (c : Config L) (m p e o) : Plain (keyGet c m p e o : Next L N A W) := by
  simp [keyGet, At.spare]
theorem plain_orStop {α} (m) (x : Except Err α) (k : α → Next L N A W) (h : ∀ a, Plain (k a)) : Plain (orStop m x k) := by
  cases x <;> simp [orStop, h]
theorem plain_start (c : Config L) (m op field origin now) : Plain (start c m op field origin now : Next L N A W) := by
  unfold start; (repeat' split) <;> simp [At.spare]

theorem signed_nonces (c : Config L) (p e) (ns : List N) (as : List A) :
    ((signed c p e ns as).map (·.inp.nonce)).Sublist ns := by
  induction ns generalizing as with
  | nil => simp [signed]
  | cons n ns ih => cases as with
    | nil => simp [signed]
    | cons a as => exact (ih as).cons_cons n

theorem step_spare (c : Config L) (m) (a : At L N A) (ev : Event N A W) (y : N) :
    ((madeBy ev (step c m a ev).2.1).map (·.inp.nonce)).count y + (step c m a ev).2.1.spare.count y ≤
      a.spare.count y + ev.drawn.count y := by
  have plain : Plain (step c m a ev) → ((madeBy ev (step c m a ev).2.1).map (·.inp.nonce)).count y +
      (step c m a ev).2.1.spare.count y ≤ a.spare.count y + ev.drawn.count y := by
    rintro ⟨h1, h2⟩
    have : madeBy ev (step c m a ev).2.1 = [] := by
      unfold madeBy; split
      · exact absurd ‹_› (h2 _ _)
      · rfl
    simp [h1, this]
  have quiet : (∀ l, ev ≠ .outputs l) → ∀ x : At L N A, madeBy ev x = [] := fun h x => by
    unfold madeBy; split
    · exact absurd rfl (h _)
    · rfl
  cases a
  case nonces => cases ev <;> simp only [step] <;> (try split) <;> simp [madeBy, refund, At.spare, Event.drawn]
  case blind =>
    cases ev <;> simp only [step, Event.toBytes, orStop, blinded] <;> (repeat' split) <;> simp_all [madeBy, stop, At.spare]
  case post =>
    cases ev <;> simp only [step, orRefund] <;> split <;> simp [madeBy, refund, At.spare]
  case finalize p e ns as parts i =>
    cases ev <;> simp only [step] <;> (repeat' split) <;> simp only [madeBy, stop, At.spare, Event.drawn] <;> try simp
    simpa using (signed_nonces ..).count_le y
  case takeRead p =>
    refine plain (plain_orStop _ _ _ fun ⟨_, w⟩ => ?_)
    dsimp only
    cases (pick c.kind.value p w.held).1 <;> simp [At.spare]
  case addRead => cases ev <;> simp only [step, orRefund] <;> (repeat' split) <;> simp [madeBy, refund, At.spare]
  case addSwap =>
    cases ev <;> simp only [step, orRefund, Event.toFlag, retry] <;> (repeat' split) <;> simp [madeBy, refund, At.spare]
  case idle => exact plain (plain_stop ..)
  case keyOld | refundRead | refundSwap | forgetRead =>
    refine plain ?_; simp only [step]; split <;> simp [retry, At.spare]
  all_goals exact plain (plain_orStop _ _ _ fun _ => by simp [retry, At.spare])

open Finset in
theorem made_drawn {dec : W → Option (Wallet N A)} {c : ℕ → Config L} {w : World L N A W} (h : w.Reach c dec) (y : N)
    (I : Finset ℕ) : (w.made.map (·.inp.nonce)).count y + ∑ i ∈ I, (w.obj i).pos.spare.count y ≤ w.drawn.count y := by
  have key : ∀ (w : World L N A W) i mv s (I : Finset ℕ), ∑ j ∈ I, ((w.play c i mv s).obj j).pos.spare.count y +
      (w.obj i).pos.spare.count y ≤ ((w.obj i).move (c i) mv).pos.spare.count y +
        ∑ j ∈ insert i I, (w.obj j).pos.spare.count y := by
    intro w i mv s I
    have : ∑ j ∈ I, ((w.play c i mv s).obj j).pos.spare.count y ≤
        ((w.obj i).move (c i) mv).pos.spare.count y + ∑ j ∈ I.erase i, (w.obj j).pos.spare.count y := by
      refine (sum_le_sum_of_subset (subset_insert i I)).trans (le_of_eq ?_)
      rw [← add_sum_erase _ _ (mem_insert_self i I), erase_insert_eq_erase]
      congr 1
      · simp [World.play]
      · exact sum_congr rfl fun j hj => by simp [World.play, ne_of_mem_erase hj]
    rw [← add_sum_erase _ _ (mem_insert_self i I), erase_insert_eq_erase]
    omega
  induction h generalizing I with
  | init s => simp [World.made, World.drawn, At.spare]
  | @begin w i op field origin now _ ih =>
    have a := key w i (.begin op field origin now) w.store I
    have b := ih (insert i I)
    have e : ((w.obj i).move (c i) (.begin op field origin now)).pos.spare = [] := (plain_start ..).1
    rw [e] at a
    change (w.made.map _).count y + _ ≤ w.drawn.count y
    simp only [List.count_nil] at a; omega
  | @got w _ i ev s _ _ ih =>
    have a := key w i (.got ev) s I
    have b := ih (insert i I)
    have d := step_spare (c i) (w.obj i).mem (w.obj i).pos ev y
    have e1 : (w.play c i (.got ev) s).made = madeBy ev (step (c i) (w.obj i).mem (w.obj i).pos ev).2.1 ++ w.made := by
      simp only [World.made, World.play, List.flatMap_cons, Obj.move]
      congr 1
      cases ev <;> try rfl
      cases (step (c i) (w.obj i).mem (w.obj i).pos (.outputs _)).2.1 <;> rfl
    have e2 : (w.play c i (.got ev) s).drawn = ev.drawn ++ w.drawn := by
      simp only [World.drawn, World.play, List.flatMap_cons]; cases ev <;> rfl
    rw [e1, e2, List.map_append, List.count_append, List.count_append]
    change _ ≤ (step ..).2.1.spare.count y + _ at a
    omega

end Sylvanite.Tok.Client
