import GyreHelped.Engine.Proof.Carry.Plan
import GyreHelped.Engine.Proof.Basic
/-! # Facts for the take of a label

Three facts that the step of a take reads: a signer has a reply of round 2 only after its round 1 (`e2_msg1`); two tables that
agree on a run give a holder a key of that run alike (`holderKey_isSome_agree`); and the game's answer to a take is a value of the
state and of whether the holder has a key, with no call and no draw (`accept_pure`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

variable {p : Setup} {L : Layer.LockField}

section Facts
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)

/-- A move of a process keeps the records of the rounds. -/
theorem procStep_rounds {Q : Type} {R : Q → Type} (plant : Plant p L) (ω : Table p L) (mv : Move p L) (n : PId)
    (s : State p L) :
    Leaves (fun y => y.2.msg1 = s.msg1 ∧ y.2.e2 = s.e2) (procStep (Q := Q) (R := R) expandA sl plant ω mv n s) := by
  unfold procStep
  split
  · split
    · split
      · exact leaves_map' fun _ => ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · split
    · split
      · refine leaves_map' fun _ => ?_
        dsimp only
        split
        · split <;> exact ⟨rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      · split
        · refine leaves_pure' ?_
          split <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- One move keeps the rule that a reply of round 2 follows a round 1. -/
theorem answer_e2 (ω : Table p L) (mv : Move p L) (s : State p L) (hs : ∀ a j, (s.e2 a j).isSome → (s.msg1 a j).isSome) :
    Leaves (fun y => ∀ a j, (y.2.e2 a j).isSome → (y.2.msg1 a j).isSome)
      (answer (Q := Empty) (R := fun _ => Unit) H expandA sl ω mv s) := by
  have keep : ∀ {α : Type} {c : Act p L Empty (fun _ => Unit) (α × State p L)},
      Leaves (fun y => y.2.msg1 = s.msg1 ∧ y.2.e2 = s.e2) c →
      Leaves (fun y => ∀ a j, (y.2.e2 a j).isSome → (y.2.msg1 a j).isSome) c := fun h =>
    leaves_mono h fun y hy a j h => by rw [hy.1]; rw [hy.2] at h; exact hs a j h
  cases mv with
  | round1 a j msg =>
    simp only [answer, answerWith]
    split
    · split
      · refine leaves_bind' _ fun _ => leaves_bind' _ fun _ => leaves_pure' fun a' j' h => ?_
        have := hs a' j' h
        dsimp only
        by_cases ha : a' = a
        · subst ha
          by_cases hj : j' = j
          · subst hj; simp
          · simpa [update_of_ne hj] using this
        · simpa [update_of_ne ha] using this
      · exact hs
    · exact hs
  | round2 a j e =>
    simp only [answer, answerWith]
    split
    · rename_i hm _
      split
      · refine leaves_bind' _ fun _ => leaves_bind' _ fun _ => leaves_bind' _ fun _ => leaves_pure' fun a' j' h => ?_
        dsimp only at h ⊢
        by_cases ha : a' = a
        · subst ha
          by_cases hj : j' = j
          · subst hj; simp [hm]
          · exact hs _ _ (by simpa [update_of_ne hj] using h)
        · exact hs _ _ (by simpa [update_of_ne ha] using h)
      · exact hs
    · exact hs
  | deal n nm => refine keep ?_; simp only [answer, answerWith]; exact procStep_rounds expandA sl _ ω _ n s
  | take n nm got => refine keep ?_; simp only [answer, answerWith]; exact procStep_rounds expandA sl _ ω _ n s
  | send n => refine keep ?_; simp only [answer, answerWith]; exact procStep_rounds expandA sl _ ω _ n s
  | shown n o => refine keep ?_; simp only [answer, answerWith]; exact procStep_rounds expandA sl _ ω _ n s
  | echo n => refine keep ?_; simp only [answer, answerWith]; exact procStep_rounds expandA sl _ ω _ n s
  | pass n => refine keep ?_; simp only [answer, answerWith]; exact procStep_rounds expandA sl _ ω _ n s
  | lists n Ls => refine keep ?_; simp only [answer, answerWith]; exact procStep_rounds expandA sl _ ω _ n s
  | sealed n Ls => refine keep ?_; simp only [answer, answerWith]; exact procStep_rounds expandA sl _ ω _ n s
  | toss n => refine keep ?_; simp only [answer, answerWith]; exact procStep_rounds expandA sl _ ω _ n s
  | _ =>
    refine keep ?_
    simp only [answer, answerWith]
    repeat' (first
      | exact leaves_pure' ⟨rfl, rfl⟩
      | exact ⟨rfl, rfl⟩
      | refine leaves_map' fun _ => ?_
      | refine leaves_bind' _ fun _ => ?_
      | split
      | refine leaves_pure' ?_)

/-- **A reply of round 2 follows a round 1**, in every state that the game reaches. -/
theorem e2_msg1 (ω : Table p L) (s : State p L) (hs : Reached H expandA sl ω s) :
    ∀ a j, (s.e2 a j).isSome → (s.msg1 a j).isSome := by
  induction hs with
  | refl => intro a j h; simp [State.empty] at h
  | tail _ hn ih =>
    obtain ⟨mv, r, hr⟩ := hn
    exact Leaves.of_possible (answer_e2 H expandA sl ω mv _ ih) hr

theorem isSome_bind_map_congr {α β γ : Type} (o : Option α) {f f' : α → Option β} (g g' : α → β → γ) (h : ∀ a, f a = f' a) :
    (o.bind fun a => (f a).map (g a)).isSome = (o.bind fun a => (f' a).map (g' a)).isSome := by
  cases o <;> simp [h]

/-- Two tables that agree on a run give a holder a key of that run alike. -/
theorem holderKey_isSome_agree {r : Run p} {ω ω' : Table p L} (h : Table.Agree r ω ω') (s : State p L) (i : Fin p.N) :
    (holderKey expandA sl ω s i r).isSome = (holderKey expandA sl ω' s i r).isSome := by
  unfold holderKey
  split
  · split
    · rw [h.helperKey_eq expandA sl s]
    · rfl
  · dsimp only
    refine isSome_bind_map_congr _ _ _ fun y => Option.bind_congr fun a _ => Option.bind_congr fun x hx => ?_
    rw [h.keyAt_eq expandA sl x (keyProc_run hx)]

/-- A holder's key reads the state's processes of key generation and stored keys alone. -/
theorem holderKey_congr (ω : Table p L) {s s' : State p L} (hk : s'.keys = s.keys) (ha : s'.accepted = s.accepted)
    (i : Fin p.N) (r : Run p) : holderKey expandA sl ω s' i r = holderKey expandA sl ω s i r := by
  unfold holderKey helperKey State.keyProc
  rw [hk, ha]

/-- What the helpers hold of a holder's key reads the state's processes of key generation alone. -/
theorem heldKey_congr (ω : Table p L) {s s' : State p L} (hk : s'.keys = s.keys) (r : Run p) :
    heldKey expandA sl ω s' r = heldKey expandA sl ω s r := by
  funext l i x
  unfold heldKey helperHeld State.keyProc
  rw [hk]

/-- The game's answer to a take, and its next state, when `key` says whether the holder has a key of the label's run. -/
def acceptOut (key : Bool) (s : State p L) (i : Fin p.N) (lab : Label p) (named : ℕ → Fin p.M → Layer.Share L p.N) :
    Bool × State p L :=
  match s.nonces[(lab.req.nonces i).val]? with
  | some (i', true) => if i ∉ p.Cs ∧ i' = i ∧ lab.req.Rules ∧ i ∈ lab.req.signers then
      if (∀ a ∈ lab.req.senders, a ∉ p.Ch → (a, .label lab) ∈ s.said) ∧ lab.rid.run ∈ s.born ∧ key then
        (true, { s with nonces := s.nonces.set (lab.req.nonces i).val (i, false), takes := s.takes ++ [(i, lab, named)] })
      else (false, { s with nonces := s.nonces.set (lab.req.nonces i).val (i, false) })
    else (false, s)
  | _ => (false, s)

/-- The game's answer to a take makes no call and no draw. -/
theorem accept_pure {Q : Type} {R : Q → Type} (plant : Plant p L) (ω : Table p L) (s : State p L) (i : Fin p.N)
    (lab : Label p) (named : ℕ → Fin p.M → Layer.Share L p.N) :
    answerWith (Q := Q) (R := R) H expandA sl plant ω (.accept i lab named) s =
      pure (acceptOut (holderKey expandA sl ω s i lab.rid.run).isSome s i lab named) := by
  have hk := holderKey_congr expandA sl ω (s := s)
    (s' := { s with nonces := s.nonces.set (lab.req.nonces i).val (i, false) }) rfl rfl i lab.rid.run
  rcases h : s.nonces[(lab.req.nonces i).val]? with _ | ⟨i', _ | _⟩ <;> simp only [answerWith, acceptOut, h, hk]

/-- What a take does to the state: either it is refused and the takes stay, or it is taken under the request's rules and the take
is added at the end; in both cases only the nonces change besides. -/
theorem acceptOut_cases (key : Bool) (s : State p L) (i : Fin p.N) (lab : Label p)
    (named : ℕ → Fin p.M → Layer.Share L p.N) :
    (∃ ns, acceptOut key s i lab named = (false, { s with nonces := ns })) ∨
      lab.req.Rules ∧ ∃ ns, acceptOut key s i lab named = (true, { s with nonces := ns, takes := s.takes ++ [(i, lab, named)] }) := by
  unfold acceptOut
  split
  · split
    · rename_i h
      split
      · exact .inr ⟨h.2.2.1, _, rfl⟩
      · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨s.nonces, rfl⟩
  · exact .inl ⟨s.nonces, rfl⟩
end Facts
end GyreHelped.Engine
