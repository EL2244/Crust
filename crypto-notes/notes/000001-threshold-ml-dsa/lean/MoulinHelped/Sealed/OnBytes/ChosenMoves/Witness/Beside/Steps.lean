import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.WalkAll
/-! # The move beside a corrupt member: Steps -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (servedLog logged logged_runs)
open MoulinHelped.Linking (passAt)
open MoulinHelped.ByteMove.Hand.OnBytes
structure Sc where
  (g : Oracles) (t : Task Tri) (T : Table Tri) (B : ℕ → Sit → Message Tri) (wd : Sit → Vals) (key : KeyInfo) (κ : Sit → PrepResult Tri)
  (own : Sit → OutputShares) (N : Sit → ℕ) (A : ℕ → Sit → List Ask) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) (p : ℕ → Sit → PreCommit Tri (PrepResult Tri))
  (r : ℕ → Broadcast Tri) (before : List (SessionId Tri × (Sit → OutputShares))) (len sto : ℕ) (Recs : List (Sit × KeyInfo × Vals) → Prop) (v : Sit → Vals)
variable (S : Sc)
def Sc.past : ℕ → List (Broadcast Tri) | 0 => [] | n + 1 => S.r n :: past n
def Sc.mine (n : ℕ) (j : Sit) : Private Tri := ⟨fun _ => none, handOf S.t (at' S.t n) (S.B n) j, ∅⟩
def Sc.I : SessionId Tri := (S.t, fun j => if j ∈ S.t.parties ∪ S.t.receivers then some ((S.r 0).nonces j) else none, (S.r 0).sid)
def Sc.start (j : Sit) : OnlineRun Tri := ⟨j, ⟨S.t, S.past (passAt S.t)⟩, (S.before.length, S.own j), [], none, none⟩
structure Sc.Ok : Prop where
  (plain : Plain S.t S.T) (first : ∀ j, S.p 0 j = S.t.plan.party S.t j) (done : ∀ j ∈ act S.t, S.p (passAt S.t) j = .done (S.κ j))
  (long : 3 ≤ passAt S.t) (slots : S.t.slots = 0) (new : S.before.lookup S.I = none) (zero : S.sto ≠ 0)
  pad : ∀ j o, padOver j (S.t.padSet j) (ownOf S.t S.T 0 S.B j).streams .online = o → padOver j S.t.parties (ownOf S.t S.T 0 S.B j).streams .online = o
  early : ∀ n < passAt S.t, ∀ j ∈ act S.t, ∃ m k, S.p n j = .send m k ∧ m.spread = false ∧ (∀ o, Has S.t S.T 0 S.B n j o → m.body o = S.B n j) ∧
    (m.lists → (S.r n).list j = (S.B n j).entry j) ∧ k (S.r n) (S.r n).list = S.p (n + 1) j
  enter : ∀ j ∈ act S.t, ∀ (s : State Tri) f k of, S.q 0 j = .send f k → S.Recs s.stored → (S.before = [] → of = 0) →
    Sup S.g (State.enter (wideAt (S.wd j)) ⟨j, ⟨S.t, S.past (passAt S.t)⟩, S.before.length, of, (S.κ j).revealed, outOf S.t S.T 0 S.B S.κ j⟩ s)
    (.sent (f.body (S.own j)), flown (logged { s with runs := s.runs ++ [S.start j] } (S.start j) (S.A 0 j)) s.runs.length (S.start j) f k)
  flies : ∀ j ∈ act S.t, ∀ n ≤ S.N j, ∃ m k, S.q n j = .send m k ∧ m.body (S.own j) = S.B (passAt S.t + n) j
  late : ∀ j ∈ act S.t, ∀ n < S.N j, ∀ m k, S.q n j = .send m k →
    let l := if m.spread then (S.mine (passAt S.t + n) j).received false else (S.r (passAt S.t + n)).list
    (m.lists → l j = (S.B (passAt S.t + n) j).entry j) ∧ servedLog S.g (k (S.r (passAt S.t + n)) l) = (S.A (n + 1) j, S.q (n + 1) j)
  stores : ∀ j ∈ act S.t, ∀ n ≤ S.N j, if n = S.sto then ∃ sh, stores (S.A n j) = [(S.key, sh)] ∧ sh (S.own j) = S.v j else stores (S.A n j) = []
  recs : ∀ j ∈ act S.t, S.sto ≤ S.N j → ∀ l, S.Recs l → S.Recs ((j, S.key, S.v j) :: l)
theorem Sc.past_last (n : ℕ) : (S.past (n + 1)).getLast? = some (S.r 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Sc.past, List.getLast?_cons, ih]; rfl
theorem Sc.past_first (n : ℕ) : (⟨S.t, S.past (n + 1)⟩ : Transcript Tri).reply 1 = S.r 0 := by
  have := S.past_last n
  rw [← List.head?_reverse, List.head?_eq_getElem?] at this
  simp only [Transcript.reply, Nat.sub_self, List.getD_eq_getElem?_getD, this, Option.getD_some]
end MoulinHelped.Moved.ByteMove.Hand
