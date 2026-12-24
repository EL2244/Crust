import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.Trio
/-! # The move beside a corrupt member: Plan -/
open MoulinHelped.Witness hiding keyReplies2 keyReplies2_nonce make_ok_trio2 th trio trio2_card trio2_inj trio2_le trio2_union trio_ok
open MoulinHelped.Moved.Witness
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Approvals (Path Does hashOf keyOf)
open MoulinHelped.Linking (passAt)
abbrev Tri : Setup := trio 2
abbrev Sit := Party Tri
def act (t : Task Tri) : Finset Sit := t.parties ∪ t.receivers
abbrev tK : Task Tri := .keygen 0
abbrev tH (key : KeyInfo) : Task Tri := .reshare (Tri.members 0) key 1
def Kind (t : Task Tri) : Prop := t = tK ∨ ∃ key : KeyInfo, key.committee = 0 ∧ t = tH key
variable (t : Task Tri) (F : List (Field Tri)) (b : Sit → Message Tri) (ν : Sit → Bytes) (ct : Sit → Sit → Bytes)
def commonOf : Bytes := F.flatMap fun
  | .nonces => (t.partyList ++ t.receiverList).flatMap ν | .sum s f => pack f (∑ j ∈ s.toFinset, (b j).sum)
  | .word n => zeros n | .image n => pack [(true, n)] 0 | .clear n => pack [(false, n)] 0
  | f@(.list _) | f@(.echo ..) => (f.senders t).flatMap fun j => pack (f.entry t j) ((b j).entry j) | _ => []
def privateOf (i : Sit) : Bytes := F.flatMap fun f => (f.sources t i).flatMap fun j => match f with
  | .ciphertexts .. => ct j i | .deal d => pack (dealForm t d) ((b j).deal d i) | .echo .. => zeros 32
  | .batched .. => pack (f.piece t).1 ((b j).entry i) ++ zeros 32 | .packed _ => pack (f.pieceAt t j).1 0 | _ => []
def listed (j : Sit) : Option (Field Tri) := F.find? fun f => (f matches .list _ ∨ f matches .echo ..) ∧ j ∈ f.senders t
def sumOf : Vals := (F.findSome? fun | .sum s f => some (cut (Form.span f) (∑ j ∈ s.toFinset, (b j).sum)) | _ => none).getD 0
def listOf (j : Sit) : Vals := (listed t F j).elim 0 fun f => cut (Form.span (f.entry t j)) ((b j).entry j)
def handOf (i : Sit) (d : Bool) (j : Sit) : Vals := if j = i then (b i).entry i else
  (F.find? fun f => j ∈ f.sources t i ∧ (f matches .batched .. ∨ f = .deal d)).elim 0 fun f =>
    cut (Form.span (f.piece t).1) (if f = .deal d then (b j).deal d i else (b j).entry i)
def Fits (r : Broadcast Tri) : Prop := r.sum = sumOf F b ∧ r.list = listOf t F b ∧ r.audited = range t.attempts ∧
  (r.rows = fun _ _ => false) ∧ r.word = 0
def heard (rid : Bytes) (first : Option (Sit → ℕ)) : Broadcast Tri where
  sum := sumOf F b
  list := listOf t F b
  nonces j := first.elim (.inr (integer ((listed t F j).elim [] fun f => pack (f.entry t j) ((b j).entry j)))) fun f =>
    if j ∈ act t then .inl (f j) else .inr 0
  sid n := rid.getD n 0
  audited := range t.attempts
  aux := (commonOf t F b ν).map (·.val)
variable (g : Oracles) (T : Table Tri) (δ : Sit → ℕ → Pair) (B : ℕ → Sit → Message Tri)
def at' (n : ℕ) : List (Field Tri) := t.rounds.getD n []
def ownOf (j : Sit) : PartyState Tri := ⟨fun i => (T j i, T i j), handOf t (at' t 1) (B 1) j, δ j⟩
def Has (n : ℕ) (j : Sit) (o : PartyState Tri) : Prop := (1 ≤ n → o.streams = (ownOf t T δ B j).streams) ∧ (2 ≤ n → o = ownOf t T δ B j)
def Plain : Prop := (∀ i j, i = j ∨ i ∉ act t ∨ j ∉ act t → T i j = 0) ∧ ∀ i j n k, (T i j (.opening n) k).2 = 0
def Early' (κ : Sit → PrepResult Tri) : Prop := Plain t T ∧
  ∃ p : ℕ → Sit → PreCommit Tri (PrepResult Tri), (∀ j, p 0 j = t.plan.party t j) ∧ (∀ j ∈ act t, p (passAt t) j = .done (κ j)) ∧
    ∀ n < passAt t, ∀ j ∈ act t, ∃ m k, p n j = .send m k ∧ m.spread = false ∧ (∀ o, Has t T δ B n j o → m.body o = B n j) ∧
      (m.lists → listOf t (at' t n) (B n) j = (B n j).entry j) ∧ ∀ r, Fits t (at' t n) (B n) r → k r r.list = p (n + 1) j
def Late' (own : Sit → OutputShares) (q₀ : Sit → PostCommit Tri (Option ReadyBatch)) (N : Sit → ℕ) (A : ℕ → Sit → List Ask) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) : Prop :=
  ∀ j ∈ act t, servedLog g (q₀ j) = (A 0 j, q 0 j) ∧ ∀ n ≤ N j, let n' := passAt t + n
    ∃ m k, q n j = .send m k ∧ m.body (own j) = B n' j ∧ (n < N j →
      let got := if m.spread then handOf t (at' t n') (B n') j false else listOf t (at' t n') (B n')
      (m.lists → got j = (B n' j).entry j) ∧ ∀ r, Fits t (at' t n') (B n') r → servedLog g (k r got) = (A (n + 1) j, q (n + 1) j))
def outOf (κ : Sit → PrepResult Tri) (j : Sit) : OutputShares :=
  (κ j).out j (ownOf t T δ B j) + Pi.single .pad (padOver j t.parties (ownOf t T δ B j).streams .online)
def KeyRun (rid : Dig) (wd : Sit → Vals) (key : KeyInfo) (v : Sit → Vals) : Prop := ∃ κ A q,
  let own (j : Sit) := outOf tK T 0 B κ j + Pi.single .wideMask (wd j)
  Early' tK T 0 B κ ∧ (∀ j, wd j ∈ (fixed g drawWideMask).support) ∧ key.committee = 0 ∧
  Late' tK g B own (fun j => (fun _ => none) <$> keygenFinish tK j rid 0 0) (fun _ => 8) A q ∧ ∀ j ∈ act tK, (∀ n < 8, stores (A n j) = []) ∧
    ∃ sh, stores (A 8 j) = [(key, sh)] ∧ sh (own j) = v j
def rosterOf (pk : Sit → Bytes) (ρ : ℕ) : Bytes :=
  [3, 3, 72, 1] ++ ((Tri.members ρ).sort (· ≤ ·)).flatMap pk ++ (.replicate 32 (.ofNat 256 ρ) ++ zeros 64)
end MoulinHelped.Moved.ByteMove.Hand
