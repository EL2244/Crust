import MoulinHelped.Proof.Approvals.Plan
import MoulinHelped.Witness.OnBytes.Kit
import MoulinHelped.Witness.Runs.LateLock
import MoulinHelped.Witness.Fast.Ready
import Moulin.Proof.Chain.WitLive
/-! # The batch among the three new parties: forms and values -/
open MoulinMajority
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Six
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Approvals (Path Does hashOf keyOf)
open MoulinHelped.Linking (passAt)
abbrev Tri : Setup := trio 2
abbrev Sit := Party Tri
/-- The new committee. -/
abbrev S1 : Finset Sit := Tri.members 1
theorem six_ok : Tri.Ok := trio_ok 2
/-- The plain batch of four attempts among the three new parties, who all sign. -/
abbrev tb (key : KeyInfo) : Task Tri := .batch S1 key ⟨4, 0, 0, {1, 2, 3}⟩
def zeros (n : ℕ) : Bytes := .replicate n 0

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
  nonces j := first.elim (.inr (integer ((listed t F j).elim [] fun f => pack (f.entry t j) ((b j).entry j)))) fun f => .inl (f j)
  sid n := rid.getD n 0
  audited := range t.attempts
  aux := (commonOf t F b ν).map (·.val)

variable (g : Oracles) (T : Table Tri) (δ : Sit → ℕ → Pair) (B : ℕ → Sit → Message Tri)
def at' (n : ℕ) : List (Field Tri) := t.rounds.getD n []
def ownOf (j : Sit) : PartyState Tri := ⟨fun i => (T j i, T i j), handOf t (at' t 1) (B 1) j, δ j⟩
def Has (n : ℕ) (j : Sit) (o : PartyState Tri) : Prop := (1 ≤ n → o.streams = (ownOf t T δ B j).streams) ∧ (2 ≤ n → o = ownOf t T δ B j)
def Tested {O : Type} (m : Outgoing Tri O) (e : Finset Sit) (n : ℕ) (j : Sit) (got : Sit → Vals) : Prop :=
  m.echo = e ∧ (m.lists → got j = (B n j).entry j) ∧ ∀ i ∈ e, (B n i).entry j = got i
def Plain : Prop := (∀ i j, i = j ∨ i ∉ S1 ∨ j ∉ S1 → T i j = 0) ∧ ∀ i j n k, (T i j (.opening n) k).2 = 0
def Early' (κ : Sit → PrepResult Tri) : Prop := Plain T ∧
  (∀ j ∈ S1, if j ∈ t.rounders ∧ t.attempts ≠ 0 then δ j ∈ (nth <$> each 64 fun _ => dither t.roundingRow).support else δ j = 0) ∧
  ∃ (p : ℕ → Sit → PreCommit Tri (PrepResult Tri)) (e : ℕ → Finset Sit), (∀ j, p 0 j = t.plan.party t j) ∧ (∀ j ∈ S1, p (passAt t) j = .done (κ j)) ∧
    ∀ n < passAt t, ∀ j ∈ S1, ∃ m k, p n j = .send m k ∧ m.spread = false ∧ (∀ o, Has t T δ B n j o → m.body o = B n j) ∧
      Tested B m (e n) n j (listOf t (at' t n) (B n)) ∧ ∀ r, Fits t (at' t n) (B n) r → k r r.list = p (n + 1) j
def Late' (own : Sit → OutputShares) (q₀ : Sit → PostCommit Tri (Option ReadyBatch)) (N : ℕ) (A : ℕ → Sit → List Ask) (q : ℕ → Sit → PostCommit Tri (Option ReadyBatch)) : Prop :=
  (∀ j ∈ S1, servedLog g (q₀ j) = (A 0 j, q 0 j)) ∧ ∃ e : ℕ → Finset Sit, ∀ n < N, ∀ j ∈ S1, let n' := passAt t + n
    ∃ m k, q n j = .send m k ∧ m.body (own j) = B n' j ∧
      let got := if m.spread then handOf t (at' t n') (B n') j false else listOf t (at' t n') (B n')
      Tested B m (e n) n' j got ∧ ∀ r, Fits t (at' t n') (B n') r → servedLog g (k r got) = (A (n + 1) j, q (n + 1) j)
def stores (l : List Ask) : List (KeyInfo × (OutputShares → Vals)) := l.filterMap fun | .store key sh => some (key, sh) | _ => none
def outOf (κ : Sit → PrepResult Tri) (j : Sit) : OutputShares :=
  (κ j).out j (ownOf t T δ B j) + Pi.single .pad (padOver j t.parties (ownOf t T δ B j).streams .online)
/-- The values of the batch, on shares that lie on a line. -/
def BatchValues : Prop := ∀ (key : KeyInfo), key.committee = 1 → ∀ (v : Sit → Vals) (c : ℕ → Vals), (∀ j ∈ S1, v j = curve 1 c (Tri.point j)) →
    ∃ (T : Table Tri) (B : ℕ → Sit → Message Tri) (κ : PrepResult Tri) (p : ReadyBatch) (A : _) (q : _),
      let own (j : Sit) : OutputShares := update (κ.out j (ownOf (tb key) T 0 B j)) .key (cut (2944, 1280) (v j))
      Early' (tb key) T 0 B (fun _ => κ) ∧ Late' (tb key) Chain.table B own (fun j => some <$> openMaskedKey (tb key) j key 0 κ.revealed) 2 A q ∧
      (∀ j ∈ S1, q 2 j = .done (some p)) ∧ p.key = key ∧ p.A = 0 ∧ p.image 0 ≠ none ∧ ∀ j ∈ S1, own j .macKeys = 0 ∧ own j (.nonce 0) = 0
end MoulinHelped.ByteMove.Six
