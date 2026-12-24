import MoulinMajority.Sealed.OnBytes.Moves.Process
import MoulinMajority.Proof.LinkCoreAll
import MoulinMajority.Witness.Runs.LateLock
/-! # The script of a key run in committees of any size, on the static types -/
noncomputable section
namespace MoulinMajority.Witness.KeyRuns
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Sessions (Memory Batch)
open MoulinMajority.Linking (passAt Follows Fields Picks Tidy)
open MoulinMajority.Sealed.OnBytes.Moves (entered onward)
variable {G : Setup}

def act (t : Task G) : Finset (Party G) := t.parties ∪ t.receivers
def at' (t : Task G) (n : ℕ) : List (Field G) := t.rounds.getD n []
section
variable (t : Task G) (F : List (Field G)) (b : Party G → Message G)
def listed (j : Party G) : Option (Field G) := F.find? fun f => (f matches .list _ ∨ f matches .echo ..) ∧ j ∈ f.senders t
def sumOf : Vals := (F.findSome? fun | .sum s f => some (cut (Form.span f) (∑ j ∈ s.toFinset, (b j).sum)) | _ => none).getD 0
def listOf (j : Party G) : Vals := (listed t F j).elim 0 fun f => cut (Form.span (f.entry t j)) ((b j).entry j)
def handOf (i : Party G) (d : Bool) (j : Party G) : Vals := if j = i then (b i).entry i else
  (F.find? fun f => j ∈ f.sources t i ∧ (f matches .batched .. ∨ f = .deal d)).elim 0 fun f =>
    cut (Form.span (f.piece t).1) (if f = .deal d then (b j).deal d i else (b j).entry i)
def Fits (r : Broadcast G) : Prop := r.sum = sumOf F b ∧ r.list = listOf t F b ∧ r.audited = ∅
end
variable (t : Task G) (T : Table G) (B : ℕ → Party G → Message G)
def ownOf (j : Party G) : PartyState G := ⟨fun i => (T j i, T i j), handOf t (at' t 1) (B 1) j, 0⟩
def Has (n : ℕ) (j : Party G) (o : PartyState G) : Prop := (1 ≤ n → o.streams = (ownOf t T B j).streams) ∧ (2 ≤ n → o = ownOf t T B j)
def stores (l : List Ask) : List (KeyInfo × (OutputShares → Vals)) := l.filterMap fun | .store key sh => some (key, sh) | _ => none
/-- The steps p before the commit point and q after it send the messages B on each reply that fits them. Party j sends N j messages after its first one past the commit point, and stores after sto replies there. -/
structure Script (rid : Dig) (g : Oracles) (v : Party G → Vals) (key : KeyInfo) (u : Party G → Vals) (κ : Party G → PrepResult G)
    (p : ℕ → Party G → PreCommit G (PrepResult G)) (own : Party G → OutputShares) (A : ℕ → Party G → List Ask) (q : ℕ → Party G → PostCommit G (Option ReadyBatch))
    (N : Party G → ℕ) (sto : ℕ) : Prop where
  first : ∀ j, p 0 j = t.plan.party t j
  done : ∀ j ∈ act t, p (passAt t) j = .done (κ j)
  early : ∀ n < passAt t, ∀ j ∈ act t, ∃ m k, p n j = .send m k ∧ m.spread = false ∧ (∀ o, Has t T B n j o → m.body o = B n j) ∧
    (m.lists → listOf t (at' t n) (B n) j = (B n j).entry j) ∧ ∀ r, Fits t (at' t n) (B n) r → k r r.list = p (n + 1) j
  enter : ∀ j ∈ act t, ∀ m (a : Batch G), a.own = ownOf t T B j → ∃ q₀, entered j t m (v j) rid 0 a (κ j) = onward t { m with batch := some a } ⟨j, a.transcript, own j, [], none, none⟩ q₀ ∧
    servedLog g q₀ = (A 0 j, q 0 j) ∧ ∀ past : List _, past.length = passAt t → Follows (Fields t j) (fun _ => True) Picks (fun _ _ => True) q₀ past 0
  tidy : ∀ j ∈ act t, Tidy (own j)
  late : ∀ j ∈ act t, ∀ n ≤ N j, let n' := passAt t + n
    ∃ m k, q n j = .send m k ∧ m.body (own j) = B n' j ∧ (n < N j →
      let got := if m.spread then handOf t (at' t n') (B n') j false else listOf t (at' t n') (B n')
      (m.lists → got j = (B n' j).entry j) ∧ ∀ r, Fits t (at' t n') (B n') r → servedLog g (k r got) = (A (n + 1) j, q (n + 1) j))
  stores : ∀ j ∈ act t, ∀ n ≤ N j, if n = sto then ∃ sh, stores (A n j) = [(key, sh)] ∧ sh (own j) = u j else stores (A n j) = []
  last : ∀ j ∈ act t, N j = sto → ∃ s x, q sto j = .send { echo := s } fun _ _ => .ask (.report x) fun _ => .done none
  coded : ∀ n name x, .batched name x ∈ at' t n → ∀ j ∈ t.parties, ∀ i ∈ t.parties, (B n j).entry i = codeword t.f (cut (Form.span [x]) (B n j).toCoordinator) (G.point i)
/-- The tables agree on what the members of committee 0 read of each other in bytes. -/
def Alike (T' : Table G) : Prop := ∀ i ∈ G.members 0, ∀ j ∈ (G.members 0).erase i, (∀ e, T' i j (.point e) = T i j (.point e) ∧ T' i j (.deal e) = T i j (.deal e)) ∧
  T' i j .rounding = T i j .rounding ∧ T' i j .online = T i j .online ∧ ∀ f n, (T' i j (.opening f) n).1 = (T i j (.opening f) n).1
end MoulinMajority.Witness.KeyRuns
