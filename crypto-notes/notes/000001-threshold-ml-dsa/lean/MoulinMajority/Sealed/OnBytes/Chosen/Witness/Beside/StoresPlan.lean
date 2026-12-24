import MoulinMajority.Sealed.OnBytes.Chosen.Witness.Beside.MachTable
/-! # The run beside a corrupt member: StoresPlan -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen.Beside
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (zeros)
open MoulinMajority.Beside.ByteMove.Run (Tri Sit commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
abbrev tK : Task Tri := .keygen 0
/-- Under a key that ends with 1, each ciphertext is 0. -/
def kem : MoulinMajority.Kem :=
  { MoulinMajority.ByteMove.Wit.plainKem with enc := fun k m => if k.getD 1567 0 = 1 then (List.replicate 1568 0, m) else MoulinMajority.ByteMove.Wit.plainKem.enc k m }
abbrev W : Wire Tri := site.wire kem
abbrev F (n : ℕ) : List (Field Tri) := MoulinMajority.Beside.ByteMove.Run.at' tK n
/-- The parts of the task, where the hash of the committee is 0. -/
def parts : List Bytes := [text "moulin-m-1", [1], [0], zeros 64, counted (((Tri.members site.home).sort (· ≤ ·)).map Tri.point), [], text "sealed"]
/-- The reply to party i on the messages b of round n + 1. Nonces, ciphertexts, tags, sums and hashes are 0. -/
def replyTo (b : Sit → Message Tri) (n : ℕ) (i : Sit) : Bytes := let c := commonOf tK (F n) b fun _ => zeros 64
  le 4 c.length ++ c ++ privateOf tK (F n) b (fun _ _ => zeros 1568) i ++ (if n ≤ 1 then [] else zeros 48) ++ zeros 192
/-- The answers to party i at the table. -/
structure Quiet (g : Oracles) (T : Table Tri) (i : Sit) (a : (x : Wish Tri) → x.Ans) : Prop where
  (ora : ∀ κ z, a (.old κ (.ora z)) = g z) (hash : ∀ κ x, a (.old κ (.hash x)) = (0 : Dig)) (cts : ∀ c, a (.cts c) = (0 : Dig)) (nonce : ∀ κ s, a (.old κ (.nonce s)) = (0 : Dig))
  due : ∀ κ v s, a (.old κ (.due v s 0)) = true
  check : ∀ κ j v (x : Bytes × Bytes), x.1.length < 2 ^ 64 → x.2.length < 2 ^ 64 → a (.old κ (.check j v (.inl x) 0)) = true
  flow : ∀ j h rid out, a (.flow j h rid out) = if out then T i j else T j i
  wide : ∀ s th, a (.wide s th) = (0 : Vals)
  cohort : ∀ y, a (.cohort y) = (0 : Dig)
abbrev Board := Config (onBytes site kem Tri)
abbrev rule : Model (onBytes site kem Tri) := .static fun c => c.T - 1
/-- The seeds of the KEM keys. -/
def seed (i : Sit) : Dig := fun _ => .ofNat 256 i
/-- The corrupt machine, the listed keys, and the bytes of the committee. -/
def bad : Sit := ⟨2, by decide⟩
def listedKey (j : Sit) : Bytes := if j = bad then List.replicate 1567 7 ++ [1] else RealKem.publicKeys kem seed j
def about : Bytes := site.header Tri ++ ((Tri.members 0).sort (· ≤ ·)).flatMap listedKey ++ zeros 96
theorem corrupt_eq : Tri.corrupt = {bad} := by decide
/-- One machine alone is corrupt, spare keys and hedges are 0, the machines know the keys, and each secret that a machine made is 0. -/
structure Clear (c : Board) : Prop where
  (clean : ∀ i ≠ bad, ¬ c.log.Corrupt i) (zero : ∀ i, (c.state i).1.1.1 = (0, 0)) (pk : ∀ i, (c.state i).1.2.pk = RealKem.publicKeys kem seed) (made : ∀ i, ∀ y ∈ (c.state i).1.2.made, y.2 = 0)
def start : Board := ⟨⟨([], ()), Tri.corrupt.toList.map .corrupt⟩, fun i => ((((0, 0), {}), { seed := seed i, pk := RealKem.publicKeys kem seed }), []), RealKem.publicKeys kem seed⟩
/-- The order that a bid of the network gives. -/
def orderOf : Bid → Order Tri | .open p .. => .start p tK (2 ^ 64, 0) parts about | .copy p p' => .copy p p' | .feed p y => .feed p y
/-- Some table answers each party quietly, and a step of the game is the step of the desk at these answers. -/
def TablePart : Prop := ∀ g T, Plain T → ∃ f, ∀ m, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, (∀ i, Quiet g T i (a i)) ∧
  (∀ p : Prog (Threshold.Move (onBytes site kem Tri)) Threshold.Move.Reply Unit,
    eval (tableAt g f m) (p.serve rule.answer start) ∈ (fixed (tableAt g f m) (rule.play Tri.corrupt fun _ => p)).support) ∧
  ∀ (c : Board) i b, i ≠ bad → Clear c → (b = .open 0 (encode parts) 0 0 about ∨ ∃ y, b = .feed 0 y) → let y := eval (a i) ((c.state i).1.1.2.step i W (.inr (orderOf b)))
    ∃ u : RealKem.Purse Tri × Kept, let c' : Board := ⟨c.log.add (.step i 0 (.inr b) y.1 []), update c.state i ((((0, 0), y.2), u.1), u.2), c.shared⟩
      eval (tableAt g f m) (rule.answer (.step i 0 (.inr b)) c) = (some (y.1, []), c') ∧ Clear c'
/-- How a party reads the replies, and what its tags cover. -/
structure FormPart : Prop where
  shape : W.shape parts = some (tK, [])
  first : ∀ (a : Seat Tri) i b, a.proc.t = tK → a.proc.depth = 0 → ∃ cts list own, a.reads i W (.reply (replyTo b 0 i)) = pure (.greet 0 cts list own) ∧
    W.cts tK i own = some cts ∧ list i = 0 ∧ list.row.getD (((everyone tK).sort (· ≤ ·)).idxOf i) 0 = list i
  later : ∀ (a : Seat Tri) i b n, a.proc.t = tK → a.proc.depth = n → 1 ≤ n → n < 27 → lastEntry i a.proc.memory = (b i).entry i →
    ∃ r list own, a.reads i W (.reply (replyTo b n i)) = pure (.layer (.reply r (handOf tK (F n) b i) 0 (if n ≤ 1 then none else some 0) list own)) ∧
      MoulinMajority.Beside.ByteMove.Run.Fits tK (F n) b r ∧ r.request = ([], []) ∧ list i = 0
  said : ∀ (f : Face Tri) (b : Sit → Message Tri) i j e, f.task = tK → f.past.length < 27 → (∀ r ∈ f.past, r.request.1 = []) → j ≠ i →
    (e = listOf tK (F f.past.length) b j ∧ (((F f.past.length).find? MoulinMajority.Linking.Field.Tags).isSome ∨ 23 ≤ f.past.length) ∨
      e = handOf tK (F f.past.length) b i false j ∧ 23 ≤ f.past.length) →
    ∃ x, W.said f j e = .inl x ∧ x.1.length < 2 ^ 64 ∧ x.2.length < 2 ^ 64
end MoulinMajority.Sealed.OnBytes.Chosen.Making.Seen.Beside
