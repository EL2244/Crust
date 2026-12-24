import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresStatement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresKept
import MoulinHelped.Witness.ResharingOnBytes.WalkAll
import MoulinHelped.Witness.ResharingOnBytes.Hand
/-! # The plan of the run that makes a key and moves it -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)

abbrev F := MoulinHelped.ByteMove.Hand.at'
abbrev seats := MoulinHelped.ByteMove.Hand.act
abbrev site : Site := ⟨.ofNat 256⟩
abbrev kem : MoulinHelped.Kem := MoulinHelped.ByteMove.Wit.plainKem
abbrev W : Wire Tri := wire kem Tri
/-- The identifier of the resharing, whose number is 1. -/
def one : Dig := fun k => if k = 0 then 1 else 0
def ridAt : Task Tri → Dig | .keygen _ => 0 | _ => one
/-- The hash of committee ρ. -/
def hashAt (ρ : ℕ) : Dig := fun _ => .ofNat 256 ρ
/-- The parts of the two tasks, where the name of the sharing and the hash of the key are 0. -/
def partsOf : Task Tri → List Bytes
  | .keygen _ => keyTask (List.ofFn (hashAt 0)) ++ [text "sealed"]
  | _ => handTask (List.ofFn (hashAt 0)) (zeros 64) (List.ofFn (hashAt 1)) (zeros 64) ++ [text "sealed"]
/-- The seeds of the KEM keys, the bytes of committee ρ, and those that a start brings. -/
def seed (i : Sit) : Dig := fun _ => .ofNat 256 i
def roster (ρ : ℕ) : Bytes := MoulinHelped.ByteMove.Hand.rosterOf (RealKem.publicKeys kem seed) ρ
def aboutOf : Task Tri → Bytes × Bytes | .keygen _ => (roster 0, roster 0) | .batch .. => (roster 1, roster 1) | _ => (roster 0, roster 1)
/-- The first bytes under a name. -/
def topOf (m : Made) : Bytes := if m.old = m.new then [.ofNat 256 m.old, .ofNat 256 m.old] else zeros 2
def nameOf : Task Tri → Bytes | .keygen _ => [] | _ => zeros 64
/-- The number of places, and of the replies that party i takes. -/
def places : Task Tri → ℕ | .keygen _ => 3 | _ => 6
def takesOf (t : Task Tri) (i : Sit) : ℕ := match t with | .keygen _ => 31 | _ => if i ∈ Tri.members 0 then 5 else 8
/-- The replies that the formats below cover. -/
def reachOf : Task Tri → ℕ | .keygen _ => 31 | _ => 9
theorem takes_reach {t : Task Tri} {i n} (h : n < takesOf t i) : n < reachOf t := by
  unfold takesOf at h; unfold reachOf; split at h <;> (try split_ifs at h) <;> simp_all <;> omega
variable (t : Task Tri) (b : Sit → Message Tri) (n : ℕ) (i : Sit)
abbrev common : Bytes := commonOf t (F t n) b fun _ => zeros 64
/-- The reply to party i on the messages b of round n + 1. Nonces, ciphertexts, tags, sums and hashes are 0. -/
def replyTo : Bytes := le 4 (common t b n).length ++ common t b n ++ privateOf t (F t n) b (fun _ _ => zeros 1568) i ++ (if n ≤ 1 then [] else zeros 48) ++ zeros (64 * places t)
/-- Its common part as the parties read it. -/
def gotAt : Broadcast Tri := if n = 0 then {} else (W.common t n (ridAt t) 0 (common t b n)).getD {}
/-- Its private part as party i reads it. An old party that has sent its term reads none. -/
def handAt : Bool → Sit → Vals := if Departs i t ∧ 3 ≤ n then 0 else handOf t (F t n) b i
/-- The answers to party i at the table. -/
structure Quiet (g : Oracles) (T : Table Tri) (i : Sit) (a : (x : Wish Tri) → x.Ans) : Prop where
  (ora : ∀ κ z, a (.old κ (.ora z)) = g z) (view : ∀ κ v r u, a (.old κ (.hash (.view v r u))) = (0 : Dig)) (part : ∀ κ h y u, a (.old κ (.hash (.part h y u))) = (0 : Dig))
  rid : ∀ κ t t' u, Kind t → u.parts = partsOf t → u.row.length ≤ 6 → a (.old κ (.hash (.rid t' u))) = ridAt t
  cohort : ∀ ρ ≤ 1, a (.cohort (roster ρ) ρ) = (fun _ => .ofNat 256 ρ : Rear)
  (cts : ∀ c, a (.cts c) = (0 : Dig)) (nonce : ∀ κ s, a (.old κ (.nonce s)) = (0 : Dig)) (due : ∀ κ v s, a (.old κ (.due v s 0)) = true)
  check : ∀ (κ : Ring Tri) j v (x : Bytes × Bytes), Proper (κ j) κ.new j i → x.1.length < 2 ^ 64 → x.2.length < 2 ^ 64 → a (.old κ (.check j v (.inl x) 0)) = true
  make : i ∈ Tri.members 0 → ∀ j h out, a (.flow j h 0 out ∅) = if out then T i j else T j i
  move : ∀ j h out, a (.flow j h one out (Tri.members 1)) = (0 : PairStreams)
  wide : ∀ s th, a (.wide s th) = (0 : Vals)
abbrev Board := Config (onBytes kem Tri)
abbrev rule : Model (onBytes kem Tri) := .static fun c => c.T - 1
/-- Nobody is corrupt, spare keys and hedges are 0, the machines know the keys, each secret that a machine made is 0, the bytes that it noted follow from the name, and it keeps the bytes of its committee. -/
structure Clear (c : Board) : Prop where
  (clean : ∀ i, ¬ c.log.Corrupt i) (zero : ∀ i, (c.state i).1.1.1 = (0, 0)) (pk : ∀ i, (c.state i).1.2.pk = RealKem.publicKeys kem seed)
  (made : ∀ i, ∀ y ∈ (c.state i).1.2.made, y.2 = 0) (tops : ∀ i, ∀ y ∈ (c.state i).2.1, y.2 = topOf y.1)
  (homed : ∀ i, Homed i (roster (Tri.committee i)) (c.state i).1.1.2) (kept : ∀ i, (c.state i).2.2 = keptOf (roster (Tri.committee i)) (c.state i).1.1.2)
def start : Board := ⟨⟨([], ()), []⟩, fun i => ((((0, 0), {}), { seed := seed i, pk := RealKem.publicKeys kem seed }), [], []), RealKem.publicKeys kem seed⟩
/-- The bids of the network at party i with the desk d, and the orders that they give. -/
inductive Gives (i : Sit) (d : Desk Tri) : Bid → Order Tri → Prop
  | make : i ∈ Tri.members 0 → Gives i d (.open 0 (encode (partsOf tK)) 0 0 none (roster 0) (roster 1)) (.start 0 tK (2 ^ 64, 0) (partsOf tK) (aboutOf tK))
  | hand (key y) : i ∈ Tri.members 0 → key.committee = 0 → d.named.lookup (zeros 64) = some (key, y) →
      Gives i d (.open 1 (encode (partsOf (tH key))) 0 0 none (roster 0) (roster 1)) (.start 1 (tH key) (2 ^ 64 * 3, 0) (partsOf (tH key)) (aboutOf (tH key)))
  | join (key) : i ∈ Tri.members 1 → key.committee = 0 →
      Gives i d (.open 1 (encode (partsOf (tH key))) 0 0 (some key) (roster 0) (roster 1)) (.start 1 (tH key) (2 ^ 64 * 3 + 2 ^ 72, 0) (partsOf (tH key)) (aboutOf (tH key)))
  | feed (p y) : Gives i d (.feed p (.reply y)) (.feed p (.reply y))
/-- Some table answers each party quietly, and a step of the game is the step of the desk at these answers. -/
def TablePart : Prop := ∀ g T, Plain tK T → ∃ f, ∀ m, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, (∀ i, Quiet g T i (a i)) ∧
  (∀ p : Prog (Threshold.Move (onBytes kem Tri)) Threshold.Move.Reply Unit,
    eval (tableAt g f m) (p.serve rule.answer start) ∈ (fixed (tableAt g f m) (rule.play Tri.corrupt fun _ => p)).support) ∧
  ∀ (c : Board) i b o, Clear c → Gives i (c.state i).1.1.2 b o → let y := eval (a i) ((c.state i).1.1.2.step i W (.inr o))
    ∃ u v, let c' : Board := ⟨c.log.add (.step i 0 (.inr b) y.1 []), update c.state i ((((0, 0), y.2), u), v), c.shared⟩
      eval (tableAt g f m) (rule.answer (.step i 0 (.inr b)) c) = (some (y.1, []), c') ∧ Clear c'
/-- How a party reads the replies, and what its tags cover. -/
structure Forms (t : Task Tri) : Prop where
  shape : W.shape (partsOf t) t.committee (target t) = some (bare t, nameOf t)
  fits : ∀ b n, MoulinHelped.ByteMove.Hand.Fits t (F t n) b (gotAt t b n) ∧ (gotAt t b n).request = ([], [])
  first : ∀ (a : Seat Tri) b, ∀ i ∈ seats t, a.proc.t = t → a.proc.depth = 0 → ∃ cts list own, a.reads i W (.reply (replyTo t b 0 i)) = pure (.greet 0 cts list own) ∧
    W.cts (bare t) i own = some cts ∧ list i = 0 ∧ list.row.getD ((placed t (everyone t)).idxOf i) 0 = list i
  later : ∀ (a : Seat Tri) b n, ∀ i ∈ seats t, a.proc.t = t → a.proc.rid = ridAt t → a.proc.depth = n → 1 ≤ n → n < reachOf t → lastEntry i a.proc.memory = (b i).entry i →
    ∃ list own, a.reads i W (.reply (replyTo t b n i)) = pure (.layer (.reply (gotAt t b n) (handAt t b n i) 0 (if n ≤ 1 then none else some 0) list own)) ∧ list i = 0
  said : ∀ (f : Face Tri) (b : Sit → Message Tri) j x, ∀ i ∈ seats t, f.task = t → f.past.length < reachOf t → (∀ r ∈ f.past, r.request.1 = []) → j ≠ i →
    (F t f.past.length).find? MoulinHelped.Linking.Field.Tags = some x → j ∈ x.senders t → j ∈ seats t ∧
    ∃ y, W.said f j (if x matches .batched .. then handOf t (F t f.past.length) b i false j else listOf t (F t f.past.length) b j) = .inl y ∧ y.1.length < 2 ^ 64 ∧ y.2.length < 2 ^ 64
def FormPart : Prop := ∀ t, Kind t → Forms t
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
