import Refine.GyreHelpedBatch.Statement.Keygen
/-! # The coordinator's calls

The coordinator keeps no state: it reads the replies of a round and writes the next messages. No claim on security trusts it. The claims
here say that each call returns on any replies shorter than `2^40` bytes, with the messages or the refusal of the specification below, and that
it gives the replies of a batch's helpers on in the form that their nodes read (`Statement/RelayKeys` says this for key generation). In setting B an honest last reply holds `N - T + 1` lists of
`1280 + 2816 N` values. It passes `2^32` bytes at large committees (`Witness.last_not_small`), and stays under `2^40` at each valid one (`Witness.last_within`). -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

/-! ## Reading replies -/

/-- The value with the property `S` whose encoding is `b`, if there is one. -/
def readAs {α : Type} (enc : α → Bytes) (S : α → Prop) (b : Bytes) : Option α := (read (fun x : {x // S x} => enc x.1) b).map (·.1)
/-- A list of values with the bytes that follow it. -/
abbrev Cell := List Fq × Bytes
def cells (l : List Cell) : Bytes := l.flatMap fun x => wire x.1 ++ x.2
/-- The list has `n` cells, and cell `i` has the property `S i`. -/
def Laid (n : ℕ) (S : ℕ → Cell → Prop) (l : List Cell) : Prop := l.length = n ∧ ∀ i (h : i < l.length), S i l[i]
/-- The values `f i` for all `i < n`, if each is there. -/
def every {α : Type} [Inhabited α] (n : ℕ) (f : ℕ → Option α) : Option (ℕ → α) :=
  if ∀ i < n, (f i).isSome then some fun i => (f i).getD default else none
/-- One list from each of `n` bodies, all of one length of at most `limit`. -/
def sameLists (n limit : ℕ) (body : ℕ → Bytes) : Option (ℕ → List Fq) :=
  (every n fun i => readAs wire (·.length ≤ limit) (body i)).filter fun L => ∀ i < n, (L i).length = (L 0).length
/-- The `n` bytes from place `a` on. -/
def cut (b : Bytes) (a n : ℕ) : Bytes := (b.drop a).take n
/-- For each receiver `j < m`, cell `j` of each sender `i < n`. -/
def crossed (n m : ℕ) (x : ℕ → List Cell) : List Bytes := (List.range m).map fun j => cells ((List.range n).map fun i => (x i).getD j default)

/-! ## The messages after a round -/

variable (B : ℕ → Bytes)
/-- A batch: nonces and lists go to all, routed parts to their receivers, and shows open to their lanes through all points. -/
def relayBatch (g : Geometry) : Option (List Bytes) :=
  let body (i : ℕ) := (B i).tail
  if ¬ ∀ i < g.M, (B i).head? = (B 0).head? then none else match (B 0).head?.map (·.val) with
  | some 1 => if ∀ i < g.M, (B i).length = 65 then some (List.replicate g.M ((List.range g.M).flatMap body)) else none
  | some 2 => (every g.M fun i => readAs (le 4 g.M ++ cells ·) (Laid g.M fun _ x => x.1.length ≤ 2 ^ 26 ∧ x.2.length = 32) (body i)).map
      (crossed g.M g.M)
  | some 3 => (sameLists g.M (2 ^ 26) body).map fun L => List.replicate g.M <| wire <|
      (List.range (L 0).length).flatMap fun t => ofFn (throughLanes g.κ univ fun a : Fin g.M => (L a).getD t 0)
  | some 4 => (sameLists g.M (2 ^ 20) body).map fun L => List.replicate g.M (le 4 g.M ++ (List.range g.M).flatMap fun a => wire (L a))
  | _ => none
/-- The links among `n` parties: replies of `len` bytes, of which party `q` gets `piece p k` from each other party `p`, where `k` is the place
of `q` among the others. -/
def relayLinks (n len : ℕ) (piece : ℕ → ℕ → Bytes) : Option (List Bytes) :=
  if ∀ p < n, (B p).length = len then some ((List.range n).map fun q => (List.range n).flatMap fun p =>
    if p = q then [] else piece p (if q < p then q else q - 1)) else none
def relayFirst (n a : ℕ) : Option (List Bytes) :=
  relayLinks B n (a + n * 1568) fun p k => cut (B p) a 1568 ++ cut (B p) (a + 1568 + k * 1568) 1568
def relaySecond (n a : ℕ) : Option (List Bytes) := relayLinks B n (a + (n - 1) * 1600) fun p k => cut (B p) (a + k * 1600) 1600

/-- The first `k` of `n` replies carry the tag of reply 0, and the others are empty. -/
def Tagged (n k : ℕ) : Prop := ∀ p < n, if p < k then (B p).head? = (B 0).head? else B p = []
variable (c : Committee)
/-- The values that party `p` deals to party `b`. -/
def Committee.due (p b : ℕ) : ℕ := ((c.helper b).map fun j => if p = b ∨ j ∈ c.seeds p then 0 else 2 * c.count p).getD 0
/-- After its MACs and `ρ`, a helper's last reply in setting B holds `t` with the digest, its values less masks, and for each holder masks and a MAC. -/
def Committee.Last (a : ℕ) : ℕ → Cell → Prop
  | 0, x => x.1.length = 1536 ∧ x.2.length = 64
  | 1, x => x.1.length = c.handed ∧ x.2 = []
  | j + 2, x => x.1.length = (if ∃ i ∈ Deal.maskSeeds c.N c.T a, i.val = j then 0 else c.handed) ∧ x.2.length = 32
/-- Key generation: the tag of party 0's reply names the step, all parties that took part carry it, and the others are silent. -/
def relayKeys : Option (List (Option Bytes)) :=
  let body (i : ℕ) := (B i).tail
  let tagged (k : ℕ) (r : Option (List Bytes)) : Option (List (Option Bytes)) :=
    if Tagged B c.parties k then r.map fun l => l.map some ++ List.replicate (c.parties - l.length) none else none
  let macs (b : ℕ) := (List.range c.M).flatMap fun a => cut (body a) (32 * b) 32
  match (B 0).head?.map (·.val) with
  | some 1 | some 2 | some 3 | some 4 => tagged c.M (relayBatch B c.geo)
  | some 16 => tagged c.parties (relayFirst B c.parties 1)
  | some 17 => tagged c.parties (relaySecond B c.parties 1)
  | some 18 => tagged c.parties <| (every c.parties fun p => readAs (le 4 c.parties ++ cells ·)
      (Laid c.parties fun b x => x.1.length = c.due p b ∧ x.2 = []) (body p)).map (crossed c.parties c.M)
  | some 19 => tagged c.M <| (sameLists c.M 32 body).map fun L => List.replicate c.M (le 4 c.M ++ (List.range c.M).flatMap fun a => wire (L a))
  | some 20 => tagged c.M <| ((every c.M fun a => readAs (fun x : Cell => wire x.1 ++ x.2)
      (fun x => x.1.length ∈ [0, 32, 1536] ∧ x.2.length = 32 * c.M) (body a)).filter fun x => ∀ a < c.M, (x a).1.length = (x 0).1.length).map
      fun x => (List.range c.M).map fun b => cells ((List.range c.M).map fun a => ((x a).1, cut (x a).2 (32 * b) 32))
  | some 21 => tagged c.M <| if c.shared then (if ∀ a < c.M, (body a).length = 32 * c.M then some ((List.range c.M).map macs) else none)
      else (every c.M fun a => if 32 * c.M + 32 ≤ (body a).length then
        readAs cells (Laid (c.N + 2) (c.Last a)) ((body a).drop (32 * c.M + 32)) else none).map fun x => (List.range c.M).map macs ++
          (List.range c.N).map fun j => cut (body 0) (32 * c.M) 4516 ++ (List.range c.M).flatMap fun a => cells [(x a).getD 1 default, (x a).getD (j + 2) default]
  | _ => none

/-! ## The claims -/

/-- A refusal of the coordinator names a malformed reply. -/
def orMalformed {α : Type} (x : Option α) : Except Abort α := x.elim (.error .Malformed) .ok
/-- The replies. -/
def replyOf (l : List (alloc.vec.Vec U8)) (i : ℕ) : Bytes := (owned l).getD i []
def Passes (M : ℕ) : engine.Relay → List Bytes → Prop
  | .All v, l => l = List.replicate M (bytes v.val)
  | .Each v, l => owned v.val = l
def NextIs (v : alloc.vec.Vec (Option (alloc.vec.Vec U8))) (l : List (Option Bytes)) : Prop := v.val.map (Option.map (bytes ·.val)) = l
/-- **The coordinator's calls return the specification's messages or refuse.** -/
def Relays : Prop := Wide → ∀ (replies : Slice (alloc.vec.Vec U8)), (∀ r ∈ replies.val, r.val.length < 2 ^ 40) →
  let B := replyOf replies.val
  let n := replies.val.length
  (∀ geo g, IsGeometry geo g →
    engine.relay geo replies ⦃ r => Gives (Passes g.M) r (orMalformed (if n = g.M then relayBatch B g else none)) ⦄) ∧
  (∀ a : Usize, n ≤ 2048 → a.val < 2 ^ 32 →
    links.route_first replies a ⦃ r => Gives (owned ·.val = ·) r (orMalformed (relayFirst B n a)) ⦄ ∧
    links.route_second replies a ⦃ r => Gives (owned ·.val = ·) r (orMalformed (relaySecond B n a)) ⦄) ∧
  ∀ x : keygen.Committee, let c := Committee.of x
    (c.Valid → keygen.relay x replies ⦃ r => Gives NextIs r (orMalformed (if n = c.parties then relayKeys B c else none)) ⦄ ∧
      ∀ task, keygen.first_message x task ⦃ r => NextIs r (List.replicate c.parties (some (bytes task.val))) ⦄) ∧
    (¬ c.Valid → keygen.relay x replies ⦃ r => r = .Err .Malformed ⦄ ∧ ∀ task, keygen.first_message x task ⦃ r => r.val = [] ⦄)
/-- **The relay hands on what helpers send.** On replies of the four forms that a helper of `Statement/Engine` gives, helper `j` gets a message
that its node reads as all nonces, as the parts addressed to it, as the lanes through all points, or as all lists. -/
def Delivers : Prop := ∀ g, Valid g → ∀ (B : ℕ → Bytes) (j : Fin g.M),
  let Gets (P : Bytes → Prop) := ∃ l, relayBatch B g = some l ∧ l.length = g.M ∧ P (l.getD j [])
  (∀ x : Fin g.M → Bytes, (∀ a, (x a).length = 64 ∧ B a = 1 :: x a) → Gets fun b => b.length = 64 * g.M ∧ ∀ a : Fin g.M, cut b (64 * a) 64 = x a) ∧
  (∀ (v : Fin g.M → Fin g.M → List Fq) (t : Fin g.M → Fin g.M → Bytes),
    (∀ a, (∀ b, (v a b).length ≤ 2 ^ 26 ∧ (t a b).length = 32) ∧ B a = 2 :: le 4 g.M ++ routed (v a) (t a)) →
    Gets fun b => readDelivery (fun i => (v i j).length) b = some (fun i => v i j, fun i => t i j)) ∧
  ∀ n (v : Fin g.M → List Fq), (∀ a, (v a).length = n) →
    (n ≤ 2 ^ 26 → (∀ a : Fin g.M, B a = 3 :: wire (v a)) → Gets fun b =>
      readLanes g.κ n b = some ((List.range n).map fun t => throughLanes g.κ univ fun a => (v a).getD t 0)) ∧
    (n ≤ 2 ^ 20 → (∀ a : Fin g.M, B a = 4 :: wire (v a)) → Gets fun b => readLists g.M n b = some v)
end Refine.GyreHelpedBatch
