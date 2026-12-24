import MoulinUnaided.Whole.Digest.Codes
import MoulinUnaided.Whole.Pads
import MoulinUnaided.Whole.Pairwise.Hosts
import MoulinUnaided.Whole.Parts.Shape
/-! # Committees as bytes, and the kits of the games in which the adversary writes them

This module defines how a committee is read from bytes, when a committee shape is fit, and the kit of fixed functions
and sizes that the games use. A committee is fit if fewer than T of its keys are not honest long-term keys, with T at
least 2. The fit rule does not assume an honest majority. The honest long-term keys and the ciphertexts between honest
parties, drawn ahead, come from the encapsulation scheme `K` applied to uniform random inputs. The adversary supplies
the bytes of the committees. -/
open Moulin.Proof MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace MoulinUnaided.Whole.Committees
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task)
open MoulinUnaided.Whole.Pairwise (Kem Label)
open MoulinUnaided.Whole.Pairwise.OnHosts (Hosts Host Public Slot Drawn)
open MoulinUnaided.Whole.DigestLayer (Codes Read)
open MoulinUnaided.Whole.DigestLayer.OnHosts (Shared)
open MoulinUnaided.Whole.Parts.Shapes (Shape Shaped Caps)
variable {G : Setup}

/-- A shape is fit if it passes the tests of reading a committee on T, N and the parameter row, and if its corrupt parties
lie among the first N. The number of corrupt parties must also be below T. -/
def Fit (s : Shape) : Prop := 2 ≤ s.t ∧ s.t ≤ s.size ∧ s.size ≤ 128 ∧ s.t ≤ most s.cls ∧ s.C ⊆ range s.size ∧ #s.C < s.t
/-- The setup `G` holds a committee of shape `s`, with the number `number k s`, for each `k` below `m` and each fit shape
`s`. These numbers differ for distinct pairs of `k` and `s`. -/
def Holds (m : ℕ) (G : Setup) (number : ℕ → Shape → ℕ) : Prop :=
  (∀ k < m, ∀ s, Fit s → Shaped G (number k s) s) ∧
  ∀ k < m, ∀ k' < m, ∀ s s', Fit s → Fit s' → number k s = number k' s' → k = k' ∧ s = s'
def Exists : Prop := ∀ (m : ℕ) (c : Caps), ∃ G number, G.Ok ∧ c.Of G ∧ Holds m G number

/-- A committee as read from bytes has a threshold T, a size N, a parameter row `cls`, and a list `keys` of long-term
keys. It omits the label and the title. -/
structure Committee where (t size : ℕ) (cls : Moulin.Proof.Class) (keys : List Bytes)
/-- This function reads a committee from bytes whose long-term keys are `width` bytes long. The first three bytes give T,
N and the parameter row, which must be 32 or 128. The N keys follow as consecutive blocks of `width` bytes. It accepts
only if 2 ≤ T ≤ N ≤ 128, T lies within the bound of the parameter row, the rest has length `width` · N + 96, and the
keys are distinct. -/
def readCommittee (width : ℕ) : Bytes → Option Committee
  | t :: n :: tc :: rest =>
    let keys := (List.range n).map fun i => (rest.drop (width * i)).take width
    (if tc = 32 then some Class.c32 else if tc = 128 then some Class.c128 else none).bind fun c =>
      if 2 ≤ t.val ∧ t.val ≤ n.val ∧ n.val ≤ 128 ∧ t.val ≤ most c ∧ rest.length = width * n + 96 ∧ keys.Nodup then
        some ⟨t, n, c, keys⟩ else none
  | _ => none
/-- This is the shape of committee `r` given the honest long-term keys `p`. A party is corrupt if its key is none of the
keys in the range of `p`. -/
def Committee.shape {H : Type} (r : Committee) (p : H → Bytes) : Shape :=
  ⟨r.t, r.size, r.cls, {i ∈ range r.size | r.keys.getD i [] ∉ Set.range p}⟩
/-- The pair `z` is (0, 0), and each old or new party `i` of task `t` has a list of keys in `l` under the number `G.home
i`. If `i` is corrupt, its key `key i` is the entry of that list at place `G.point i - 1`. -/
def Listed (l : List (ℕ × List Bytes)) (t : Moulin.Engine.Task (eng G)) (z : ℕ × ℕ) (key : Party G → Bytes) : Prop :=
  z = (0, 0) ∧ ∀ i ∈ t.old ∪ t.new, ∃ keys ∈ l.lookup (G.home i), i ∈ G.C → key i = keys.getD (G.point i - 1) []

/-- The kit holds the fixed functions and sizes of the games. These are the cap `nb` on runs, the honest long-term keys
`N`, the encapsulation scheme `K`, the Hash `A p` with the bytes of its inputs for each list `p` of public keys, the
PRF `f`, and the bytes `pk` of a key. `width` is the length of a long-term key, and nothing ties it to `K`. The maps
`index` and `number` give the committee with bytes `b` and shape `s` the committee number `number (index b) s`. -/
structure Kit (G : Setup) where
  (nb : ℕ) (N : OnHosts.Hosts (eng G)) (K : Kem) (A : Public N → Codes (eng G) (Item G) PadLayer.Long (Vec 5 Fq) PadLayer.Long)
  (f : Pairwise.Block → (y : Label × Bytes) → Read (Pad := PadLayer.Long) (Share := Vec 5 Fq) (Long := PadLayer.Long) y)
  (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes) (width count : ℕ) (index : Bytes → ℕ) (number : ℕ → Shape → ℕ)
variable (k : Kit G)
/-- This is the Hash `A p` for the list `p` of public keys, run through the PRF `f`. -/
abbrev through (p : Public k.N) := (k.A p).through k.f
def drawn : PMF (OnHosts.Drawn k.N) := (unif _).map fun w : (Host k.N → Wide) ×
  (OnHosts.Slot k.N → Pairwise.Block) => .of k.K w.1 w.2
/-- For the list `p` of public keys, any byte string `b` that reads as a committee of fit shape names itself. That is, `A
p` maps the number `number (index b) s` of that committee, paired with 0, to `b`. -/
def Kit.Writes (p : Public k.N) : Prop := ∀ b, ∀ r ∈ readCommittee k.width b, Fit (r.shape p) →
  (k.A p).roster ((k.number (k.index b) (r.shape p)).pair 0) = b
/-- For the list `p` of public keys, the context of each output of `A p` differs from every value of the following form.
Such a value is either a committee number mapped by the committee map of `A p`, or another input mapped by the byte
map of `A p`. So no input outside the setup has a context whose committees all carry the bytes of a number. -/
def Kit.Apart (p : Public k.N) : Prop := ∀ y c, ((k.A p).out y).2.2.1 ≠ Sum.map (k.A p).roster (k.A p).bytes c
/-- The kit is sound if all lists of public keys share one Hash, and if `A p` is Ok and satisfies `Writes` and `Apart` for
each list `p`. The setup `G` must also hold a committee of each fit shape for each of the `count` numbers. Every
readable byte string must have an index below `count`, and distinct readable byte strings must have distinct indices. -/
def Kit.Fine : Prop := Shared k.A ∧ (∀ p, (k.A p).Ok ∧ k.Writes p ∧ k.Apart p) ∧ Holds k.count G k.number ∧
  (∀ b, (readCommittee k.width b).isSome → k.index b < k.count) ∧ Set.InjOn k.index {b | (readCommittee k.width b).isSome}
end MoulinUnaided.Whole.Committees
