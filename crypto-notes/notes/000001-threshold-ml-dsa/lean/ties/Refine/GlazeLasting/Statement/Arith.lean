import Refine.GlazeLasting.Statement.Values
import Refine.MoulinUnaided.Statement.Ring
/-! # Arithmetic modulo Q, packed residues and draws (sections 1 and 2 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives)
open Glaze (Flow Runs firstKept draws)
open MoulinUnaided.Ring (big)

/-! ## The text -/

/-- Residues at 132 bits each, lowest bit first, with no gap. -/
def packZ (v : List ZQ) : Bytes := le ((132 * v.length + 7) / 8) (Nat.ofDigits (2 ^ 132) (v.map ZMod.val))
/-- The first n words of 132 bits. -/
def wordsZ (n : ℕ) (b : Bytes) : List ℕ := (List.range n).map fun i => number b / 2 ^ (132 * i) % 2 ^ 132
/-- n residues from bytes of just that length, if each word lies below Q and the unused bits are zero. -/
def unpackZ (n : ℕ) (b : Bytes) : Option (List ZQ) :=
  if b.length = (132 * n + 7) / 8 ∧ number b < 2 ^ (132 * n) ∧ ∀ y ∈ wordsZ n b, y < Q then some ((wordsZ n b).map Nat.cast) else none
/-- A candidate of 17 bytes gives its low 132 bits, if they lie below Q. -/
def candidate (b : Bytes) : Option ZQ := if number b % 2 ^ 132 < Q then some (number b % 2 ^ 132 : ℕ) else none
/-- A draw modulo Q from place i of a stream, and the place after it. -/
def drawQ (f : Flow) : ℕ → Option (ZQ × ℕ) := firstKept 17 candidate f
/-- The residues that the candidates in b give. -/
def keptZ (b : Bytes) : List ZQ := (GlazeJoined.cut 17 (b.length / 17) b).filterMap candidate
/-- The weight at the point x of the member at this place, on the points j + 1 of the set. It is 0 if the point of this member stands twice. -/
def lagrange (set : List ℕ) (place : ℕ) (x : ℤ) : ZQ :=
  (∏ i ∈ (range set.length).erase place, ((x - set[i]! - 1 : ℤ) : ZQ)) / ∏ i ∈ (range set.length).erase place, (((set[place]! : ℤ) - set[i]! : ℤ) : ZQ)

/-! ## Sums and groups of four -/

/-- Three numbers of two words each, at most n 2^103, hold v at the weights 1, 2^44 and 2^88. -/
def IsSum (n : ℕ) (s : zq.Sum) (v : ZQ) : Prop :=
  let w (i : ℕ) := s.val[2 * i]!.val + 2 ^ 64 * s.val[2 * i + 1]!.val
  (∀ i < 3, w i ≤ n * 2 ^ 103) ∧ ((w 0 + 2 ^ 44 * w 1 + 2 ^ 88 * w 2 : ℕ) : ZQ) = v
/-- In each of four lanes, five limbs below b hold v at the weights 2^(27 i). -/
def IsFour (b : ℕ) (x : zq.four.Four) (v : ℕ → ZQ) : Prop :=
  ∀ l < 4, (∀ i < 5, (x.val[i]!.val[l]!).val < b) ∧ ((∑ i ∈ range 5, 2 ^ (27 * i) * (x.val[i]!.val[l]!).val : ℕ) : ZQ) = v l
def AreFour (b : ℕ) (x : List zq.four.Four) (v : ℕ → ℕ → ZQ) : Prop := ∀ g < x.length, IsFour b x[g]! (v g)
/-- The same for nine words of at most B. -/
def IsSums (B : ℕ) (s : zq.four.Sums) (v : ℕ → ZQ) : Prop :=
  ∀ l < 4, (∀ i < 9, (s.val[i]!.val[l]!).val ≤ B) ∧ ((∑ i ∈ range 9, 2 ^ (27 * i) * (s.val[i]!.val[l]!).val : ℕ) : ZQ) = v l

/-! ## The calls -/

/-- **The calls of zq compute in the field of Q elements**, on least residues. -/
class Arith.Laws : Prop where
  zero : IsZ zq.Zq.ZERO 0
  one : IsZ zq.Zq.ONE 1
  modulus : zq.Q ⦃ r => big r = Q ⦄
  add : ∀ {x y u v}, IsZ x u → IsZ y v → zq.Zq.Insts.CoreOpsArithAddZqZq.add x y ⦃ r => IsZ r (u + v) ⦄
  sub : ∀ {x y u v}, IsZ x u → IsZ y v → zq.Zq.Insts.CoreOpsArithSubZqZq.sub x y ⦃ r => IsZ r (u - v) ⦄
  neg : ∀ {x u}, IsZ x u → zq.Zq.Insts.CoreOpsArithNegZq.neg x ⦃ r => IsZ r (-u) ⦄
  mul : ∀ {x y u v}, IsZ x u → IsZ y v → zq.Zq.Insts.CoreOpsArithMulZqZq.mul x y ⦃ r => IsZ r (u * v) ⦄
  add_assign : ∀ {x y u v}, IsZ x u → IsZ y v → zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign x y ⦃ r => IsZ r (u + v) ⦄
  sub_assign : ∀ {x y u v}, IsZ x u → IsZ y v → zq.Zq.Insts.CoreOpsArithSubAssignZq.sub_assign x y ⦃ r => IsZ r (u - v) ⦄
  from_u64 : ∀ x, zq.Zq.from_u64 x ⦃ r => IsZ r (x.val : ℕ) ⦄
  from_words : ∀ low top, zq.Zq.from_words low top ⦃ r => IsZ r (low.val + 2 ^ 128 * top.val : ℕ) ⦄
  from_big : ∀ x, zq.Zq.from_big x ⦃ r => IsZ r (big x : ℤ) ⦄
  from_i128 : ∀ x, zq.Zq.from_i128 x ⦃ r => IsZ r (x.val : ℤ) ⦄
  from_i64 : ∀ x, zq.Zq.from_i64 x ⦃ r => IsZ r (x.val : ℤ) ⦄
  value : ∀ {x u}, IsZ x u → x.value ⦃ r => big r = u.val ⦄
  centred : ∀ {x u}, IsZ x u → x.centred ⦃ r => big r = u.valMinAbs ⦄
  any : ∀ {x u}, IsZ x u → x.any ⦃ r => r.val = 0 ↔ u = 0 ⦄
  pow : ∀ {x u} e, IsZ x u → 0 ≤ big e → x.pow e ⦃ r => IsZ r (u ^ (big e).toNat) ⦄
  inverse : ∀ {x u}, IsZ x u → x.inverse ⦃ r => IsZ r u⁻¹ ⦄
  sum_zero : IsSum 0 zq.Sum.ZERO 0
  add_product : ∀ {n s t x y u v}, IsSum n s t → IsZ x u → IsZ y v → n < 2 ^ 22 → s.add_product x y ⦃ r => IsSum (n + 1) r (t + u * v) ⦄
  add_small : ∀ {n s t x u} (k : U64), IsSum n s t → IsZ x u → k.val < 2 ^ 50 → n < 2 ^ 22 →
    s.add_small x k ⦃ r => IsSum (n + 1) r (t + (k.val : ℕ) * u) ⦄
  reduce : ∀ {n s t}, IsSum n s t → n ≤ 2 ^ 22 → s.reduce ⦃ r => IsZ r t ⦄
  dot : ∀ {u v} (a b : Slice zq.Zq), AreZ a.val u → AreZ b.val v → a.length ≤ b.length → a.length ≤ 2 ^ 22 →
    zq.dot a b ⦃ r => IsZ r (∑ i ∈ range a.length, u[i]! * v[i]!) ⦄
  lagrange : ∀ (set : Slice Usize) (place : Usize) (x : I64), place.val < set.length → (∀ j ∈ set.val, j.val < 2 ^ 32) → |x.val| < 2 ^ 32 →
    zq.lagrange set place x ⦃ r => IsZ r (lagrange (nats set.val) place.val x.val) ⦄
  size : ∀ n : Usize, 132 * n.val ≤ Usize.max → zq.bytes n ⦃ r => r.val = (132 * n.val + 7) / 8 ⦄
  pack : ∀ {v} (x : Slice zq.Zq) (out : alloc.vec.Vec U8), AreZ x.val v → out.length + 132 * x.length ≤ Usize.max →
    zq.pack x out ⦃ r => bytes r.val = bytes out.val ++ packZ v ⦄
  unpack_masked : ∀ (b : Slice U8) (n : Usize), b.length = (132 * n.val + 7) / 8 → zq.unpack_masked b n ⦃ r off =>
    List.Forall₂ (fun (x : zq.Zq) y => (∀ w ∈ x.val, w.val < 2 ^ 44) ∧ limbs x = y) r.val (wordsZ n.val (bytes b.val)) ∧
    (off.val = 0 ↔ (unpackZ n.val (bytes b.val)).isSome) ∧ ∀ v ∈ unpackZ n.val (bytes b.val), AreZ r.val v ⦄
  unpack : ∀ (b : Slice U8) (n : Usize), 132 * n.val ≤ Usize.max → zq.unpack b n ⦃ r =>
    Option.Rel (fun (x : alloc.vec.Vec zq.Zq) v => AreZ x.val v) r (unpackZ n.val (bytes b.val)) ⦄
  keep : ∀ (b : Slice U8) (out : Slice zq.Zq) (done : Usize), done.val + b.length / 17 ≤ out.length → zq.keep b out done ⦃ next r =>
    let k := keptZ (bytes b.val)
    next.val = done.val + k.length ∧ ∃ x, AreZ x k ∧ r.val = out.val.take done.val ++ x ++ out.val.drop next.val ⦄
  fill : ∀ {f i} (s : mldsa.keccak.Stream) (out : Slice zq.Zq), Gives s f i →
    Runs (zq.Zq.fill s out) (draws (drawQ f) out.length i) fun r y => AreZ r.2.val y.1 ∧ Gives r.1 f y.2
  draw : ∀ {f i} (s : mldsa.keccak.Stream), Gives s f i → Runs (zq.Zq.draw s) (drawQ f i) fun r y => IsZ r.1 y.1 ∧ Gives r.2 f y.2

/-- **The calls on four lanes compute in the same field**, within their bounds on limbs. -/
class Quad.Laws : Prop where
  zero : IsFour 1 zq.four.Four.ZERO 0
  of : ∀ {v} (x : Array zq.Zq 4#usize), AreZ x.val v → zq.four.Four.of x ⦃ r => IsFour (2 ^ 27) r (v[·]!) ⦄
  part : ∀ {v} (x : Slice zq.Zq) (first : Usize), AreZ x.val v → first.val + 4 ≤ x.length →
    zq.four.Four.at x first ⦃ r => IsFour (2 ^ 27) r fun l => v[first.val + l]! ⦄
  gather : ∀ {v} (x : Slice zq.Zq) (first step : Usize), AreZ x.val v → first.val + step.val * 3 ≤ Usize.max →
    zq.four.Four.gather x first step ⦃ r => IsFour (2 ^ 27) r fun l => v.getD (first.val + step.val * l) 0 ⦄
  residues : ∀ {x w}, IsFour (2 ^ 32) x w → x.residues ⦃ r => ∀ l < 4, IsZ r.val[l]! (w l) ⦄
  scatter : ∀ {y w} (x : Slice zq.Zq) (first step : Usize), IsFour (2 ^ 32) y w → 0 < step.val → first.val + step.val * 3 ≤ Usize.max →
    y.scatter x first step ⦃ r => r.length = x.length ∧ (∀ l < 4, first.val + step.val * l < x.length → IsZ r.val[first.val + step.val * l]! (w l)) ∧
      ∀ i, (∀ l < 4, i ≠ first.val + step.val * l) → r.val[i]! = x.val[i]! ⦄
  twice : ∀ {x v}, IsFour (2 ^ 27) x v → x.twice ⦃ r => IsFour (2 ^ 28) r (2 * v ·) ⦄
  times : ∀ {x y u v}, IsFour (2 ^ 32) x u → IsFour (2 ^ 27) y v → x.times y ⦃ r => IsFour (2 ^ 27 + 2 ^ 8) r fun l => u l * v l ⦄
  both : ∀ {b x t u v}, IsFour b x u → IsFour (2 ^ 27 + 2 ^ 8) t v → b + 2 ^ 28 ≤ 2 ^ 32 →
    x.both t ⦃ r r' => IsFour (b + 2 ^ 28) r (fun l => u l + v l) ∧ IsFour (b + 2 ^ 28) r' fun l => u l - v l ⦄
  sums_zero : IsSums 0 zq.four.Sums.ZERO 0
  add_product : ∀ {B A A' s t x y u v}, IsSums B s t → IsFour A x u → IsFour A' y v → B + 5 * A * A' < 2 ^ 64 →
    s.add_product x y ⦃ r => IsSums (B + 5 * A * A') r fun l => t l + u l * v l ⦄
  add_small : ∀ {B A s t x u} (k : U64), IsSums B s t → IsFour A x u → k.val < 2 ^ 54 → B + 2 * A * 2 ^ 27 < 2 ^ 64 →
    s.add_small x k ⦃ r => IsSums (B + 2 * A * 2 ^ 27) r fun l => t l + (k.val : ℕ) * u l ⦄
  reduce : ∀ {B s t}, IsSums B s t → B ≤ 2 ^ 64 - 2 ^ 38 → s.reduce ⦃ r => IsFour (2 ^ 27 + 2 ^ 8) r t ⦄
  group : ∀ {v} (x : Slice zq.Zq) (out : Slice zq.four.Four), AreZ x.val v → x.length / 4 ≤ out.length → 4 * out.length + 4 ≤ Usize.max →
    zq.four.group x out ⦃ r => r.length = out.length ∧ AreFour (2 ^ 27) r.val fun g l => v.getD (4 * g + l) 0 ⦄
  products : ∀ {A A'} {u w : ℕ → ℕ → ZQ} (a b : Slice zq.four.Four), a.length ≤ 64 → a.length ≤ b.length → AreFour A a.val u →
    (∀ g < a.length, IsFour A' b.val[g]! (w g)) → A * A' ≤ 2 ^ 55 →
    zq.four.products a b ⦃ r => IsFour (2 ^ 27 + 2 ^ 8) r fun l => ∑ g ∈ range a.length, u g l * w g l ⦄
  dot : ∀ {A A' u w} (a b : Slice zq.four.Four), a.length = b.length → a.length < 2 ^ 31 → AreFour A a.val u → AreFour A' b.val w → A * A' ≤ 2 ^ 55 →
    zq.four.dot a b ⦃ r => IsZ r (∑ g ∈ range a.length, ∑ l ∈ range 4, u g l * w g l) ⦄

def Arith.Claim : Prop := Arith.Laws ∧ Quad.Laws
end Refine.GlazeLasting
