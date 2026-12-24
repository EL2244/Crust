import Rime.Mldsa87.Model.StampedSigning
import Rime.Mldsa87.Proof.Dealt
import Rime.Mldsa87.Proof.HashBytes.CodeSpec
import Rime.Mldsa87.Proof.ToolTvSpec
/-! # The stamped form: digits and offsets from streams of bytes

Digits and Fresh of the specification, on the 280 m and 816 bytes that they read, with its rules for a stream that
runs short. The signer on streams reads digits and offsets through these maps. The layer toValues leads from its game
after key generation to that of the signer on uniform values, by planting the value from below in a private uniform
stream. -/
noncomputable section
namespace Rime.Mldsa87.Streamed
open Finset Function Shared.Games Common Rime.Mldsa87.Stamped
variable {ρ : Row} {α : Type}

/-- The least 256 / b * b over the bases b, where / rounds down. -/
def top (ρ : Row) : ℕ := (ρ.bases.map fun b => 256 / b * b).foldr min 256
/-- The bytes below top, in order. -/
def kept (x : B (280 * ρ.m)) : Bytes := x.bytes.filter (·.val < top ρ)
/-- Digits of the specification. Zeros follow the kept bytes. A value here is the byte mod b, and Digits.poly takes b / 2
off it. -/
def digitsOf (x : B (280 * ρ.m)) : Digits ρ := fun a p => .ofNat _ (((kept x).getD (256 * a + p) 0).val % ρ.bases[a])
def words (x : B 816) : List ℕ := (List.range 403).map fun i => le (B.slice (10 + 2 * i) 2 x)
def place (signs : ℕ) (s : List ℕ × (ℕ → SignType)) (e : ℕ) : List ℕ × (ℕ → SignType) :=
  let js := s.1.dropWhile (1712 + e < ·); let j := js.headD (1712 + e)
  (js.tail, update (update s.2 (1712 + e) (s.2 j)) j (if signs.testBit e then -1 else 1))
/-- Fresh of the specification. -/
def spread (x : B 816) : Vec 7 SignType :=
  let y := ((List.range 80).foldl (place (le (B.take 10 x))) ((words x).map (· % 2048), fun _ => 0)).2; fun p => y p
/-- The same as a value of Offsets. Facts shows that the second branch is never taken. -/
def offsetOf (x : B 816) : Offsets := if h : #{p | spread x p ≠ 0} = 80 then ⟨spread x, h⟩ else Classical.arbitrary _
def count (ok : ℕ → α → Bool) : ℕ → List α → ℕ
  | k, [] => k
  | k, v :: l => count ok (if ok k v then k + 1 else k) l
def fits (e v : ℕ) : Bool := e < 80 ∧ v % 2048 ≤ 1712 + e

def reset (ok : ℕ → α → Bool) (new : ℕ → α → α) : ℕ → List α → List α
  | _, [] => []
  | k, v :: l => if ok k v then new k v :: reset ok new (k + 1) l else v :: reset ok new k l
/-- The stream u, with the residue of each of its first 256 m kept bytes, modulo the base of its column, set to the digit. -/
def plantDigits (d : Digits ρ) (u : B (280 * ρ.m)) : B (280 * ρ.m) :=
  let l := reset (fun _ v => v.val < top ρ) (fun k v => if h : k / 256 < ρ.m then
    .ofNat 256 (v.val / ρ.bases[k / 256] * ρ.bases[k / 256] + d ⟨k / 256, h⟩ (.ofNat 256 k)) else v) 0 u.bytes
  fun i => l.getD i 0
def undo (r : ℕ → ℕ) : ℕ → (ℕ → SignType) → List (ℕ × Bool)
  | 0, _ => []
  | e + 1, y => let j := ((List.range (1713 + e)).filter (y · ≠ 0)).getD (r e) 0
    undo r e (update y j (y (1712 + e))) ++ [(j, decide (y j = -1))]
abbrev Ranks := (e : Fin 80) → Fin (e + 1)
/-- A stream whose signs and accepted numbers are set to give the offset y. -/
def plantOffset (y : Offsets) (z : B 816 × Ranks) : B 816 :=
  let u := undo (fun e => if h : e < 80 then z.2 ⟨e, h⟩ else 0) 80 fun p => if h : p < 1792 then y.1 ⟨p, h⟩ else 0
  let l := bitPack 1 (fun e : Fin 80 => (u.getD e (0, false)).2.toNat) ++
    (reset fits (fun e v => v / 2048 * 2048 + (u.getD e (0, false)).1) 0 (words z.1)).flatMap Encoding.le16
  fun i => l.getD i 0

section
variable {G : Setting}
/-- New answers for the inputs of a signer, a map back to its answers, the answers that run short, and a way to plant an
answer in a private value. -/
structure Streams (T : Signer G) where
  (A : T.P → Type) (law : (x : T.P) → PMF (A x)) (read : (x : T.P) → A x → T.A x) (short : (x : T.P) → Set (A x))
  (Z : T.P → Type) (side : (x : T.P) → PMF (Z x)) (plant : (x : T.P) → T.A x → Z x → A x)
variable {T : Signer G} (S : Streams T)
def Streams.route : (z : Ask G T.P) → Prog (Ask G T.P) (Ask.Reply S.A) (z.Reply T.A)
  | .h x => S.read x <$> call (Ask.h x) | .f y => call (Ask.f y) | .own u => call (Ask.own u) | .pair j u => call (Ask.pair j u)
/-- The signer with the new answers, read through the map. -/
abbrev Streams.signer : Signer G :=
  ⟨T.P, S.A, S.law, T.Req, T.Rep, T.Link, T.empty, fun g a room x s => (T.step g a room x s).via S.route, T.Released⟩
/-- The layer into the game for the signer on values. -/
def Streams.toValues : Layer (Dealt.Input G) (Dealt.Call.Reply (T := S.signer)) Dealt.Output (Dealt.Input G)
    (Dealt.Call.Reply (T := T)) Dealt.Output where
  σ := Unit
  Z := T.P
  V := S.Z
  ν := S.side
  first i := pure (i, ())
  host
    | .s x, s => .ask (.inl (.s x)) fun a => .ask (.inr x) fun z => .ret (S.plant x a z, s)
    | .f y, s => .ask (.inl (.f y)) fun a => .ret (a, s)
    | .tries, s => .ask (.inl .tries) fun a => .ret (a, s)
    | .deal img, s => .ask (.inl (.deal img)) fun a => .ret (a, s)
    | .load i E k, s => .ask (.inl (.load i E k)) fun a => .ret (a, s)
    | .name gid vs, s => .ask (.inl (.name gid vs)) fun a => .ret (a, s)
    | .request i l free x, s => .ask (.inl (.request i l free x)) fun a => .ret (a, s)
  last o _ := pure o
/-- A planted answer has the law of the new answers, it reads back unless it runs short, and that has a chance of at most
μ. -/
structure Streams.Sound (μ : ℝ) : Prop where
  law : ∀ x, ((T.law x).bind fun a => (S.side x).map (S.plant x a)) = S.law x
  back : ∀ x a z, S.plant x a z ∉ S.short x → S.read x (S.plant x a z) = a
  rare : ∀ x, (S.law x).toOuterMeasure (S.short x) ≤ .ofReal μ
end

variable {W : World ρ.n}
abbrev Ans : Stamped.Point ρ W → Type
  | .digits .. => B (280 * ρ.m) | .offset .. => B 816 | .commit .. => Dig × Dig
  | .handle _ | .token .. | .nonce .. | .stamp .. | .session .. | .challenges .. | .coin .. | .mask .. => Dig
abbrev Side : Stamped.Point ρ W → Type
  | .digits .. => B (280 * ρ.m) | .offset .. => B 816 × Ranks
  | .commit .. | .handle _ | .token .. | .nonce .. | .stamp .. | .session .. | .challenges .. | .coin .. | .mask .. => Unit
variable (ρ W)
/-- The streams of the stamped form. -/
def flows : Streams (Stamped.signer ρ W) where
  A := Ans
  law | .digits .. | .offset .. | .commit .. | .handle _ | .token .. | .nonce .. | .stamp .. | .session .. | .challenges .. | .coin .. | .mask .. => unif _
  read
    | .digits .., o => digitsOf o | .offset .., o => offsetOf o
    | .commit .., o | .handle _, o | .token .., o | .nonce .., o | .stamp .., o | .session .., o | .challenges .., o | .coin .., o | .mask .., o => o
  short
    | .digits .. => {o | (kept o).length < 256 * ρ.m} | .offset .. => {o | count fits 0 (words o) < 80}
    | .commit .. | .handle _ | .token .. | .nonce .. | .stamp .. | .session .. | .challenges .. | .coin .. | .mask .. => ∅
  Z := Side
  side | .digits .. | .offset .. | .commit .. | .handle _ | .token .. | .nonce .. | .stamp .. | .session .. | .challenges .. | .coin .. | .mask .. => unif _
  plant
    | .digits .., a, z => plantDigits a z | .offset .., a, z => plantOffset a z
    | .commit .., a, _ | .handle _, a, _ | .token .., a, _ | .nonce .., a, _ | .stamp .., a, _ | .session .., a, _ | .challenges .., a, _
    | .coin .., a, _ | .mask .., a, _ => a
/-- The stamped signer on streams. -/
abbrev signer := (flows ρ W).signer
/-- The bases are odd and share the value 256 / b * b, of 251 or more, and there are at least 24 columns. -/
def Bases (ρ : Row) : Prop := (∀ b ∈ ρ.bases, b % 2 = 1 ∧ 256 / b * b = top ρ) ∧ 251 ≤ top ρ ∧ 24 ≤ ρ.m
/-- Each output of Fresh has 80 nonzero entries. At each row that meets Bases, the streams are sound at 2^-600, and each
value read from a uniform stream is within 2^-600 of uniform. -/
def Facts : Prop := (∀ x, #{p | spread x p ≠ 0} = 80) ∧ ∀ (ρ : Row) (W : World ρ.n), Bases ρ →
  (flows ρ W).Sound (1 / 2 ^ 600) ∧
  ∀ x, tv (((flows ρ W).law x).map ((flows ρ W).read x)) x.law ≤ .ofReal (1 / 2 ^ 600)
end Rime.Mldsa87.Streamed
