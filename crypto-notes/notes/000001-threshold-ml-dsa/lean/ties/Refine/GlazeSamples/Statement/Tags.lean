import Rust.GlazeSamplesTags.Funs
import Refine.GlazeSamples.Statement.Wide
/-! # Counters, tags, keys, the column test and joined digits (section 3 of specs/glaze-lasting-samples.md)

The numbers [lt] + dt and [lk] are inputs here, and Statement/Inner holds the calls that form them. Value c n + v of a table stands at place v of column c. -/
noncomputable section
namespace Refine.GlazeSamples.Tags
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical Finset
open Glaze (F)
open MoulinUnaided.Ring (big)
open GlazeLasting (Q ZQ IsZ)
open moulin_mpc.ring.int192 (I192)

/-! ## The text -/

variable (k : Kind)
def shift (t : ℕ) : ℤ := (k.cell / 256 * (97 * t % 256) : ℕ)
def margin (rs : ℤ) : ℤ := 47 * 10 ^ 9 + 1024 * |rs|
def centre (s : ℤ) : ℤ := 2 ^ k.cut * s + 2 ^ (k.cut - 1)
/-- nb(t), in [0, Q2). -/
def shifted (x : ℤ) (t : ℕ) : ℤ := (x + shift k t) % Q2
/-- nb(t) keeps the margin from both ends of its cell. -/
def Clear (x rs : ℤ) (t : ℕ) : Prop := margin rs ≤ shifted k x t % k.cell ∧ shifted k x t % k.cell < k.cell - margin rs
/-- The least counter that clears all places of chunk j among n places. If none below 255 does, it is 255, untested, which the proof of Clears excludes on short rests. -/
def counter (n : ℕ) (x rs : ℕ → ℤ) (j : ℕ) : ℕ := ((List.range 255).find? fun t => ∀ v < n, v / 28 = j → Clear k (x v) (rs v) t).getD 255
/-- All counters, by column and then by chunk. -/
def counters (n : ℕ) (x rs : ℕ → ℤ) : List ℕ := (List.range 20).flatMap fun c => (List.range ((n + 27) / 28)).map (counter k n (fun v => x (c * n + v)) rs)
def tag (x : ℤ) (t : ℕ) : ZMod k.p := (shifted k x t / k.cell : ℤ)
def key (d s lk : ℤ) (t : ℕ) : ZMod k.p := (shifted k (d * centre k s - lk) t / k.cell : ℤ)
/-- The sum of column c in the lane with the weights w. -/
def laneSum {R : Type} [CommRing R] (n : ℕ) (w f : ℕ → R) (c : ℕ) : R := ∑ v ∈ range n, w v * f (c * n + v)
/-- Twenty values join modulo Q, and in K by coefficients. -/
def joinQ (f : ℕ → ZQ) : ZQ := ∑ c ∈ range 20, f c * 2 ^ (11 * c)
def joinK (f : ℕ → F) : Fin 5 → F := fun i => ∑ j ∈ range 4, f (4 * i.val + j) * 2 ^ (11 * j)

/-! ## The calls -/

/-- The list has n entries, and entry i reads as f i. -/
def Holds {α β : Type} (Is : α → β → Prop) (l : List α) (n : ℕ) (f : ℕ → β) : Prop := l.length = n ∧ ∀ i (h : i < l.length), Is l[i] (f i)
def IsTable {M β : Type} (Is : M → β → Prop) (t : samples.Table M) (n : ℕ) (f : ℕ → β) : Prop := t.count.val = n ∧ Holds Is t.data.val (20 * n) f
def Bigs (l : List I192) (n : ℕ) (f : ℕ → ℤ) : Prop := Holds (big · = ·) l n f
def Smalls (l : List I32) (f : ℕ → ℤ) (b : ℤ) : Prop := Holds (·.val = ·) l 20 f ∧ ∀ c < 20, |f c| ≤ b
def Lanes {M β : Type} (Is : M → β → Prop) (l : List (alloc.vec.Vec M)) (m n : ℕ) (w : ℕ → ℕ → β) : Prop := Holds (fun a u => Holds Is a.val n u) l m w

/-- **The calls at one modulus**, on up to 2^20 places and 2^16 lanes. -/
class Laws {M : Type} (I : wide.Modulus M) (k : Kind) (Is : M → ZMod k.p → Prop) : Prop where
  rounded : ∀ {n x rs} (a b : Slice I192), n ≤ 2 ^ 20 → Bigs a.val (20 * n) x → Bigs b.val n rs → (∀ i < 20 * n, |x i| < 2 ^ 190) → (∀ v < n, |rs v| < 2 ^ 150) →
    samples.rounded I a b ⦃ r => nats r.1.1.val = counters k n x rs ∧
      IsTable Is r.1.2 n (fun i => tag k (x i) (counter k n (fun v => x (i / n * n + v)) rs (i % n / 28))) ∧ Bigs r.2.val (20 * n) fun i => x i % Q2 % k.cell ⦄
  keyed : ∀ {n d lk s} (g : Slice I32) (a b : Slice I192) (t : samples.Counters), n ≤ 2 ^ 20 → Smalls g.val d 2048 → Bigs a.val (20 * n) lk → Bigs b.val n s →
    (∀ i < 20 * n, |lk i| < 2 ^ 180) → (∀ v < n, 0 ≤ s v ∧ s v < 2 ^ k.bits) → t.val.length = 20 * ((n + 27) / 28) →
    samples.keyed I g a b t ⦃ r => IsTable Is r n fun i => key k (d (i / n)) (s (i % n)) (lk i) (nats t.val)[(n + 27) / 28 * (i / n) + i % n / 28]! ⦄
  sums : ∀ {t n f m w} (l : Slice (alloc.vec.Vec M)), n ≤ 2 ^ 20 → m ≤ 2 ^ 16 → IsTable Is t n f → Lanes Is l.val m n w →
    samples.Table.sums I t l ⦃ r => Holds Is r.val (20 * m) fun i => laneSum n (w (i % m)) f (i / m) ⦄
  expected : ∀ {t n f m w d u} (l : Slice (alloc.vec.Vec M)) (g : Slice I32) (o : Slice M), n ≤ 2 ^ 20 → m ≤ 2 ^ 16 → IsTable Is t n f → Lanes Is l.val m n w →
    Smalls g.val d (2 ^ 31) → Holds Is o.val m u →
    samples.Table.expected I t l g o ⦃ r => Holds Is r.val (20 * m) fun i => laneSum n (w (i % m)) f (i / m) - d (i / m) * u (i % m) ⦄
/-- **The joins.** -/
class Joins : Prop where
  join_q : ∀ {t n f}, n ≤ 2 ^ 20 → IsTable IsZ t n f → samples.join_q t ⦃ r => Holds IsZ r.val n fun v => joinQ fun c => f (c * n + v) ⦄
  join_k : ∀ {t n} {f : ℕ → F}, n ≤ 2 ^ 20 → IsTable IsP t n f → samples.join_k t ⦃ r => Holds IsK r.val n fun v => joinK fun c => f (c * n + v) ⦄
  digit_q : ∀ {d} (g : Slice I32), Smalls g.val d (2 ^ 31) → samples.digit_q g ⦃ r => IsZ r (joinQ fun c => d c) ⦄

/-- **Key = tag + digit × value** at a place whose counter clears it. The sample commits to w on [os] with the noise er, the key reads [lk] = d [os] - [lt],
d is at most 1,024 in size and d er - dt lies within wd. The chance that it does not is no claim. -/
def Rounds : Prop := ∀ k, k = onP ∨ k = onQ → ∀ (os w er s rs lt dt d lk : ℤ) t, centre k s + rs ≡ os + k.cell * w + er [ZMOD Q2] → lk ≡ d * os - lt [ZMOD Q2] →
  |d| ≤ 1024 → |d * er - dt| ≤ 47 * 10 ^ 9 → Clear k (lt + dt) rs t → key k d s lk t = tag k (lt + dt) t + d * w
/-- **A counter exists**: on rests of size 2^(cut - 1) at most, as Commit leaves them, the counter of a chunk clears each of its places. -/
def Clears : Prop := ∀ k, k = onP ∨ k = onQ → ∀ n (x rs : ℕ → ℤ), (∀ v < n, |rs v| ≤ 2 ^ (k.cut - 1)) → ∀ v < n, Clear k (x v) (rs v) (counter k n x rs (v / 28))
/-- **True keys pass**: sums on keys less digit × opened value are the sums on tags, and joined keys are joined tags plus the joined digit × value. -/
def Passes : Prop := (∀ (R : Type) [CommRing R] n (w val tags keys : ℕ → R) c d, (∀ v < n, keys (c * n + v) = tags (c * n + v) + d * val v) →
    laneSum n w keys c - d * ∑ v ∈ range n, w v * val v = laneSum n w tags c) ∧
  (∀ (tags d : ℕ → ZQ) w, joinQ (fun c => tags c + d c * w) = joinQ tags + joinQ d * w) ∧
  ∀ (tags d : ℕ → F) w, joinK (fun c => tags c + d c * w) = joinK tags + fun i => joinK d i * w
def Claim : Prop := (∀ [Wide.Laws] (M : Type) (I : wide.Modulus M) k Is [Modulus.Laws I k Is], Laws I k Is) ∧
  (∀ [GlazeLasting.Arith.Laws], Joins) ∧ Clears ∧ Rounds ∧ Passes

end Refine.GlazeSamples.Tags
