import Refine.Glaze.Statement.GamePrograms
import Glaze.Game.Statement.Streams
/-! # The streams of the code as the typed streams of the game

Glaze.Game.Statement.Streams reads private values from typed oracles at a seed. Here each answer is read from a stream
of bytes, laid out as the code reads it at the argument's level 192, and on uniform bytes it has the law that the game asks.
No claim here joins this layout to the steps. -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical MeasureTheory
open Common (Bytes Pair Mat)
open Fips204 (R Rq)
open Mldsa (read)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

/-- The first word of 24 bytes that the normal value keeps. -/
def word : Flow → ℕ → Option (Word 192 × ℕ) := firstKept 24 fun b =>
  if number b % 2 ^ 191 < 2 ^ 96 then none else some (Fin.ofNat _ (number b))
/-- The words of a direction, and its two indices. -/
def fixing (f : Flow) (i : ℕ) : Option (Streams.Fixing × ℕ) := (draws (word f) 257 i).map fun (z, j) =>
  ((fun t => z[t.val]!, (number (read f j 8) : ℕ), (number (read f (j + 8) 8) : ℕ)), j + 16)
/-- The w bytes from place i, and n such strings in a row. -/
def string (w : ℕ) (f : Flow) (i : ℕ) (m : Fin w) : Fin 256 := f (i + m)
def strings (n w : ℕ) (f : Flow) (i : ℕ) (k : Fin n) : Fin w → Fin 256 := string w f (i + w * k)
/-- The stream of Pool1, for B blocks and n attempts, with salts of 24 bytes. -/
def pooled (B n : ℕ) (f : Flow) (i : ℕ) : Option (((Fin n → Streams.Fixing) × (Fin B → B32) × (Fin n → B24) × (Fin 2 → B32)) × ℕ) :=
  (draws (fixing f) n i).map fun (x, j) =>
    ((fun k => x.getD k 0, strings B 32 f j, strings n 24 f (j + 32 * B), strings 2 32 f (j + 32 * B + 24 * n)), j + 32 * B + 24 * n + 64)

variable (ρ : Row) (Δ : Dealer ρ) (rules : JointTest.Rules) (heavy) (shape : Shape)
/-- The sampler of latent and nonce, on the game's matrix, rest, entry and twist. -/
def sampler (A : Mat) (x : Pair) (p : Entry × (Fin 257 → ℤ)) (w : Twist .spec) (f : Flow) (i : ℕ) :
    Option (((ℤ × ℤ × (Fin 257 → ℤ)) × Pair) × ℕ) :=
  let t : Nonce.Rest := ⟨.ofFn fun k : Fin 11 => .ofFn (Spec.poly (Spec.flat x) k), ρ.D, (shape x p.1.κ).1, (shape x p.1.κ).2,
    Spec.variance ρ false, Spec.variance ρ true, Spec.variance ρ true⟩
  let r : Rot := ⟨.ofFn fun k => (List.ofFn (Spec.mirror w.word k)).drop k, [], .ofFn (Spec.sign w.word), []⟩
  (committing t (.ofFn fun a => .ofFn fun b => Fips204.ntt (.ofFn (A a b))) ⟨.ofFn p.2, .ofFn p.1.a, p.1.j.val, p.1.j'.val⟩
    (w.shift.val, w.shift'.val) r f i).map fun (y, j) => ((((y.1.rho + 2 ^ 53) / 2 ^ 54, y.1.rho, fn y.1.g), pairOf y.2.y), j)
/-- The stream of Commit: the seed of the pad, and then each attempt that has an entry and a twist. -/
def committed {n : ℕ} (A : Mat) (x : Pair) (q : Fin n → Option ((Entry × (Fin 257 → ℤ)) × Twist .spec)) (f : Flow) (i : ℕ) :
    Option ((B32 × (Fin n → Option ((ℤ × ℤ × (Fin 257 → ℤ)) × Pair))) × ℕ) :=
  ((List.ofFn q).foldlM (fun (d : List _ × ℕ) y => (Option.elim y (some (none, d.2)) fun y =>
      (sampler ρ shape A x y.1 y.2 f d.2).map fun z => (some z.1, z.2)).map fun z => (d.1 ++ [z.1], z.2)) ([], i + 32)).map fun d =>
    ((string 32 f i, fun k => d.1.getD k none), d.2)
/-- The law of what S reads from a stream that begins with the tape and goes on with uniform bytes. -/
def beyond {α : Type} [Inhabited α] {L : ℕ} (S : Flow → ℕ → Option (α × ℕ)) (tape : Fin L → Fin 256) : PMF α :=
  let m (v : α) := flows {f | ∃ j, S (fun n => if h : n < L then tape ⟨n, h⟩ else f n) 0 = some (v, j)}
  if h : HasSum m 1 then ⟨m, h⟩ else PMF.pure default
/-- The tape of Commit is the first L bytes of its stream. -/
def tapes (L : ℕ) : Tapes (Γ := ⟨ρ, .spec, Δ, rules, heavy⟩) (routine ρ shape).draws where
  Tape := Fin L → Fin 256
  law := Common.unif _
  read A x q := beyond (committed ρ shape A x q)

/-- **The reader of the tape is fair**, at each row and length. If the draws end within the tape, it gives their values alone. -/
def Fair : Prop := ∀ ρ Δ rules heavy shape L, Listed ρ → (tapes ρ Δ rules heavy shape L).Fair ∧
  ∀ A x q (f : Flow) v, ∀ j ≤ L, committed ρ shape A x q f 0 = some (v, j) →
    (tapes ρ Δ rules heavy shape L).read A x q (fun n => f n) = PMF.pure v
/-- **On uniform bytes the streams have the laws of the game's oracles** for Pool1, Pool5, Commit and Score. -/
def Typed : Prop := ∀ ρ Δ rules heavy shape L, let N := tapes ρ Δ rules heavy shape L
  (∀ seed pool i B, HasLaw (pooled B (B * ρ.K)) id (Streams.law N (.pool seed pool i B))) ∧
  (∀ seed pool i, HasLaw (fun f j => some (string 32 f j, j + 32)) id (Streams.law N (.salt seed pool i))) ∧
  (∀ seed b, HasLaw (fun f j => some (string L f j, j + L)) id (Streams.law N (.commit seed b))) ∧
  ∀ seed b, HasLaw (fun f j => draws (word f) ρ.K j) (fun x (k : Fin ρ.K) => x.getD k 0) (Streams.law N (.score seed b))

/-- **The samplers of the code read these values.** The normal value and the fixed values are functions of the kept words, and
latent and nonce are those of sampler. -/
def Reading : Prop := ∀ shape, (∀ f i, Normal.standard f i = (word f i).map fun y => ((series shape).normal y.1, y.2)) ∧
  (∀ f i, Sample.fix f i = (fixing f i).map fun y => let a := Sample.direction (List.ofFn fun t => (series shape).normal (y.1.1 t))
    (⟨a, a.map (roundedUp · 68), y.1.2.1.val, y.1.2.2.val⟩, y.2)) ∧
  ∀ ρ t A x (e : Entry) a (w : Twist .spec) r (fixed : Fixed) (k : Common.KeyOnly.Public), Holding ρ t x →
    shape x e.κ = (t.inverse, t.phi) → SameMatrix A k → Turns r w.word → fixed.direction = List.ofFn a → fixed.j = e.j.val →
    fixed.j' = e.j'.val → ∀ f i, sampler ρ shape k.1.2 x (e, a) w f i = (committing t A fixed (w.shift.val, w.shift'.val) r f i).map
      fun y => ((((y.1.1.rho + 2 ^ 53) / 2 ^ 54, y.1.1.rho, fn y.1.1.g), pairOf y.1.2.y), y.2)

/-- A loop of tries S keeps its first value at try n + 1 with the chance (1 - P)^n times the mass of that value, where P is the
chance to keep a try. -/
def Counted {α : Type} (S : Flow → ℕ → Option (α × ℕ)) (keep : α → Prop) : Prop := ∃ p : PMF α, HasLaw S id p ∧ ∀ i n v, keep v →
  flows {f | (∀ m < n, ∃ y ∈ tried (S f) m i >>= S f, ¬ keep y.1) ∧ ∃ j, tried (S f) n i >>= S f = some (v, j)} =
    (1 - p.toOuterMeasure {y | keep y}) ^ n * p v
/-- A try of w bytes, and the loop that ends at the first kept try. -/
def Tries {α : Type} (w : ℕ) (loop : Flow → ℕ → Option (α × ℕ)) : Prop := ∃ k : Bytes → Option α, loop = firstKept w k ∧
  Counted (fun f i => some (k (read f i w), i + w)) (·.isSome)
/-- **The counts of tries**, which the crate opens. In each of the five loops the count is geometric, and at fixed arguments it
does not depend on the value. The chance to keep depends on the centre in the rounder and in step 6. -/
def Counts : Prop := Tries 24 Normal.standard ∧ (∀ c, Tries 24 (Normal.round c)) ∧ (∀ l k t, Tries (64 * ((l + k) / 2) * 136) (Nonce.draw₂ l k t)) ∧
  (∀ v, Tries (Gauss.words v 1 * 8) (Nonce.sample1 v)) ∧
  ∀ ρ t x A (k : Common.KeyOnly.Public) g, Listed ρ → Holding ρ t x → SameMatrix A k →
    Counted (Nonce.attempt t A 8184 g) fun y => Common.q - 1 ∉ Nonce.image A y.y

def OnStreams : Prop := Fair ∧ Typed ∧ Reading ∧ Counts

end Refine.Glaze.Play
