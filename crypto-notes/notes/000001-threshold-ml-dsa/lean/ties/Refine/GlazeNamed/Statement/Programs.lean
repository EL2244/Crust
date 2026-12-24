import Refine.GlazeNamed.Statement.Forms
/-! # The code's samplers and streams, at three variances

The game prints its samplers as functions of words. Here the words are read from a stream of bytes, laid out as the code reads them at the argument's level 192. -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Mat)
open Common.KeyOnly (Public)
open Fips204 (R Rq)
open Mldsa (read intProduct)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

/-- A stream that begins with these bytes. -/
def opening (b : Bytes) : Flow := fun i => b[i]!
/-- Values for kappa^-1 and phi, from a rest and a kappa. This is any function. -/
abbrev Shape := Pair → (Fin 128 → ℤ) → R × R
/-- The series of the code: the normal value and the radius at a word, the threshold of the rounder, and the values of keys. -/
def series (t : Shape) : Glaze.Game.Series where
  normal x := ((Normal.standard (opening (le 24 x)) 0).map (·.1)).getD 0
  radius s u := Normal.radius s (opening (le 8 (u / 2 ^ 64) ++ le 8 (u % 2 ^ 64))) 0
  keep c y := let r := c - roundedUp c 64 * 2 ^ 64
    Normal.chebyshev (ints tables.KEEP.val) ((2 * y * r - rounded (r * r) 64) * 2 ^ 40) / 2 ^ 48
  inverse x κ e := (t x κ).1[e]
  phi x κ e := (t x κ).2[e]
/-- The printed programs of each row at these series, with the direction as the code forms it. -/
def routine {ρ : Row} (Δ : Dealer ρ) (t : ℕ → Shape) : Routine Δ .spec :=
  { Δ.programs fun r => series (t r) with fix r z e := (Sample.direction (List.ofFn fun j => (series (t r)).normal (z j)))[e.val]! }
/-- What the nonce reads of a key: the rest x, the scale, kappa^-1 and phi, and the three variances of the row. -/
def restAt (ρ : Row) (x : Pair) (t : R × R) : Nonce.Rest := ⟨polys x, ρ.D, t.1, t.2, Spec.variance ρ 0, Spec.variance ρ 2, Spec.variance ρ 1⟩
def matrixOf (A : Mat) : Vector (Vector Rq 5) 6 := .ofFn fun a => .ofFn fun b => Fips204.ntt (.ofFn (A a b))
def cellOf (ten : Bool) : ℕ := if ten then 8184 else 4092
def inverseScale (ρ : Row) : ℤ := ln2Wide * ρ.m₀ / (9 ^ 6 * 6)
open _root_.Glaze in
/-- The values kappa^-1 and phi of keys that pass the check have the relative errors that the game asks at each root. -/
def Shape.Sharp (t : Shape) (ρ : Row) : Prop := ∀ x κ, ρ.Passes x κ → ∀ j, let K := ρ.checked x κ; let k := (value K.kappa j).re
  ‖k * value (fun e => ρ.D * (series t).inverse x κ e / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 77 ∧
  ‖(k ^ 2 * (1 + √(1 - K.load j / k ^ 2)) : ℝ) * value (fun e => ρ.D * (series t).phi x κ e / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 65
/-- **The routine of the code meets the table of precisions** at each row at which kappa^-1 and phi are sharp. -/
def Tabled : Prop := ∀ ρ (Δ : Dealer ρ) t r, Δ.row r ∈ rows → (t r).Sharp (Δ.row r) → ((routine Δ t).row r).Meets (2 ^ (-44.2 : ℝ))

/-! ## Streams -/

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
/-- The latent, and then the nonce, as Commit draws them. -/
def committing (t : Nonce.Rest) (A : Vector (Vector Rq 5) 6) (cell : ℕ) (x : Fixed) (s : ℕ × ℕ) (r : Rot) (f : Flow) (i : ℕ) :
    Option ((Latent × Nonce) × ℕ) :=
  let l := Sample.latent x s r f i
  (Nonce.build t A cell (l.1.g.take 256) f l.2).map fun y => ((l.1, y.1), y.2)
section
variable (ρ : Row) (shape : Shape)
/-- This sampler on the game's matrix, rest, entry and twist. The width of cells moves neither value. -/
def sampler (A : Mat) (x : Pair) (p : Entry × (Fin 257 → ℤ)) (w : Twist .spec) (f : Flow) (i : ℕ) :
    Option (((ℤ × ℤ × (Fin 257 → ℤ)) × Pair) × ℕ) :=
  let r : Rot := ⟨.ofFn fun k => (List.ofFn (Spec.mirror w.word k)).drop k, [], .ofFn (Spec.sign w.word), []⟩
  (committing (restAt ρ x (shape x p.1.κ)) (matrixOf A) 8184 ⟨.ofFn p.2, .ofFn p.1.a, p.1.j.val, p.1.j'.val⟩
    (w.shift.val, w.shift'.val) r f i).map fun (y, j) => ((((y.1.rho + 2 ^ 53) / 2 ^ 54, y.1.rho, fn y.1.g), pairOf y.2.y), j)
/-- The stream of Commit: the seed of the pad, and then each attempt that has an entry and a twist. -/
def committed {n : ℕ} (A : Mat) (x : Pair) (q : Fin n → Option ((Entry × (Fin 257 → ℤ)) × Twist .spec)) (f : Flow) (i : ℕ) :
    Option ((B32 × (Fin n → Option ((ℤ × ℤ × (Fin 257 → ℤ)) × Pair))) × ℕ) :=
  ((List.ofFn q).foldlM (fun (d : List _ × ℕ) y => (Option.elim y (some (none, d.2)) fun y =>
      (sampler ρ shape A x y.1 y.2 f d.2).map fun z => (some z.1, z.2)).map fun z => (d.1 ++ [z.1], z.2)) ([], i + 32)).map fun d =>
    ((string 32 f i, fun k => d.1.getD k none), d.2)
end
/-- The law of what S reads from a stream that begins with the tape and goes on with uniform bytes. -/
def beyond {α : Type} [Inhabited α] {L : ℕ} (S : Flow → ℕ → Option (α × ℕ)) (tape : Fin L → Fin 256) : PMF α :=
  let m (v : α) := flows {f | ∃ j, S (fun n => if h : n < L then tape ⟨n, h⟩ else f n) 0 = some (v, j)}
  if h : HasSum m 1 then ⟨m, h⟩ else PMF.pure default
/-- The tape of Commit is the first L bytes of its stream. -/
def tapes (ρ : Row) (Δ : Dealer ρ) (rules heavy) (shape : ℕ → Shape) (L : ℕ) : Tapes (Γ := ⟨ρ, .spec, Δ, rules, heavy⟩) (routine Δ shape).draws where
  Tape := Fin L → Fin 256
  law := Common.unif _
  read r A x _ q := beyond (committed (Δ.row r) (shape r) A x q)
/-- **The reader of the tape is fair**: on uniform bytes the code's draws at Commit (the seed of the pad, latent and nonce, with Sample1) have the laws of the game's programs. -/
def Fair : Prop := ∀ ρ (Δ : Dealer ρ) rules heavy shape L, Δ.OnRows → (tapes ρ Δ rules heavy shape L).Fair
/-- **On uniform bytes the streams have the laws of the game's oracles** for Pool1, Pool5, Commit and Score. No other stream has such a claim. -/
def Typed : Prop := ∀ ρ (Δ : Dealer ρ) rules heavy shape L, let N := tapes ρ Δ rules heavy shape L
  (∀ seed pool i B K, HasLaw (pooled B (B * K)) id (Streams.law N (.pool seed pool i B K))) ∧
  (∀ seed pool i, HasLaw (fun f j => some (string 32 f j, j + 32)) id (Streams.law N (.salt seed pool i))) ∧
  (∀ seed b, HasLaw (fun f j => some (string L f j, j + L)) id (Streams.law N (.commit seed b))) ∧
  ∀ seed b K, HasLaw (fun f j => draws (word f) K j) (fun x (k : Fin K) => x.getD k 0) (Streams.law N (.score seed b K))
/-- **The samplers of the code read these values.** The normal value and the fixed values are functions of the kept words, and draws that end within the tape read no more. -/
def Reading : Prop := (∀ shape, (∀ f i, Normal.standard f i = (word f i).map fun y => ((series shape).normal y.1, y.2)) ∧
  ∀ f i, Sample.fix f i = (fixing f i).map fun y => let a := Sample.direction (List.ofFn fun t => (series shape).normal (y.1.1 t))
    (⟨a, a.map (roundedUp · 68), y.1.2.1.val, y.1.2.2.val⟩, y.2)) ∧
  ∀ ρ (Δ : Dealer ρ) rules heavy shape L, Δ.OnRows → ∀ r A x n q (f : Flow) v, ∀ j ≤ L, committed (Δ.row r) (shape r) A x q f 0 = some (v, j) →
    (tapes ρ Δ rules heavy shape L).read r A x n q (fun m => f m) = PMF.pure v

end Refine.Glaze.Play
