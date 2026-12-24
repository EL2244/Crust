import Refine.GraupelReshare.Statement.Unforgeable
import Refine.GraupelReshare.Statement.Hash
import Refine.Graupel.Statement.KmacGame
/-! # The terms on the PRF across resharing, at KMACXOF256

The problem is KMACXOF256 under an independent key for each name of the model's problem, or a random function, on n bytes a call.
The readers take plain bytes for keys, tags and draws, and six streams through the sampler Uniform for a point, one for each prime.
The crates' inputs reach KMACXOF256 as distinct strings, so the step costs the samplers' distance alone. Two uses under one string, a
short read or a biased sampler make it fail. The claims are for classical adversaries. No claim counts the bytes that the reductions
ask for, or takes the step to one key. As written, a value modulo Q is chosen by its residues, which the Chinese remainder theorem computes. -/
noncomputable section
namespace Refine.GraupelReshare.Kmac
open Classical Finset Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.GraupelFhe MeasureTheory
open Refine.Graupel.Hash (Stream start below parts prfAnswer)
open Refine.Graupel (ascii)
open Refine.Graupel.Kmac (ext)
open Hash (prfInput StandardPrf)
open Fips204.Keccak (kmacXof256)
variable {L : Line}

/-- The name of a key, the customization string and the input. -/
abbrev Strings (L : Line) := Name L Capsule × Bytes × Bytes
variable (L) in
/-- KMACXOF256 under independent uniform keys, or a random function, on n bytes. -/
def kmacs (n : ℕ) : Bool → Game Unit (fun _ : Strings L => Fin n → Fin 256) Bool
  | true => .on (V := fun _ : Name L Capsule => Key) (fun _ => unif Key) (pure ((), ()))
      (fun s u => (fun k => (start (kmacXof256 (List.ofFn k) s.2.2 s.2.1) n, u)) <$> call s.1) fun b _ => pure b
  | false => .on (V := fun _ : Strings L => Fin n → Fin 256) (fun _ => unif _) (pure ((), ())) (fun s u => (·, u) <$> call s)
      fun b _ => pure b
/-- The count of streams that an input reads. -/
def width : PrfIn Capsule → ℕ | .point .. => 6 | _ => 1
/-- The answer from the streams f. -/
def answer : (x : PrfIn Capsule) → (ℕ → Stream) → x.Ans
  | .base x, f => prfAnswer x (f 0)
  | .pair .., f | .tag _, f | .capsule .., f | .coinKey .., f | .stored .., f => start (f 0) 32
  | .draw _ _ .nonce _, f | .draw _ _ .bytes _, f => start (f 0) 64
  | .draw _ _ .blinds _, f => fun a b c => f 0 (432 * a.val + (16 * b.val + c.val))
  | .point .., f => epsilon fun p => ∀ i < 6, ∀ k : Fin 15400, (flat p k).val % prime i = (below (prime i) 15400 (f i) k).val
/-- The string of stream i of a call. -/
def strings (c : PrfAsk L Capsule) (i : ℕ) : Strings L := (c.1, ascii (prfInput i c.2).1, parts (prfInput i c.2).2)
/-- A program on the model's PRF, on the crates' strings. -/
def teller (n : ℕ) (B : Prog (PrfAsk L Capsule) PrfAsk.Ans Bool) : Prog (Strings L) (fun _ => Fin n → Fin 256) Bool :=
  B.via fun c => (fun v => answer c.2 fun i => if h : i < width c.2 then ext (v ⟨i, h⟩) else 0) <$>
    each (width c.2) fun i => call (strings c i)
/-- For each program with m calls the step costs m 2 ^ (-370). -/
def Step : Prop := ∀ (E : Evaluator) (L : Line) (M : Mlkem) (F : Prims E L Capsule) B m n, StandardPrf F.prf → 2 ^ 24 ≤ n → Asks B m →
  advantage (prfs (kem := M.kem) F) B ≤ advantage (kmacs L n) (teller n B) + m * (1 / 2 ^ 370) ∧ Asks (teller n B) (6 * m)
variable {E : Evaluator} (M : Mlkem) (F : Prims E L Capsule) (C : Finset (Seat L)) (moment : Moment) (A : Reshare.Adversary (kem := M.kem) F)
/-- The term outer, with its five terms on the PRF at KMACXOF256 and x for its term on the hash, for m messages. -/
def outer (n m : ℕ) (x : ℝ) : ℝ := let B := caller (kem := M.kem) F C moment A
  x + max 0 ((kems L M.kem true).chance ((toKem (kem := M.kem) F C).run B) - (kems L M.kem false).chance ((toKem (kem := M.kem) F C).run B)) +
  ∑ level ∈ {1, 2, 4, 5, 6}, (advantage (kmacs L n) (teller n ((toPrf (kem := M.kem) F C level).run B ())) + (2 ^ 14 * (m + 2) : ℕ) * (1 / 2 ^ 370))
/-- The bound boundAt, with o for the term outer. -/
def boundWith (ε : ℝ) (qH m : ℕ) (o : ℝ) : Moment → ℝ
  | .opened => bound (calls qH m) ε o (Reshare.machinery (kem := M.kem) F C A) (Reshare.core (kem := M.kem) F C A)
  | .answered => bound (calls qH m) ε o (Reshare.LastMessage.machinery (kem := M.kem) F C A)
      (2 ^ (1.21 : ℝ) * Reshare.LastMessage.core (kem := M.kem) F C A)
/-- The bounds of Unforgeable, for each deployment on the crates' PRF. -/
def Joined : Prop := ∀ (D : Deployment) (moment : Moment) (C : Finset (Seat D.L)) (ε : ℝ) (A : D.Attacker) (qH m n : ℕ),
  StandardPrf D.F.prf → 2 ^ 24 ≤ n → Fits C → 0 ≤ ε → D.E.Correct ε →
  (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) m) → let B := D.relay A
  ∃ g : Tables → ℝ, Integrable g tables ∧ (∀ W, D.forgeAt moment C A W ≤ g W) ∧ ∫ W, g W ∂tables ≤ boundWith D.M D.F C B ε qH m
    (outer D.M D.F C moment B n m (collision (kem := D.M.kem) D.F ((toCollision (kem := D.M.kem) D.F C).run B ()))) moment
end Refine.GraupelReshare.Kmac
