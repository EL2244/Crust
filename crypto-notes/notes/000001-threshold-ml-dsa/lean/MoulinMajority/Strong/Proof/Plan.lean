import MoulinMajority.Strong.Reduction
import MoulinMajority.Proof.KeyOnly.Top
/-! # The games between the ideal signer and the solvers, and the steps -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Finset Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt)
open Moulin.Proof.Chain (Cover rate one eCell)
variable (C : Caps)

/-- The point that each opened attempt picked, and the points of released attempts. -/
structure Book where (opened : ℕ × Fin 4 → Option Bytes) (released : List Bytes)
def Book.empty : Book := ⟨fun _ => none, []⟩
/-- What a call and its reply add, read in the state s after the call. -/
def Book.note (B : Book) (s : Chain.State) : (x : Reduction.Ask) → x.Reply → Book
  | .use (.commit no i _ W), some w => { B with opened := update B.opened (no, i) <| match (s.tries.get no i).map Attempt.stage with
      | some (.opened mu _ (some p)) => some (point s.A mu (enc' 14 (w + W)) p.k)
      | _ => none }
  | .use (.release no i), some (some _) => { B with released := (B.opened (no, i)).toList ++ B.released }
  | _, _ => B
/-- All signatures of the cut list verify, and the point of one of them meets E. -/
def someAt (E : Bytes → Prop) (o : Many) (s : Chain.State) : P Bool := s.named.elim (pure false) fun n => do
  let ok ← (o.2.take (C.opens + 1)).mapM (KeyOnly.accepts (Chain.read s.set) 55 (s.pk n.2) o.1)
  let l ← marked C s.set (s.pk n.2) o
  pure (decide ((∀ v ∈ ok, v) ∧ ∃ x ∈ l, E x.2))
/-- The first simulator, which writes at all 16 points, with the book. -/
def booked : Game Mat Reduction.Ask.Reply Many := .on (fun _ : Bytes => unif Out)
  ((fun y => (y.1, y.2, Book.empty)) <$> KeyOnly.start)
  (fun x (σ : Chain.State × Book) => (fun y => (y.1, y.2, σ.2.note y.2 x y.1)) <$> reply (simulate C) x σ.1)
  fun o σ => (· && decide (∀ n ∈ σ.1.named, Chain.Good n.1 σ.1.A)) <$> someAt C (· ∉ σ.2.released) o σ.1
/-- The simulator with one write. -/
def spared : Game Mat Reduction.Ask.Reply Many := .on (fun _ : Bytes => unif Out) KeyOnly.start (reply (sparse C))
  fun o s => someAt C (s.set · = none) o s

/-- A uniform stream gives a challenge that fails the filter with chance at most 0.9401. -/
def Passing : Prop := (unif Out).toOuterMeasure {o | ¬ Filter (sampleInBall o)} ≤ .ofReal 0.9401
/-- The search for a passing value fails with chance at most 2^-360. -/
def Seeks : Prop := Pr ((· = none) <$> seek (fun _ => none) 4096) ≤ 1 / 2 ^ 360
def Rate : Prop := ∀ (cls : Moulin.Proof.Class) v, rate cls.row v ≤ 0.607
def Splits : Prop := ∀ C B, (idealGame C).chance B ≤ ∑ κ ∈ range C.keys, (idealGame (one C)).chance ((oneKey C κ).run B)
/-- Two callers of the first game, with no bound on their work, which hand in a key just when the list wins in one of the two ways. -/
def Wraps : Prop := ∃ fresh twice : Caps → Caller → IdealSigner.Caller, ∀ C B,
  (idealGame (one C)).chance B ≤ (IdealSigner.idealGame (one C)).chance (fresh C B) + (IdealSigner.idealGame (one C)).chance (twice C B) ∧
  (core C .first true).chance ((Reduction.keyFree C).run (fresh C B)) ≤ (booked C).chance ((keyFree C).run B) ∧
  (core C .real false).chance ((Reduction.keyFree C).run (twice C B)) ≤ World.rom.msis65 (twin C B) ∧
  ∀ (v : Gains) M, v.Bounds IdealSigner.Call.isOra B → Common.Sends IdealSigner.Call.isOra B M →
    (v.under id (8 * (C.opens + 8) * (M + 2))).Bounds IdealSigner.Call.isOra (fresh C B) ∧ Common.Sends IdealSigner.Call.isOra (fresh C B) (M + 2)
/-- From 16 writes for each attempt to one write for each attempt that will pass. -/
def Spares : Prop := Seeks → Rate → ∀ C (B : Inner) (v : Gains) M, C.opens ≤ 2 ^ 64 → v.Bounds Reduction.Ask.isOra B →
  Common.Sends Reduction.Ask.isOra B M → (∀ j ≤ 8 * (C.opens + 600) * (M + 2), let E := v.freshE 1 j C.opens (2 * eCell)
    0 ≤ E ∧ E ≤ 1 / 2 ^ 4900 ∧ v.freshX 1 j C.opens (2 * eCell) ≤ √E) →
  (booked C).chance B ≤ 2.5449 * (spared C).chance B + 1 / 2 ^ 290
/-- A valid signature at an unwritten point is a key-only forgery. -/
def Ends : Prop := ∀ C (B : Caller) (v : Gains) M, v.Bounds Reduction.Ask.isOra ((keyFree C).run B) →
  Common.Sends Reduction.Ask.isOra ((keyFree C).run B) M → (spared C).chance ((keyFree C).run B) ≤
    (1 + 1 / 2 ^ 180) * KeyOnly.nma (forger C B) + max 0 (v.search 1 (8 * (C.opens + 600) * (M + 2)) (1 / 2 ^ 512))
end MoulinMajority.Strong
