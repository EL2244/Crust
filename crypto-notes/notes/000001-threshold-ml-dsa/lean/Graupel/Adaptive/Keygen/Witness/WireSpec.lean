import Graupel.Adaptive.Keygen.Statement.Wired
import Graupel.Keygen.Links.Witness.Spec
import Graupel.Adaptive.Keygen.Witness.Spec
/-! # Rounds 23 to 32 on real messages with falls: a store is reached, the game is won, and a fall opens the streams

The coordinator relays true sums, and no test on loading is run. It lets parties fall by a schedule, from round 23 on, and it plays
each fallen party by the party's own code, on the state that the fall showed and on looks at its streams. No party falls between its
commitment and its opening, where the coordinator would have to form the opening again. No claim shows that the stored key signs,
and no control cuts a test in this game. No run has a fall before round 23 or a named key, and Opens needs no order. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names View)
open Graupel.Keygen.Links (Tools Seat Order Part Peer Lines)
open Graupel.Keygen.Whole.Control (rate)
variable (Λ : Tools) (T N : ℕ) {E : Evaluator} (F : Primitives E) (when : Party → ℕ)

/-! ## The coordinator -/
abbrev Player := Prog (Call Λ T N F ⊕ Names) (Tamper.Named (Call.Ans Λ T N F) Names)
def ask (x : Call Λ T N F) : Player Λ T N F x.Ans := call (Sum.inl x)
/-- The oracles, G and the streams, as far as the coordinator may read them. -/
def seeing : (z : Cell Λ) → Player Λ T N F z.Ans
  | .inl (.inl z) => ask Λ T N F (.move (.oracle z)) | .inl (.inr z) => ask Λ T N F (.stream z) | .inr (.inl x) => ask Λ T N F (.hash x)
  | .inr (.inr z) => (·.getD (Tools.Secret.dist Λ z).support_nonempty.some) <$> ask Λ T N F (.look z)
/-- For each fallen party, its state in key generation, a key store for it, and the secrets that its fall showed. -/
abbrev Board := Party → Option (Seat Λ × Store Λ × Secrets)
/-- Party j falls before the replies to round when j. Round 32 comes after the store. -/
def falls (ι : ℕ) (b : Board Λ) : Player Λ T N F (Board Λ) := each 128 fun j => if when j ≠ ι ∨ N ≤ j.val then pure (b j) else
  (·.map fun y => (y.1, (⟨default, 0, fun _ => if y.1.round < 30 then none else some (y.1.vow, y.1.opening)⟩, fun _ => ∅),
    y.2.1.secrets)) <$> ask Λ T N F (.fall j)
def falling : Finset Party := {j | j.val < N ∧ 23 ≤ when j ∧ when j ≤ 32}
/-- An order to party i, or a step of its code. -/
def order (b : Board Λ) (i : Party) (o : Order Λ) : Player Λ T N F (Keygen.Links.Message × Option (Seat Λ × Store Λ × Secrets)) :=
  (b i).elim ((·.getD {}, none) <$> ask Λ T N F (.order i o)) fun y => (fun r => (r.1.1.getD {}, some (r.1.2.2, r.2, y.2.2))) <$>
    running N (seeing Λ T N F) ∅ (y.1.step T N (fun _ => True) o) y.2.1
/-- The parts so far, the last messages and the fallen parties. -/
abbrev Stand := List Part × (Party → Keygen.Links.Message) × Board Λ
def turn (y : Stand Λ) (ι : ℕ) : Player Λ T N F (Stand Λ) := do
  let b ← falls Λ T N F when ι y.2.2; let p := Keygen.Links.Control.sums ι y.2.1
  (fun r => (y.1 ++ [p], fun i => (r i).1, fun i => (r i).2)) <$>
    each 128 fun i => order Λ T N F b i (.reply p (fun j => (y.2.1 j).sealed i) fun j => (y.2.1 j).tags i)
def relay : Player Λ T N F (List Part × Board Λ) := do
  let _ ← call (Sum.inr 0)
  let m ← each 128 fun i => order Λ T N F (fun _ => none) i (.begin default [] default 0)
  let y ← (List.range' 23 9).foldlM (turn Λ T N F when) ([], fun i => (m i).1, fun _ => none)
  (y.1, ·) <$> falls Λ T N F when 32 y.2.2
def asks {α : Type} (p : Keygen.Whole.Code α) : Player Λ T N F α :=
  p.via fun | .inl z => ask Λ T N F (.move (.oracle (.inl z))) | .inr z => ask Λ T N F (.stream z)
/-- A run, and then a signature under a short vector that a search with unbounded time finds. -/
def forging (msg : Bytes) : Adversary Λ T N F := fun _ => do
  let l := (← relay Λ T N F when).1
  let v ← l.zipIdx.foldlM (fun v y => asks Λ T N F ((v.take (23 + y.2) (y.1.reply 0 0 0 0 0)).getD (pure v))) View.start
  (⟨⟨v.table.pk, committee T N⟩, msg, ·⟩) <$> asks Λ T N F
    (Keygen.Whole.onOracle (Reuse.signZero v.table.pk msg (epsilon (Graupel.Control.Opens v.table.pk))))

/-! ## Claims -/
/-- The chance that p ends with a true statement on its result and the last state. -/
def reach {α : Type} (p : Player Λ T N F α) (test : α → Stage Λ T N F → Prop) : ℝ := (Env.random (Cell.law Λ)).Pr <|
  (fun r => test r.1 r.2) <$> p.serve (answer Λ T N (fun _ => True) F) (false, Seat.blank, (⟨default, 0, fun _ => none⟩, fun _ => ∅),
    ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])
def Each (p : ∀ (_ : Tools) (_ _ : ℕ) (E : Evaluator), Primitives E → (Party → ℕ) → Prop) : Prop :=
  ∀ Λ T N E F when, 2 ≤ T → T ≤ N → N ≤ 128 → (∀ j, when j ≠ 30) → #(falling N when) < T → p Λ T N E F when
/-- All falls are served and all other parties store. A fall after the store shows keys that looks at the streams give again. -/
def Ends : Prop := Each fun Λ T N _ F when => rate T N ∅ (·.bit = 1) ≤ reach Λ T N F (do
    let b := (← relay Λ T N F when).2
    (fun x : Party → Party → Option Lines => (b, x)) <$> each 128 fun j => each 128 fun i =>
      ask Λ T N F (.look (.inl ((default, min j i, max j i), min j i, max j i, .stored default))))
  fun r s => fallen T N F s.2.2.2.1 = falling N when ∧ (∀ i : Party, i.val < N → i ∉ falling N when → (s.2.1 i).round = 32) ∧
    ∀ j, j.val < N → when j = 32 → ∃ y ∈ r.1 j, ∀ i, Peer N j i → ∃ x ∈ r.2 j i, y.2.2.keys i = x.2.2
/-- The forger with unbounded time wins after such a run, at each count. -/
def Won : Prop := Each fun Λ T N _ F when => ∀ c msg, rate T N ∅ (·.bit = 1) ≤ forge Λ T N (fun _ => True) F c (forging Λ T N F when msg)
/-- A stream of party a is refused before its fall and shown after it. -/
def Opens : Prop := ∀ Λ T N (E : Evaluator) (F : Primitives E) (a : Party) z, 2 ≤ T → a.val < N → ¬ Shown ∅ z → Shown {a} z → reach Λ T N F (do
    let x ← ask Λ T N F (.look z); let f ← ask Λ T N F (.fall a); let y ← ask Λ T N F (.look z)
    pure (x = none ∧ f.isSome ∧ y.isSome)) (fun r _ => r) = 1
def Claims : Prop := Ends ∧ Won ∧ Opens
end Graupel.Adaptive.Keygen.Wire.Control
