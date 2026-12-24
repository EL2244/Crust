import Refine.MoulinUnaided.Statement.Runs
import Refine.MoulinUnaided.Statement.Dealing
import MoulinUnaided.Statement.Outputs
/-! # Outputs and dealing are the model's

What the sessions keep of a program is what MoulinUnaided.Joined hands the scheme. The dealing on values and its test are those
of Moulin.Engine. The encryption of dealt points and the law of the drawn coefficients stay outside. -/
noncomputable section
namespace Refine.MoulinUnaided.Runs
open Classical Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Wire Finset
open _root_.MoulinUnaided.Layout (Kind kindOf placing)
open _root_.Moulin.Engine (Rounds Results Setup Scene said OnePolynomial)
open _root_.MoulinUnaided.Joined (Job keyingOf pubOf dealtOf Live)

/-- The rounds end with the results o on some replies. -/
def Reaches {G : Setup} : Rounds G (Option Results) → Results → Prop
  | .done x, o => x = some o
  | .step _ _ _ next, o => ∃ y, Reaches (next y) o
/-- A party's points, by the model's places. -/
def dealt (x : Points) : Moulin.Engine.Dealt := (fun p => x.1 (finSumFinEquiv (m := 5895) (n := 6) p), x.2)
/-- What a holder keeps of a run of the task t is what MoulinUnaided.Joined hands the scheme: its shares, and its points x with the
opened difference of key generation. The scheme adds the public sums D and dq to them later. -/
def Outputs : Prop := ∀ Z C R (t : Job Z C R) G r c g h o, Reaches (rounds (kindOf t) G r c g) o →
  let sh := told o; let f := kept h o
  let Keeps (y : KeyKept) := y.1 = keyingOf h.least t sh f ∧
    ∀ x : Points, (Wire.authOf (List.ofFn x.1) + y.2, wideOf x.2) = dealtOf t sh (dealt x)
  match t.kind with
  | .make _ => Keeps (madeOf h o)
  | .hand .. => Keeps (movedOf h o)
  | .batch _ _ _ K => let b := batchOf h o (K / 4); let m := Joined.batchOf h.least t sh f
    b.1.batch.1 = m.1 ∧ b.1.batch.2.1 = m.2.1 ∧ (∀ a, a ∈ b.2 ↔ Live t sh a) ∧
      ∀ a ∈ b.2, b.1.batch.2.2 a = m.2.2 a ∧ b.1.pub a = pubOf t sh a
/-- The parameter set and its row follow the number of signers as in the model. A key session has the same rounds under
both rows, and the model takes the large one. -/
def Sizes : Prop := sizeFor = Joined.sizeOf ∧ row = Joined.rowOf ∧
  ∀ (G : Setup) (k : Kind) s, k.Deals → rounds k G (row s) = rounds k G (row .large)
/-- The coefficient of degree e + 1 that the stream f gives a polynomial of degree below t. -/
def higher (m w t : ℕ) (f : Stream) (e : Fin 127) : Fin w → ZMod m := (draw m w ((afterDraw m w)^[t - 2 - e] f)).getD 0
/-- A signer deals its shares of the model's masks, and what it deals to receiver i is the model's dealing. -/
def Dealing [Ext] : Prop := ∀ (G : Setup) (D : Scene G) j ρ k r dst ω read why keep (a b : List Fp) least wide n f f' p p',
  k.Valid → k.Deals → D.L = (placing k).layout k r dst → D.t.to = some ρ → G.t ρ ≤ 128 →
  a.length = 16384 * k.cts →
  shareOut ((keyRun (ω := ω) G k read r why keep).masks a least) (G.t ρ) n f = .ok p → shareOut (fun i => (wide i : Fq)) (G.t ρ) n f' = .ok p' →
  ∀ i, 1 ≤ G.point i → G.point i ≤ n → dealt (p (G.point i - 1), p' (G.point i - 1)) =
    D.dealing j (fun v => (a ++ b).getD (place k v) 0)
      (fun e x => higher P 5901 (G.t ρ) f e (finSumFinEquiv (m := 5895) (n := 6) x), higher q 1301 (G.t ρ) f', wide) (some i)
/-- The weights of the test are the draws from the streams of toss 4. A receiver lists the model's six sums, and the test
on the lists of the points 1 to n is the model's. -/
def Testing : Prop :=
  (∀ O t (g : Moulin.Engine.Coin), dealWeights O t = .ok (List.ofFn g) ↔ ∀ l, draw P 5895 (t.stream O (l.val + 1) 0) = some (g l)) ∧
  (∀ O t x (g : Moulin.Engine.Coin), dealWeights O t = .ok (List.ofFn g) →
    testValues O t x = .ok (packMod (List.ofFn (said g (dealt x))))) ∧
  ∀ (G : Setup) ρ (l : Landed) n, (l.values P 0).length = 6 → (l.listed P 1).length = 6 * n → (G.on ρ).image G.point = Icc 1 n →
    (testDegree l (G.t ρ) = .ok () ↔ OnePolynomial ρ (fun k => (l.values P 0).getD k 0)
      fun i k => (l.listed P 1).getD (6 * (G.point i - 1) + k) 0)
end Refine.MoulinUnaided.Runs
