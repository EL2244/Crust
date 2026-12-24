import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Estimates.Repair.Proof.ExpandA.Spec
import Rime.Estimates.Repair.Statement.Claims
import Rime.Estimates.Repair.Statement.Identity
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
/-! # Keys from seeds and repair: the right sides with hedged identity keys

The right sides are those of the game with the specification's checks, with each sum of terms euf replaced by the sum
of prices at the hedged advantage of the forger. δ bounds the chance that the signer of identity keys gives up, and d
is the signature that a forger returns when it has none. -/
open Rime.Estimates.Repair.Bound Rime.Estimates.Repair.Still.Identity Rime.Estimates.Repair.Whole Rime.Estimates.Repair.Wide
noncomputable section
namespace Rime.Estimates.Repair.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Moves
open Rime.Identity (hedged)
open Rime.Estimates.Bound (Choice)
variable {G : Setting}
/-- The price of the step for an adversary with N moves. Below the layer of repair it makes at most 2 (N + 2) moves, so δ
counts 2 N + 8 times. -/
def price (G : Setting) (w : ℕ) (v : Gains) (N : ℕ) (δ x : ℝ) : ℝ :=
  Still.Identity.price G w (v.under id ((8 * G.n + 16) * (N + 2))) (2 * (N + 2)) δ x
/-- The bound on key generation below the layer of repair, with e for the identity keys. -/
def below (S : Still.Keygen.Solvers) (T : Signer G) (c : Win) (U : PieceSet G) (dl : Party G) (w : ℕ) (A : Still.Attacker T)
    (v : Gains) (N : ℕ) (x : ℕ → ℝ) (e : ℝ) : ℝ := let n := Still.Keygen.calls G w N; let m := Still.Keygen.calls G w n
  v.collide 1 n (1 / 2 ^ 512) + e + ∑ r ∈ range G.W.qG, S.run T c U dl A (v.under id n) n m r (x r)
    + (√((G.W.qRun * n : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id n).hideE 1 m (G.W.qRun / 2 ^ 512)
      + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id n).hideX 1 m (G.W.qRun / 2 ^ 512)) ^ 2
variable [M : Caps] (T : Signer G)
/-- The hedged forger of party i's identity key, from key generation and repair. -/
def forger (i : HonestParty G) (d : G.W.identity.Sig) (A : Attacker T) := Still.Identity.forger false T i d ((toStill T).run A)
/-- The hedged forger of party i's identity key, from the check of recovery data against the heads. -/
def forgerHeads (i : HonestParty G) (d : G.W.identity.Sig) (A : Attacker T) :=
  Still.Identity.forger true T i d ((moves 0 T).run ((Whole.toRec T).run A))
/-- The bound on key generation and repair, with e for the identity keys, given the chance x r after key generation in run
r. -/
def keyed (S : Solvers) (c : Win) (U : PieceSet G) (dl : Party G) (w : ℕ) (A : Attacker T) (v : Gains) (N : ℕ) (x : ℕ → ℝ) (e : ℝ) : ℝ :=
  let n := calls G w N; let B := (S.toLasting T c).run A
  (√(below S.low T c U dl w ((toStill T).run A) (v.under id ((8 * G.n + 16) * (N + 2))) (2 * (N + 2)) x e
      + v.collide 1 n (1 / 2 ^ 512)
      + ∑ i ∈ range M.keys, ∑ j ∈ range M.perKey,
          (cca G.W.kem ((toLast G.W.kem _ _ M.keys M.perKey i j).run B) + slip G.W.kem ((toSlip G.W.kem _ _ M.keys M.perKey i j).run B))
      + (M.messages + M.restores : ℕ) / 2 ^ 256 + (N + 1 : ℕ) ^ 2 / 2 ^ 512
      + ((hops G).map fun x => v.hideE 1 n (x.1 / 2 ^ x.2.2) + x.2.1 ^ 2 / (2 * 2 ^ x.2.2)).sum)
    + ((hops G).map fun x => v.hideX 1 n (x.1 / 2 ^ x.2.2)).sum) ^ 2
/-- The price of heads, with e for the identity keys. -/
def headed (G : Setting) (v : Gains) (n : ℕ) (e : ℝ) : ℝ := let μ : ℝ := (G.n + M.devices) / 2 ^ 256
  max 0 (v.search 1 n (36 / 2 ^ 512)) + (√(v.collide 1 n (1 / 2 ^ 512) + max 0 (v.search 1 n (36 / 2 ^ 256)) + e
    + v.hideE 1 n μ + (G.n + M.devices) ^ 2 / (2 * 2 ^ 256)) + v.hideX 1 n μ) ^ 2
variable (δ : ℝ) (d : G.W.identity.Sig) (w : ℕ)
/-- The sum of prices over the honest parties' identity keys. -/
def identity (A : Attacker T) (v : Gains) (N : ℕ) : ℝ := ∑ i, price G w v N δ (hedged G.W.identity (forger T i d A))
/-- The price of heads for an adversary with N moves. -/
def heading (A : Attacker T) (v : Gains) (N : ℕ) : ℝ :=
  headed G v (2 * calls G w N) (∑ i, price G w v N δ (hedged G.W.identity (forgerHeads T i d A)))
/-- The bound on typed points, where rest bounds the win after key generation. -/
def whole (p : Bound.Route) (c : Win) (U : PieceSet G) (dl : Party G) (A : Attacker T) (v : Gains) (N : ℕ)
    (rest : Bool → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ) : ℝ :=
  keyed T p.S c U dl w A v N (fun r => let B := (p.S.toDealt T U dl r).run A
    rest (c = .weak) B (v.under (max · (p.width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T U).run B) else 0) (identity T δ d w A v N)
/-- The same with SHAKE128 under ExpandA. -/
def wide (p : Wide.Route) (c : Win) (U : PieceSet G) (dl : Party G) (A : Wide.Attacker T) (v : Gains) (N : ℕ)
    (rest : Bool → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ) : ℝ :=
  keyed T p.S c U dl w ((Wide.toMat T).run A) (v.under (· + 1) 0) N (fun r => let B := (Wide.planted p T U dl r).run A
    rest (c = .weak) B (v.under (max · (p.width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T U).run B) else 0)
    (identity T δ d w ((Wide.toMat T).run A) (v.under (· + 1) 0) N)
section
variable {ρ : Row} {W : World ρ.n} (δ : ℝ) (d : W.identity.Sig) (U : PieceSet (Masked.setting ρ W)) (dl : Fin ρ.n) (x : Choice) (c : Win)
/-- The right side on typed points. -/
def onTyped (p : Bound.Route) (A : Attacker (Masked.signer ρ W)) (v : Gains) (N : ℕ) : ℝ :=
  whole (Masked.signer ρ W) δ d (Rest.Share.work ρ) p c U dl A v N (restFlags U x) + Plain.zero W v N
/-- The right side on both hashes. -/
def onBoth (p : Wide.Route) {wire : Encoding.Wire (Masked.setting ρ W)} (A : Wide.Both (codeFlags wire)) (v : Gains) (N : ℕ) : ℝ :=
  let T := Masked.signer ρ W; let w := Rest.Share.work ρ; let B := (Wide.toWide (codeFlags wire)).run A
  Wide.hidden v (30 * calls (Masked.setting ρ W) w N) (wide T δ d w p c U dl B v N (restFlags U x) +
    heading T δ d w ((Wide.toMat T).run B) (v.under (· + 1) 0) N) + Plain.zero W v N
end
end Rime.Estimates.Repair.Identity
