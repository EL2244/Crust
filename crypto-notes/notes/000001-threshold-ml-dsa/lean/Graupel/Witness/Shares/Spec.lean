import Graupel.Statement.Release.Game
import Graupel.Witness.Reuse.Spec
/-! # Graupel: a control on the threshold

Any T shares give the opening key, and the table's row on s1 then gives s1, which is enough to sign. The adversary below does this
with no message to any party and no search. It interpolates its shares, decrypts the encryptions of c s1 and c' s1 that
anyone can form from the table, rounds them, divides their difference by c - c', and signs with the nonce 0.

The game deals shares to all 128 machines, also to those outside the committee. So T corrupt machines, of which fewer than
T are in the committee, leave the key protected in the sense of Model.Protects, and their signature counts. The premise that fewer than T machines are
corrupt is what excludes this forger from the claims. -/
noncomputable section
namespace Graupel.Shares
open Classical Finset Common Common.Threshold Graupel.Control Graupel.Reuse
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The value at 0 of the polynomial through the shares of C. -/
def joined (state : Party → Option (State E)) : RQ := ∑ j ∈ C, lagrange C j • (state j).elim 0 (·.secrets.share)
/-- The first 1,280 coefficients of the phase under x of the encryption of c s1, each rounded to a residue modulo q. -/
def opened (table : Table) (x : RQ) (c : Challenge) : Vec 5 Fq := fun i => let ct := table.ctResponse c
  Release.nearest q (coefficients (ct.1 + ct.2 * x) (i.castLE (by decide)))
/-- The forger, for two fixed challenges. -/
def thief (c c' : Challenge) (msg : Bytes) : Adversary F T N := fun y => let x := joined C y.2
  (⟨⟨y.1.pk, committee T N⟩, msg, ·⟩) <$> asks F T N (signZero y.1.pk msg (divide (c - c') (opened y.1 x c - opened y.1 x c')))
/-- The verifier accepts the signature under the dealt key. -/
def accepted (msg : Bytes) : Goal (scheme F T N) (Forgery types) := fun f g =>
  accepts (fun x => call (Oracle.H x)) 55 g.log.pub.pk msg f.sig
/-- For two fixed challenges, each evaluator, hash and PRF, and T or more corrupt machines: the forger makes four calls of the
hash and sends no message, and its signature is valid with chance 1 - 2 ^ (-193) or more. If fewer than T of the machines
are in the committee, the signature counts as a forgery at both moments. -/
def Claims : Prop := ∃ c c', ∀ (E : Evaluator) (F : Primitives E) T N (C : Finset Party) msg, 0 < T → T ≤ #C →
  Bounded F T N (thief F T N C c c' msg) 4 0 ∧
  1 - 2 ^ (-193 : ℝ) ≤ (model F T N).adv (.random Oracle.dist) C (accepted F T N msg) (thief F T N C c c' msg) ∧
  (#{j ∈ C | j.val < N} < T → ∀ moment, 1 - 2 ^ (-193 : ℝ) ≤ forge F T N moment C (thief F T N C c c' msg))
end Graupel.Shares
