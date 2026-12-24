import Rime.Statement.Identity
open Rime.Bound Rime.Constants
noncomputable section
namespace Rime.Identity.Session
open Classical Finset Shared.Games Common Rime.Keygen Rime.Sess
variable {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (Open.setting ℓ W))
def forger (j : Signers W) (d : W.identity.Sig) (B : Player ℓ W) : (scheme W.identity).Forger (Bytes × W.identity.Sig) :=
  (strip W.identity d).run ((toSigner W.identity j).run ((toForge C').run B))
def Hop : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (C' : PieceSet (Open.setting ℓ W)) (B : Player ℓ W) N δ d j, Sends isOra B N → 0 ≤ δ →
  GivesUp W.identity δ → euf W.identity ((toSigner W.identity j).run ((toForge C').run B)) ≤ hedged W.identity (forger C' j d B) + N * δ
def opened (x : Choice) (δ : ℝ) (d : W.identity.Sig) (weak : Bool) (B : Player ℓ W) (v : Gains) (N : ℕ) : ℝ :=
  let n := Sess.work ℓ * (N + 2); let μ : ℝ := seedCount W / 2 ^ 384; let D := (toTries C').run B
  v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 384 + seedCount W ^ 2 / 2 ^ 385 +
    (if weak then 0 else ∑ j : Signers W, (hedged W.identity (forger C' j d B) + N * δ)) +
    (√(Core.Single.bound ℓ W Bound.mark (figOpen ℓ x.a) vector (leastM ℓ) x.tries (v.under (max · 2) n) D weak
      + streams W.prf ((toStreams ℓ W weak).run D ()) + W.qS * ℓ.K * Constants.void ^ 2 + v.factor 1 n (2 ^ 512) + v.hideE 1 n μ)
      + v.hideX 1 n μ) ^ 2
def Opened : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (C' : PieceSet (Open.setting ℓ W)) x δ d weak (B : Player ℓ W) v N, Sends isOra B N →
  0 ≤ δ → GivesUp W.identity δ → Bound.opened C' x weak B v N ≤ opened C' x δ d weak B v N
def Row : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (C' : PieceSet (Open.setting ℓ W)) ld r j d,
  Keygen.Fit (Open.signer ℓ W) C' ld (Sess.work ℓ) → let D := toDealt (Open.signer ℓ W) C' ld r
  Hop.Solver (D.comp ((toForge C').comp ((toSigner W.identity j).comp (strip W.identity d)))) Call.isOra (fun _ => false)
    (fun A => forger C' j d (D.run A)) (fun s => (s.1.2.1.data, (), (), ())) (·.1.Fits ld) (width (Open.setting ℓ W))
    (atop (Open.setting ℓ W) (Sess.work ℓ) 1 (Sess.work ℓ)) False ∧
  Asks (fun A => forger C' j d (D.run A)) Call.isOra (· + 2)
def Claims : Prop := Hop ∧ Opened ∧ Row
end Rime.Identity.Session
