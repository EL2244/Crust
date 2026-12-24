import Gyre.Party.Bridge.Proof.DeliverFin
import Gyre.Party.Bridge.Proof.DeliverCoins
/-! # A delivery on fixed coins of signatures -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Record)
variable {p : Setup} (κ : Fixed) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)

/-- The keys, coins and seed that a member draws when it deals. -/
abbrev Draws (p : Setup) := (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32
/-- The wallet of a process in a delivery. -/
def walletOf (q : Drawn.Proc p) (k : Draws p) : Drawn.Wallet p := match q.member.phase with
  | .hello _ => { q.wallet with keys := k.1, coins := k.2.1, seed := k.2.2 }
  | _ => q.wallet
/-- The reply of a delivery: the certificate of a share that is taken, or the last reply with the drawn seed in a disclosure. -/
def replyL (X : Drawn.State p) (i : ℕ) (wl : Drawn.Wallet p) (y : Except Abort Bytes × Member) : Except Abort Bytes :=
  (y.2.takeShare ((X.disk.find? (·.1 = i)).map (·.2))).1.elim (if y.1 = pure (6 :: zeros 32) then pure (6 :: List.ofFn wl.seed) else y.1) (pure ·.2)
/-- A delivery in the game with drawn secrets, at the draws `k` and the coins `sign`. -/
def deliverL (g : Table) (ids : Fin p.N → Seed) (X : Drawn.State p) (n : ℕ) (q : Drawn.Proc p) (b : Bytes) (k : Draws p) (sign : Seed → Seed32) :
    Except Abort Bytes × Drawn.State p :=
  let y := q.member.step (Drawn.oracles κ g q.member.task.who X.vault q.party (walletOf q k) sign) H E Ends
    (some { identity p κ ids q.party [] with coins := [] }) b
  (replyL X q.party (walletOf q k) y, finL X n q.party q.job y.2 (walletOf q k))
/-- On any coins of signatures a delivery draws the dealer's secrets alone, and signs distinct digests unless it marks a twin. On
the member's own coins it gives the member's reply and keeps the relation, unless a twin appears. -/
def Det : Prop := ∀ (p : Setup) κ (gt : (x : In p (prims κ)) → x.Out) gp z H E Ends ids (X : Drawn.State p) (w : World p κ) n b q sign,
  p.Ok → CodedFor wd p → Sizes κ → Rooted κ ids z → Mirror κ H E Ends gt gp z X w.d w.s w.b → w.d.signed = [] → X.procs[n]? = some q →
  b.length < 2 ^ 62 → ∃ out : Draws p → Except Abort Bytes × World p κ,
    lawT gt gp z H E sign (deliverT κ wd H E Ends n b) w = (unif _).map (fun k => ((((out k).1, (out k).2.d), (out k).2.s), (out k).2.b)) ∧
    ∀ k, (out k).2.d.twin = false → (∃ l, (out k).2.b.signed = l ++ w.b.signed ∧ (l.map fun e => coinKey e.2).Nodup) ∧
      (w.Fits sign → ¬ Twin κ (out k).2.s → let y := deliverL κ H E Ends (glued κ wd gt gp) ids X n q b k sign
        y.1 = (out k).1 ∧ Mirror κ H E Ends gt gp z y.2 (out k).2.d (out k).2.s (out k).2.b)
end Gyre.Party.Bridge
