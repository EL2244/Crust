import Gyre.Party.Many.Proof.DeliverFin
import Gyre.Party.Many.Proof.DeliverCoins
import Gyre.Party.Bridge.Proof.DeliverDet
/-! # A delivery on fixed coins of signatures -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records.Typed (In)
open Gyre.Party.Drawn (Wallet)
export Gyre.Party.Bridge (Draws)
variable [Width] {p : Setup} (κ : Fixed) {K : ℕ} (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)

/-- The wallet of a process in a delivery. -/
def walletOf (q : LProc p) (k : Draws p) : Wallet p := match q.member.1.phase with
  | .hello _ => { q.member.2 with keys := k.1, coins := k.2.1, seed := k.2.2 }
  | _ => q.member.2
/-- The reply of a delivery: the certificate of a share that is kept, or the last reply with the drawn seed in a disclosure. -/
def replyL (X : Drawn.State p) (q : LProc p) (wl : Wallet p) (y : Except Abort Bytes × Member) : Except Abort Bytes :=
  (keptL X q y.2).elim (if y.1 = pure (6 :: zeros 32) then pure (6 :: List.ofFn wl.seed) else y.1) (pure ·.2)
/-- A delivery in the game with drawn secrets, at the draws `k` and the coins `sign`. -/
def deliverL (g : Table) (v : Locks p K) (X : Drawn.State p) (n : ℕ) (q : LProc p) (b : Bytes) (k : Draws p) (sign : Seed → Seed32) :
    Except Abort Bytes × Drawn.State p :=
  let y := q.member.1.step (Drawn.oracles κ K v.ids g v.toVault q.record q.slot (walletOf q k) sign) H E Ends
    (some { identity κ v.ids q.party [] with coins := [] }) b
  (replyL X q (walletOf q k) y, finL κ v X n q y.2 (walletOf q k))
/-- On any coins of signatures a delivery draws the dealer's secrets alone, and signs distinct digests unless it marks a twin. On
the member's own coins it gives the member's reply and keeps the relation, unless a twin appears. -/
def Det : Prop := ∀ (p : Setup) κ K (gt : (x : In p (primitives p κ K)) → x.Out) gp (z : Ring p (primitives p κ K)) H E Ends v (X : Drawn.State p) (w : World p κ K) n b q sign,
  Coded wd p → Sizes κ → Ground gt gp z v w.s.seeds → (∀ t ∈ w.s.procs, Placing z t) → Mirror H E Ends gt gp v z.toSeeds X w.d w.s w.b → w.d.signed = [] → X.procs[n]? = some q →
  b.length < 2 ^ 62 → ∃ out : Draws p → Except Abort Bytes × World p κ K,
    lawT gt gp z H E sign (deliverT κ K wd H E Ends n b) w = (unif _).map (fun k => ((((out k).1, (out k).2.d), (out k).2.s), (out k).2.b)) ∧
    ∀ k, (out k).2.d.twin = false → (∃ l, (out k).2.b.signed = l ++ w.b.signed ∧ (l.map fun e => coinKey e.2).Nodup) ∧
      (w.Fits sign → ¬ Twin κ (out k).2.s → let y := deliverL κ H E Ends (glued κ wd gt gp) v X n q b k sign
        y.1 = (out k).1 ∧ Mirror H E Ends gt gp v z.toSeeds y.2 (out k).2.d (out k).2.s (out k).2.b)
end Gyre.Party.Many
