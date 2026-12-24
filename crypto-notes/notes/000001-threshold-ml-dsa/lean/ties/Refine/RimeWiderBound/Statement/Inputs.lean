import Refine.RimeWider.Statement.Apart
import Refine.RimeWiderBound.Statement.Steps
/-! # The inputs of H in bound sessions

The claims of Refine.RimeWider.Statement.Apart for the steps of the option, on the same table of labels. They speak of the text alone and bound no chance. -/
noncomputable section
namespace Refine.RimeWider.Bound
open Common
open Rust (le)

/-- An offer reads key name, party, own key, the session's name and fresh bytes. The token reads the secret of the offer, the set, all handles and fresh bytes, and the seed,
its digest and the nonces follow from it. The name of the session binds the approved message, the set, digests, sum and handles. Gates and covers read it with both places. -/
def Inputs : Prop := ∀ (φ : Fns) (a : Signer),
  (∀ nm fresh, (a.key a.i).length = 32 → nm.length = 16 → Hashed φ ((offer φ a nm fresh).v ++ (offer φ a nm fresh).hd) "offer" [a.g.gid φ, le 2 a.i, a.key a.i, nm, fresh] 112 ∧
    (offer φ a nm fresh).v.length = 64) ∧
  (∀ serves (o : Offered) b fresh l m, o.v.length = 64 → fresh.length = 48 → commit φ a serves o b fresh = .ok (l, m) → l.hds.length = 48 * a.g.ρ.T ∧
    Hashed φ l.c.tk "bound-token" [a.g.gid φ, le 2 a.i, o.v, le 8 (bitset l.S), l.hds, fresh] ∧ Drawn φ a l.c) ∧
  (∀ l b ctx msg r m, reveal φ a l b ctx msg = .ok (r, m) → r.c = l.c ∧ r.S = l.S ∧ a.g.mu φ ctx msg = .ok r.mu ∧ r.digests.length = 64 * a.g.ρ.T ∧ r.sum.length = a.g.sumLen ∧
    Hashed φ r.ssid "bound-session" [a.g.gid φ, r.mu, le 8 (bitset l.S), r.digests ++ r.sum ++ l.hds] ∧ m = covered φ a l.c.sd l.S r.ssid) ∧
  ∀ key ssid j l, ssid.length = 64 → (key.length = 32 → Hashed φ (gate φ key ssid j l) "gate" [key, ssid, le 2 j, le 2 l] 32) ∧
    ∀ x, Hashed φ (cover φ ssid j l x) "cover" [ssid, le 2 j, le 2 l, x] 48
end Refine.RimeWider.Bound
