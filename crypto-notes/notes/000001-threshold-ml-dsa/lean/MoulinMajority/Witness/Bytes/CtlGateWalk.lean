import MoulinMajority.Witness.Bytes.CtlGateFn
import MoulinMajority.Witness.Bytes.CtlGateLayer
import MoulinMajority.Witness.Bytes.RunLayer
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} (k : Kit G) {L : ℕ} (g : Gt k L)

theorem gw_hash (x : Bytes) (z : (game k L).σ) : BStep k L g (.fn (.hash x)) z (g (.inr (.inr (.inl (.hash x))))) z :=
  (gf_hash k (lost L) (fun w => g (.inr w)) x z z _).2 ⟨rfl, rfl⟩
theorem gw_ora (o : Box.Ora) (z : (game k L).σ) : BStep k L g (.ora o) z (g (.inr (.inl (.inr (.inr o))))) z :=
  (gf_ora k (lost L) (fun w => g (.inr w)) o z z _).2 ⟨rfl, rfl⟩

theorem gw_restart (h : Party G) (d : Hosts G) (z : (game k L).σ) :
    Walk k L g (Approvals.answer k (.inl (.restart h)) d) z (some (), ggRestarted k h d) z := by
  rw [gg_restart]; exact ⟨rfl, rfl⟩
theorem gw_dead (c : ℕ) (a b : Bytes) (d : Hosts G) (τ : Trace G) (hc : d.traces[c]? = some τ) (hl : τ.live = false)
    (z : (game k L).σ) : Walk k L g (Approvals.answer k (.inr (.reply c a b)) d) z (none, d) z := by
  rw [gg_dead k c a b d τ hc hl]; exact ⟨rfl, rfl⟩
theorem gw_stop (c : ℕ) (d : Hosts G) (τ : Trace G) (hc : d.traces[c]? = some τ) (hl : τ.live = true)
    {z z' : (game k L).σ} {y : Option Bytes} (st : BStep k L g (.abort c) z y z') :
    Walk k L g (Approvals.answer k (.inr (.abort c)) d) z (y, d) z' := by
  rw [gg_stop k c d τ hc hl]; exact ⟨y, z', st, rfl, rfl⟩
theorem gw_later (c : ℕ) (a b : Bytes) (d : Hosts G) (τ : Trace G) (hc : d.traces[c]? = some τ) (hl : τ.live = true)
    (hn : τ.n ≠ 0) (hm : τ.makes = false) (hj : τ.joins = false) {z z' : (game k L).σ} {y : Option Bytes}
    (st : BStep k L g (.reply c a b) z y z') :
    let x := encode [label "view", τ.digest, a]
    Walk k L g (Approvals.answer k (.inr (.reply c a b)) d) z (y, ggAfter d c τ (List.ofFn (g (.inr (.inr (.inl (.hash x)))))) [x]) z' := by
  intro x
  rw [gg_later k c a b d τ hc hl hn hm hj]
  exact ⟨_, z, gw_hash k g x z, y, z', st, rfl, rfl⟩
theorem gw_first (c : ℕ) (a b : Bytes) (d : Hosts G) (τ : Trace G) (hc : d.traces[c]? = some τ) (hl : τ.live = true)
    (hn : τ.n = 0) (hm : τ.makes = false) (hj : τ.joins = false) {z z' : (game k L).σ} {y : Option Bytes}
    (st : BStep k L g (.reply c a b) z y z') :
    let xr := encode (label "rid" :: (τ.parts ++ pieces (List.replicate (a.length / 64) 64) a))
    let xv := encode [label "view", List.ofFn (g (.inr (.inr (.inl (.hash xr))))), a]
    Walk k L g (Approvals.answer k (.inr (.reply c a b)) d) z (y, ggAfter d c τ (List.ofFn (g (.inr (.inr (.inl (.hash xv)))))) [xv, xr]) z' := by
  intro xr xv
  rw [gg_first k c a b d τ hc hl hn hm hj]
  exact ⟨_, z, gw_hash k g xr z, _, z, gw_hash k g xv z, y, z', st, rfl, rfl⟩
end MoulinMajority.OnBytes.Witness
