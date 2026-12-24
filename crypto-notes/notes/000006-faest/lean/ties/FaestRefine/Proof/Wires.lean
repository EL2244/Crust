import FaestRefine.Proof.WiresCons
/-! quicksilver.rs: the constraints of AES -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

open Wires in
theorem wires_spec {k : keys.PublicKey} {pk : PK E.P} (h : KeyOf E k pk) (s : Slice K) (w : Vector K E.ell) (hs : s.val = w.toList) (Δ : K) :
    quicksilver.Wires.new k s Δ ⦃ W => W.constraints Δ ⦃ r =>
      let z := mkZK (verifierAlg Δ)
      r.val = (z.owfConstraints E.owf (z.groupBytes (w.map (·, 1))) (bytesOf pk.x) (bytesOf pk.y)).map (·.1) ⦄ ⦄ := by
  obtain ⟨n, hn, he⟩ : ∃ n, n = (if E.em then 16 else 56) ∧ E.ell = 8 * (n + 64) :=
    ⟨_, rfl, by rw [E.ell_eq]; cases E.em <;> rfl⟩
  have hw : (vz Δ).groupBytes (w.map (·, 1)) = tab (n + 64) (wit s) := by
    rw [ZK.groupBytes, show E.ell / 8 = n + 64 by omega]
    refine tab_congr fun i hi => ?_
    have (j) (hj : j < 8) : (w.map (·, 1)).getD (8 * i + j) (vz Δ).z1 = (s.val[8 * i + j]!, 1) := by
      simp [hs, Vector.getD, show 8 * i + j < E.ell by omega]
    simp only [wit, U, Faest.Byte.ofFn, this, Nat.reduceLT]
  refine spec_mono (new_spec h.x h.y (h.params ▸ E.p_em) (n := n) (by simp [hs, he])) ?_
  rintro W ⟨h1, h2, h3, h4, -⟩
  refine spec_mono (Wires.constraints_spec h4 h2) fun r hr => ?_
  dsimp only
  rw [hw, owfConstraints_tab Δ E.em _ _ _ (by simp) (by simp) n hn, hr, h1, h3]
  rfl

end FaestRefine
