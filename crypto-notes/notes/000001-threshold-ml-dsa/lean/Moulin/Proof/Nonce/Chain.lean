import Moulin.Model.Reduction
import Moulin.Proof.Nonce.Theorem

namespace Moulin.Proof.Nonce

noncomputable def constants : Chain.Constants := ⟨s0q, sigq, epsq⟩

theorem chain_theoremG : Chain.TheoremG constants :=
  ⟨one_le_s0, one_le_sig, eps_nonneg, fun ι J Act _ _ _ _ _ Y U A bb Smax cap ρ0 hH hU hJ hb0 hb h9 hcap h0 h1 hG =>
    theoremG_k21 ι J Act Y U A bb Smax cap ρ0 hH hU hJ hb0 (by linarith) h9 hcap h0 h1 hG⟩

theorem chain_mixes : Chain.Mixes := flat_Hd

end Moulin.Proof.Nonce
