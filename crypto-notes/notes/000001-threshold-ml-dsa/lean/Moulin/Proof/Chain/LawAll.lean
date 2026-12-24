import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Model.ReductionConcrete
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Nonce.Chain
open Moulin.Proof.Nonce
namespace Moulin.Proof.Chain
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad
theorem concl_mono {Ξ ι J V : Type} [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable V]
    {Y : Layout ι J} {S : Src Ξ ι} {ρ : ℝ} {A : Acts Y V} {a : ℕ} {s0 σ eps s0' σ' eps' : ℝ} (h : ConclM S ρ A a s0 σ eps)
    (h0 : 0 ≤ s0) (h1 : 0 ≤ σ) (l0 : s0 ≤ s0') (l1 : σ ≤ σ') (l2 : eps ≤ eps') : ConclM S ρ A a s0' σ' eps' := by
  intro β _ _ A₀ _ μ _ ch hch hL T M hM E hE
  have := h0.trans l0
  refine (h β A₀ μ ch hch hL T M hM E hE).trans ?_
  gcongr
theorem met : Met := by
  refine ⟨⟨by norm_num [law21], by norm_num [law21], by norm_num [law21], ?_⟩, chain_mixes⟩
  intro ι J V _ _ _ _ _ Y U A bb Smax cap ρ0 hι hU hJ b0 b1 b2 b3 r0 r1 hG
  obtain ⟨a, b, -, h⟩ := chain_theoremG
  exact concl_mono (h ι J V Y U A bb Smax cap ρ0 hι hU hJ b0 b1 b2 b3 r0 r1 hG) (zero_le_one.trans a) (zero_le_one.trans b)
    (by norm_num [Nonce.constants, s0q, law21]) (by norm_num [Nonce.constants, sigq, law21])
    (by norm_num [Nonce.constants, epsq, law21])
end Moulin.Proof.Chain
