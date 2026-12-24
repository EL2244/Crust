import Sylvanite.Spec.Math.Nizk.Client
import Sylvanite.Spec.Math.Nizk.NumCheck
import Sylvanite.Spec.Lemmas.Eqns.Spec.Nizk.Client
/-!
`NumA` and side conditions give `ClientCfg.Ok`; `coinsOf` is a bijection; under `Ok` the coins are within `nCoins · 2
^ -256` of uniform.
-/
open ENNReal
namespace Sylvanite.Nizk.ClientCfg
open Client
variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {ψ a lam zk : ℕ}
theorem Ok.of_num (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a lam c.e c.μ zk)
    (hψ : c.ψ = ψ) (hl : c.l ≤ 2 ^ c.logN) (d₀ : 4 ∣ c.J₀) (d₁ : 4 ∣ c.J₁) (dN : 8 ∣ P.N)
    (hB : 256 * (c.η * (c.nr + c.e + c.e) + c.e * (c.J₀ + c.J₁) + c.e + c.l) + 1 ≤ 17 * c.B)
    (b₀ : c.J₀ / 4 * (n₀ P * P.N / 8) ≤ 17 * c.B) (b₁ : c.J₁ / 4 * (n₁ P * P.N / 8) ≤ 17 * c.B) :
    c.Ok :=
  ⟨h.q_ne, h.q_le, h.le_q, h.bits_le, h.g_le, h.logN_le, hψ ▸ zmod_root h.root, h.mu_pos, h.cube,
    h.cols, h.l_pos, hl, d₀, d₁, dN, by omega, by omega, by omega, by omega, b₀, b₁⟩

variable [Fintype K]

omit [Fintype K] in
theorem coinsOf_bijective : Function.Bijective c.coinsOf := by
  constructor
  · intro v v' e
    funext i
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective i
      exact congrFun (congrFun (congrArg TailA.Coins.ρ e) x.1) x.2
    | right i =>
      induction i using Fin.addCases with
      | left i =>
        obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective i
        exact congrFun (c.basis.equivFun.symm.injective
          (congrFun (congrArg TailA.Coins.u₁ e) x.2)) x.1
      | right i =>
        induction i using Fin.addCases with
        | left i =>
          obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective i
          exact congrFun (c.basis.equivFun.symm.injective
            (congrFun (congrArg TailA.Coins.u₀ e) x.2)) x.1
        | right i =>
          obtain ⟨x, rfl⟩ := finProdFinEquiv.surjective i
          exact congrFun (congrFun (congrArg TailA.Coins.M e) x.1) x.2
  · rintro ⟨ρ, u₁, u₀, M⟩
    refine ⟨Fin.append (fun i => Function.uncurry (ρ) (finProdFinEquiv.symm i)) (Fin.append
      (fun i => Function.uncurry (fun t j => c.basis.equivFun (u₁ j) t) (finProdFinEquiv.symm i)) (Fin.append
      (fun i => Function.uncurry (fun t j => c.basis.equivFun (u₀ j) t) (finProdFinEquiv.symm i))
      fun i => Function.uncurry (M) (finProdFinEquiv.symm i))), ?_⟩
    simp only [coinsOf, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply,
      Function.uncurry_apply_pair, LinearEquiv.symm_apply_apply]

omit [Fintype K] in
theorem reads_coins : c.coins.Reads (c.nCoins * 256) :=
  ((Sampler.reads_vec P.q c.bits c.nCoins).bind (m := 0) fun _ => .pure _ _).mono
    (by rw [Sampler.cap, Nat.add_zero])

/-- The coins read from a uniform stream are uniform, up to the sampler's failure. -/
theorem Ok.coins_close (ok : c.Ok) :
    Close (c.nCoins * (2 ^ 256)⁻¹) c.coins.dist ((U _).map some) := by
  have h := ((Sampler.vec_close ok.q_le ok.bits_le c.nCoins).map (Option.map c.coinsOf))
  rw [coins, Sampler.dist_map, U, ← uniform_map_equiv (Equiv.ofBijective _ c.coinsOf_bijective),
    PMF.map_comp]
  rw [PMF.map_comp] at h
  exact h.mono (by gcongr; exact Sampler.rej_le_half ok.q_ge)

end Sylvanite.Nizk.ClientCfg
