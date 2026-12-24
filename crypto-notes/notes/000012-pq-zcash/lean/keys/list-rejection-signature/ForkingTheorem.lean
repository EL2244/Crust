import IidFork

/-! Classical forking for a signature under a shifted key. The algorithm B is the forger together with its extractor. -/
set_option linter.unusedSectionVars false
open Finset Function
namespace ListRejectionSig.Fork
open ListRejectionSig.ListSignerMasking

variable {Ω C R M Y E O D Kk D1 D2 W : Type*} [Fintype Ω] [Fintype C] [DecidableEq C] [Nonempty C] {N : ℕ}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup Y] [Module R Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "U" => unif (Fin N → C)

/-- what one run of B outputs -/
structure Out (C M Y O Kk : Type*) where
  c : C        -- challenge in the signature
  Z : M        -- (Z1, V) over the integers
  o : O        -- opening (rho, w1) of mu
  rk : Y       -- e + Dl tau used by the verifier
  rk' : Y      -- e + Dl tau in the spend witness
  r : M        -- extracted r*
  k : Kk       -- extracted opening of the key commitment (contains t*)

/-- instance (part of the coins ω) and the deterministic algorithm B(ω; h_1..h_N) -/
structure Alg (Ω C R M Y E O D Kk D1 D2 W : Type*) (N : ℕ) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup Y] [Module R Y] [AddCommGroup E] where
  ι : C → R
  emb : M × R →+ E              -- coefficient embedding (norm)
  f : Ω → M →ₗ[R] Y
  k0 : Ω → Kk                   -- honest opening of the key commitment
  tOf : Kk → Y                  -- t = tOf k0
  w1 : O → W
  tgt : Ω → W → Y               -- rep(w1) + e'
  crh : Ω → O → D               -- mu = crh(rho, w1)
  hρ : Ω → Y → D1               -- rho = crh(tau)
  hk : Ω → Kk → D2              -- the hash chain from (t, ..) to the honest note's nf
  J : Ω → (Fin N → C) → Option (Fin N)
  qry : Ω → Fin N → (Fin N → C) → D   -- mu-part of the i-th query
  out : Ω → (Fin N → C) → Out C M Y O Kk

namespace Alg
variable (B : Alg Ω C R M Y E O D Kk D1 D2 W N)

def t (ω : Ω) : Y := B.tOf (B.k0 ω)
/-- a = (Z - c r*, c) -/
def a (ω : Ω) (h : Fin N → C) : M × R :=
  ((B.out ω h).Z - B.ι (B.out ω h).c • (B.out ω h).r, B.ι (B.out ω h).c)

/-- meaning of "B succeeds with fork position i" -/
structure Sound (G : Type*) [Group G] [MulAction G C] (b : ℝ) : Prop where
  causal : ∀ ω i h h', (∀ k < i, h k = h' k) → B.qry ω i h = B.qry ω i h'
  orbit : ∀ ω h i, B.J ω h = some i → ∃ g : G, (B.out ω h).c = g • h i
  mu : ∀ ω h i, B.J ω h = some i → B.crh ω (B.out ω h).o = B.qry ω i h
  check : ∀ ω h i, B.J ω h = some i →
    B.f ω (B.out ω h).Z - B.ι (B.out ω h).c • (B.out ω h).rk = B.tgt ω (B.w1 (B.out ω h).o)
  leaf : ∀ ω h i, B.J ω h = some i → (B.out ω h).rk' = B.tOf (B.out ω h).k + B.f ω (B.out ω h).r
  rho : ∀ ω h i, B.J ω h = some i → B.hρ ω (B.out ω h).rk = B.hρ ω (B.out ω h).rk'
  key : ∀ ω h i, B.J ω h = some i → B.hk ω (B.out ω h).k = B.hk ω (B.k0 ω)
  norm : ∀ ω h i, B.J ω h = some i → ‖B.emb (B.a ω h)‖ ≤ b

def Collide {A A' : Type*} (H : A → A') (x y : A) : Prop := x ≠ y ∧ H x = H y
def coll1 (ω : Ω) (h : Fin N → C) : Prop :=
  Collide (B.hρ ω) (B.out ω h).rk (B.out ω h).rk' ∨ Collide (B.hk ω) (B.out ω h).k (B.k0 ω)
/-- the two runs exhibit an explicit hash collision -/
def coll (ω : Ω) (h h' : Fin N → C) : Prop :=
  Collide (B.crh ω) (B.out ω h).o (B.out ω h').o ∨ B.coll1 ω h ∨ B.coll1 ω h'
/-- v is an MSIS solution for [A | I | -t] of norm ≤ β -/
def msis (ω : Ω) (β : ℝ) (v : M × R) : Prop := v ≠ 0 ∧ B.f ω v.1 - v.2 • B.t ω = 0 ∧ ‖B.emb v‖ ≤ β

variable {B} {G : Type*} [Group G] [Fintype G] [MulAction G C] {b : ℝ} {μ : Ω → ℝ}

theorem Sound.eqn (s : B.Sound G b) {ω h i} (hJ : B.J ω h = some i) (hc : ¬ B.coll1 ω h) :
    B.f ω (B.a ω h).1 - (B.a ω h).2 • B.t ω = B.tgt ω (B.w1 (B.out ω h).o) := by
  have e1 : (B.out ω h).rk = (B.out ω h).rk' := by
    by_contra x; exact hc (Or.inl ⟨x, s.rho _ _ _ hJ⟩)
  have e2 : (B.out ω h).k = B.k0 ω := by
    by_contra x; exact hc (Or.inr ⟨x, s.key _ _ _ hJ⟩)
  rw [← s.check _ _ _ hJ, e1, s.leaf _ _ _ hJ, e2]
  simp only [a, t, map_sub, map_smul, smul_add]; abel

theorem Sound.same (s : B.Sound G b) {ω h h' i} (hJ : B.J ω h = some i) (hJ' : B.J ω (mix i h h') = some i)
    (hc : ¬ B.coll ω h (mix i h h')) : (B.out ω h).o = (B.out ω (mix i h h')).o := by
  by_contra x
  refine hc (Or.inl ⟨x, ?_⟩)
  rw [s.mu _ _ _ hJ, s.mu _ _ _ hJ']
  exact s.causal _ _ _ _ fun k hk => by simp [mix, hk]

/-- success probability of the MSIS solver "fork B, output a - a'" and of the collision finder -/
noncomputable def advMSIS (B : Alg Ω C R M Y E O D Kk D1 D2 W N) (μ : Ω → ℝ) (β : ℝ) : ℝ :=
  forkPr μ B.J fun ω h h' => B.msis ω β (B.a ω h - B.a ω h')
noncomputable def advCR (B : Alg Ω C R M Y E O D Kk D1 D2 W N) (μ : Ω → ℝ) : ℝ := forkPr μ B.J B.coll

theorem forking_core (s : B.Sound G b) (hι : Injective B.ι) (hμ : IsLaw μ) (S : Finset (Fin N))
    (hS : ∀ ω h i, B.J ω h = some i → i ∈ S) {Q : ℝ} (hQ : 0 < Q) (hSQ : (S.card : ℝ) ≤ Q) (hb : 0 < b) :
    succ μ B.J * (succ μ B.J / (17 * Q) - Fintype.card G / Fintype.card C)
      ≤ B.advMSIS μ (1.46 * b) + B.advCR μ := by
  refine (fork17 hμ S hS hQ hSQ hb (fun ω h => B.emb (B.a ω h)) s.norm (fun ω h => (B.out ω h).c)
    (fun x y => ∃ g : G, x = g • y) s.orbit (orbit_prob G)).trans (forkPr_le_add hμ ?_)
  rintro ω i h h' hJ hJ' ⟨h1, h2⟩
  by_cases hc : B.coll ω h (mix i h h')
  · exact Or.inr hc
  refine Or.inl ⟨fun x => h2 (hι (congrArg Prod.snd (sub_eq_zero.mp x))), ?_, ?_⟩
  · have e1 := s.eqn hJ fun x => hc (Or.inr (Or.inl x))
    have e2 := s.eqn hJ' fun x => hc (Or.inr (Or.inr x))
    rw [s.same hJ hJ' hc, ← e2] at e1
    simp only [Prod.fst_sub, Prod.snd_sub, map_sub, sub_smul]
    rw [← sub_eq_zero] at e1
    rw [← e1]; abel
  · rw [map_sub]; exact le_146 hb.le h1

/-- **Forking theorem**: the reduction to Module-SIS, for an orbit group G, when B succeeds with probability at
least ε - κ. Proposition 15 is the case of a trivial group and r = 0. -/
theorem forking_bound (s : B.Sound G b) (hι : Injective B.ι) (hμ : IsLaw μ) (S : Finset (Fin N))
    (hS : ∀ ω h i, B.J ω h = some i → i ∈ S) {Q : ℝ} (hQ : 0 < Q) (hSQ : (S.card : ℝ) ≤ Q) (hb : 0 < b)
    {ε κ : ℝ} (hε : ε - κ ≤ succ μ B.J) :
    ε ≤ κ + 17 * Fintype.card G * Q / Fintype.card C
      + Real.sqrt (17 * Q * (B.advMSIS μ (1.46 * b) + B.advCR μ)) := by
  have := solve (by positivity) (by positivity) (forking_core s hι hμ S hS hQ hSQ hb)
  have e : 17 * Q * ((Fintype.card G : ℝ) / Fintype.card C) = 17 * Fintype.card G * Q / Fintype.card C := by ring
  linarith

end Alg

/-- b = sqrt(beta^2 + k), beta = B + |c r| bound, when the two blocks of the embedding are orthogonal -/
theorem norm_a (emb : M × R →+ E) (horth : ∀ x c, inner ℝ (emb (x, 0)) (emb (0, c)) = 0)
    (Z v : M) (c : R) {B0 B1 k : ℝ} (hZ : ‖emb (Z, 0)‖ ≤ B0) (hv : ‖emb (v, 0)‖ ≤ B1)
    (hc : ‖emb (0, c)‖ ^ 2 ≤ k) : ‖emb (Z - v, c)‖ ≤ Real.sqrt ((B0 + B1) ^ 2 + k) := by
  have e : emb (Z - v, c) = emb (Z - v, 0) + emb (0, c) := by rw [← map_add]; simp
  have e2 : emb (Z - v, 0) = emb (Z, 0) - emb (v, 0) := by rw [← map_sub]; simp
  have h : ‖emb (Z - v, 0)‖ ≤ B0 + B1 := by rw [e2]; linarith [norm_sub_le (emb (Z, 0)) (emb (v, 0))]
  refine Real.le_sqrt_of_sq_le ?_
  rw [e, norm_add_sq_real, horth]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

end ListRejectionSig.Fork

#print axioms ListRejectionSig.Fork.Alg.forking_core
#print axioms ListRejectionSig.Fork.Alg.forking_bound
#print axioms ListRejectionSig.Fork.norm_a
