import LowDegreePcd.ConcreteSimulator
import LowDegreePcd.CellRemainingClauses
/-! Closed statements. -/
namespace LowDegreeOracle
open Finset Classical Module
noncomputable section
section
variable {F Φ Y Pt T0 Dig Sym C Non Ix St Wit Cl N : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder T0] {b s : ℕ} [Fintype (Φ →ₗ[F] Y)] [Fintype T0] [Fintype Dig] [Fintype Sym]
/-- **Theorem 4**: all clauses, for the typed format and any adversary with the simulator -/
theorem Game.cell_pcd_extraction_full {Sym' : Type*} [Fintype Non] [Nonempty Non] (G : Game Y Pt T0 Dig Sym C Non b s)
    (Lc : Locator F Φ (Call T0 Dig Sym b s) Pt)
    (O : IOPBlocks F Φ Y (T0 × Fin (b+1)) Sym' (Fin (b+1)) Ix St Wit Cl C Pt Lc.ev) (ht) (key : St → N → Dig) (which kids)
    (dat mute hm plain hp) (H : (G.S.scheme Lc O ht G.τ G.o key which kids dat mute hm plain hp).Reads)
    (hk : O.kap = G.kap) {η : ℝ} (hB : G.n ≤ Lc.B)
    (hB1 : O.u + 1 ≤ Lc.B') (hB2 : O.u' ≤ Lc.B') (hδ0 : 0 ≤ O.δ) (hδ : O.δ ≤ η)
    (hη : ∀ d r, P (fun y => G.kap y = r ∧ G.τ y = d) ≤ η * P (fun y => G.kap y = r))
    (hN : ∀ d, P (fun v => G.nn v = d) ≤ η) :
    (G.sim Lc).Pr (fun ω f =>
        ¬ (G.S.scheme Lc O ht G.τ G.o key which kids dat mute hm plain hp).Full (G.R Lc ω) H f) ≤
      G.n * O.ε + G.n * ((G.n + 1) / 2 + O.u' + G.nS * (O.u + 2)) * η :=
  (G.S.scheme Lc O ht G.τ G.o key which kids dat mute hm plain hp).cell_pcd_extraction_full H (G.sim Lc) hB hB1 hB2
    (hδ0.trans hδ) (fun d r => by have := hη d r; rw [← hk] at this; exact this) hδ0 hδ hN (G.nuFresh Lc hη)
    (G.simOK Lc O ht key which kids dat mute hm plain hp)
omit [Fintype T0] [Fintype Dig] [Fintype Sym] in
/-- with no simulated proofs the oracle of the game is a uniform f -/
theorem Game.Pr_uniform [Fintype Non] (G : Game Y Pt T0 Dig Sym C Non b s) (Lc : Locator F Φ (Call T0 Dig Sym b s) Pt)
    (h : G.nS = 0) (A) : (G.sim Lc).Pr A = mean fun ω => P (A ω) := by
  have cur : ∀ v j (σ : SS Dig Sym Y Non b s), σ.m = none → ∃ z, G.cur v j σ = .inl z := fun v j σ m => by
    unfold Game.cur; rw [m]
    cases G.adv σ.h with
    | inl z => exact ⟨z, rfl⟩
    | inr sp => exact ⟨G.z0, by simp [h]⟩
  have m : ∀ ω f j, ((G.mach ω).st Lc f j).m = none := fun ω f j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨z, e⟩ := cur (G.om ω j) j _ ih
      show Option.bind (G.cur (G.om ω j) j _).getRight? _ = none
      rw [e]; rfl
  refine congrArg (· / _) (sum_congr rfl fun ω _ => (G.R Lc ω).M_noprog (fun j f => ?_) _ _)
  obtain ⟨z, e⟩ := cur (G.om ω j) j _ (m ω f j)
  show Option.map _ (Sum.getRight? (Sum.map _ _ (G.cur (G.om ω j) j _))) = none
  rw [e]; rfl
end

/-- **Total model, D ≥ m + δ + δ', oneCurveIop, typed format: closed statement.** -/
theorem tot_cell_pcd_extraction {K σ J N Cn Ix St Wit Nm T0 Dig Sym C Non : Type*} [PartialOrder T0] {b s : ℕ} [Field K]
    [Fintype K] [Fintype J] [Fintype N] [Fintype Cn] [Fintype σ] [Fintype T0] [Fintype Dig] [Fintype Sym]
    [Inhabited Wit] [Fintype Non] [Nonempty Non] {D dl dl' : ℕ}
    [Fintype (Dual K (MvPolynomial.restrictTotalDegree σ K D) →ₗ[K] (J → K))]
    (G : Game (J → K) (σ → K) T0 Dig Sym C Non b s)
    (bits : Call T0 Dig Sym b s → σ → Bool) (hb : Function.Injective bits) (hD : Fintype.card σ + dl + dl' ≤ D)
    (t1 : T0) (h1 : G.S.kind t1 = .other) (L L' : ℕ) (lamW hL lamP hL') (k0 : (Fin (b+1) → C) → Cn) (k1 c0)
    {g : Gate1 K J N Cn} (rows : Wit → Rows1 σ g) (Ts hT) (X : ProxBlocks _ Ix St) (μ ε0 m0 m1 hε)
    (key : St → Nm → Dig) (which kids) (hk : X.kap = G.kap) {η : ℝ} (h0 : 0 ≤ η)
    (hT1 : G.n ≤ 2 ^ (dl + 1) - 2) (hT2 : L * (D * g.e + 1) + 1 ≤ 2 ^ (dl' + 1) - 2)
    (hη : ∀ d r, P (fun y => G.kap y = r ∧ G.τ y = d) ≤ η * P (fun y => G.kap y = r))
    (hN : ∀ d, P (fun v => G.nn v = d) ≤ η) :
    (G.sim (locTotal bits hb hD)).Pr (fun ω f => ¬ (G.S.pcd (locTotal bits hb hD)
        (oneCurveIop (t1, 0) L L' lamW hL lamP hL' k0 k1 c0 _ 0 D D
          (fun p h => (MvPolynomial.mem_restrictTotalDegree _ _ _).1 h) rows Ts hT X le_rfl (fun _ => by simp)
          μ ε0 m0 m1 hε) (fun t (e : t = (t1, 0)) => e ▸ h1) G.τ G.o key which kids).Good (G.R _ ω) f) ≤
      G.n * max ε0 (max (L * (g.N0 * μ)) (L * L' * ((D * g.e : ℕ) * μ))) +
        (G.n.choose 2 + G.n * (L * (D * g.e + 1) : ℕ) + G.nS * G.n * ((L * (D * g.e + 1) : ℕ) + 2)) * η +
        G.n * (1 / (Fintype.card K : ℝ) ^ Fintype.card J) :=
  Game.cell_pcd_extraction G (locTotal bits hb hD) _ (fun t (e : t = (t1, 0)) => e ▸ h1) key which kids _ _
    (fun _ _ _ _ _ _ h => h.elim) _ False.elim hk hT1 hT2 ((Nat.le_succ _).trans hT2) h0
    (by show (0:ℝ) ≤ 1 / _; positivity) hη hN

section mach
variable {F Φ Y : Type} {W Pt St : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
  [Fintype Y] [Fintype (Φ →ₗ[F] Y)] [Module.Finite F Φ] (A : Mach Y W Pt St) (Lc : Locator F Φ W Pt)
def Mach.ofHist : List Y → St
  | [] => A.init
  | y :: h => A.upd h.length (Mach.ofHist h) y
def Mach.alg : Alg Φ Y where
  op h := (Lc.ev (A.pnt Lc h.length (A.ofHist h)), (A.op h.length (A.ofHist h)).getRight?.map Prod.snd)
  nonneg h ν e := by
    obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 e
    exact A.nonneg _ _ x (Sum.getRight?_eq_some_iff.1 a)
  one h ν e := by
    obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 e
    exact A.one _ _ x (Sum.getRight?_eq_some_iff.1 a)
/-- the measure used in Game.cell_pcd_extraction is the law of the lazy sampler -/
theorem Mach.lazy_M (n : ℕ) (E : (Φ →ₗ[F] Y) → Prop) : (A.alg Lc).lazy E n [] ⊥ 0 = (A.run Lc n).M n E := by
  have k : ∀ (f : Φ →ₗ[F] Y) j, ((A.alg Lc).hist f j).length = j ∧ A.ofHist ((A.alg Lc).hist f j) = A.st Lc f j ∧
      (A.alg Lc).span f j = spanPts F Lc.ev (A.Q Lc f j) := by
    intro f j
    induction j with
    | zero => simp [Alg.hist, Alg.span, Mach.ofHist, Mach.st, Mach.Q, spanPts]
    | succ j ih =>
      have o : ((A.alg Lc).op ((A.alg Lc).hist f j)).1 = Lc.ev (A.pnt Lc j (A.st Lc f j)) := by
        show Lc.ev (A.pnt Lc _ _) = _
        rw [ih.1, ih.2.1]
      simp only [Alg.hist, Alg.span, Mach.ofHist, Mach.st, Mach.Q, o, ih, List.length_cons, true_and, spanPts,
        coe_insert, Set.image_insert_eq, Submodule.span_insert]
      exact sup_comm _ _
  rw [Alg.lazy_M]
  unfold PRun.M
  congr 1
  refine sum_congr rfl fun f _ => prod_congr rfl fun j _ => ?_
  have e1 : ((A.alg Lc).toRun F n).prog j f = (A.run Lc n).prog j f := by
    show Option.map (fun ν => (Lc.ev (A.pnt Lc _ _), ν)) (Option.map _ (A.op _ _).getRight?) = Option.map _ _
    rw [(k f j).1, (k f j).2.1]
    unfold Mach.pnt
    cases A.op j (A.st Lc f j) <;> rfl
  have e2 : ((A.alg Lc).toRun F n).S j f = (A.run Lc n).S j f := (k f j).2.2
  unfold PRun.fac
  rw [e1, e2]
end mach
end
end LowDegreeOracle
#print axioms LowDegreeOracle.Game.cell_pcd_extraction_full
#print axioms LowDegreeOracle.Game.Pr_uniform
#print axioms LowDegreeOracle.tot_cell_pcd_extraction
#print axioms LowDegreeOracle.Mach.lazy_M
