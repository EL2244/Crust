import LowDegreePcd.OneCurveStep
import LowDegreePcd.LocatorProperty
/-! The one-curve IOP meets both conditions that the cell compiler asks of an IOP. -/
namespace LowDegreeOracle
open Finset Classical Module
noncomputable section

section compose
variable {F Φ Y A Sym Blk Ix St Wit Cl Co Pt : Type*} [Field F] [AddCommGroup Φ] [Module F Φ]
  [AddCommGroup Y] [Module F Y] [Fintype Y] [Fintype Blk] [DecidableEq Blk]
/-- HYPOTHESIS: an oracle-free IOP, round error ε0, that one listed trace meets the circuit and fits the
step; index, instance and accumulator are read (rd) from the transcript -/
structure ProxBlocks (S : Step F Φ Y (Word A Sym) (Blk → Co) Wit Cl) (Ix St : Type*) where
  pI : List A
  aI : A
  enc : Ix → Word A Sym
  kap : Y → Co
  V : St → Cl → Pre (Word A Sym) (Blk → Co) → (Blk → Co) → Prop
  Circ : Ix → St → Wit → Prop
  rd : Pre (Word A Sym) (Blk → Co) → Ix × St × Cl
  Bad : Pre (Word A Sym) (Blk → Co) → (Blk → Co) → Prop
  ε0 : Pre (Word A Sym) (Blk → Co) → ℝ
  den : ∀ p, P (fun y : Blk → Y => Bad p (kap ∘ y)) ≤ ε0 p
  sound : ∀ ix x z p' p ρ, V x z p' ρ → Pre.Rel Word.Sub p' p →
    (∀ pos s, enc ix pos = some s → p.first (pI ++ aI :: pos) = some s) →
    Clean1 Bad p → ¬ Bad p ρ → rd p = (ix, x, z) ∧ ∃ c ∈ S.Lam (S.name p), Circ ix x c ∧ S.Fit z p c

/-- the point sets of a step: gates, probes, lag -/
structure Pts (S : Step F Φ Y (Word A Sym) (Blk → Co) Wit Cl) (ev : Pt → Φ) where
  gates : Wit → List (Pt × (Y → Prop))
  gates_in : ∀ c, ∀ g ∈ gates c, (ev g.1, g.2) ∈ S.gates c
  u : ℕ
  J : Pre (Word A Sym) (Blk → Co) → Finset Pt
  J_card : ∀ p, (J p).card ≤ u
  meas : ∀ p f g, Agree (spanPts F ev (J p)) f g → ∀ ρ, S.Bad f p ρ → S.Bad g p ρ
  u' : ℕ
  tree : A → Prop
  Jc : Pre (Word A Sym) (Blk → Co) → (Blk → Co) → Finset Pt
  Jt : A → Word A Sym → Finset Pt
  Jc_card : ∀ p ρ, (Jc p ρ).card ≤ u'
  Jt_card : ∀ t m, (Jt t m).card ≤ u'
  lag : ∀ p, J p = ∅ ∨ (∃ p0 ρ m, p = .next p0 ρ m ∧ J p ⊆ Jc p0 ρ) ∨
    ∃ t, tree t ∧ (p.top [t]).isSome ∧ J p ⊆ Jt t fun pos => p.top (t :: pos)

def ProxBlocks.iop [Inhabited Wit] {S : Step F Φ Y (Word A Sym) (Blk → Co) Wit Cl} (X : ProxBlocks S Ix St)
    {ev : Pt → Φ} (T : Pts S ev) (ε : ℝ)
    (h : ∀ f p, X.ε0 p + P (fun y : Blk → Y => S.Bad f p (X.kap ∘ y)) ≤ ε) :
    IOPBlocks F Φ Y A Sym Blk Ix St Wit Cl Co Pt ev where
  pI := X.pI
  aI := X.aI
  enc := X.enc
  kap := X.kap
  V := X.V
  tru := S.tru
  Valid f ix x c := X.Circ ix x c ∧ S.Tr f c
  gates := T.gates
  δ := S.δ
  gate_den c g hg := S.gate_den c (ev g.1, g.2) (T.gates_in c g hg)
  Ext p := ((S.Lam (S.name p)).find? fun c =>
    decide (X.Circ (X.rd p).1 (X.rd p).2.1 c ∧ S.Fit (X.rd p).2.2 p c)).getD default
  u := T.u
  J := T.J
  J_card := T.J_card
  Bad f p ρ := X.Bad p ρ ∨ S.Bad f p ρ
  Bad_meas p f g a ρ b := b.imp id (T.meas p f g a ρ)
  ε := ε
  Bad_den f p := (P_or _ _).trans ((add_le_add (X.den p) le_rfl).trans (h f p))
  sound f ix x z p' p ρ v r e cl nb tr := by
    obtain ⟨rd, c, m, a⟩ := X.sound ix x z p' p ρ v r e (cl.imp fun _ _ b => .inl b) fun b => nb (.inl b)
    have k := S.sound f z p tr fun q ρ m l => Clean1.prefix l (cl.imp fun _ _ b => .inr b)
    rw [rd]
    cases hf : (S.Lam (S.name p)).find? fun c => decide (X.Circ ix x c ∧ S.Fit z p c) with
    | none => exact absurd (decide_eq_true a) (List.find?_eq_none.1 hf c m)
    | some c' =>
      have b : X.Circ ix x c' ∧ S.Fit z p c' := by simpa using List.find?_some hf
      have t := k c' (List.mem_of_find?_eq_some hf) b.2
      exact ⟨⟨b.1, t⟩, fun g hg => S.gate_tr f c' t (ev g.1, g.2) (T.gates_in c' g hg)⟩
  u' := T.u'
  tree := T.tree
  Jc := T.Jc
  Jt := T.Jt
  Jc_card := T.Jc_card
  Jt_card := T.Jt_card
  lag := T.lag
end compose

variable {K σ J N Cn A Sym Blk Ix St Wit Co : Type*} [Field K] [Fintype K] [Fintype J] [Fintype N]
  [Fintype Cn] [Fintype Blk] [DecidableEq Blk]

/-- points of a curve at the parameters Ts -/
def cpts (γ : σ → Polynomial K) (Ts : Finset K) : Finset (σ → K) := Ts.image fun s i => (γ i).eval s
omit [Fintype K] [Fintype J] in
/-- D e + 1 points fix f on the curve -/
theorem cpts_agree (V : Submodule K (MvPolynomial σ K)) [FiniteDimensional K V] {D e : ℕ}
    (hV : ∀ p ∈ V, p.totalDegree ≤ D) (γ : σ → Polynomial K) (hγ : ∀ i, (γ i).natDegree ≤ e) (Ts : Finset K)
    (hT : D * e < Ts.card) {S : Finset (σ → K)} (hS : cpts γ Ts ⊆ S) {f g : Dual K V →ₗ[K] (J → K)}
    (h : Agree (spanPts K (pev V) S) f g) : Agree (qry V γ) f g := by
  obtain ⟨v, rfl⟩ := (orc K V J).surjective f
  obtain ⟨v', rfl⟩ := (orc K V J).surjective g
  refine (qry_agree_iff V γ v v').2 fun k => Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ Ts
    (fun s hs => ?_) (max_lt ((curve_deg _ (hV _ (v k).2) _ hγ).trans_lt hT)
      ((curve_deg _ (hV _ (v' k).2) _ hγ).trans_lt hT))
  rw [curve_eval, curve_eval]
  exact congrFun (h _ (mem_spanPts (hS (mem_image_of_mem _ hs)))) k
omit [Fintype K] [Fintype J] in
theorem agree_fsup {Φ Y ι : Type*} [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y] (I : Finset ι)
    (U : ι → Submodule K Φ) {f g : Φ →ₗ[K] Y} (h : ∀ i ∈ I, Agree (U i) f g) : Agree (I.sup U) f g :=
  (Finset.sup_le (a := LinearMap.eqLocus f g) h :)

def Pre.rnd {α C : Type*} : Pre α C → ℕ | .start _ => 0 | .next p _ _ => p.rnd + 1
theorem Pre.first_le {α C : Type*} (p : Pre α C) : (Pre.start p.first).Le p := by
  induction p with
  | start => exact .refl _
  | next p ρ m ih => exact .step ρ m ih

variable (t1 : A) (L L' : ℕ) (lamW : Word A Sym → List Wit) (hL : ∀ m, (lamW m).length ≤ L)
  (lamP : Word A Sym → Finset (Polynomial K)) (hL' : ∀ m, (lamP m).card ≤ L')
  (k0 : (Blk → Co) → Cn) (k1 : (Blk → Co) → K) (c0 : Cn)
/-- Π_1 is the tree under slot t1 of message 1; α is coin 1; Π_2 is message 2; β is coin 2 -/
def layCurve : Lay K Cn (Word A Sym) (Blk → Co) Wit where
  name p := .start p.first
  name_le := Pre.first_le
  L := L
  Lam p := if (p.first [t1]).isSome then lamW fun pos => p.first (t1 :: pos) else []
  Lam_len p := by split_ifs; exacts [hL _, Nat.zero_le _]
  role := Pre.rnd
  k0 := k0
  k1 := k1
  cOf p := match p with | .start _ => c0 | .next _ ρ _ => k0 ρ
  L' _ := L'
  LamP p := lamP p.top
  LamP_card _ := hL' _

variable (V : Submodule K (MvPolynomial σ K)) [FiniteDimensional K V] (f0 : J → MvPolynomial σ K) (D D' : ℕ)
  (hV : ∀ p ∈ V, p.totalDegree ≤ D) {g : Gate1 K J N Cn} (rows : Wit → Rows1 σ g)
  (Ts : Finset K) (hT : Ts.card = D * g.e + 1)
def lpts (l : List Wit) : Finset (σ → K) := l.toFinset.biUnion fun w => cpts (rows w).γ Ts
omit [Fintype K] [Fintype N] in
include hT in
theorem lpts_card (l : List Wit) (h : l.length ≤ L) : (lpts rows Ts l).card ≤ L * (D * g.e + 1) :=
  (card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans hT.le).trans
    (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans h))

def ptsCurve : Pts ((layCurve t1 L L' lamW hL lamP hL' k0 k1 c0).step1 V f0 D D' hV rows) (pev V) where
  gates w := (univ : Finset N).toList.map fun n => ((rows w).x n,
      fun y => ∀ j, True → val (f0 j) ((rows w).x n) + y j = (rows w).y n j)
  gates_in w γ h := by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨n, hn, rfl⟩
  u := L * (D * g.e + 1)
  J p := if p.rnd ≤ 1 then lpts rows Ts ((layCurve t1 L L' lamW hL lamP hL' k0 k1 c0).Lam p) else ∅
  J_card p := by
    split_ifs
    · exact lpts_card L D rows Ts hT _ (Lay.Lam_len _ p)
    · simp
  meas p f f' h ρ b := by
    have r : p.rnd ≤ 1 := by
      rcases b with b | b
      · exact (le_of_eq b.1).trans zero_le_one
      · exact le_of_eq b.1
    rw [if_pos r] at h
    exact ((layCurve t1 L L' lamW hL lamP hL' k0 k1 c0).step1 V f0 D D' hV rows).Bad_meas p f f' (agree_fsup _ _ fun w hw => cpts_agree V hV _ (rows w).γ_deg Ts (by omega)
      (subset_biUnion_of_mem (fun w => cpts (rows w).γ Ts) hw) h) ρ b
  u' := L * (D * g.e + 1)
  tree t := t = t1
  Jc p _ := lpts rows Ts ((layCurve t1 L L' lamW hL lamP hL' k0 k1 c0).Lam p)
  Jt _ m := lpts rows Ts (lamW m)
  Jc_card p _ := lpts_card L D rows Ts hT _ (Lay.Lam_len _ p)
  Jt_card _ m := lpts_card L D rows Ts hT _ (hL m)
  lag p := by
    cases p with
    | start m =>
      by_cases h : (m [t1]).isSome
      · exact .inr (.inr ⟨t1, rfl, h, by simp [Pre.rnd, layCurve, Pre.first, Pre.top, h]⟩)
      · exact .inl (by simp [layCurve, Pre.first, h, lpts])
    | next p ρ m =>
      refine .inr (.inl ⟨p, ρ, m, rfl, ?_⟩)
      split_ifs
      · exact subset_rfl
      · exact empty_subset _

/-- **The one-curve IOP meets both compiler conditions.** X.ε0 is 0 in the two gate rounds and ≤ ε0 later; coins α, β have
point masses ≤ μ (1/|S|). -/
def oneCurveIop [Inhabited Wit]
    (X : ProxBlocks ((layCurve t1 L L' lamW hL lamP hL' k0 k1 c0).step1 V f0 D D' hV rows) Ix St)
    (hD : D ≤ D') (hf0 : ∀ j, (f0 j).totalDegree ≤ D') (μ ε0 : ℝ)
    (m0 : ∀ c, P (fun y : Blk → J → K => k0 (X.kap ∘ y) = c) ≤ μ)
    (m1 : ∀ c, P (fun y : Blk → J → K => k1 (X.kap ∘ y) = c) ≤ μ)
    (hε : ∀ p, X.ε0 p ≤ if p.rnd ≤ 1 then 0 else ε0) :
    IOPBlocks K (Dual K V) (J → K) A Sym Blk Ix St Wit ((σ → K) × (J → K)) Co (σ → K) (pev V) :=
  X.iop (ptsCurve t1 L L' lamW hL lamP hL' k0 k1 c0 V f0 D D' hV rows Ts hT)
    (max ε0 (max (L * (g.N0 * μ)) (L * L' * ((D' * g.e : ℕ) * μ)))) fun f p => by
      have a := (layCurve t1 L L' lamW hL lamP hL' k0 k1 c0).den1 V f0 D D' hV rows
        (fun y : Blk → J → K => X.kap ∘ y) μ μ hD hf0 m0 m1 f p
      refine (add_le_add (hε p) a).trans ?_
      show _ + Lay.err1 _ D' g μ μ 0 p.rnd ≤ _
      rcases p.rnd with _ | _ | n <;> simp [Lay.err1, layCurve]

theorem gate_iop_numbers [Inhabited Wit] (X hD hf0 μ ε0 m0 m1 hε) :
    let O := oneCurveIop (Ix := Ix) (St := St) t1 L L' lamW hL lamP hL' k0 k1 c0 V f0 D D' hV rows Ts hT X hD hf0 μ ε0 m0 m1 hε
    O.ε = max ε0 (max (L * (g.N0 * μ)) (L * L' * ((D' * g.e : ℕ) * μ))) ∧ O.u = L * (D * g.e + 1) ∧
      O.u' = L * (D * g.e + 1) ∧ O.δ = 1 / (Fintype.card K : ℝ) ^ Fintype.card J ∧
      (∀ f ix x c, O.Valid f ix x c ↔ X.Circ ix x c ∧ (rows c).True' (pol V f0 f)) ∧
      ∀ f z, O.tru f z ↔ ∀ j, val (pol V f0 f j) z.1 = z.2 j :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => .rfl, fun _ _ => .rfl⟩
end
end LowDegreeOracle
#print axioms LowDegreeOracle.ProxBlocks.iop
#print axioms LowDegreeOracle.oneCurveIop
#print axioms LowDegreeOracle.gate_iop_numbers
