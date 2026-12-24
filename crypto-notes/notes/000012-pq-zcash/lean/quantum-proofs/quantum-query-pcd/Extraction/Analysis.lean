import Extraction.Flip
/-! The format meets what steps (1) and (2) ask. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
lemma cl_some {p a} (h : S.cl p = some a) : ∃ w, S.bits w = p ∧ ¬ S.App w ∧ S.Z.hd w = a := by
  unfold cl at h
  split_ifs at h with c
  exact ⟨_, c.choose_spec.1, c.choose_spec.2, Option.some.inj h⟩
lemma blk_app {a} (r : S.Z.M.Round a) (n : ¬ S.App a) (i) : ¬ S.App (S.Z.blk i a) := by
  rwa [← S.app_hd, S.Z.hd_blk a i r]
lemma cl_blk {a} (r : S.Z.M.Round a) (n : ¬ S.App a) (i) : S.cl (S.bits (S.Z.blk i a)) = some a := by
  rw [S.cl_bits (S.blk_app r n i), S.Z.hd_blk a i r]
def blkEquiv {a} (r : S.Z.M.Round a) (n : ¬ S.App a) : Blk ≃ {p // S.cl p = some a} :=
  Equiv.ofBijective (fun i => ⟨_, S.cl_blk r n i⟩) ⟨fun i j e => S.Z.blk_inj a r (S.bits.injective (congrArg Subtype.val e)),
    fun ⟨p, h⟩ => by
      obtain ⟨w, rfl, -, e⟩ := S.cl_some h
      obtain ⟨i, rfl⟩ := S.blks a w r e
      exact ⟨i, rfl⟩⟩
def BadAt (ξ : Option W) (t : DB S.cl Y) (f : Φ →ₗ[F] Y) (v : Val S.cl Y ξ) : Prop :=
  ∃ a p, ξ = some a ∧ ¬ S.App a ∧ S.parse t a = some p ∧ (∀ x, S.Z.hd x = a → x ∉ S.Z.Lc.R' (S.Z.O.J p)) ∧
    S.Z.O.Bad f p fun i => S.Z.O.kap (S.Z.o (S.Z.blk i a) + S.val v (S.Z.blk i a))
lemma eps0 : 0 ≤ S.Z.O.ε := (P_nonneg _).trans (S.Z.O.Bad_den 0 (.start fun _ => none))
variable [Fintype W] [Fintype Cu] [Fintype (Φ →ₗ[F] Y)]
lemma mem_out {lg : Finset W} {a} : some a ∈ S.out lg ↔ a ∈ lg := by simp [out]
def ana (n : ℕ) {η : ℝ} (hB : S.Z.O.u' ≤ S.Z.Lc.B') (hη : S.Z.Eta η) (hδ0 : 0 ≤ S.Z.O.δ) (hδ : S.Z.O.δ ≤ η) :
    Ana S.π S.cl (Finset W) (DB S.cl Y) n S.Z.O.ε η ((3 * n + S.Z.O.u' : ℕ) * η) where
  app := none
  out := S.out
  l0 := ∅
  out0 := by simp [out]
  tr ξ D := ξ.elim (fun _ => none) (S.under D)
  tr_self ξ D o := by
    cases ξ with
    | none => rfl
    | some a => exact under_self a o
  tr_thin ξ D i h := by
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 h
    cases ξ with
    | none => exact ⟨∅, by simpa using hδ0.trans hδ, fun _ _ => rfl⟩
    | some w => exact under_thin (hδ0.trans hδ) hη D w a
  u := S.Z.O.u
  J ξ t := (ξ.bind (S.parse t)).elim ∅ S.Z.O.J
  J_card ξ t := by
    cases ξ.bind (S.parse t) with
    | none => simp
    | some p => exact S.Z.O.J_card p
  Bad := S.BadAt
  Bad_inv := by
    rintro _ t f g v m ⟨a, p, rfl, n, e, c, b⟩
    refine ⟨a, p, rfl, n, e, c, S.Z.O.Bad_meas p f _ (fun u hu => ?_) _ b⟩
    rw [Option.bind_some, e, S.van_iff] at m
    have : spanPts F S.Z.Lc.ev (S.Z.O.J p) ≤ LinearMap.ker g := Submodule.span_le.2 (by rintro _ ⟨z, hz, rfl⟩; exact m z hz)
    simp [LinearMap.mem_ker.1 (this hu)]
  Bad_far := by
    rintro _ t f v ⟨a, p, rfl, n, e, c, b⟩ x h m
    obtain ⟨w, rfl, -, hw⟩ := S.cl_some h
    rw [Option.bind_some, e] at m
    exact c w hw (S.far _ _ m)
  Bad_den ξ t f := by
    by_cases c : ∃ a p, ξ = some a ∧ ¬ S.App a ∧ S.parse t a = some p
    · obtain ⟨a, p, rfl, n, e⟩ := c
      have r := parse_round e
      refine le_trans ?_ ((P_equiv (((S.blkEquiv r n).arrowCongr (Equiv.refl Y)).symm.trans
        (Equiv.addLeft fun i => S.Z.o (S.Z.blk i a))) _).trans_le (S.Z.O.Bad_den f p))
      refine P_mono ?_
      rintro v ⟨a', p', ⟨⟩, -, e', -, b⟩
      rw [e] at e'; cases e'
      convert b using 2 with i
      rw [val, dif_pos (S.cl_blk r n i)]; rfl
    · exact (P_mono fun v ⟨a, p, h1, h2, h3, _⟩ => c ⟨a, p, h1, h2, h3⟩).trans (P_false.trans_le S.eps0)
  Unc := S.Unc
  unc0 D h := by
    have z : ∀ w, S.q D w = none := fun w => by
      by_contra c
      obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 c
      have : some (S.Z.hd w) ∈ dom none D := by simp [dom, (q_some e).2]
      simp [h] at this
    rintro ((⟨w, w', y, y', -, -, -, -, e, -⟩ | ⟨w, -, y, e, -⟩ | ⟨ω, c⟩) | ⟨a, m, -⟩)
    · simp [z] at e
    · simp [z] at e
    · obtain ⟨b, e, -⟩ := Relation.TransGen.head'_iff.1 c
      exact e.1 (z _)
    · simp at m
  unc_thin l D i h1 h2 h3 := by
    cases i with
    | none => exact absurd h1 h2
    | some a => exact unc_thin (hδ0.trans hδ) hη hδ hB D (mt S.mem_out.2 h2) h3
end Sys
end QueryPcd
