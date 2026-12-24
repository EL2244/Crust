import Gyre.Async.Proof.Keys.CircMap
import Gyre.Async.Proof.Keys.GoodAll
import Gyre.Async.Proof.Keys.MapSpec
import Gyre.Async.Proof.Keys.MapStepSub
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Θ Θ₂ : One L} (E : Env L) (ω : Ω I) (σ : State ℕ (V L))

theorem c_circ : (E.c ω).circ = E.p.circuit E.u ω.H := rfl
theorem c_fits : Plan.Fits (E.c ω) E.p.counts E.p.roots (E.p.whole E.u ω.H) := fits_params E.p E.u ω.H ω.τ ω.υ ω.π _ E.dims (tau_mem ω) (upsilon_mem ω)
theorem prods_lift' {s η vals k} {y} (h : y ∈ (E.c ω).circ.prods s η vals k) :
    ∃ a b l : Sv, y = (E.p.lift a, E.p.lift b, E.p.lift l) := by
  have e : (E.c ω).circ.prods s η vals k = (E.p.whole E.u ω.H).prods s η vals k := rfl
  rw [e, prods_eq] at h
  split_ifs at h
  · have e2 : (E.p.base ω.H (E.p.keyAt E.u s)).prods s η vals k =
        (E.p.circ ω.H (E.p.keyAt E.u s)).prods s η vals k := rfl
    rw [e2] at h
    obtain ⟨-, -, n, a, b, l, i, -, rfl⟩ := Sg.prods_lift h
    exact ⟨_, _, _, rfl⟩
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 h
    exact ⟨_, _, _, rfl⟩
theorem c_nodes : (E.c ω).I = nodes := rfl
theorem c_cor : (E.c ω).cor = E.p.cor := rfl
theorem c_nu (s η k i) : (E.c ω).circ.nu s η (.pre k) i = .pk (2 + E.p.counts.e s) (E.p.counts.places1 s η (.nu k i)) := rfl
theorem digestW_in {s : Sd L} (dg : Option (Digest ℕ (V L))) (hs : ∀ d ∈ dg, d.sid = s) (t : ℕ) :
    digestWeights (E.c ω) dg t ∈ inE L (degree s.committee) := by
  rcases dg with _ | dg
  · exact zero_mem _
  · obtain rfl := hs dg rfl
    show bitProd 28 (fun b => diag (nth (ω.τ (.kings dg)) b)) t ∈ _
    unfold bitProd
    refine prod_mem fun b _ => ?_
    split_ifs
    exacts [diag_inE (nth_tau_mem ω (.kings dg) b), one_mem _]
theorem triple_scalar (s η vals k t) (x : Wire → V L) : let y := tripleAt (listOf (E.c ω) s η vals (.pre k)) t
    evL x y.1 ∈ Set.range (algebraMap Fq (V L)) ∧ evL x y.2.1 ∈ Set.range (algebraMap Fq (V L)) ∧
      evL x y.2.2 ∈ Set.range (algebraMap Fq (V L)) := by
  intro y
  have hy : y = (0, 0, 0) ∨ y ∈ listOf (E.c ω) s η vals (.pre k) := by
    simp only [y, tripleAt, List.getD_eq_getElem?_getD]
    rcases h : (listOf (E.c ω) s η vals (.pre k))[t]? with _ | z
    · exact .inl rfl
    · exact .inr (List.mem_of_getElem? h)
  rcases hy with e | hy
  · rw [e]; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 hy
    obtain ⟨a, b, l, rfl⟩ := prods_lift' E ω hz
    rw [← e]
    exact ⟨lift_scalar _ _ (onFirst x), lift_scalar _ _ (onFirst x), lift_scalar _ _ (onFirst x)⟩
theorem preVals_scalar {s η vals k} (hm : (E.c ω).circ.mode s η k = .mul) (x : Wire → V L) (t : ℕ) :
    ((E.c ω).preVals s η vals k x).getD t 0 ∈ Set.range (algebraMap Fq (V L)) := by
  rw [Ctx.preVals, if_pos hm, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases h : ((E.c ω).circ.prods s η vals k)[t]? with _ | y
  · exact ⟨0, by simp⟩
  · obtain ⟨a, b, l, rfl⟩ := prods_lift' E ω (List.mem_of_getElem? h)
    obtain ⟨a1, e1⟩ := lift_scalar E.p.toSetup a (onFirst x)
    obtain ⟨a2, e2⟩ := lift_scalar E.p.toSetup b (onFirst x)
    obtain ⟨a3, e3⟩ := lift_scalar E.p.toSetup l (onFirst x)
    exact ⟨a1 * a2 - a3, by simp only [Option.map_some, Option.getD_some, ← e1, ← e2, ← e3, map_sub, map_mul]⟩
theorem preVals_in {e : ℕ} (s η vals k) (x : Wire → V L) (t : ℕ) : ((E.c ω).preVals s η vals k x).getD t 0 ∈ inE L e := by
  by_cases hm : (E.c ω).circ.mode s η k = .mul
  · exact scalar_inE (preVals_scalar E ω hm x t)
  · refine getD_mem _ (fun y hy => ?_) t
    rw [Ctx.preVals, if_neg hm] at hy
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hy
    have hs : s.hd.kind = .sign := by
      by_contra hk
      exact hm (show (E.p.whole E.u ω.H).mode s η k = .mul by rw [mode_eq, if_neg hk])
    have e : (E.c ω).circ.forms s η none vals (.pre k) = (E.p.base ω.H (E.p.keyAt E.u s)).forms s η none vals (.pre k) := by
      show (E.p.whole E.u ω.H).forms s η none vals (.pre k) = _
      rw [forms_eq]
    rw [e] at hφ
    obtain ⟨op, -, h⟩ := List.mem_flatMap.1 hφ
    cases op with
    | reveal n v =>
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h
      exact scalar_inE (lift_scalar E.p.toSetup _ _)
    | _ => simp at h
theorem wire_pk_in (s ys Ds pt e ps) : (E.c ω).wire .none s ys Ds pt (.pk (2 + e) ps) ∈ inE L e := by
  rw [Values.wire_pk]
  split_ifs
  · refine list_sum_mem fun y hy => ?_
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    have e1 : (E.c ω).circ.pack (2 + e) z.2 = E.p.ways.sc.smulRight (E.p.ways.coeff (2 + e) z.2) := rfl
    rw [e1, LinearMap.smulRight_apply, Plan.coeff_basis]
    exact Subalgebra.smul_mem _ (diag_inE ((E.p.X e).gen ^ z.2).2) _
  · exact zero_mem _

theorem c_chkForms (s η pub st j pf e) : (E.c ω).chkForms s η pub st j pf e =
    if pf.masked.length = 2 * (E.box ω).rounds s [η] st 1 + 2 then
      chkFormsP (E.c ω) (E.box ω) s η pub st j pf e else ⟨0, if e = 2 then 1 else 0⟩ := rfl
theorem c_chkMasked (s η pub st j dg u) : (E.c ω).chkMasked s η pub st j dg u =
    chkMaskedP (E.c ω) (E.box ω) s η pub st j dg u := rfl

theorem first_pk (s D e ps) : E.first ω Θ s D (.pk e ps) = 0 := rfl
theorem first_a (s D b r g) : E.first ω Θ s D (.a b r g) ∈ Set.range (algebraMap Fq (V L)) := by
  unfold Env.first
  dsimp only
  split_ifs
  exacts [⟨_, rfl⟩, ⟨0, map_zero _⟩]
theorem nus_in (s pub k dg i) : E.nus ω Θ s pub k dg i ∈ inE L (degree s.committee) := by
  simp only [Env.nus]
  split_ifs with h
  exacts [h.choose_spec.1 i, zero_mem _]
theorem second_in (s D e ps) : E.second ω Θ σ s D (.pk e ps) ∈ inE L (degree s.committee) := by
  unfold Env.second
  dsimp only
  split_ifs
  · split
    exacts [nus_in .., zero_mem _]
  · rw [first_pk]; exact zero_mem _
theorem kmask_in (s pub k dg j pf n) (hs : dg.sid = s) (hp : (E.c ω).honest s j → ∀ d ∈ pf.dg, d.sid = s) :
    E.kmask ω Θ σ s pub k dg j pf n ∈ inE L (degree s.committee) := by
  have hc := chain_inE (e := degree s.committee) (x := fun last v => ω.τ (.check s (.pre k) j last ⟨some dg, [], pf.ts, v⟩))
    fun last v c => tau_mem ω (.check s (.pre k) j last ⟨some dg, [], pf.ts, v⟩) c
  have hw := digestW_in E ω (s := s) (some dg) fun _ h => Option.some.inj h ▸ hs
  have hx : ∀ x t, evL x (digestWeights (E.c ω) (some dg) t •
      (tripleAt (listOf (E.c ω) s ((E.c ω).shapeOn .none s pub) pub.vals (.pre k)) t).1) ∈ inE L (degree s.committee) := fun x t => by
    rw [map_smul]; exact mul_mem (hw _) (scalar_inE (triple_scalar E ω _ _ _ _ t x).1)
  have hy : ∀ x t, evL x (tripleAt (listOf (E.c ω) s ((E.c ω).shapeOn .none s pub) pub.vals (.pre k)) t).2.1 ∈ inE L (degree s.committee) :=
    fun x t => scalar_inE (triple_scalar E ω _ _ _ _ t x).2.1
  unfold Env.kmask
  dsimp only
  split_ifs with hh
  · have he : ∀ e < 2, ((E.c ω).chkForms s ((E.c ω).shapeOn .none s pub) pub (.pre k) j pf e).ev
        ((E.c ω).wires .none s pub ((E.c ω).truePt s j)) ∈ inE L (degree s.committee) := fun e he => by
      have hd := chain_inE (e := degree s.committee) (x := fun last v => ω.τ (.check s (.pre k) j last ⟨pf.dg, [], pf.ts, v⟩))
        fun last v c => tau_mem ω (.check s (.pre k) j last ⟨pf.dg, [], pf.ts, v⟩) c
      rw [c_chkForms]
      split_ifs with h1 h2
      · rw [chkFormsP, chainForm_ev]
        interval_cases e
        · refine add_mem (wire_pk_in ..) (mul_mem (hd _).2.1 (sub_mem (extendAt_mem _ (fun t => ?_) fun _ => (hd _).1) (wire_pk_in ..)))
          rw [map_smul]; exact mul_mem (digestW_in E ω pf.dg (hp hh) _) (scalar_inE (triple_scalar E ω _ _ _ _ t _).1)
        · exact add_mem (wire_pk_in ..) (mul_mem (hd _).2.1 (sub_mem (extendAt_mem _ (hy _) fun _ => (hd _).1) (wire_pk_in ..)))
      · omega
      · simp [Form.ev]
    refine mul_mem (inverse_inE (alg_inE _)) ?_
    exact (masksFor_subS _ (fun v => (hc v).1) (hc _).2.1 (hc _).2.2.1 (hx _) (hy _) (hx _) (hy _) (he 0 (by omega))
      (he 1 (by omega)) n)
  · refine endShift_inS _ (Subalgebra.algebraMap_mem _ _) (fun v => (hc v).1) (hc _).2.1 (hc _).2.2.1
      (fun t => linL_mem _ (fun x => hx x t) _) (fun t => linL_mem _ (fun x => hy x t) _) (sub_mem ?_ ?_) n
    · simp only [chkSum, thirdSum, map_sub, map_add, map_sum, map_smul, linL_const, linL_proj, smul_eq_mul]
      refine sub_mem (add_mem (zero_mem _) (sum_mem fun t _ => mul_mem (hw _) (linL_mem _ (fun x =>
        scalar_inE (triple_scalar E ω _ _ _ _ t x).2.2) _))) (sum_mem fun i _ => mul_mem (pow_mem (natCast_mem _ _) _) ?_)
      exact second_in ..
    · exact sum_mem fun t _ => mul_mem (hw _) (sub_mem (preVals_in ..) (preVals_in ..))
theorem digOf_sid {s k dg} (h : digOf σ s k = some dg) : dg.sid = s := by
  unfold digOf at h
  split_ifs at h with e
  exact Option.some.inj h ▸ e.choose_spec.2.1
theorem target_in {s D} (h : HeldAt E ω σ s D) (e ps) : E.target ω Θ σ s D (.pk e ps) ∈ inE L (degree s.committee) := by
  unfold Env.target
  dsimp only
  split_ifs
  · split
    · next h2 h3 => exact kmask_in E ω σ _ _ _ _ _ _ _ (digOf_sid σ h2) fun _ => h.named _ _ _ h3
    · exact zero_mem _
  · exact second_in ..
theorem second_flat (s D) {w : Wire} (hw : ∀ e ps, w ≠ .pk e ps) : E.second ω Θ σ s D w = E.first ω Θ s D w := by
  unfold Env.second
  exact dif_neg fun ⟨_, _, _, h⟩ => hw _ _ h
theorem target_flat (s D) {w : Wire} (hw : ∀ e ps, w ≠ .pk e ps) : E.target ω Θ σ s D w = E.first ω Θ s D w := by
  unfold Env.target
  exact (dif_neg fun ⟨_, _, _, _, h⟩ => hw _ _ h).trans (second_flat E ω σ s D hw)
end Gyre.Async.Coupling
