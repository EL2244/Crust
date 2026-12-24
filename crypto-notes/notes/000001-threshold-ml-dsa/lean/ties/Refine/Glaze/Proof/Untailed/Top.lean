import Refine.Glaze.Proof.Untailed.Cut
import Refine.Glaze.Proof.Bytes.Apart
import Refine.Glaze.Witness.Carried.Flows
import Common.Tools.Mean
/-! # The limit of long tapes -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Filter
variable {Y : Setup} {K : Funs Y} {n : ℕ} {K' : Funs (Y.longer n)}

theorem run_cut (l : Y.L ≤ n) (c : OnCut K n K') (h g) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) {α : Type}
    (p : Prog (Asked Y) (Shown₆ Y) α) : ∀ s : Hosted Y,
    lawWith (hostBytes K' h g dealt) (p.via fun y => y.back n <$> call (R := Shown₆ (Y.longer n)) (y.longer n)) (s.longer n) =
      (lawWith (hostCut K n h (cutAll n g) dealt) p s).map fun r => (r.1, r.2.longer n) := by
  induction p with
  | ret a => exact fun s => by rw [lawWith, PMF.pure_map]; rfl
  | draw q k ih => exact fun s => (congrArg q.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    intro s
    let F (r : Shown₆ Y y × Hosted (Y.longer n)) := lawWith (hostBytes K' h g dealt)
      ((k r.1).via fun y => y.back n <$> call (R := Shown₆ (Y.longer n)) (y.longer n)) r.2
    refine (PMF.bind_map (hostBytes K' h g dealt (y.longer n) (s.longer n)) (fun r => (y.back n r.1, r.2)) F).symm.trans ?_
    rw [host_longer l c, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem wins_cut (g : (Y.longer n).Tables) (k o) (s : Hosted Y) : Wins g k o (s.longer n) = Wins (cutAll n g) k o s := by
  have v {Y : Setup} (g : Y.Tables) : fixed g (Y.S.verify (k, 0) k.pk o.1 (Fips204.decodeSig o.2)) =
      fixed (fun x => (g (.inl (.inl x)) : Out)) (Common.accepts call 55 k.pk o.1 (Fips204.decodeSig o.2)) := by
    have e : Y.S.verify (k, 0) k.pk o.1 (Fips204.decodeSig o.2) = (Common.accepts call 55 k.pk o.1 (Fips204.decodeSig o.2)).via
        fun x => call (R := Streams.Hashes₅ Y.N) (.inl (.inl x)) := by
      rw [Common.via_accepts']
      exact Common.via_accepts' ..
    rw [e]
    exact fixed_through (fun _ => rfl) _
  unfold Wins
  rw [v, v]
  rfl
theorem bytes_cut (l : Y.L ≤ n) (c : OnCut K n K') (A : Reader Y) (h g) : winsBytes K' (A.longer n) (h, g) = winsCut K A n (h, cutAll n g) := by
  unfold winsBytes winsCut
  rw [setup_law, setup_law]
  refine congrArg (fun p : PMF Prop => p True) ?_
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => congrArg _ (funext fun P => ?_)))
  refine (congrArg (PMF.map _) (run_cut l c h g _ (A _) {})).trans ?_
  rw [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun z => wins_cut ..)

/-! ## Longer tables -/
/-- A tape of L bytes, filled up by e. -/
def fillTo (n : ℕ) : (z : Y.Point) → (Fin n → Fin 256) → Streams.Hashes₅ Y.N z → Streams.Hashes₅ (Y.longer n).N z
  | .inr (.commit ..), e, v => fun j : Fin n => if h : j.val < Y.L then v ⟨j, h⟩ else e j
  | .inl _, _, v | .inr (.pool ..), _, v | .inr (.salt ..), _, v | .inr (.score ..), _, v | .inr (.start ..), _, v | .inr (.block ..), _, v => v
theorem cut_fill (l : Y.L ≤ n) (z : Y.Point) (e v) : cutTo n z (fillTo n z e v) = v := by
  rcases z with z | z
  · rfl
  cases z <;> try rfl
  exact funext fun j => (dif_pos (j.isLt.trans_le l)).trans (dif_pos j.isLt)
theorem fill_law (l : Y.L ≤ n) (z : Y.Point) :
    (Common.unif (Fin n → Fin 256)).bind (fun e => (Streams.oracles Y.N z).map (fillTo n z e)) = Streams.oracles (Y.longer n).N z := by
  have same (e : ∀ x, (Streams.oracles Y.N z).map (fillTo n z x) = Streams.oracles (Y.longer n).N z) :
      (Common.unif (Fin n → Fin 256)).bind (fun e => (Streams.oracles Y.N z).map (fillTo n z e)) = Streams.oracles (Y.longer n).N z := by
    rw [funext e, PMF.bind_const]
  rcases z with z | z
  · exact same fun _ => PMF.map_id _
  cases z <;> try exact same fun _ => PMF.map_id _
  let Φ (p : (Fin n → Fin 256) × (Fin Y.L → Fin 256)) : (Fin n → Fin 256) × (Fin Y.L → Fin 256) :=
    (fun j => if h : j.val < Y.L then p.2 ⟨j, h⟩ else p.1 j, fun j => p.1 ⟨j, j.isLt.trans_le l⟩)
  have inv : Involutive Φ := fun p => Prod.ext (funext fun j => by
    simp only [Φ]
    split
    exacts [rfl, rfl]) (funext fun j => dif_pos j.isLt)
  have e := congrArg (PMF.map Prod.fst) (Common.unif_map_equiv inv.toPerm)
  rw [PMF.map_comp, Common.unif_prod, PMF.map_bind, PMF.map_bind] at e
  simp only [PMF.map_comp, Function.comp_def] at e
  exact e.trans ((congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _))
theorem fill_meas (z : Y.Point) : Measurable fun p : (Y.Point → Fin n → Fin 256) × Y.Tables => fillTo n z (p.1 z) (p.2 z) :=
  Measurable.comp (g := fun x : (Fin n → Fin 256) × Streams.Hashes₅ Y.N z => fillTo n z x.1 x.2) (f := fun p : (Y.Point → Fin n → Fin 256) × Y.Tables => (p.1 z, p.2 z))
    (measurable_of_countable _) (((measurable_pi_apply z).comp measurable_fst).prodMk ((measurable_pi_apply z).comp measurable_snd))
theorem fill_tables (l : Y.L ≤ n) : ((Measure.infinitePi fun _ : Y.Point => (Common.unif (Fin n → Fin 256)).toMeasure).prod
      (Measure.infinitePi fun z => (Streams.oracles Y.N z).toMeasure)).map (fun p z => fillTo n z (p.1 z) (p.2 z)) =
    Measure.infinitePi fun z => (Streams.oracles (Y.longer n).N z).toMeasure := by
  refine Cells.map_cells _ _ _ (fun z p => fillTo n z (p.1 z) (p.2 z)) fill_meas (fun z => {z}) (fun z => {z})
    (fun z p p' a b => by dsimp only; rw [a z rfl, b z rfl]) (fun z z' e => by simp [e]) fun z => Measure.ext_of_singleton fun v => ?_
  have s : (fun p : (Y.Point → Fin n → Fin 256) × Y.Tables => fillTo n z (p.1 z) (p.2 z)) ⁻¹' {v} =
      ⋃ e, ((fun t => t z) ⁻¹' {e}) ×ˢ ((fun g : Y.Tables => g z) ⁻¹' (fillTo n z e ⁻¹' {v})) := by
    ext p; simp
  rw [Measure.map_apply (fill_meas z) .of_discrete, PMF.toMeasure_apply_singleton _ _ .of_discrete, ← fill_law l, PMF.bind_apply, s, measure_iUnion]
  · refine tsum_congr fun e => ?_
    rw [Measure.prod_prod, ← Measure.map_apply (measurable_pi_apply z) .of_discrete, ← Measure.map_apply (measurable_pi_apply z) .of_discrete,
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ _ .of_discrete,
      ← PMF.toMeasure_apply_singleton _ v .of_discrete, PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) .of_discrete]
  · exact fun a b e => Set.disjoint_left.2 fun p x y => e (x.1.symm.trans y.1)
  · exact fun e => (measurable_pi_apply z .of_discrete).prod (measurable_pi_apply z .of_discrete)

/-! ## The claim -/
theorem calls_longer (row : Y.ρ ∈ rows) (K : Calls Y) (n : ℕ) : ∃ K' : Calls (Y.longer n), OnCut K.toFuns n K'.toFuns := by
  have hN : Y.ρ.N < 2 ^ 16 := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  choose t ht using fun g : (Y.longer n).Tables => Reader.named_parts (Y := Y) hN
    (fun a f => g (.inr (.commit a.1 a.2)) = string n f 0) (fun a => Reader.ex_tape _) false
  refine ⟨⟨⟨K.φ, fun g B => { K.X (cutAll n g) B with H := fun l y => if l = "glaze/commit" then t g y else (K.X (cutAll n g) B).H l y }⟩,
    fun g B d => ?_⟩, rfl, fun h g B => ?_⟩
  · have R := K.reads (cutAll n g) B fun z => by
      rcases z with z | z
      · exact d (.inl z)
      have := d (.inr z)
      cases z
      case commit => exact PMF.mem_support_uniformOfFintype (α := Fin Y.L → Fin 256) _
      all_goals exact this
    refine ⟨fun z => ?_, R.steers, R.commits, R.opens, R.proves, R.verifies⟩
    have w := R.gives z
    rcases z with (_ | (z | z) | z) | z
    · exact w
    all_goals cases z
    all_goals first | exact w | exact fun c => ht g (_, _) c
  · have e : cutAll n (reread h g) = reread h (cutAll n g) := funext fun z => by
      rcases z with (_ | _ | z) | z
      · rfl
      · rfl
      all_goals cases z <;> rfl
    simp only [Funs.over, Outer.over, e]
    rfl
theorem untailed : Untailed := by
  refine fun Y row => ⟨fun K n _ => calls_longer row K n, fun K K' A m ε c e0 => ?_, fun A n o q x h => ?_⟩
  swap
  · exact one_mul q ▸ Common.Hop.calls_via (k := 1) h fun y => Common.Law.calls_map.2 (Common.Hop.calls_call _ (by simp))
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  by_contra no
  push Not at no
  let I (n : ℕ) := ⨅ (u : (Spot → Flow) × (Y.longer n).Tables → ENNReal) (_ : Measurable u) (_ : winsBytes (K' n) (A.longer n) ≤ u), ∫⁻ t, u t ∂both₆ (Y.longer n)
  let J := ⨅ (u : (Spot → Flow) × Y.Tables → ENNReal) (_ : Measurable u) (_ : winsWhole K A ≤ u), ∫⁻ t, u t ∂both₆ Y
  have one {Y : Setup} (w : (Spot → Flow) × Y.Tables → ENNReal) (h : ∀ t, w t ≤ 1) :
      (⨅ (u : (Spot → Flow) × Y.Tables → ENNReal) (_ : Measurable u) (_ : w ≤ u), ∫⁻ t, u t ∂both₆ Y) ≤ 1 :=
    (iInf_le _ fun _ => 1).trans ((iInf_le _ measurable_const).trans ((iInf_le _ h).trans (by simp)))
  have fI (n) : I n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (one _ fun _ => PMF.coe_le_one _ _)
  have fJ : J ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (one _ fun _ => PMF.coe_le_one _ _)
  let δ := ENNReal.ofReal (ε / 2)
  have pick (n) : ∃ v : (Spot → Flow) × Y.Tables → ENNReal, Measurable v ∧ (Y.L ≤ n → winsCut K A n ≤ v ∧ ∫⁻ t, v t ∂both₆ Y ≤ I n + δ) := by
    by_cases l : Y.L ≤ n
    swap; · exact ⟨0, measurable_const, fun a => (l a).elim⟩
    obtain ⟨u, hu⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right (fI n) (show δ ≠ 0 by simpa [δ] using e0))
    obtain ⟨mu, hu⟩ := iInf_lt_iff.1 hu
    obtain ⟨ge, hu⟩ := iInf_lt_iff.1 hu
    let E := Measure.infinitePi fun _ : Y.Point => (Common.unif (Fin n → Fin 256)).toMeasure
    have F : Measurable fun p : (Y.Point → Fin n → Fin 256) × Y.Tables => fun z => fillTo n z (p.1 z) (p.2 z) := Measurable.of_eval fill_meas
    have M : Measurable fun p : ((Spot → Flow) × Y.Tables) × (Y.Point → Fin n → Fin 256) => u (p.1.1, fun z => fillTo (Y := Y) n z (p.2 z) (p.1.2 z)) :=
      mu.comp (measurable_fst.fst.prodMk (F.comp (measurable_snd.prodMk measurable_fst.snd)))
    refine ⟨fun t => ∫⁻ e, u (t.1, fun z => fillTo (Y := Y) n z (e z) (t.2 z)) ∂E, M.lintegral_prod_right', fun _ => ⟨fun t => ?_, le_trans (le_of_eq ?_) hu.le⟩⟩
    · refine le_trans (by simp [E]) (lintegral_mono (f := fun _ => winsCut K A n t) fun e => le_trans (le_of_eq ?_) (ge _))
      rw [bytes_cut l (c n l)]
      exact congrArg (winsCut K A n) (Prod.ext rfl (funext fun z => (cut_fill l z _ _).symm))
    · rw [lintegral_prod _ M.lintegral_prod_right'.aemeasurable, lintegral_prod _ mu.aemeasurable]
      refine lintegral_congr fun h => ?_
      rw [← fill_tables l]
      exact (lintegral_prod_symm _ ((mu.comp (measurable_prodMk_left (x := h))).comp F).aemeasurable).symm.trans
        (lintegral_map (mu.comp (measurable_prodMk_left (x := h))) F).symm
  choose v mv hv using pick
  obtain ⟨N, sub, mN, null⟩ := exists_measurable_superset_of_null (ae_iff.1 (Measure.quasiMeasurePreserving_fst.ae (allEnd row) : ∀ᵐ t ∂both₆ Y, _))
  have up : J ≤ liminf (fun n => ∫⁻ t, v n t ∂both₆ Y) atTop := by
    refine (iInf_le _ fun t => if t ∈ N then 1 else liminf (v · t) atTop).trans ((iInf_le _ (Measurable.ite mN measurable_const (.liminf mv))).trans
      ((iInf_le _ fun t => ?_).trans ((lintegral_congr_ae ?_).le.trans (lintegral_liminf_le mv))))
    · dsimp only
      split
      · exact PMF.coe_le_one _ _
      · exact (whole_le K A row (not_not.1 fun a => ‹t ∉ N› (sub a))).trans
          (liminf_le_liminf ((eventually_ge_atTop Y.L).mono fun n l => (hv n l).1 t))
    · exact (measure_eq_zero_iff_ae_notMem.1 null).mono fun t ht => if_neg ht
  have down : liminf (fun n => ∫⁻ t, v n t ∂both₆ Y) atTop ≤ ENNReal.ofReal (J.toReal - ε / 2) := by
    refine liminf_le_of_frequently_le' ((eventually_ge_atTop (max m Y.L)).mono fun n l => ((hv n (le_of_max_le_right l)).2).trans ?_).frequently
    have : (I n).toReal + ε < J.toReal := no n (le_of_max_le_left l)
    rw [← ENNReal.ofReal_toReal (fI n), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have low : (I m).toReal + ε < J.toReal := no m le_rfl
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := I m)]) (up.trans down)
  linarith

end Refine.Glaze.Play
