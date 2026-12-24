import Refine.Graupel.Proof.DeliverCode
import Refine.Graupel.Proof.DeliverModel
import Refine.Graupel.Proof.DeliverLucky
import Refine.Graupel.Proof.Game
import Refine.Graupel.Proof.Hash
/-! # A lucky run on the crate's calls ends in a signature -/
noncomputable section
namespace Refine.Graupel.Deliver
open Classical Finset Function Common Common.Threshold Rust _root_.Graupel Deployment MeasureTheory
open scoped ENNReal
variable (D : Deployment) (O : Table') (t : Task) (C : Finset Party) (I : Finset Attempt) (msg : Bytes)

/-- A coupling with no loss serves in both directions. -/
theorem mean_flip {α β : Type} {R : α → β → Prop} {p : PMF α} {p' : PMF β} (h : Coupled R 1 0 p p') (F : α → ℝ≥0∞)
    (F' : β → ℝ≥0∞) (hF : ∀ a, F a ≤ 1) (hF' : ∀ b, F' b ≤ 1) (u : ∀ a b, R a b → F' b ≤ F a) : mean p' F' ≤ mean p F := by
  have sum {γ : Type} (q : PMF γ) (G : γ → ℝ≥0∞) (hG : ∀ c, G c ≤ 1) : mean q G + mean q (fun c => 1 - G c) = 1 := by
    rw [← mean_add, funext fun c => add_tsub_cancel_of_le (hG c), mean_const]
  have := h (fun a => 1 - F a) (fun b => 1 - F' b) (fun _ => tsub_le_self) fun a b r => tsub_le_tsub_left (u a b r) 1
  rw [one_mul, add_zero] at this
  rw [← ENNReal.add_le_add_iff_right (mean_ne_top p' (g := fun b => 1 - F' b) fun _ => tsub_le_self), sum p' F' hF']
  exact (sum p F hF).ge.trans (add_le_add le_rfl this)
theorem bind_true {α : Type} (p : PMF α) (f : α → PMF Prop) : (p.bind f) True = mean p fun a => f a True := by
  rw [← mean_ind_true, mean_bind]; simp only [mean_ind_true]
/-- From one dealt key, the relayed coordinator on the model delivers no more often than the crate's. -/
theorem relayed_le (hP : Parties) {d : Table × (Party → State D.E)} (hd : d ∈ (Common.fixed O (deal D.F D.T D.N)).support)
    (p : D.Player (List Bytes)) (pk : PK) :
    chance D.F D.T D.N O (listWin D.F D.T D.N O msg pk) (run D p
      ⟨fun i => (if i ∈ C then some (d.2 i) else none).isSome, [], fun _ _ => .idle, fun _ _ => none, D.file d.1⟩)
      ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩ ≤
    Common.fixed O ((p.via (D.pass (D.codeStep O))).serve (D.modelWith (D.codeStep O)).answer
      ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩ >>= fun r => pure (Accepted O pk msg r.1)) True := by
  have c := D.run_coupled O hP p _ _ _ (D.link_first O hd C)
  simp only [chance, run, serve_map, serve_serve_pair, serve_via, Common.Threshold.Witness.fixed_bind, bind_true]
  rw [fixed_map', fixed_map', fixed_serve, fixed_serve, mean_map, mean_map]
  refine mean_flip c _ _ (fun _ => PMF.coe_le_one ..) (fun _ => PMF.coe_le_one ..) ?_
  rintro ⟨a, g⟩ ⟨_, w, g'⟩ ⟨rfl, -, l⟩
  exact le_rfl

open _root_.Graupel.Control _root_.Graupel.Live in
theorem key_of {κ : _root_.Graupel.Keys} (h : κ ∈ (Common.fixed O keyGen).support) : κ.table.t = _root_.Common.image κ.table.A κ.s := by
  by_contra no
  have := fixed_zero (g := O) (p := (fun k => k = κ) <$> keyGen) (sure_map.2 (sure_key.mono fun k e e' => no (e' ▸ e)))
  rw [fixed_map'] at this
  exact (PMF.mem_support_iff ..).1 ((PMF.mem_support_map_iff (fun k => k = κ) _ _).2 ⟨κ, h, eq_true rfl⟩) this
theorem deal_mem (x : Deal D.T) (h : x.κ ∈ (Common.fixed O keyGen).support) :
    (x.κ.table, fun i => (⟨D.secrets x i, fun _ => .idle, fun _ => none⟩ : State D.E)) ∈ (Common.fixed O (deal D.F D.T D.N)).support := by
  simp only [deal, Common.Threshold.Witness.fixed_bind, PMF.mem_support_bind_iff]
  refine ⟨x.κ, h, x.a, ?_, x.K, ?_, ?_⟩
  · exact (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · exact (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · rw [fixed_pure, PMF.support_pure]; rfl
open _root_.Graupel.Control _root_.Graupel.Live in
theorem lucky_le (hP : Parties) (hc : Coordinators) (h : D.Honest t C I msg) (x : Deal D.T)
    (hx : x.κ ∈ (Common.fixed O keyGen).support) (exact : D.Exact C x.κ) (st : Stocks (D.X O) O x.κ.table.pk msg) :
    Common.fixed O (D.lucky t C I msg x) True ≤
    Common.fixed O (((D.coordinate t (D.X O) x.κ.table I msg).via (D.pass (D.codeStep O))).serve (D.modelWith (D.codeStep O)).answer
      ⟨⟨x.κ.table, C.toList.map .corrupt⟩, fun i => D.machine (D.secrets x i), ()⟩ >>= fun r =>
        pure (Accepted O x.κ.table.pk msg r.1)) True := by
  obtain ⟨V, hS, hV⟩ := st
  have hd := deal_mem D O x hx
  have hA := (D.dealt_of O hd 0).1.A
  obtain ⟨few, many, good, any, has, -⟩ := id h
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  refine le_trans ?_ (relayed_le D O C msg hP hd _ _)
  refine le_trans ?_ (below_spec hc hS x.κ.table hA h ⟨fun j hj => by simp [(good j hj).2], fun _ _ => rfl, fun _ _ => rfl, le_rfl, nofun⟩ _)
  refine le_trans ?_ (live_le_spec (dealtBy D.F D.T D.N x.κ x.a x.K) hV few many good any has)
  rw [chance_bind]
  refine fixed_mono (Sure.mono (plays_first (dealtBy D.F D.T D.N x.κ x.a x.K) few many good any has) ?_)
  rintro ⟨r, w⟩ u
  by_cases luck : ∃ a, Lucky D.F O x.κ t r w a
  swap
  · rw [fixed_zero ((sure_some x.κ r w).mono fun _ u v => luck (u.1 v))]; exact zero_le
  obtain ⟨b, luck⟩ := luck
  rcases u with failed | ⟨view, kept, told⟩
  · obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
    obtain ⟨_, run, -⟩ := (live j₀ m₀).2
    cases run.symm.trans (failed.2 j₀ m₀).2.1
  · refine (PMF.coe_le_one ..).trans_eq (fixed_one (sure_bind.2 ?_)).symm
    exact plays_strong told few D.sizes.2.2 many good exact (D.law x.κ.table).alike (key_of O hx) luck

theorem sure_mem {Z α : Type} {R : Z → Type} {g : (z : Z) → R z} {p : Prog Z R α} {P : α → Prop} (h : Control.Sure g p P) {a}
    (ha : a ∈ (Common.fixed g p).support) : P a := by
  by_contra no
  have := Live.fixed_zero (g := g) (p := (fun k => k = a) <$> p) (Control.sure_map.2 (h.mono fun k e e' => no (e' ▸ e)))
  rw [fixed_map'] at this
  exact (PMF.mem_support_iff ..).1 ((PMF.mem_support_map_iff (fun k => k = a) _ _).2 ⟨a, ha, eq_true rfl⟩) this
/-- No move changes the public output of the set-up. -/
theorem pub_stays {τ : Types} {Z α : Type} {R : Z → Type} {S : Scheme τ Z R} (M : Model S) (g : (z : Z) → R z)
    (p : Prog (Move S) Move.Reply α) (w : Config S) : Control.Sure g (p.serve M.answer w) fun r => r.2.log.pub = w.log.pub := by
  induction p generalizing w with
  | ret a => rfl
  | draw q k ih => exact fun b _ => ih b w
  | ask x k ih =>
    refine Control.sure_bind.2 (Control.Sure.mono (P := fun r => r.2.log.pub = w.log.pub) ?_ fun r e => e ▸ ih r.1 r.2)
    cases x with
    | oracle z => rfl
    | step i r x =>
      rw [Model.answer]
      split
      · exact Control.sure_bind.2 (Control.sure_all _ fun _ => Control.sure_bind.2 (Control.sure_all _ fun _ => rfl))
      · rfl
    | corrupt i => rw [Model.answer]; split <;> rfl
    | ideal c x =>
      rw [Model.answer]
      split
      · exact Control.sure_map.2 (Control.sure_all _ fun _ => rfl)
      · rfl

theorem exact_le (hP : Parties) (hc : Coordinators) (h : D.Honest t C I msg)
    (st : ∀ pk : PK, pk.A = O (.expandA pk.rho) → Stocks (D.X O) O pk msg) :
    (Env.fixed O).Pr (D.luckyExact t C I msg) ≤ D.signsAt t C I msg O := by
  unfold signsAt Model.adv Env.Pr
  simp only []
  rw [Env.law_fixed, Env.law_fixed]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  have eC : Common.fixed O ((D.modelWith (D.codeStep O)).game C (fun l g => pure (Accepted O g.log.pub.pk msg l))
      fun v => (D.coordinate t (D.X O) v.1 I msg).via (D.pass (D.codeStep O))) = (Common.fixed O (deal D.F D.T D.N)).bind fun d =>
        Common.fixed O (((D.coordinate t (D.X O) d.1 I msg).via (D.pass (D.codeStep O))).serve (D.modelWith (D.codeStep O)).answer
          ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩ >>= fun r =>
            pure (Accepted O r.2.log.pub.pk msg r.1)) := by
    simp only [Model.game, Model.play, Common.Threshold.Witness.fixed_bind, fixed_map', PMF.bind_map, PMF.bind_bind]
    rfl
  refine le_of_le_of_eq ?_ (congrArg (· True) eC).symm
  simp only [luckyExact, deal, Common.Threshold.Witness.fixed_bind, PMF.bind_bind, fixed_pure, PMF.pure_bind, bind_true]
  refine mean_mono _ fun κ hκ => mean_mono _ fun a _ => mean_mono _ fun K _ => ?_
  by_cases e : D.Exact C κ
  swap
  · exact (Live.fixed_zero (Control.sure_map.2 (Control.sure_all _ fun _ u => e u.2))).trans_le zero_le
  have hA := (D.dealt_of O (deal_mem D O ⟨κ, a, K⟩ hκ) 0).1.A
  have := lucky_le D O t C I msg hP hc h ⟨κ, a, K⟩ hκ e (st _ hA)
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · rw [show (fun x => x ∧ D.Exact C κ) = id from funext fun x => propext (and_iff_left e), id_map]
  · rw [Common.Threshold.Witness.fixed_bind, bind_true]
    refine mean_mono _ fun r hr => ?_
    have e := sure_mem (pub_stays (D.modelWith (D.codeStep O)) O _ _) hr
    rw [fixed_pure, e]

open _root_.Graupel.Control _root_.Graupel.Live in
theorem luck_le (h : D.Honest t C I msg) {ε : ℝ} (pos : 0 ≤ ε) (right : D.E.Correct ε) :
    luck D.F D.T D.N C t I msg - (ε + 2 ^ (-193 : ℝ)) ≤ (Env.random Oracle.dist).Pr (D.luckyExact t C I msg) := by
  have one : luck D.F D.T D.N C t I msg ≤ (Env.random Oracle.dist).Pr (D.luckyExact t C I msg) +
      (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (¬ D.Exact C κ)) := by
    refine random_le _ fun g => fixed_le (sure_all _ fun κ => ?_)
    by_cases e : D.Exact C κ
    · refine le_trans (le_of_eq ?_) le_self_add
      rw [show (fun x => x ∧ D.Exact C κ) = id from funext fun x => propext (and_iff_left e)]
      simp only [id_map]
      rfl
    · rw [fixed_one (p := pure (¬ D.Exact C κ)) e]; exact (PMF.coe_le_one ..).trans le_add_self
  have three : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (¬ D.Exact C κ)) ≤ ε + 2 ^ (-193 : ℝ) := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg pos (Real.rpow_nonneg zero_le_two _))
      (inexact_le D.sizes.2.1 D.sizes.2.2 h.1 pos right)
  linarith
end Refine.Graupel.Deliver

namespace Refine.Graupel
open Common MeasureTheory
theorem delivers_of (hP : Parties) (hc : Coordinators) : Delivers := by
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  refine ⟨fun D t C I msg h => ⟨fun O x hx e st => ?_, fun O st => Deliver.exact_le D O t C I msg hP hc h st,
    Integrable.of_bound (measurable_pr_oracle _).aestronglyMeasurable 1 (.of_forall fun O => ?_), fun ε pos right => ?_⟩,
    fun σ O pk msg hO hA hE => ⟨Hash.stock, Hash.computes.2.2.2.1, fun ct w₁ z valid back full => ?_⟩⟩
  · rw [Env.law_fixed] at hx
    unfold Deployment.signsFrom Env.Pr
    simp only []
    rw [Env.law_fixed, Env.law_fixed, map_eq_pure_bind]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Deliver.lucky_le D O t C I msg hP hc h x hx e st)
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
  · rw [integral_pr_oracle]; exact Deliver.luck_le D t C I msg h pos right
  · exact (Match.delivered σ O pk msg ct w₁ z hO hA hE full).trans (if_pos ⟨valid, back⟩)
end Refine.Graupel
