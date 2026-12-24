import IncrementalProofs.RowChainRule
/-! The process, cut at a uniform step: the acceptance bound and the attack bound (cap and search loss apart). -/
open Classical
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048
namespace IncrementalProofs
open Law Real Rev
section
variable {W R R' D Ω : Type} [Fintype W] [Fintype R] [Fintype R'] [Fintype D] [Fintype Ω] [Nonempty Ω]
  {O : W → D → Ω}
def Rev.either (s : Rev O R) (s' : Rev O R') (b : Bool) : Rev O (R ⊕ R') :=
  ⟨fun w => cond b (.inl (s.r w)) (.inr (s'.r w)), Sum.elim s.tab s'.tab, Sum.elim s.val s'.val,
    by cases b; exacts [s'.ok, s.ok]⟩
theorem Rev.Phi_either (μ : Law W) (β : Law Bool) (s : Rev O R) (s' : Rev O R') :
    (mix (s.either s')).Phi (β.prod μ) = β.w true * s.Phi μ + β.w false * s'.Phi μ := by
  rw [Phi_mix, Fintype.sum_bool, Phi_congr μ (s.either s' true) s (by simp [either]) fun _ => rfl,
    Phi_congr μ (s.either s' false) s' (by simp [either]) fun _ => rfl]
end
theorem fresh0 {V A B : Type} [Fintype V] [Fintype A] [Fintype B] {M : ℕ} (β : Law V) (ξ : Law A) (κ : Law B)
    (a : Fin M) (F : ((Fin M → V) × A) × B → V → ℝ)
    (hF : ∀ c x r v, F ((Function.update c a v, x), r) = F ((c, x), r)) :
    ∑ z, (((Law.pi fun _ => β).prod ξ).prod κ).w z * F z (z.1.1 a)
      = ∑ z, (((Law.pi fun _ => β).prod ξ).prod κ).w z * ∑ v, β.w v * F z v := by
  refine ((Push.left κ (Push.left ξ (push_update (fun _ : Fin M => β) a))).sum
    fun z => F z (z.1.1 a)).symm.trans ?_
  simp only [hF, Function.update_self, sum_prod]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
noncomputable def coinM (M : ℕ) [NeZero M] : Law Bool :=
  ⟨fun b => cond b (1 / M) (1 - 1 / M), fun b => by
    have : (1:ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    cases b
    · exact sub_nonneg.2 ((div_le_one (by linarith)).2 this)
    · exact div_nonneg zero_le_one (by linarith), by simp⟩

/-- the revealed frame s0 (public runs done), makers, columns, decoder, selector of the attack -/
structure Cfg (W0 Fr X Co Pi Vc Z Y H I D Ω : Type) (M : ℕ) [Fintype W0] [Fintype X] [Fintype Co]
    [Fintype Vc] [Fintype H] where
  μ0 : Law W0
  O0 : W0 → D → Ω
  s0 : Rev O0 Fr
  ξ : Law X
  κ : Law Co
  β : Law Vc
  ν : Law H
  h : H → I → Y
  mak : Fr → X → Co → (D → Ω) → Pi
  glue : Fr → Fin M → X → Pi → Loc D Ω Z
  V : Fr → Fin M → X → Z → Vc → Loc D Ω Prop
  dec : Fr × Finset D × (D → Ω) → Fin M → X → Pi → (Fin M → Vc) → Y → D → Option Ω
  sel : Fr × Finset D × (D → Ω) → Fin M × (Fin M → Vc) × H → X → Pi × I
  Fl : Finset X
  ne : Fl.Nonempty

variable {W0 Fr X Co Pi Vc Z Y H I D Ω : Type} {M : ℕ} [Fintype W0] [Fintype Fr] [Fintype X] [Fintype Co]
  [Fintype Pi] [Nonempty Pi] [Fintype Vc] [Fintype Y] [Nonempty Y] [Fintype H] [Fintype I] [Nonempty I]
  [Fintype D] [Fintype Ω] [Nonempty Ω] [NeZero M] (P : Cfg W0 Fr X Co Pi Vc Z Y H I D Ω M)
namespace Cfg
noncomputable def colm (f : Fr) (x : X) (pf : Pi) (c : Fin M → Vc) (a : Fin M) : Loc D Ω Prop :=
  (P.glue f a x pf).bind fun z => P.V f a x z (c a)
/-- τ > tab > G -/
noncomputable def ex (tb : Fr × Finset D × (D → Ω)) (τ : D → Option Ω) (G : D → Ω) : D → Ω :=
  ovr (tb.2.1 ∪ Finset.univ.filter fun x => (τ x).isSome) (fun x => (τ x).getD (tb.2.2 x)) G
noncomputable def acc1 (tb : Fr × Finset D × (D → Ω)) (a : Fin M) (x : X) (pf : Pi)
    (τ : D → Option Ω) (v : Vc) : ℝ := (RO D Ω).pr fun G =>
  (P.V tb.1 a x ((P.glue tb.1 a x pf).run (ex tb τ G)) v).run (ovr tb.2.1 tb.2.2 G)
noncomputable def accT (tb : Fr × Finset D × (D → Ω)) (a : Fin M) (x : X) (pf : Pi)
    (τ : D → Option Ω) : ℝ := ∑ v, P.β.w v * P.acc1 tb a x pf τ v
/-- acc of V'(c,x,u), c = (tb, draw d) -/
noncomputable def acc (tb : Fr × Finset D × (D → Ω)) (d : Fin M × (Fin M → Vc) × H) (x : X) (u : Pi × I) : ℝ :=
  P.accT tb d.1 x u.1 (P.dec tb d.1 x u.1 d.2.1 (P.h d.2.2 u.2))
/-- the attack, with V's coin v -/
noncomputable def att (tb : Fr × Finset D × (D → Ω)) (d : Fin M × (Fin M → Vc) × H) (x : X) (v : Vc) :
    Loc D Ω Prop :=
  let u := P.sel tb d x
  let τ := P.dec tb d.1 x u.1 d.2.1 (P.h d.2.2 u.2)
  Loc.bind ⟨fun o => (P.glue tb.1 d.1 x u.1).run (ex tb τ o), fun o => (P.glue tb.1 d.1 x u.1).pts (ex tb τ o),
    fun o o' e => (P.glue tb.1 d.1 x u.1).loc _ _ fun y hy => by have := e y hy; rw [ex, ovr, this]; rfl⟩
    fun z => P.V tb.1 d.1 x z v
noncomputable def lc := Law.pi fun _ : Fin M => P.β
noncomputable def ld := (unif (Fin M)).prod (P.lc.prod P.ν)

structure St : Type 1 where
  (W R : Type)
  [fW : Fintype W]
  [fR : Fintype R]
  μ : Law W
  pj : W → W0
  push : Push μ P.μ0 pj
  s : Rev (fun w => P.O0 (pj w)) R
  fr : R → Fr
  hfr : ∀ w, fr (s.r w) = P.s0.r (pj w)
  htab : ∀ w, P.s0.tab (P.s0.r (pj w)) ⊆ s.tab (s.r w)
attribute [instance] St.fW St.fR
variable {P}
namespace St
variable (t : P.St)
def tb (ρ : t.R) : Fr × Finset D × (D → Ω) := (t.fr ρ, t.s.tab ρ, t.s.val ρ)
noncomputable def μ1 := (P.lc.prod P.ξ).prod (P.κ.prod t.μ)
noncomputable def μ2 := (P.β.prod P.ld).prod t.μ1
/-- a row: V's coins and x, hidden maker coins, the proof -/
def sR := (mix fun _ : (Fin M → Vc) × X => t.s.lift Co).reveal
  fun z => P.mak (t.fr (t.s.r z.2.2)) z.1.2 z.2.1 (P.O0 (t.pj z.2.2))
noncomputable def cl (ρ : (Σ _ : (Fin M → Vc) × X, t.R) × Pi) := P.colm (t.fr ρ.1.2) ρ.1.1.2 ρ.2 ρ.1.1.1
noncomputable def row : ℝ := t.sR.kl t.μ1 fun ρ => pre (t.cl ρ) M
def sA := mix fun _ : Vc × (Fin M × (Fin M → Vc) × H) => (t.s.lift Co).lift ((Fin M → Vc) × X)
noncomputable def aT (x : X) (ρ : Σ _ : Vc × (Fin M × (Fin M → Vc) × H), t.R) := P.att (t.tb ρ.2) ρ.1.2 x ρ.1.1
noncomputable def akl (x : X) : ℝ := t.sA.kl t.μ2 (t.aT x)
noncomputable def xf : X := (P.Fl.exists_max_image t.akl P.ne).choose
noncomputable def next : P.St where
  W := Bool × _ × _ × Co × t.W
  R := _
  μ := (coinM M).prod t.μ2
  pj z := t.pj z.2.2.2.2
  push := ((((Push.snd _ _).trans (Push.snd _ _)).trans (Push.snd _ _)).trans (Push.snd _ _)).trans t.push
  s := mix (((t.sR.run fun ρ => pre (t.cl ρ) M).lift _).either (t.sA.run (t.aT t.xf)))
  fr ρ := Sum.elim (fun r => t.fr r.1.1.2) (fun r => t.fr r.1.2) ρ.2
  hfr := by rintro ⟨_ | _, z⟩ <;> exact t.hfr _
  htab := by rintro ⟨_ | _, z⟩ <;> exact (t.htab _).trans Finset.subset_union_left
noncomputable def Phi : ℝ := t.s.Phi t.μ
attribute [local irreducible] Law.pr Law.prod Law.unif mKL klb Rev.kl Rev.Phi
theorem step {p : ℕ} (hp : Fintype.card Pi ≤ 2 ^ (p+1)) : t.next.Phi ≤
    1 / M * (t.Phi + (p + 1) - t.row) + (1 - 1 / M) * (t.Phi - t.akl t.xf) := by
  have e := Phi_either t.μ2 (coinM M) ((t.sR.run fun ρ => pre (t.cl ρ) M).lift _) (t.sA.run (t.aT t.xf))
  have r1 : t.sR.Phi t.μ1 ≤ t.Phi + (p + 1) := (Phi_proof _ _ _ hp).trans
    (add_le_add_left ((Phi_fresh _ _ _).trans (Phi_lift _ _ _)).le _)
  have r2 : t.sA.Phi t.μ2 = t.Phi := (Phi_fresh _ _ _).trans ((Phi_lift _ _ _).trans (Phi_lift _ _ _))
  have r3 := (Phi_lift t.μ1 (t.sR.run fun ρ => pre (t.cl ρ) M) (P.β.prod P.ld)).trans (Phi_run _ _ _)
  rw [Phi_run, r2] at e
  refine (le_of_eq e).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (r3.trans_le (sub_le_sub_right r1 _)) ((coinM M).nn true)) _)

/-- the attack bound at this state, linear in KL -/
theorem b_lin (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ∑ z, (P.ld.prod t.μ1).w z * P.acc (t.tb (t.s.r z.2.2.2)) z.1 x (P.sel (t.tb (t.s.r z.2.2.2)) z.1 x)
      ≤ t.μ2.pr (fun z => (P.att (t.tb (t.s.r z.2.2.2)) z.1.2 x z.1.1).run (P.O0 (t.pj z.2.2.2)))
        + (t.akl x * log 2 / (4 * δ) + δ / 2) := by
  refine le_trans (le_of_eq ?_) (neg_le_sub_iff_le_add.1 (abs_le.1 (t.sA.swap_lin t.μ2 (t.aT x) hδ)).1)
  have e : ∀ (tb : Fr × Finset D × (D → Ω)) τ G, ex tb τ (ovr tb.2.1 tb.2.2 G) = ex tb τ G := fun tb τ G => by
    funext y; unfold ex ovr; split_ifs with a b
    · rfl
    · exact absurd (Finset.mem_union_left _ b) a
    · rfl
  refine Eq.trans ?_ (((Push.assoc P.β P.ld t.μ1).trans (Push.swap _ _)).sum fun z => (RO D Ω).pr fun G =>
    (P.att (t.tb (t.s.r z.1.2.2.2)) z.1.1 x z.2).run
      (ovr (t.tb (t.s.r z.1.2.2.2)).2.1 (t.tb (t.s.r z.1.2.2.2)).2.2 G)).symm
  rw [sum_prod _ P.β]
  simp only [att, Loc.bind, e]; rfl
end St

/-- column a accepts on O and its V asks no point of an earlier column outside the public table -/
def good (P : Cfg W0 Fr X Co Pi Vc Z Y H I D Ω M) (a : Fin M) (z : ((Fin M → Vc) × X) × Co × W0) : Prop :=
  let f := P.s0.r z.2.2; let O := P.O0 z.2.2; let pf := P.mak f z.1.2 z.2.1 O
  (P.colm f z.1.2 pf z.1.1 a).run O ∧ ∀ y ∈ (P.V f a z.1.2 ((P.glue f a z.1.2 pf).run O) (z.1.1 a)).pts O,
    y ∈ (pre (P.colm f z.1.2 pf z.1.1) a).pts O → y ∈ P.s0.tab f
/-- reading answers off a uniform string gives the law of the pairs asked under tab > G -/
def DecOk (P : Cfg W0 Fr X Co Pi Vc Z Y H I D Ω M) : Prop := ∀ tb a x pf c τ,
  (unif Y).pr (fun y => P.dec tb a x pf c y = τ) =
    (RO D Ω).pr fun G => (pre (P.colm tb.1 x pf c) a).view (ovr tb.2.1 tb.2.2 G) = τ
namespace St
variable (t : P.St)
noncomputable def T2 (a : Fin M) (z : ((Σ _ : (Fin M → Vc) × X, t.R) × Pi) × (D → Option Ω)) :=
  t.sR.col (fun ρ => pre (t.cl ρ) a) (fun ρ => P.glue (t.fr ρ.1.2) a ρ.1.1.2 ρ.2)
    (fun ρ => P.V (t.fr ρ.1.2) a ρ.1.1.2) (z, z.1.1.1.1 a)
noncomputable def vala (a : Fin M) : ℝ := ∑ z, t.μ1.w z * ∑ η, P.ν.w η *
  Finset.univ.sup' Finset.univ_nonempty (P.acc (t.tb (t.s.r z.2.2)) (a, z.1.1, η) z.1.2)
attribute [local irreducible] Law.pr Law.prod Law.unif mKL klb Rev.Phi
theorem fresh (a : Fin M) (F : (((Fin M → Vc) × X) × Co × t.W) → Vc → ℝ)
    (hF : ∀ c x r v, F ((Function.update c a v, x), r) = F ((c, x), r)) :
    ∑ z, t.μ1.w z * F z (z.1.1 a) = ∑ z, t.μ1.w z * ∑ v, P.β.w v * F z v := by
  exact fresh0 P.β P.ξ (P.κ.prod t.μ) a F hF
theorem a_lin (a : Fin M) {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ) (hd : P.DecOk)
    (hw : TW P.ν P.h 2) (hI : 1 ≤ δ * (Fintype.card I * (2:ℝ) ^ (-(κ + 1) / δ))) :
    ((P.lc.prod P.ξ).prod (P.κ.prod P.μ0)).pr (P.good a) - ((t.sR.run fun ρ => pre (t.cl ρ) a).kl t.μ1
      (t.T2 a) * log 2 / (4 * (0.84 * δ)) + 0.84 * δ / 2) - (2 * δ + t.row / κ) ≤ t.vala a := by
  have c := compress t.μ1 t.sR.r _ _ (t.sR.ref_pos fun ρ => pre (t.cl ρ) a)
    (fun ρ => P.dec (t.tb ρ.1.2) a ρ.1.1.2 ρ.2 ρ.1.1.1) (fun ρ τ => hd (t.tb ρ.1.2) a _ _ _ τ)
    (fun z => P.accT (t.tb z.1.1.2) a z.1.1.1.2 z.1.2 z.2)
    (fun _ => Finset.sum_nonneg fun v _ => mul_nonneg (P.β.nn v) (pr_nonneg _ _))
    (fun _ => P.β.one ▸ Finset.sum_le_sum fun v _ => mul_le_of_le_one_right (P.β.nn v) (pr_le_one _ _))
    hw hδ hδ1 hκ hI (δ' := t.row / κ)
    (((t.sR.row_chain t.μ1 t.cl t.T2 fun _ _ _ => rfl).2 a).trans_eq (mul_div_cancel₀ _ hκ.ne').symm)
  have sw := sub_le_comm.1 (abs_le.1 ((t.sR.run fun ρ => pre (t.cl ρ) a).swap_lin t.μ1 (t.T2 a)
    (show 0 < 0.84 * δ by positivity))).2
  refine le_trans (sub_le_sub_right (le_trans (sub_le_sub_right ?_ _) (sw.trans ?_)) _) (c.trans ?_)
  · rw [← Push.right (P.lc.prod P.ξ) (fun _ => Push.right P.κ fun _ => t.push) (P.good a)]
    refine pr_mono _ ?_
    rintro ⟨⟨c, x⟩, k, w⟩ q
    simp only [good, ← t.hfr] at q
    refine ⟨q.1, fun y hy hn => ?_⟩
    have hn := Finset.mem_sdiff.1 hn
    have := (t.sR.run_tab (fun ρ => pre (t.cl ρ) a) ((c, x), k, w)).subset hn.1
    exact (Finset.mem_union.1 this).elim hn.2 fun r => hn.2 (t.htab w (t.hfr w ▸ q.2 y hy r))
  · refine le_trans (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (pr_mono _ ?_) (t.μ1.nn z))
      (t.fresh a (fun z => P.acc1 (t.tb (t.s.r z.2.2)) a z.1.2 (t.sR.r z).2
        ((pre (t.cl (t.sR.r z)) a).view (P.O0 (t.pj z.2.2)))) fun c x r v => ?_).le
    · rintro G ⟨q1, q2⟩
      refine ((P.V _ a _ _ (z.1.1 a)).loc _ _ fun y hy => ?_).1.mpr q1
      by_cases hy' : y ∈ t.s.tab (t.s.r z.2.2)
      · exact ((ovr_in (Finset.mem_union_left _ hy')).trans ((t.sR.run fun ρ => pre (t.cl ρ) a).ok z y
          (Finset.mem_union_left _ hy'))).trans ((ovr_in hy').trans (t.s.ok _ y hy')).symm
      · exact (ovr_out fun q => q2 y hy (Finset.mem_sdiff.2 ⟨q, hy'⟩)).trans (ovr_out hy').symm
    · have : ∀ f pf, pre (P.colm f x pf (Function.update c a v)) a = pre (P.colm f x pf c) a := fun f pf =>
        congrArg Loc.all (funext fun b => by
          unfold colm; rw [Function.update_of_ne (Fin.ne_of_lt b.2)])
      exact congrArg (fun q => P.acc1 _ a x _ (Loc.view q _)) (this _ _)
  · refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun η _ =>
      mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun i _ => ?_) (P.ν.nn η)) (t.μ1.nn z)
    exact Finset.le_sup' (P.acc (t.tb (t.s.r z.2.2)) (a, z.1.1, η) z.1.2) (Finset.mem_univ ((t.sR.r z).2, i))
end St

noncomputable def proc (P : Cfg W0 Fr X Co Pi Vc Z Y H I D Ω M) : ℕ → P.St
  | 0 => ⟨W0, Fr, P.μ0, id, Push.refl _, P.s0, id, fun _ => rfl, fun _ _ => id⟩
  | i+1 => (proc P i).next

attribute [local irreducible] Law.pr Rev.kl St.vala St.row St.akl Cfg.acc in
/-- Both bounds for the uncapped process, means over the cut i < SM (and a*).  g = γ + b.
The acceptance bound loses 3.84δ (the cap adds δ); the attack bound loses δ (the search for u adds δ). -/
theorem proc_bounds (P : Cfg W0 Fr X Co Pi Vc Z Y H I D Ω M) {S p : ℕ} {δ g : ℝ} (hδ : 0 < δ) (h5 : δ < 1/5)
    (hM : (p + 1) / δ ^ 2 ≤ M) (hS : 0 < S) (hp : Fintype.card Pi ≤ 2 ^ (p+1))
    (h0 : P.s0.Phi P.μ0 ≤ S * (p + 1)) (hd : P.DecOk) (hw : TW P.ν P.h 2)
    (hI : 1 ≤ δ * (Fintype.card I * (2:ℝ) ^ (-(2 * (p + 1) / δ + 1) / δ)))
    (hg : 1 - g ≤ (∑ a, ((P.lc.prod P.ξ).prod (P.κ.prod P.μ0)).pr (P.good a)) / M) :
    1 - g - 3.84 * δ ≤ (∑ i ∈ Finset.range (S * M), (∑ a, (P.proc i).vala a) / M) / (S * M) ∧
    ∀ x ∈ P.Fl, (∑ i ∈ Finset.range (S * M), let t := P.proc i; ∑ z, (P.ld.prod t.μ1).w z *
        P.acc (t.tb (t.s.r z.2.2.2)) z.1 x (P.sel (t.tb (t.s.r z.2.2.2)) z.1 x)) / (S * M)
      ≤ (∑ i ∈ Finset.range (S * M), let t := P.proc i; t.μ2.pr fun z =>
        (P.att (t.tb (t.s.r z.2.2.2)) z.1.2 x z.1.1).run (P.O0 (t.pj z.2.2.2))) / (S * M) + δ := by
  obtain ⟨b1, b2, b3⟩ := budget hδ h5 hM hS (fun i => (P.proc i).Phi) (fun i => (P.proc i).row)
    (fun i => (P.proc i).akl (P.proc i).xf) h0 (kl_nonneg _ _ _)
    (fun i => by unfold St.row; exact kl_nonneg _ _ _) (fun i => by unfold St.akl; exact kl_nonneg _ _ _)
    fun i => (P.proc i).step hp
  have M0 : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have N0 : (0:ℝ) < S * M := by have : (0:ℝ) < S := by exact_mod_cast hS
                                positivity
  have l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have mean : ∀ (f : ℕ → ℝ) (c k : ℝ), (∑ i ∈ Finset.range (S * M), (c + k * f i)) / (S * M)
      = c + k * ((∑ i ∈ Finset.range (S * M), f i) / (S * M)) := fun f c k => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; field_simp
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right (Finset.sum_le_sum (f := fun i => (1 - g - 2.42 * δ) +
      (-(log 2 / (4 * (0.84 * δ)) / M + 1 / (2 * (p + 1) / δ))) * (P.proc i).row) fun i _ => ?_) N0.le)
    · rw [mean]
      generalize (∑ i ∈ Finset.range (S * M), (P.proc i).row) / (S * M) = r at *
      have q1 : log 2 / (4 * (0.84 * δ)) / M * r ≤ 0.42 * δ := by
        rw [show log 2 / (4 * (0.84 * δ)) / M * r = r / M * log 2 / (4 * (0.84 * δ)) by ring,
          div_le_iff₀ (by positivity)]
        linarith [const_84 b2]
      have q2 : 1 / (2 * (p + 1) / δ) * r ≤ δ := by
        rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; gcongr
      linarith
    · generalize P.proc i = t
      have s := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
        t.a_lin a hδ (by linarith) (by positivity) hd hw hI
      have ch : ∑ a : Fin M, (t.sR.run fun ρ => pre (t.cl ρ) a).kl t.μ1 (t.T2 a) ≤ t.row := by
        unfold St.row; exact (t.sR.row_chain t.μ1 t.cl t.T2 fun _ _ _ => rfl).1
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
      rw [le_div_iff₀ M0] at hg ⊢
      have q := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ch l2)
        (show 0 ≤ 4 * (0.84 * δ) by positivity)
      have e : log 2 / (4 * (0.84 * δ)) / M * t.row * M = t.row * log 2 / (4 * (0.84 * δ)) := by field_simp
      have e2 : 1 / (2 * (p + 1) / δ) * t.row = t.row / (2 * (p + 1) / δ) := by ring
      have e3 : M * t.row / (2 * (p + 1) / δ) = M * (t.row / (2 * (p + 1) / δ)) := by ring
      rw [neg_mul, add_mul (log 2 / _ / _), e2]
      try rw [e3] at s
      linarith
  · intro x hx
    refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ((P.proc i).b_lin x hδ).trans
      (add_le_add_right (c := δ / 2 + log 2 / (4 * δ) * (P.proc i).akl (P.proc i).xf) ?_ _)) N0.le) ?_
    · have := mul_le_mul_of_nonneg_left ((P.Fl.exists_max_image (P.proc i).akl P.ne).choose_spec.2 x hx)
        (show 0 ≤ log 2 / (4 * δ) by positivity)
      refine le_trans (le_of_eq (by ring)) (add_le_add_right this (δ / 2))
    · rw [Finset.sum_add_distrib, add_div, mean]
      refine add_le_add_right ?_ _
      rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      linarith [const_21 b3.le]
end Cfg
#print axioms Cfg.proc_bounds
#print axioms Cfg.St.step
#print axioms Cfg.St.a_lin
#print axioms Cfg.St.b_lin
end IncrementalProofs
