import LowerBounds.Trapdoor.Wrap.Statement
import LowerBounds.Trapdoor.Middle.Proof.Base
import Common.Tools.Calls
/-! # The games beside the unbounded attacker, and the bound -/
noncomputable section
namespace LowerBounds.Trapdoor.Wrap
open Classical Function LowerBounds.Trapdoor.Middle
open Common hiding ind ind_le_one
open scoped ENNReal

section Real
variable {α : Type} {X P : Type} {W : Arg X} (S : Levels (P := P) W)
/-- The chance that the verifier accepts what the program sends, from the oracle's state `o`. -/
def acc (p : W.Par) (pp : P) (a : Prog S.Q S.A (Option S.Out)) (o : S.oracle.σ) : ℝ≥0∞ :=
  ((lawWith S.oracle.answer (a >>= S.verify p pp) o).map Prod.fst) True
theorem acc_draw (p pp) (q : PMF α) (k : α → Prog S.Q S.A (Option S.Out)) (o) :
    acc S p pp (.draw q k) o = ex q fun a => acc S p pp (k a) o :=
  congrArg (· True) (PMF.map_bind q (fun a => lawWith S.oracle.answer (k a >>= S.verify p pp) o) Prod.fst)
theorem forges_eq (B : S.Attacker) : S.forges B = (ex S.oracle.start fun o => ex W.gen fun p =>
    ex (lawWith S.oracle.answer (S.setup p) o) fun r => acc S p r.1 (B p r.1) r.2).toReal := by
  have e : S.forges B = ((S.oracle.start.bind fun o => (W.gen.bind fun p =>
      lawWith S.oracle.answer ((S.setup p).bind fun pp => B p pp >>= S.verify p pp) o).map Prod.fst)
      True).toReal := rfl
  rw [e]; congr 1
  simp only [PMF.map_bind, Common.lawWith_bind]
  rfl
/-- A bound at each point of the real game bounds the chance to forge. -/
theorem forges_ge (B : S.Attacker) {d : ℝ} (hd : 0 ≤ d) (h : ∀ p ∈ W.gen.support,
    ∀ o ∈ S.oracle.start.support, ∀ r ∈ (lawWith S.oracle.answer (S.setup p) o).support,
      1 ≤ acc S p r.1 (B p r.1) r.2 + ENNReal.ofReal d) : 1 - d ≤ S.forges B := by
  rw [forges_eq]
  have h1 : 1 ≤ (ex S.oracle.start fun o => ex W.gen fun p =>
      ex (lawWith S.oracle.answer (S.setup p) o) fun r => acc S p r.1 (B p r.1) r.2) + ENNReal.ofReal d := by
    have := ex_le_on S.oracle.start fun o ho => ex_le_on W.gen fun p hp =>
      ex_le_on _ fun r hr => h p hp o ho r hr
    simpa only [ex_add, ex_const] using this
  have hb := ne_top_of_le_ne_top ENNReal.one_ne_top (ex_le_one S.oracle.start fun o => ex_le_one W.gen fun p =>
    ex_le_one (lawWith S.oracle.answer (S.setup p) o) fun r =>
      (PMF.coe_le_one _ _ : acc S p r.1 (B p r.1) r.2 ≤ 1))
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd] at this
  simp only [ENNReal.toReal_one] at this; exact sub_le_iff_le_add.2 this
end Real

variable {Γ : Scheme} {X P Salt Reg : Type} [Fintype Salt] [Nonempty Salt] {V : Arg X} {ρ : Room Γ X V.Pf Salt}
  {S : Levels (P := P) (V.changed ρ)}

/-- A public key with its secret key found by search is an honest key pair. -/
theorem one_secret {α : Type} (g : PMF α) (G : α × Γ.PK → Γ.SK → ℝ≥0∞) :
    (ex (g.bind fun p => (distr Γ.keygen).map fun k => (p, k.1)) fun p₁ => ex (secretOf Γ p₁.2) fun sk => G p₁ sk) =
    ex g fun p => ex (distr Γ.keygen) fun k => G (p, k.1) k.2 := by
  simp only [ex_bind, ex_map]
  exact congrArg (ex g) (funext fun p => ex_secret fun pk sk => G (p, pk) sk)

theorem ex_child (sk : Γ.SK) (pp : P) (H : Option V.Pf → ℝ≥0∞) : ex (child S sk pp) H =
    ex (unif Salt) fun r => ex (distr (Γ.sign sk (ρ.enc (S.invent pp, r)))) fun σ => H (σ.map (ρ.join r)) := by
  simp only [child, ex_bind, ex_map]

/-- The search for the key may be made before the run. -/
theorem lawWith_unbounded {C T σ : Type} {R : C → Type} (D : ShortRecord S Reg C R T) (h : (x : C) → σ → PMF (R x × σ))
    (p : V.Par × Γ.PK) (s : σ) : lawWith h (D.play (unbounded S) p) s =
    (secretOf Γ p.2).bind fun sk => lawWith h (D.play (keyed S sk) p) s := by
  have e : ∀ B : S.Attacker, lawWith h (D.play B p) s =
      (lawWith h (D.start p) s).bind fun r => lawWith h (D.rest r.1.2 (B p r.1.1)) r.2 :=
    fun B => Common.lawWith_bind (D.start p) _ s
  have e2 : ∀ b pp t, lawWith h (D.rest b (unbounded S p pp)) t = (secretOf Γ p.2).bind fun sk =>
      lawWith h (D.rest b (keyed S sk p pp)) t := fun _ _ _ => rfl
  simp only [e, e2]
  exact PMF.bind_comm _ _ _
theorem ex_unbounded {T : Type} (D : ShortRecord S Reg Empty (fun _ => Unit) T) (p : V.Par × Γ.PK) (F : T → ℝ≥0∞) :
    ex (distr (D.play (unbounded S) p)) F =
    ex (secretOf Γ p.2) fun sk => ex (distr (D.play (keyed S sk) p)) F := by
  simp only [distr_fst, ex_map]
  exact (congrArg (ex · _) (lawWith_unbounded D Env.closed.answer p ())).trans (by simp only [ex_bind])
theorem ex_keyed {T : Type} (D : ShortRecord S Reg Empty (fun _ => Unit) T) (sk : Γ.SK) (p : V.Par × Γ.PK)
    (F : T → ℝ≥0∞) : ex (distr (D.play (keyed S sk) p)) F =
    ex (distr (D.start p)) fun a => ex (child S sk a.1) fun c => ex (distr (D.rest a.2 (S.send p a.1 c))) F := by
  refine (congrArg (ex · F) (distr_bind' (D.start p) fun a => D.rest a.2 (keyed S sk p a.1))).trans ?_
  rw [ex_bind]
  refine congrArg (ex _) (funext fun a => ?_)
  exact (congrArg (ex · F) (distr_draw' (child S sk a.1) fun c => D.rest a.2 (S.send p a.1 c))).trans (ex_bind _ _ _)

omit [Fintype Salt] [Nonempty Salt] in
/-- The rest of a run sees the child through the outer proof and the register alone. -/
theorem distr_rest {T : Type} (D : ShortRecord S Reg Empty (fun _ => Unit) T) (b : D.Base)
    (a : Prog S.Q S.A (Option S.Out)) :
    distr (D.rest b a) = (distr (a.serve (D.host b) (D.blank b))).bind fun v => distr (D.finish b v.2 v.1) :=
  distr_bind' _ _

theorem one_le_ex_add {α : Type} (p : PMF α) (G : α → ℝ≥0∞) {d : ℝ≥0∞} (h : ∀ a ∈ p.support, 1 ≤ G a + d) :
    1 ≤ ex p G + d := by simpa only [ex_add, ex_const] using ex_le_on p h
theorem ind_mul_le' (P : Prop) (p : PMF Prop) : ind P * p True ≤ 1 := mul_le_one' (ind_le_one P) (PMF.coe_le_one _ _)

/-- The inner game. -/
theorem inner_le [Fintype Reg] [Fintype S.Out] (D : ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf)) (L : X → Prop) :
    innerWin D L (unbounded S) ≤
      V.snd L (B₁ D) + Γ.euf Env.closed (B₂ D) + (Fintype.card S.Out + 1) * Fintype.card Reg / Fintype.card Salt := by
  have hN : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := by simp
  have hc : ((Fintype.card (Option S.Out × Reg) : ℝ≥0∞) / Fintype.card Salt).toReal =
      (Fintype.card S.Out + 1) * Fintype.card Reg / Fintype.card Salt := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; simp [Fintype.card_prod, Fintype.card_option]
  have t1 := ex_ne_top (V.gen) ENNReal.one_ne_top fun p => ex_le_one (B₁ D p) fun t => ind_le_one
    (V.accepts p t.1 t.2 ∧ ¬ L t.1)
  rw [innerWin, snd_eq, snd_eq, B₂, euf_oneRequest, ← hc,
    ← ENNReal.toReal_add t1
      (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le' _ _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t1,
      ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le' _ _⟩)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hN)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t1,
      ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le' _ _⟩,
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hN⟩) ?_
  refine le_of_eq_of_le ((congrArg (ex _) (funext fun p => ex_unbounded D p _)).trans
    (one_secret V.gen fun p sk => ex (distr (D.play (keyed S sk) p)) fun t =>
      ind ((V.changed ρ).accepts p t.1 t.2 ∧ ¬ L t.1))) ?_
  simp only [B₁, ex_bind, ex_map, ex_keyed, ex_child]
  rw [ex_swap (distr Γ.keygen) V.gen, ← ex_add, ← ex_const V.gen (_ / _), ← ex_add]
  refine ex_mono _ fun p => ?_
  rw [← ex_add, ← ex_const (distr Γ.keygen) (_ / _), ← ex_add]; refine ex_mono _ fun k => ?_
  rw [← ex_add, ← ex_const (distr (D.start (p, k.1))) (_ / _), ← ex_add]; refine ex_mono _ fun a => ?_
  have hg := guess_le (fun r : Salt => (distr (Γ.sign k.2 (ρ.enc (S.invent a.1, r)))).bind fun σ =>
      distr ((S.send (p, k.1) a.1 (σ.map (ρ.join r))).serve (D.host a.2) (D.blank a.2)))
    fun v => (distr (D.finish a.2 v.2 v.1)).map fun t => (ρ.split t.2).1
  refine le_trans ?_ (add_le_add le_rfl hg)
  simp only [apply_eq_ind (PMF.map _ _), ex_bind, ex_map, distr_rest, ← ex_add]
  refine ex_mono _ fun r => ex_mono _ fun σ => ex_mono _ fun v => ex_mono _ fun t => ?_
  by_cases h : (V.accepts p t.1 t.2 ∨ Valid Γ k.1 (ρ.spell (t.1, t.2)).1 (ρ.spell (t.1, t.2)).2) ∧ ¬ L t.1
  · rw [ind_true h]
    rcases h.1 with h1 | h1
    · rw [ind_true ⟨h1, h.2⟩]; exact le_self_add.trans le_self_add
    · by_cases e : ρ.enc (S.invent a.1, r) = (ρ.spell t).1
      · rw [ind_true (P := (ρ.split t.2).1 = r) (congrArg Prod.snd (ρ.enc_injective e)).symm]; exact le_add_self
      · rw [ind_true (P := some _ ≠ some _) fun h => e (Option.some.inj h), one_mul]
        exact (le_add_left (le_of_eq (Eq.symm h1))).trans le_self_add
  · rw [ind_false h]; exact zero_le

theorem lawWith_free {C T σ : Type} {R : C → Type} (D : Wrap.Reduction S C R T) (h : (x : C) → σ → PMF (R x × σ))
    (p : V.Par × Γ.PK) (s : σ) : lawWith h (D.play (unbounded S) p) s =
    (secretOf Γ p.2).bind fun sk => lawWith h (D.play (keyed S sk) p) s := by
  have e : ∀ B : S.Attacker, lawWith h (D.play B p) s = (lawWith h (D.start p) s).bind fun r =>
      lawWith h (((B p r.1.1).serve D.answer r.1.2).bind fun a => D.finish a.2 a.1) r.2 :=
    fun B => Common.lawWith_bind (D.start p) _ s
  have e2 : ∀ st pp t, lawWith h (((unbounded S p pp).serve D.answer st).bind fun a => D.finish a.2 a.1) t =
      (secretOf Γ p.2).bind fun sk => lawWith h (((keyed S sk p pp).serve D.answer st).bind fun a => D.finish a.2 a.1) t :=
    fun _ _ _ => rfl
  simp only [e, e2]
  exact PMF.bind_comm _ _ _
/-- A further game. -/
theorem game_eq (G : Game) (D : Wrap.Reduction S G.C G.R G.T) : gameWin G D (unbounded S) = G.of (B₅ G D) := by
  refine congrArg G.value (eq_of_ex fun F => ?_)
  have e : ∀ (p : Prog G.C G.R G.T) o, ex ((lawWith G.env.answer (p >>= G.judge) o).map Prod.fst) F =
      ex (lawWith G.env.answer p o) fun r => ex (lawWith G.env.answer (G.judge r.1) r.2) fun v => F v.1 := fun p o => by
    rw [ex_map]; exact (congrArg (ex · _) (Common.lawWith_bind p G.judge o)).trans (ex_bind _ _ _)
  simp only [Env.law, ex_bind, e]
  refine congrArg (ex _) (funext fun o => ?_)
  have e1 : lawWith G.env.answer (do
      let p ← sample (V.changed ρ).gen
      D.play (unbounded S) p) o = (V.changed ρ).gen.bind fun p =>
        lawWith G.env.answer (D.play (unbounded S) p) o := rfl
  have e2 : lawWith G.env.answer (B₅ G D) o = V.gen.bind fun p => (distr Γ.keygen).bind fun k =>
      lawWith G.env.answer (D.play (keyed S k.2) (p, k.1)) o := rfl
  rw [e1, e2, ex_bind]
  refine ((congrArg (ex _) (funext fun p => by rw [lawWith_free, ex_bind]))).trans
    ((one_secret V.gen fun p sk => ex (lawWith G.env.answer (D.play (keyed S sk) p) o)
      fun r => ex (lawWith G.env.answer (G.judge r.1) r.2) fun v => F v.1).trans ?_)
  simp only [ex_bind]

/-- The unbounded attacker forges. -/
theorem unbounded_forges {η δ : ℝ} (hs : Signs Γ η) (ht : S.Takes δ) (hδ : 0 ≤ δ) :
    1 - δ - η ≤ S.forges (unbounded S) := by
  obtain ⟨k₀, hk₀⟩ := (distr Γ.keygen).support_nonempty
  have hη : 0 ≤ η := ENNReal.toReal_nonneg.trans (hs k₀ hk₀ []).1
  have hn : ∀ k ∈ (distr Γ.keygen).support, ∀ m, distr (Γ.sign k.2 m) none ≤ ENNReal.ofReal η := fun k hk m =>
    (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal (hs k hk m).1)
  rw [show 1 - δ - η = 1 - (δ + η) by ring]
  refine forges_ge S _ (by linarith) fun p hp o ho r hr => ?_
  rw [ENNReal.ofReal_add hδ hη]
  have e : acc S p r.1 (unbounded S p r.1) r.2 = ex (secretOf Γ p.2) fun sk =>
      ex (child S sk r.1) fun c => acc S p r.1 (S.send p r.1 c) r.2 :=
    (acc_draw S _ _ _ _ _).trans (congrArg (ex _) (funext fun sk => acc_draw S _ _ _ _ _))
  rw [e]
  refine one_le_ex_add _ _ fun sk hk => ?_
  have k := secret_support (changed_support hp) hk
  rw [ex_child]
  refine one_le_ex_add _ _ fun salt _ => ?_
  rw [← add_assoc]
  refine one_le_option _ _ (hn _ k _) fun σ hσ => one_le_of_toReal (PMF.coe_le_one _ _) ?_
  exact ht p o ho r hr _ (accepts_join ρ hs k p.1 _ salt hσ)

theorem games_claim : GamesClaim := fun _ _ _ _ _ _ hs =>
  ⟨unbounded_forges hs, inner_le, game_eq⟩

theorem bound_claim : BoundClaim := by
  intro Γ X P Salt Reg ι _ _ _ V ρ S _ L D₁ G D q η δ J hs ht hδ he hJ hq hp hh
  have hf := unbounded_forges hs ht hδ
  have hc : ∀ p pp, (unbounded S p pp).Calls (fun _ => true) q := fun p pp sk c => by
    rcases c with _ | c
    exacts [trivial, Prog.Calls.map (hq ..)]
  rcases hp (unbounded S) hc (by linarith) with h | ⟨i, h⟩
  · have h1 := inner_le D₁ L
    have hN : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos
    have e : 1 / J = 1 / (2 * J) + 1 / (2 * J) := by field_simp; ring
    have h2 : 1 / (2 * J) ≤ (Fintype.card S.Out + 1) * Fintype.card Reg / (Fintype.card Salt : ℝ) := by linarith [hh.1]
    rw [div_le_div_iff₀ (by positivity) hN] at h2
    linarith
  · rw [game_eq] at h; linarith [hh.2 i]

theorem bits_claim : BitsClaim := by
  intro l b L₀ salts values J hl hJ hs hv h
  have h1 : ((values : ℝ) + 1) ≤ 2 ^ (b + 1) := by exact_mod_cast hv
  have h2 : (2 : ℝ) ^ (l - 26472) ≤ 2 * J * 2 ^ (b + 1 + L₀) := by
    calc (2 : ℝ) ^ (l - 26472) = salts := by rw [hs]; push_cast; rfl
      _ ≤ _ := h.trans (by rw [pow_add (2 : ℝ) (b + 1) L₀]; gcongr)
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) hJ.ne', Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), Nat.cast_sub hl] at h3
  push_cast at h3; linarith

end LowerBounds.Trapdoor.Wrap
