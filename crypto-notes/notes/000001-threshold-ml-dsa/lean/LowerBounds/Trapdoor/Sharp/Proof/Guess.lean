import LowerBounds.Trapdoor.Sharp.Statement
import LowerBounds.Trapdoor.Mldsa.Main
/-! # Guessing salt and signature -/
noncomputable section
namespace LowerBounds.Trapdoor.Sharp
open Classical Function Middle Mldsa
open Common hiding ind ind_le_one
open scoped ENNReal
variable {Γ : Scheme} {α : Type}

/-- The strong game of a forger with at most one request. -/
theorem suf_oneRequest (before : Γ.PK → PMF α) (request : α → Bytes)
    (after : Γ.PK → α → Option Γ.Sig → PMF (Bytes × Γ.Sig)) :
    Γ.suf Env.closed (oneRequest before (fun a => some (request a)) after) =
      (ex (distr Γ.keygen) fun k => ex (before k.1) fun a => ex (distr (Γ.sign k.2 (request a))) fun σ =>
        ex (after k.1 a σ) fun f => ind ((f.1, some f.2) ≠ (request a, σ)) * distr (Γ.verify k.1 f.1 f.2) True).toReal := by
  have e : Γ.suf Env.closed (oneRequest before (fun a => some (request a)) after) = (distr (Γ.keygen.bind fun k =>
      .draw (before k.1) fun a => ((((Γ.sign k.2 (request a)).bind fun s => .ret (s, [(request a, s)])).bind fun r =>
        (sample (after k.1 a r.1) : Asks Γ _).serve (Γ.oracle k.2) r.2).bind fun r =>
        (Γ.verify k.1 r.1.1 r.1.2).bind fun v => .ret (v ∧ (r.1.1, some r.1.2) ∉ r.2))) True).toReal := rfl
  rw [e, distr_bind', PMF.bind_apply]
  congr 1
  refine congrArg (ex _) (funext fun k => ?_)
  rw [distr_draw', PMF.bind_apply]
  refine congrArg (ex _) (funext fun a => ?_)
  rw [Law.bind_assoc, Law.bind_assoc, distr_bind', PMF.bind_apply]
  refine congrArg (ex _) (funext fun σ => ?_)
  refine (congrArg (· True) (distr_draw' (after k.1 a σ) _)).trans ?_
  refine congrArg (ex _) (funext fun f => ?_)
  refine (distr_and' _ _).trans ?_
  simp [ind]

/-- A guess that sees salt and signature through a value of `N` alone. -/
theorem guess_both {Salt Sg N : Type} [Fintype Salt] [Nonempty Salt] [Fintype N] (sgn : Salt → PMF (Option Sg)) {c : ℝ≥0∞}
    (hc : ∀ r s, sgn r (some s) ≤ c) (K : Salt → Option Sg → PMF N) (g : N → PMF (Salt × Sg)) :
    (ex (unif Salt) fun r => ex (sgn r) fun σ => ex (K r σ) fun v => ex (g v) fun t => ind ((t.1, some t.2) = (r, σ))) ≤
      Fintype.card N * (c / Fintype.card Salt) := by
  have one : ∀ v, (ex (unif Salt) fun r => ex (sgn r) fun σ => ex (g v) fun t => ind ((t.1, some t.2) = (r, σ))) ≤
      c / Fintype.card Salt := fun v => by
    rw [funext fun r => ex_swap (sgn r) (g v) _, ex_swap]
    refine (ex_mono _ fun t => ?_).trans (ex_const _ _).le
    calc _ ≤ ex (unif Salt) fun r => c * ind (r = t.1) := ex_mono _ fun r => by
          by_cases e : r = t.1
          · rw [ind_true e, mul_one]
            refine le_trans (ex_mono _ fun σ => ?_) ((apply_eq_ind (sgn r) (some t.2)).ge.trans (hc r t.2))
            by_cases h : σ = some t.2
            · rw [ind_true h]; exact ind_le_one _
            · exact (ind_false fun x => h (congrArg Prod.snd x).symm).le.trans zero_le
          · exact (ex_mono _ fun σ => (ind_false fun x => e (congrArg Prod.fst x).symm).le).trans ((ex_const _ 0).le.trans zero_le)
      _ = _ := by rw [ex_mul_left, ← apply_eq_ind, PMF.uniformOfFintype_apply, div_eq_mul_inv]
  calc _ ≤ ex (unif Salt) fun r => ex (sgn r) fun σ => ∑ v, ex (g v) fun t => ind ((t.1, some t.2) = (r, σ)) :=
        ex_mono _ fun r => ex_mono _ fun σ => (ex_mono _ fun v => Finset.single_le_sum
          (f := fun v => ex (g v) fun t => ind ((t.1, some t.2) = (r, σ))) (fun _ _ => zero_le) (Finset.mem_univ v)).trans
          (ex_const _ _).le
    _ = ∑ v, ex (unif Salt) fun r => ex (sgn r) fun σ => ex (g v) fun t => ind ((t.1, some t.2) = (r, σ)) := by
        simp only [ex_sum]
    _ ≤ ∑ _v : N, c / Fintype.card Salt := Finset.sum_le_sum fun v _ => one v
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem three {a b c d : ℝ≥0∞} {e : ℝ} (h : a ≤ b + c + d) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≠ ∞) (he : d.toReal = e) :
    a.toReal ≤ b.toReal + c.toReal + e := by
  have tb := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have tc := ne_top_of_le_ne_top ENNReal.one_ne_top hc
  rw [← he, ← ENNReal.toReal_add tb tc, ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨tb, tc⟩) hd]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨tb, tc⟩, hd⟩) h
/-- A win is a break, a strong forgery, or the pair that the attacker signed. -/
theorem cases {X Salt : Type} {V : Arg X} (ρ : Room Γ X V.Pf Salt) (L : X → Prop) (p : V.Par) (pk : Γ.PK) (x : X) (r : Salt)
    (σ : Option Γ.Sig) (t : X × V.Pf) : ind ((V.changed ρ).accepts (p, pk) t.1 t.2 ∧ ¬ L t.1) ≤
      ind (V.accepts p t.1 t.2 ∧ ¬ L t.1) +
      ind (((ρ.spell t).1, some (ρ.spell t).2) ≠ (ρ.enc (x, r), σ)) * distr (Γ.verify pk (ρ.spell t).1 (ρ.spell t).2) True +
      ind (((ρ.split t.2).1, some (ρ.split t.2).2) = (r, σ)) := by
  by_cases h : (V.changed ρ).accepts (p, pk) t.1 t.2 ∧ ¬ L t.1
  · rw [ind_true h]
    rcases h.1 with h1 | h1
    · rw [ind_true ⟨h1, h.2⟩]; exact le_self_add.trans le_self_add
    · by_cases e : ((ρ.spell t).1, some (ρ.spell t).2) = (ρ.enc (x, r), σ)
      · have e1 : (ρ.split t.2).1 = r := congrArg Prod.snd (ρ.enc_injective (congrArg Prod.fst e))
        have e2 : some (ρ.split t.2).2 = σ := congrArg Prod.snd e
        exact le_add_left (ind_true (Prod.ext e1 e2)).ge
      · rw [ind_true (P := _ ≠ _) e, one_mul]
        exact (le_add_left (le_of_eq (Eq.symm h1))).trans le_self_add
  · rw [ind_false h]; exact zero_le
theorem fin_term (n : ℕ) (κ : ℝ) (Salt : Type) [Fintype Salt] [Nonempty Salt] :
    (n : ℝ≥0∞) * (ENNReal.ofReal (2 ^ (-κ)) / Fintype.card Salt) ≠ ∞ :=
  ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))

theorem middle_game : MiddleGame := by
  intro Γ X P M Salt _ _ _ V₁ ρ₁ V₂ ρ₂ S κ hκ D L
  rw [innerWin, snd_eq, snd_eq]
  refine le_of_le_of_eq (three ?_ (ex_le_one _ fun _ => ex_le_one _ fun _ => ind_le_one _)
    (ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le _ _)
    (fin_term (Fintype.card (Option M)) κ Salt) ?_) (congrArg (fun z => _ + z + _) (suf_oneRequest _ _ _).symm)
  · refine le_of_eq_of_le ((congrArg (ex _) (funext fun p₁ => (ex_bind _ _ _).trans (congrArg (ex _) (funext fun p₂ =>
      ex_unbounded D p₁ p₂ _)))).trans (two_secrets V₁.gen V₂.gen fun p₁ p₂ sk₁ sk₂ =>
        ex (distr (D.play (keyed S sk₁ sk₂) p₁ p₂)) fun t => ind ((V₁.changed ρ₁).accepts p₁ t.1 t.2 ∧ ¬ L t.1))) ?_
    simp only [B₁, ex_bind, ex_map, ex_keyed, below]
    rw [ex_swap (distr Γ.keygen) V₁.gen, ← ex_add, ← ex_const V₁.gen (_ * _), ← ex_add]
    refine ex_mono _ fun p => ?_
    rw [← ex_add, ← ex_const (distr Γ.keygen) (_ * _), ← ex_add]; refine ex_le_on _ fun k₁ hk₁ => ?_
    rw [← ex_add, ← ex_const V₂.gen (_ * _), ← ex_add]; refine ex_mono _ fun q => ?_
    rw [← ex_add, ← ex_const (distr Γ.keygen) (_ * _), ← ex_add]; refine ex_mono _ fun k₂ => ?_
    rw [← ex_add, ← ex_const (distr (D.start (p, k₁.1) (q, k₂.1))) (_ * _), ← ex_add]; refine ex_mono _ fun a => ?_
    have hg := guess_both (fun r : Salt => distr (Γ.sign k₁.2 (ρ₁.enc (S.invent a.1, r)))) (fun r s => hκ k₁ hk₁ _ s)
      (above S (p, k₁.1) a.1) fun s => (signed ρ₂ k₂.2 (p, k₁.1) a.1 s).bind fun c =>
        (distr (D.rest a.2 (S.send (p, k₁.1) (q, k₂.1) a.1 c))).map fun t => ρ₁.split t.2
    refine le_trans ?_ (add_le_add le_rfl hg)
    simp only [ex_bind, ex_map, ← ex_add]
    exact ex_mono _ fun r => ex_mono _ fun σ => ex_mono _ fun s => ex_mono _ fun c => ex_mono _ fun t =>
      cases ρ₁ L p k₁.1 _ r σ t
  · rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)]
    simp

theorem wrap_game : WrapGame := by
  intro Γ X P Salt Reg _ _ _ V ρ S _ κ hκ D L
  rw [Wrap.innerWin, snd_eq, snd_eq]
  refine le_of_le_of_eq (three ?_ (ex_le_one _ fun _ => ex_le_one _ fun _ => ind_le_one _)
    (ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => ind_mul_le _ _)
    (fin_term (Fintype.card (Option S.Out × Reg)) κ Salt) ?_) (congrArg (fun z => _ + z + _) (suf_oneRequest _ _ _).symm)
  · refine le_of_eq_of_le ((congrArg (ex _) (funext fun p => Wrap.ex_unbounded D p _)).trans
      (Wrap.one_secret V.gen fun p sk => ex (distr (D.play (Wrap.keyed S sk) p)) fun t =>
        ind ((V.changed ρ).accepts p t.1 t.2 ∧ ¬ L t.1))) ?_
    simp only [Wrap.B₁, ex_bind, ex_map, Wrap.ex_keyed, Wrap.ex_child]
    rw [ex_swap (distr Γ.keygen) V.gen, ← ex_add, ← ex_const V.gen (_ * _), ← ex_add]
    refine ex_mono _ fun p => ?_
    rw [← ex_add, ← ex_const (distr Γ.keygen) (_ * _), ← ex_add]; refine ex_le_on _ fun k hk => ?_
    rw [← ex_add, ← ex_const (distr (D.start (p, k.1))) (_ * _), ← ex_add]; refine ex_mono _ fun a => ?_
    have hg := guess_both (fun r : Salt => distr (Γ.sign k.2 (ρ.enc (S.invent a.1, r)))) (fun r s => hκ k hk _ s)
      (fun r σ => distr ((S.send (p, k.1) a.1 (σ.map (ρ.join r))).serve (D.host a.2) (D.blank a.2)))
      fun v => (distr (D.finish a.2 v.2 v.1)).map fun t => ρ.split t.2
    refine le_trans ?_ (add_le_add le_rfl hg)
    simp only [ex_bind, ex_map, Wrap.distr_rest, ← ex_add]
    exact ex_mono _ fun r => ex_mono _ fun σ => ex_mono _ fun v => ex_mono _ fun t => cases ρ L p k.1 _ r σ t
  · rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)]
    simp

/-- From the count to bits. -/
theorem bits {m n : ℕ} {J N : ℝ} (hJ : 0 < J) (hN : N ≤ 2 ^ n)
    (h : 1 / (2 * J) ≤ N * (2 ^ (-(25590 : ℝ)) / Fintype.card (Str m))) : (8 * m : ℝ) + 25590 - Real.logb 2 J - 1 ≤ n := by
  have c : (Fintype.card (Str m) : ℝ) = 2 ^ ((8 * m : ℕ) : ℝ) := by
    rw [card_str, Nat.add_sub_cancel, Real.rpow_natCast]; push_cast; rfl
  have h2 : 1 / (2 * J) ≤ (2 : ℝ) ^ ((n : ℝ) + (-25590 - ((8 * m : ℕ) : ℝ))) := by
    rw [Real.rpow_add two_pos, Real.rpow_sub two_pos, Real.rpow_natCast, ← c]
    exact h.trans (mul_le_mul_of_nonneg_right hN (by positivity))
  have h3 := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) h2
  rw [Real.logb_rpow two_pos (by norm_num), one_div, Real.logb_inv, Real.logb_mul two_ne_zero hJ.ne',
    Real.logb_self_eq_one one_lt_two] at h3
  push_cast at h3; linarith

theorem middle_claim : MiddleClaim := by
  intro H expandA full L X P M ι _ m V₁ ρ₁ V₂ ρ₂ S lang D₁ D₂ G D q b η δ J hL hη ht hδ he hJ hq hp hh hs hb
  have sg := signs_claim H expandA full L η hη
  have hf := unbounded_forges sg ht hδ
  have hc : ∀ p₁ p₂ pp, (unbounded S p₁ p₂ pp).Calls (fun _ => true) q := fun p₁ p₂ pp sk₁ sk₂ c => by
    rcases c with _ | c
    exacts [trivial, Prog.Calls.map (hq ..)]
  have e : 1 / J = 1 / (2 * J) + 1 / (2 * J) := by field_simp; ring
  rcases hp (unbounded S) hc (by linarith) with h | h | ⟨i, h⟩
  · have g := middle_game V₁ ρ₁ V₂ ρ₂ S 25590 (fun k _ msg => spread_65 H expandA full hL _ msg) D₁ lang
    have := bits (m := m) (n := b + 1) hJ (by exact_mod_cast hb) (show _ ≤ ((Fintype.card M : ℝ) + 1) * _ by linarith)
    push_cast at this; linarith
  · linarith [middle_le sg D₂, hh.2.1]
  · rw [game_eq] at h; linarith [hh.2.2 i]
theorem wrap_claim : WrapClaim := by
  intro H expandA full L X P Reg ι _ m V ρ S _ lang D₁ G D q b L₀ η δ J hL hη ht hδ he hJ hq hp hh hs hb hr
  have hf := Wrap.unbounded_forges (signs_claim H expandA full L η hη) ht hδ
  have hc : ∀ p pp, (Wrap.unbounded S p pp).Calls (fun _ => true) q := fun p pp sk c => by
    rcases c with _ | c
    exacts [trivial, Prog.Calls.map (hq ..)]
  have e : 1 / J = 1 / (2 * J) + 1 / (2 * J) := by field_simp; ring
  rcases hp (Wrap.unbounded S) hc (by linarith) with h | ⟨i, h⟩
  · have g := wrap_game V ρ S 25590 (fun k _ msg => spread_65 H expandA full hL _ msg) D₁ lang
    have hN : ((Fintype.card S.Out : ℝ) + 1) * Fintype.card Reg ≤ 2 ^ (b + 1 + L₀) := by
      rw [pow_add (2 : ℝ) (b + 1)]; exact_mod_cast Nat.mul_le_mul hb hr
    have := bits (m := m) hJ hN (by linarith)
    push_cast at this; linarith
  · rw [Wrap.game_eq] at h; linarith [hh.2 i]

end LowerBounds.Trapdoor.Sharp
