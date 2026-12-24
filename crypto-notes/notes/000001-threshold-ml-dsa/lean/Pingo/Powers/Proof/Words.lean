import Pingo.Powers.Proof.Algebra
import Pingo.Powers.Proof.Basic
import Pingo.Seeds.Proof.Piece
import Mathlib.Algebra.MvPolynomial.Equiv
/-! Words and their values: roots of polynomials, lucky weights, and tables as good words or defects. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
open MvPolynomial
open Engine.Proof (mean_swap unif_coord)

section Roots
variable {F B : Type} [Field F] [Fintype B] [Nonempty B] {γ : ℝ≥0∞}

theorem zippel_fin : ∀ (n : ℕ) (φ : Fin n → B → F), (∀ i x, mean (unif B) (fun b => ind (φ i b = x)) ≤ γ) →
    ∀ p : MvPolynomial (Fin n) F, p ≠ 0 →
      mean (unif (Fin n → B)) (fun w => ind (eval (fun i => φ i (w i)) p = 0)) ≤ p.totalDegree * γ
  | 0, φ, _, p, hp => by
    refine (mean_le _ fun w _ => (ind_neg ?_).le).trans zero_le
    rw [eq_C_of_isEmpty p] at hp ⊢
    simpa using hp
  | n + 1, φ, hφ, p, hp => by
    have ne : finSuccEquiv F n p ≠ 0 := by simpa using hp
    have lc : (finSuccEquiv F n p).coeff (finSuccEquiv F n p).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 ne
    have deg := totalDegree_coeff_finSuccEquiv_add_le p _ lc
    have ih := zippel_fin n (fun i => φ i.succ) (fun i => hφ i.succ) _ lc
    rw [← mean_unif_congr (Fin.consEquiv fun _ => B), mean_unif_prod, mean_comm]
    refine le_trans (mean_mono _ (g' := fun w => ind (eval (fun i => φ i.succ (w i))
      ((finSuccEquiv F n p).coeff (finSuccEquiv F n p).natDegree) = 0) + (finSuccEquiv F n p).natDegree * γ) fun w _ => ?_) ?_
    · by_cases z : eval (fun i => φ i.succ (w i)) ((finSuccEquiv F n p).coeff (finSuccEquiv F n p).natDegree) = 0
      · rw [ind_pos z]; exact (mean_ind_le_one _ _).trans le_self_add
      · refine le_trans ?_ le_add_self
        set q := (finSuccEquiv F n p).map (eval fun i => φ i.succ (w i)) with hq
        have q0 : q ≠ 0 := fun e => z (by rw [← Polynomial.coeff_map, ← hq, e, Polynomial.coeff_zero])
        refine le_trans (mean_ind_mono _ (E' := fun b => ∃ x ∈ q.roots.toFinset, φ 0 b = x) fun b _ k => ⟨_, ?_, rfl⟩)
          ((mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ γ fun x _ => hφ 0 x).trans ?_))
        · rw [Multiset.mem_toFinset, Polynomial.mem_roots q0, Polynomial.IsRoot, hq, ← eval_eq_eval_mv_eval', ← k]
          congr 2
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        · rw [nsmul_eq_mul]
          gcongr
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans Polynomial.natDegree_map_le)
    · rw [mean_add_const]
      refine (add_le_add_left ih _).trans ?_
      rw [← add_mul]
      gcongr
      exact_mod_cast deg

/-- **Schwartz and Zippel,** for independent values with masses of at most `γ`. -/
theorem zippel {ι : Type} [Fintype ι] [Fintype (ι → B)] (φ : ι → B → F) (hφ : ∀ i x, mean (unif B) (fun b => ind (φ i b = x)) ≤ γ)
    {p : MvPolynomial ι F} (hp : p ≠ 0) :
    mean (unif (ι → B)) (fun w => ind (eval (fun i => φ i (w i)) p = 0)) ≤ p.totalDegree * γ := by
  let e := Fintype.equivFin ι
  have := zippel_fin _ (fun i => φ (e.symm i)) (fun i => hφ _) (rename e p)
    fun z => hp (rename_injective _ e.injective (z.trans (map_zero _).symm))
  rw [← mean_unif_congr (e.arrowCongr (Equiv.refl B))] at this
  simp only [eval_rename] at this
  refine le_trans (le_of_eq (mean_congr _ fun w _ => ?_)) (this.trans ?_)
  · simp [comp_def]
  · gcongr; exact totalDegree_rename_le _ _
end Roots

theorem mean_extend {ι κ B : Type} [Fintype (κ → B)] [Fintype (ι → B)] [Nonempty B] {pos : ι → κ} (inj : Injective pos)
    (g : (κ → B) → ℝ≥0∞) :
    mean (unif (κ → B)) g = mean (unif (κ → B)) fun ω => mean (unif (ι → B)) fun x => g (extend pos x ω) :=
  mean_swap (fun ω x => extend pos x ω) (fun ω _ => ω ∘ pos) (fun ω x => funext fun k => by
      by_cases h : ∃ i, pos i = k
      · obtain ⟨i, rfl⟩ := h; rw [inj.extend_apply]; rfl
      · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h])
    (fun ω x => funext fun i => inj.extend_apply ..) g

variable {G : Setting} {L : G.Lay}

/-- The two maps that fix the printed field and words. -/
def fe (pr : G.Printed) : G.F ≃+* ZMod prime := pr.values.choose
def be (pr : G.Printed) : G.Word ≃ Seeds.Bits := pr.values.choose_spec.choose
theorem fe_red (pr : G.Printed) (w : G.Word) : fe pr (G.red w) = Seeds.reduced (be pr w) := pr.values.choose_spec.choose_spec w

/-- The word below `P` with the given value. -/
def lift (pr : G.Printed) (x : G.F) : G.Word := (be pr).symm ⟨(fe pr x).val, (ZMod.val_lt _).trans_le (Nat.sub_le _ _)⟩

theorem red_lift (pr : G.Printed) (x : G.F) : G.red (lift pr x) = x := (fe pr).injective (by
  rw [fe_red, lift, Equiv.apply_symm_apply]; exact ZMod.natCast_zmod_val (fe pr x))

theorem mass_le (pr : G.Printed) (x : G.F) : mean (unif G.Word) (fun w => ind (G.red w = x)) ≤ 1 / 2 ^ 254 := by
  refine le_trans (le_of_eq ?_) (Seeds.Proof.fieldPiece.2 (fe pr x))
  rw [Seeds.Proof.piece_apply, ← mean_unif_congr (be pr)]
  exact mean_congr _ fun w _ => ind_congr (by rw [← fe_red, (fe pr).injective.eq_iff])

theorem flaw_le (pr : G.Printed) : mean (unif G.Word) (fun w => ind (w ∉ Set.range (lift pr))) ≤ 19 / 2 ^ 255 := by
  have h := mean_unif_set {b : Seeds.Bits | prime ≤ b.val} 19 (by
    refine le_trans (Set.encard_le_encard_of_injOn (t := (Ico prime (2 ^ 255) : Finset ℕ)) (f := Fin.val)
      (fun b hb => mem_coe.2 (mem_Ico.2 ⟨hb, b.2⟩)) Fin.val_injective.injOn) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico, Nat.sub_sub_self (by norm_num)])
  rw [← mean_unif_congr (be pr), Fintype.card_fin] at h
  refine le_trans (mean_ind_mono _ fun w _ k => ?_) (h.trans (le_of_eq (by rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat])))
  refine (not_lt.1 fun lt => k ⟨G.red w, ?_⟩ : prime ≤ (be pr w).val)
  rw [lift, Equiv.symm_apply_eq]
  exact Fin.ext (by simp only [fe_red, Seeds.reduced]; exact ZMod.val_cast_of_lt lt)

theorem card_field (pr : G.Printed) : Fintype.card G.F = prime := (Fintype.card_congr (fe pr).toEquiv).trans (ZMod.card _)

theorem card_le (pr : G.Printed) : (1 : ℝ≥0∞) / Fintype.card G.F ≤ 1 / 2 ^ 254 := by
  rw [card_field pr]
  gcongr
  exact_mod_cast (by norm_num : 2 ^ 254 ≤ prime)

theorem lucky : Lucky := fun G pr L ε h => by
  obtain ⟨m, hm, a, ha, k, c0⟩ := exists_factor h
  rw [mean_swap (fun (w : G.Coins) (x : G.Word) => update w a (update (w a) k x)) (fun w _ => w a k) (by simp) (by simp)]
  refine mean_le _ fun w _ => le_trans (mean_ind_mono _ fun x _ z => ?_) (mass_le pr (G.red (w a k) -
    (∑ a ∈ L.series, ∑ k, (factor ε a k).coeff m * G.red (w a k)) / (factor ε a k).coeff m))
  have e := (coeff_check hm _).symm.trans (z m hm)
  have d : ∑ b ∈ L.series, ∑ l, (factor ε b l).coeff m * G.red (update w a (update (w a) k x) b l) -
      ∑ b ∈ L.series, ∑ l, (factor ε b l).coeff m * G.red (w b l) = (factor ε a k).coeff m * (G.red x - G.red (w a k)) := by
    rw [← sum_sub_distrib, sum_eq_single a (fun b _ ne => by rw [update_of_ne ne, sub_self]) fun n => absurd ha n,
      ← sum_sub_distrib, sum_eq_single k (fun l _ ne => by rw [update_self, update_of_ne ne, sub_self]) (by simp)]
    simp only [update_self]; ring
  rw [e] at d
  field_simp
  linear_combination -d

theorem errors_append (v w : G.Seen) (I : G.Inputs) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ v.length) :
    errors L (v ++ w) I r = errors L v I r := by
  rw [errors, errors, reply_append v w h1 hr, truth, truth, term_append _ _ _ _ _ (by omega)]

theorem early_congr {ε ε' : ℕ → G.Msg} (e : ∀ r, 1 ≤ r → r ≤ 30 → ε r = ε' r) (h : EarlyError L ε) : EarlyError L ε' := by
  obtain ⟨a, ha, u, h1, h2, n⟩ := h
  exact ⟨a, ha, u, h1, h2, by rwa [← e u h1 h2]⟩

theorem coeff_congr {ε ε' : ℕ → G.Msg} (e : ∀ r, 1 ≤ r → r ≤ 30 → ε r = ε' r) {m : G.Place →₀ ℕ} (hm : m ≠ 0) (ϑ) :
    (check L ε ϑ).coeff m = (check L ε' ϑ).coeff m := by
  rw [coeff_check hm, coeff_check hm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun k _ => by rw [factor_congr fun r h1 h2 => by rw [e r h1 h2]]

theorem roundByRound (pr : G.Printed) {v : G.Seen} {I : G.Inputs} (lt : v.length < 31) (h : Caught L v I) (m : G.Msg) :
    mean (unif G.Coins) (fun c => ind (¬ Caught L (v ++ [(keep L (v.length + 1) m, c)]) I)) ≤ 1 / 2 ^ 254 := by
  generalize keep L (v.length + 1) m = m
  have none : (∀ c, Caught L (v ++ [(m, c)]) I) → mean (unif G.Coins) (fun c => ind (¬ Caught L (v ++ [(m, c)]) I)) ≤ 1 / 2 ^ 254 :=
    fun k => (mean_le _ fun c _ => (ind_neg (not_not.2 (k c))).le).trans zero_le
  rcases lt_trichotomy v.length 29 with a | a | a
  · exact none fun c k => by simp at k; omega
  · let ε := errors L (v ++ [(m, Classical.arbitrary _)]) I
    have e : ∀ c r, 1 ≤ r → r ≤ 30 → errors L (v ++ [(m, c)]) I r = ε r := fun c r h1 h2 => by
      rcases h2.eq_or_lt with rfl | h2
      · simp only [ε, errors, truth]
        rw [term_append _ _ _ _ _ (by omega), term_append _ _ _ _ _ (by omega)]
        simp [reply, ← a]
      · rw [errors_append _ _ _ h1 (by omega)]; exact (errors_append _ _ _ h1 (by omega)).symm
    by_cases k : EarlyError L ε
    · refine le_trans (mean_ind_mono _ fun c _ n m' hm => by_contra fun z => n fun _ _ => ⟨m', hm, ?_⟩) (lucky G pr L ε k)
      rwa [coeff_congr (e c) hm, show weight (v ++ [(m, c)]) = fun a k => G.red (c a k) by funext b l; simp [Setting.weight, ← a]]
    · exact none fun c _ z => absurd (early_congr (e c) z) k
  · refine none fun c _ z => ?_
    have e : ∀ r, 1 ≤ r → r ≤ 30 → errors L (v ++ [(m, c)]) I r = errors L v I r := fun r h1 h2 =>
      errors_append _ _ _ h1 (by omega)
    obtain ⟨m', hm, k⟩ := h (by omega) (early_congr e z)
    exact ⟨m', hm, by rwa [coeff_congr e hm, weight_append _ _ (by omega)]⟩

/-! ## Tables as cells -/

variable (G) in
/-- For each position a word and a value. -/
abbrev Cells := G.Label × G.Group → G.Word × G.F

/-- The word of the position lies below `P`. -/
def Fine (pr : G.Printed) (ω : Cells G) (ℓ : G.Label) (A : G.Group) : Prop := (ω (ℓ, A)).1 ∈ Set.range (lift pr)

/-- The value of the cell where the word is below `P`, and the value of the word elsewhere. -/
def tableOf (pr : G.Printed) (ω : Cells G) : G.Table :=
  redraw (Fine pr ω) (fun ℓ A => G.red (ω (ℓ, A)).1) fun ℓ A => (ω (ℓ, A)).2

/-- A word below `P` and a value change places. -/
def turn (pr : G.Printed) (c : G.Word × G.F) : G.Word × G.F := if c.1 ∈ Set.range (lift pr) then (lift pr c.2, G.red c.1) else c

theorem turn_turn (pr : G.Printed) : Involutive (turn pr) := fun c => by
  by_cases h : c.1 ∈ Set.range (lift pr)
  · have e : turn pr c = (lift pr c.2, G.red c.1) := if_pos h
    obtain ⟨x, hx⟩ := h
    rw [e, turn, if_pos ⟨_, rfl⟩, red_lift, ← hx, red_lift, hx]
  · have e : turn pr c = c := if_neg h
    rw [e, e]

theorem tableOf_eq (pr : G.Printed) (ω : Cells G) (ℓ A) : tableOf pr ω ℓ A = G.red (turn pr (ω (ℓ, A))).1 := by
  by_cases h : (ω (ℓ, A)).1 ∈ Set.range (lift pr)
  · rw [turn, if_pos h, red_lift]; exact if_pos h
  · rw [turn, if_neg h]; exact if_neg h

theorem streams_eq (pr : G.Printed) : G.streams = (unif (Cells G)).map (tableOf pr) := ext_mean fun g => by
  have inv : Involutive fun (ω : Cells G) q => turn pr (ω q) := fun ω => funext fun q => turn_turn pr _
  have a := mean_unif_equiv inv.toPerm fun ω => g fun ℓ A => G.red (ω (ℓ, A)).1
  let e : (G.Label → G.Group → G.Word) × (G.Label × G.Group → G.F) ≃ Cells G :=
    ⟨fun x q => (x.1 q.1 q.2, x.2 q), fun ω => (fun ℓ A => (ω (ℓ, A)).1, fun q => (ω q).2), fun _ => rfl, fun _ => rfl⟩
  have b := mean_unif_congr e fun ω => g fun ℓ A => G.red (ω (ℓ, A)).1
  rw [mean_unif_prod] at b
  rw [streams, mean_map, mean_map, show tableOf pr = fun ω ℓ A => G.red (turn pr (ω (ℓ, A))).1 from
    funext fun ω => funext fun ℓ => funext fun A => tableOf_eq pr ω ℓ A]
  refine Eq.trans ?_ (b.trans a.symm)
  exact mean_congr _ fun w _ => (mean_const _ _).symm

theorem cell_mass (pr : G.Printed) (c x : G.F) :
    mean (unif (G.Word × G.F)) (fun y => ind (G.red (turn pr y).1 + c = x)) ≤ 1 / 2 ^ 254 := by
  refine (mean_unif_equiv (turn_turn pr).toPerm fun y => ind (G.red y.1 + c = x)).le.trans ?_
  rw [mean_unif_prod]
  simp only [mean_const, ← eq_sub_iff_add_eq]
  exact mass_le pr _

theorem fine_le (pr : G.Printed) {Q : G.Label × G.Group → Prop} {ℓ A} (h : ¬ Q (ℓ, A)) (ω₀ : Cells G) :
    mean (unif (Cells G)) (fun ω => ind (¬ Fine pr (graft Q ω₀ ω) ℓ A)) ≤ 19 / 2 ^ 255 := by
  simp only [Fine, graft, if_neg h]
  rw [← mean_map (unif (Cells G)) (· (ℓ, A)) fun c => ind (c.1 ∉ Set.range (lift pr)), unif_coord, mean_unif_prod]
  simp only [mean_const]
  exact flaw_le pr

theorem union_le (pr : G.Printed) {Ω ι : Type} (μ : PMF Ω) (s : Finset ι) (hs : #s ≤ 2 ^ 16) (j : Fin G.T) {E : ι → Ω → Prop}
    {E' : ι → Fin G.T → Ω → Prop} {δ : ℝ≥0∞} (h : ∀ p, mean μ (fun ω => ind (E p ω)) ≤ δ)
    (h' : ∀ p l, mean μ (fun ω => ind (E' p l ω)) ≤ δ) :
    mean μ (fun ω => ind (∃ p ∈ s, E p ω ∨ ∃ l ≠ j, E' p l ω)) ≤ 2 ^ 21 * δ := by
  refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ (32 * δ) fun p _ => ?_).trans ?_)
  · refine (mean_ind_or_le _ _ _).trans ((add_le_add (h p) ((mean_ind_mono _ (E' := fun ω => ∃ l ∈ univ.erase j, E' p l ω)
      fun ω _ ⟨l, a, b⟩ => ⟨l, by simpa using a, b⟩).trans ((mean_ind_exists_le _ _ _).trans
        (sum_le_card_nsmul _ _ δ fun l _ => h' p l)))).trans ?_)
    rw [nsmul_eq_mul, ← one_add_mul]
    gcongr
    have := pr.holders
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact_mod_cast (by omega : 1 + (G.T - 1) ≤ 32)
  · rw [nsmul_eq_mul, ← mul_assoc]
    gcongr
    exact_mod_cast (by omega : #s * 32 ≤ 2 ^ 21)

theorem card_uses (pr : G.Printed) (L : G.Lay) (r : ℕ) : #{p | Uses L r p} ≤ 2 ^ 16 := by
  by_cases h : r = 31
  · refine (card_le_card (t := {none}) fun p hp => ?_).trans (by simp)
    cases p with
    | none => simp
    | some a => have := (mem_filter.1 hp).2.2.2; omega
  · refine (card_le_card (t := univ.image some) fun p hp => ?_).trans (card_image_le.trans pr.series)
    cases p with
    | none => exact absurd (mem_filter.1 hp).2 h
    | some a => simp

theorem flawed_le (pr : G.Printed) {j : Fin G.T} {v : G.View} (Q : G.Label × G.Group → Prop)
    (h1 : ∀ ℓ A, IsLink ℓ → ¬ Q (ℓ, A)) (h2 : ∀ r p A, ¬ Q (.mask v.pid r p, A)) (ω₀ : Cells G) :
    mean (unif (Cells G)) (fun ω => ind (Flawed (Fine pr (graft Q ω₀ ω)) L j v)) ≤ 2 ^ 21 * 19 / 2 ^ 255 := by
  rw [mul_div_assoc]
  unfold Flawed
  split_ifs
  · refine le_trans (mean_ind_mono _ fun ω _ ⟨p, a, b⟩ => ⟨p, mem_filter.2 ⟨mem_univ _, a⟩, b⟩)
      (union_le pr _ _ (card_uses pr L (v.len + 1)) j (fun p => fine_le pr (h2 _ _ _) ω₀) fun p l => fine_le pr (h1 _ _ (by trivial)) ω₀)
  · refine le_trans (mean_ind_mono _ fun ω _ ⟨p, b⟩ => ⟨p, mem_univ _, b⟩)
      (union_le pr _ univ ?_ j (fun p => fine_le pr (h1 _ _ (by trivial)) ω₀) fun p l => fine_le pr (h1 _ _ (by trivial)) ω₀)
    have := pr.holders
    rw [card_univ, Fintype.card_fin]; omega

/-- The positions of the pieces of `λ` and the coins for `U*`. -/
def spot (L : G.Lay) (pid : G.Dg) (p : G.Place) : G.Label × G.Group := (.secret pid p, starGroup L)

theorem spot_inj (pid : G.Dg) : Injective (spot L pid) := fun _ _ e => (Label.secret.inj (Prod.mk.inj e).1).2

theorem extend_other (ok : G.Ok) {pid : G.Dg} (x : G.Place → G.Word × G.F) (ω : Cells G) (ℓ : G.Label) {U : Sets G.T G.f}
    (ne : U ≠ ustar ok L) : extend (spot L pid) x ω (ℓ, group L U) = ω (ℓ, group L U) :=
  extend_apply' _ _ _ fun ⟨_, e⟩ => ne (group_injective L ((Prod.mk.inj e).2.symm.trans (group_ustar ok L).symm))

theorem star_root (ok : G.Ok) (pr : G.Printed) (pid : G.Dg) {D : MvPolynomial G.Place G.F} (h0 : D ≠ 0) (hd : D.totalDegree ≤ 32)
    (f : Cells G → G.Place → Sets G.T G.f → G.F) (h1 : ∀ ω p, f ω p (ustar ok L) = G.red (turn pr (ω (spot L pid p))).1)
    (h2 : ∀ ω x p U, U ≠ ustar ok L → f (extend (spot L pid) x ω) p U = f ω p U) :
    mean (unif (Cells G)) (fun ω => ind (eval (fun p => value (f ω p)) D = 0)) ≤ 32 / 2 ^ 254 := by
  rw [mean_extend (spot_inj (L := L) pid)]
  refine mean_le _ fun ω _ => ?_
  have e : ∀ x p, value (f (extend (spot L pid) x ω) p) = G.red (turn pr (x p)).1 + ∑ U ∈ univ.erase (ustar ok L), f ω p U :=
    fun x p => by
      rw [value, ← add_sum_erase _ _ (mem_univ (ustar ok L)), h1, (spot_inj pid).extend_apply,
        sum_congr rfl fun U hU => h2 ω x p U (ne_of_mem_erase hU)]
  simp only [e]
  refine (zippel (fun p (y : G.Word × G.F) => G.red (turn pr y).1 + ∑ U ∈ univ.erase (ustar ok L), f ω p U)
    (fun _ _ => cell_mass pr _ _) h0).trans ?_
  rw [mul_one_div]
  gcongr
  exact_mod_cast hd

theorem roots : Roots := fun G ok pr L pid t D h0 hd => by
  rw [streams_eq pr, mean_map]
  refine star_root (L := L) ok pr pid h0 hd (fun ω p U => redraw (StarSecret L) t (tableOf pr ω) (.secret pid p) (group L U))
    (fun ω p => ?_) fun ω x p U ne => ?_
  · exact (if_pos ⟨⟨_, _, rfl⟩, rfl⟩).trans (tableOf_eq ..)
  · simp only [redraw, tableOf_eq, extend_other ok _ _ _ ne]

theorem root_le (ok : G.Ok) (pr : G.Printed) {v : G.View} (Q : G.Label × G.Group → Prop) (h : ∀ p A, ¬ Q (.secret v.pid p, A))
    (ω₀ : Cells G) (k : G.Secrets) (l : G.Log) :
    mean (unif (Cells G)) (fun ω => ind (Root (mix (tableOf pr (graft Q ω₀ ω)).secrets k) l L v)) ≤ 32 / 2 ^ 254 := by
  by_cases h0 : check L (drawnErrors l v) (weight v.seen) = 0
  · exact (mean_le _ fun ω _ => (ind_neg fun r => r.1 h0).le).trans zero_le
  refine le_trans (mean_ind_mono _ fun ω _ r => r.2) (star_root (L := L) ok pr v.pid h0 (check_degree ..)
    (fun ω p U => mix (tableOf pr (graft Q ω₀ ω)).secrets k (v.pid, p) (group L U)) (fun ω p => ?_) fun ω x p U ne => ?_)
  · rw [group_ustar, mix_hid _ _ _ (secret_star L), Table.secrets, tableOf_eq, graft, if_neg (h _ _)]; rfl
  · simp only [mix, Table.secrets, tableOf_eq, graft, if_neg (h _ _), extend_other ok _ _ _ ne]

end Pingo.Powers.Proof
