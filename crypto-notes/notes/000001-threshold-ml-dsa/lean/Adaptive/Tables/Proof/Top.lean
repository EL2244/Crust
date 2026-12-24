import Adaptive.Tables.Proof.Real
import Adaptive.Tables.Proof.Tally
import Common.OracleGames.Proof.Chains
/-! # The bounds on finds, and the claims -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (ind pr ind_le avg_le_one pr_nonneg Close)
open scoped ENNReal
variable {K G α : Type} {RG : G → Type} {M : Box K} {E : Env G RG} {A : M.Player RG α} {a : G → Bool} {q d n : ℕ}

theorem leaves_twice {Q β σ : Type} {R : Q → Type} {I : σ → Prop} {p : Prog Q R (β × σ)} (h : Leaves (fun r => I r.2) p) :
    Leaves (fun y : β × σ × σ => y.2.1 = y.2.2 ∧ I y.2.2) ((fun r => (r.1, r.2, r.2)) <$> p) := by
  induction p with
  | ret a => exact ⟨rfl, h⟩
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_mono {Q β : Type} {R : Q → Type} {P P' : β → Prop} {p : Prog Q R β} (h : Leaves P p) (u : ∀ b, P b → P' b) : Leaves P' p := by
  induction p with
  | ret a => exact u a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
/-- The places of a call that hold a string where e may stand. -/
def places (e : M.E) (s : M.State) : M.Call G → ℕ
  | .hash p x => (Finset.univ.filter fun j => (∃ k, p j = .str k) ∧ M.may s.pub x j e).card
  | _ => 0
theorem places_le (e : M.E) (s : M.State) (c : M.Call G) : places e s c ≤ M.ν := by
  cases c with
  | hash p x => exact (Finset.card_filter_le _ _).trans (by simp)
  | _ => exact zero_le
theorem places_zero (e : M.E) (s : M.State) (c : M.Call G) (h : ¬ strings c) : places e s c = 0 := by
  cases c with
  | hash p x => exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ w => h (decide_eq_true ⟨j, w.1⟩))
  | _ => rfl
theorem places_sum {b : ℕ} {s : M.State} (hb : ∀ x j, {e | M.may s.pub x j e}.ncard ≤ b) (c : M.Call G) : ∑ e, places e s c ≤ b * M.ν := by
  cases c with
  | hash p x =>
    simp only [places, Finset.card_filter]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ b fun j _ => le_trans ?_ (hb x j)).trans_eq (by simp [mul_comm])
    rw [← Finset.card_filter, Set.ncard_eq_toFinset_card']
    exact Finset.card_le_card fun e he => by simpa using (Finset.mem_filter.1 he).2.2
  | _ => simp [places]
theorem holds_string {u : K} {e : M.E} {s : M.State} {c : M.Call G} (w : HoldsAs u e s c) : strings c := by
  cases c with
  | hash p x => obtain ⟨_, j, w, _⟩ := w; exact decide_eq_true ⟨j, _, w⟩
  | _ => exact w.elim
theorem serve_calls {Q σ β : Type} {R : Q → Type} {h : (x : Q) → σ → Prog G RG (R x × σ)} (hh : ∀ x s, Law.Calls (fun _ => true) (h x s) 1)
    {p : Prog Q R β} {N} (c : Law.Calls (fun _ => true) p N) (s) : Law.Calls (fun _ => true) (p.serve h s) N := by
  induction p generalizing N s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb) s
  | ask x k ih => exact Law.calls_bind.2 (Law.spends_of_calls (hh x s) c.1 fun r m u => Law.calls_mono (ih r.1 (c.2 _) r.2) u)
abbrev at' (E : Env G RG) (A : M.Player RG α) (z : M.Coins) (m r : M.State → M.Call G → Prop) (φ : Verdict α → ℝ≥0∞)
    (g : (Fin M.ν → M.E ⊕ K) × M.X → M.Y) (e : E.σ) : ℝ≥0∞ := fm (tab E g) (sure E g) (run A z m r) φ A.start e
variable (hA : A.Meets strings (Law.Plain (queried a) · 1) q d n) (hE : Tabled E a)
include hA
/-- The sets may be read with the secrets of the first state. -/
theorem same_keys (z : M.Coins) {m m' r r' : M.State → M.Call G → Prop}
    (h : ∀ s : M.State, s.key = (start z).key ∧ s.pub = (start z).pub → ∀ c, (m' s c ↔ m s c) ∧ (r' s c ↔ r s c)) (φ g e) : at' E A z m' r' φ g e = at' E A z m r φ g e :=
  watch_rel _ _ (fun u s => u = s ∧ s.key = (start z).key ∧ s.pub = (start z).pub) (fun _ s u => u.1 ▸ h s u.2) (fun _ _ _ _ => by rfl)
    (fun u s c w _ => ⟨(fun r => (r.1, r.2, r.2)) <$> table M RG c s,
      leaves_twice (I := fun s : M.State => s.key = (start z).key ∧ s.pub = (start z).pub)
        (leaves_mono (host_keeps _ _ _ c s) fun _ v => ⟨v.2.1.trans w.2.1, v.1.trans w.2.2⟩), by
      rw [w.1, Functor.map_map]; exact (id_map _).symm, by rw [Functor.map_map]; exact (id_map _).symm⟩) (hA.2 _) _ _ _ _ _ ⟨rfl, rfl, rfl⟩
theorem own_key (z : M.Coins) (e : M.E) (φ g x) :
    at' E A z (HoldsAs ((start z).key e) e) (·.Ends e) φ g x = at' E A z (·.Holds e) (·.Ends e) φ g x :=
  same_keys hA z (fun s u c => ⟨by rw [HoldsAs, ← u.1, update_eq_self], .rfl⟩) φ g x
theorem at_run (hE : Still a E.answer) (z : M.Coins) (m r φ g e) : Term.at E ⟨(run A z m r).shadow A.start, φ⟩ g e = at' E A z m r φ g e :=
  at_watch hA hE (table_pointwise a) m r _ _ φ g e
include hE
theorem worth_own (z : M.Coins) (e : M.E) :
    worth E A z (HoldsAs ((start z).key e) e) (·.Ends e) anyFound = worth E A z (·.Holds e) (·.Ends e) anyFound :=
  le_antisymm (val_congr hE _ fun _ hE g x => by rw [at_run hA hE, at_run hA hE, own_key hA])
    (val_congr hE _ fun _ hE g x => by rw [at_run hA hE, at_run hA hE, own_key hA])
theorem hit_le (z : M.Coins) : worth E A z Hit none' anyFound + ind (fun z => Clash (start z)) z ≤
    ∑ e, if ∃ e' ≠ e, (start z).key e' = (start z).key e then 1 else found E A z (·.Holds e) (·.Ends e) := by
  have z₀ : anyFound (Verdict.stopped (β := α)) = 0 := by simp [anyFound, ind]
  have z₁ (b : α) : anyFound (Verdict.done b) = 0 := by simp [anyFound, ind]
  have zero (c : ¬ (¬ Clash (start z) ∧ Distinct (start z).pub)) : worth E A z Hit none' anyFound ≤ 0 := by
      simpa [worth] using mix₂ (fun _ => unif M.Y) hE (fun _ : Unit => ⟨(run A z Hit none').shadow A.start, anyFound⟩)
        (fun _ => ⟨(run A z Hit none').shadow A.start, anyFound⟩) 0 0 fun E hE g x => by
          simp only [Finset.univ_unique, Finset.sum_singleton, zero_mul, add_zero, at_run hA hE]
          exact (dead _ _ z₀ z₁ (Dead := fun s => ¬ (¬ Clash s ∧ Distinct s.pub)) (fun s _ u w => u w.1)
            (fun s y u => leaves_mono (host_keeps _ _ _ y s) fun r v => by rwa [Clash, v.2.1, v.1]) _ _ _ _ c).le
  by_cases c : Clash (start z)
  · rw [le_antisymm (zero fun u => u.1 c) zero_le, zero_add]
    obtain ⟨e, c⟩ := c
    exact (ind_le _ _).trans ((if_pos c).ge.trans (Finset.single_le_sum (f := fun e => if ∃ e' ≠ e, (start z).key e' = (start z).key e
      then 1 else found E A z (·.Holds e) (·.Ends e)) (fun _ _ => zero_le) (Finset.mem_univ e)))
  rw [show ind (fun z => Clash (start z)) z = 0 from if_neg c, Finset.sum_congr rfl fun e _ => if_neg fun u => c ⟨e, u⟩]
  by_cases ds : Distinct (start z).pub
  swap; · exact (add_zero _).trans_le ((zero fun u => ds u.2).trans zero_le)
  simp only [found, if_pos ds]
  have := liftMix hE (fun _ => unif M.Y) Finset.univ ⟨(run A z Hit none').shadow A.start, anyFound⟩
    (fun e => ⟨(run A z (·.Holds e) (·.Ends e)).shadow A.start, anyFound⟩) 1 0 0 fun E hE g x => by
      simp only [at_run hA hE, add_zero, Pi.one_apply, one_mul]
      rw [same_keys hA z (m' := Hit) (m := fun s c => ∃ e, s.Holds e c) (r := none') fun s u y => ⟨and_iff_right ⟨by rwa [Clash, u.1], by rwa [u.2]⟩, .rfl⟩]
      refine le_trans ?_ (Finset.sum_le_sum fun e _ => early _ _ z₀ z₁ (r := fun s c => ∃ e' ≠ e, s.Holds e' c) (Dead := (e ∈ ·.seen))
        (fun s y u w => by cases y <;> first | exact w.1 u | exact w) (fun s y u => leaves_mono (host_keeps _ _ _ y s) fun r v => v.2.2.2 u)
        (fun _ _ => .inl) (fun s y u => u.imp_right ?_) (hA.2 _) _ _ _)
      · simp only [at', run, anyFound_eq, fm_add, Finset.sum_add_distrib]
        have o (e : M.E) (s : M.State) (y : M.Call G) : (s.Holds e y ∨ ∃ e' ≠ e, s.Holds e' y) ↔ (∃ e, s.Holds e y) ∨ none' s y :=
          ⟨fun u => .inl (u.elim (⟨e, ·⟩) fun ⟨e', _, u⟩ => ⟨e', u⟩), fun u => (u.resolve_right id).elim fun e' u =>
            (Classical.em (e' = e)).imp (fun w : e' = e => w ▸ u) (⟨e', ·, u⟩)⟩
        exact add_le_add (split _ _ _ _ (fun _ _ => .rfl) o _ _ _ _ _) (split _ _ _ _ (fun _ _ => .rfl) o _ _ _ _ _)
      · rintro (rfl | rfl)
        exacts [⟨by simp [queried], Set.mem_insert _ _⟩, ⟨by simp [queried], .inr rfl⟩]
  simpa only [add_zero, Pi.one_apply, one_mul, worth] using this
theorem fits : Fits (Box.game State.entry α) E A (queried a) strings a 1 q d n := ⟨hA, table_pointwise a, hE⟩

variable [Fintype K] [Nonempty K]
theorem accepts_true (e : M.E) : ENNReal.ofReal (accepts E A e true) = ∑' z, unif M.Coins z *
    if ∃ e' ≠ e, (start z).key e' = (start z).key e then 1 else found E A z (·.Holds e) (·.Ends e) := by
  simp only [accepts_eq hA hE, if_true, psum_const, found, worth_own hA hE]
omit hA hE in
theorem accepts_nonneg (e : M.E) (b) : 0 ≤ accepts E A e b := ENNReal.toReal_nonneg
theorem core {T : ℝ} (hT : ∑ e, accepts E A e true ≤ T) : Gap E A d T := fun P => by
  have cl := (semiClassical _ _ _ _ _ _ _ _ _ E () A _ _ _ _ _ _ _ (fits hA hE) (plain mixed RG) Hit P
    (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) mixed_agrees).2.1
  change Close (Box.chance State.entry E A P) (Box.chance mixed E A P) _ _ at cl
  set F := finds (Box.game State.entry α) E () A Hit none'
  have f (b) : 0 ≤ F b := pr_nonneg _ _
  have pc := pr_nonneg (unif M.Coins) fun z => Clash (start z)
  have key : F true + F false + pr (unif M.Coins) (fun z => Clash (start z)) ≤ T := by
    refine le_trans ?_ hT
    rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun e _ => accepts_nonneg e _), ENNReal.ofReal_add (add_nonneg (f _) (f _)) pc,
      ← val_any (L := Box.game State.entry α) (E := E) (i := ()) (A := A) Hit none', ENNReal.ofReal_sum_of_nonneg fun e _ => accepts_nonneg e _, ofReal_pr]
    simp only [accepts_true hA hE, ← wsum_fin]
    exact ((congrArg (· + _) (val_draw E _ _ _ _)).trans (wsum_add _ _ _).symm).trans_le (wsum_le fun z _ => hit_le hA hE z)
  have near := abs_sub_le_iff.1 (real_near E A P)
  have bad := badness_le (M := M)
  have b0 : 0 ≤ badness M := pr_nonneg _ _
  have x : 2 * √(d * F true) ≤ 2 * √(d * T) := by
    have := f false; gcongr; linarith
  have p (pt : _ → _ → _ → (Fin M.ν → M.E ⊕ K) × M.X) : 0 ≤ Box.chance pt E A P := pr_nonneg _ _
  have c1 := abs_sub_le_iff.1 cl.1
  refine ⟨abs_sub_le_iff.2 ⟨by linarith [f true], by linarith [f true]⟩, ?_, ?_⟩
  · exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith [f true]) (by simpa using x) (chains.2.1 _ _ _ _ _ _ _ (p _) (add_nonneg (p _) (f _)) b0
      (by positivity) (chains.1 _ (Box.chance mixed E A P) (badness M) (by linarith)) cl.2.2)
  · exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith [f true]) x cl.2.1

omit hA hE in
theorem share_le {ι : Type} (s : Finset ι) (r : ι → K → Prop) (one : ∀ i u u', r i u → r i u' → u = u') (P : K → Prop)
    (h : ∀ u, P u → ∃ i ∈ s, r i u) : ∑' u, unif K u * ind P u ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * s.card := by
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  calc _ ≤ ∑ u, ∑ i ∈ s, ind (r i) u := Finset.sum_le_sum fun u _ => by
        by_cases w : P u
        · obtain ⟨i, hi, w⟩ := h u w
          exact (ind_le _ _).trans ((if_pos w).ge.trans (Finset.single_le_sum (f := fun i => ind (r i) u) (fun _ _ => zero_le) hi))
        · simp [ind, w]
    _ ≤ _ := by
        rw [Finset.sum_comm]
        refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
        simp only [ind, Finset.sum_boole]
        exact_mod_cast Finset.card_le_one.2 fun u hu u' hu' => one i u u' (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hu').2
omit hA hE
theorem holds_share (e : M.E) (s : M.State) (c : M.Call G) :
    ∑' u, unif K u * ind (HoldsAs · e s c) u ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * places e s c := by
  cases c with
  | hash p x =>
    refine share_le _ (fun j u => p j = .str u) (fun j u u' w w' => by rw [w] at w'; cases w'; rfl) _ fun u ⟨_, j, w, m⟩ => ?_
    simp only [update_self] at w
    exact ⟨j, by simpa using ⟨⟨u, w⟩, m⟩, w⟩
  | _ => simp [ind, HoldsAs, State.Holds]
/-- Finds on a uniform key. -/
def blindly (E : Env G RG) (A : M.Player RG α) (e : M.E) : ℝ≥0∞ :=
  ∑' z, unif M.Coins z * ∑' u, unif K u * found E A z (HoldsAs u e) (·.Ends e)
include hA hE
theorem accepts_false (e : M.E) : ENNReal.ofReal (accepts E A e false) ≤
    .ofReal ((Fintype.card M.E - 1) / Fintype.card K) + blindly E A e := by
  rw [accepts_eq hA hE, blindly, ← psum_const (unif M.Coins) (.ofReal _), ← wsum_add]
  refine wsum_le fun z _ => le_trans (wsum_le (B := fun u => ind (fun u => ∃ e' ≠ e, (start z).key e' = u) u +
    found E A z (HoldsAs u e) (·.Ends e)) fun u _ => ?_) ?_
  · simp only [Bool.false_eq_true, if_false, ind]; split_ifs <;> simp
  rw [wsum_add]
  refine add_le_add ((share_le (Finset.univ.erase e) (fun e' u => (start z).key e' = u) (fun _ _ _ w w' => w.symm.trans w') _
    fun u ⟨e', ne, w⟩ => ⟨e', by simp [ne], w⟩).trans (le_of_eq ?_)) le_rfl
  have : 1 ≤ Fintype.card M.E := Fintype.card_pos_iff.2 ⟨e⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub this,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_comm, div_eq_mul_inv]
omit hA hE in
theorem inv_card : (Fintype.card K : ℝ≥0∞)⁻¹ = .ofReal (1 / Fintype.card K) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
theorem blindly_le (e : M.E) : let μ : ℝ := M.ν / Fintype.card K; blindly E A e ≤ .ofReal ((√((q + n) * μ) + √(q * μ)) ^ 2) := by
  intro μ
  have := unrelated _ _ _ _ _ _ _ _ _ E () A _ _ _ _ _ _ _ (fits hA hE) K (unif K) (fun _ => table M RG) (HoldsAs · e) (·.Ends e) μ
    (by positivity) (fun _ => table_pointwise a) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ => holds_string) fun s c => by
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_pr]
      refine (holds_share e s c).trans ?_
      rw [inv_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_right (Nat.cast_le.2 (places_le e s c)) (Nat.cast_nonneg _))
  refine le_trans (wsum_le fun z _ => wsum_le (B := fun u => worth E A z (HoldsAs u e) (·.Ends e) anyFound) fun u _ => by
    unfold found; split_ifs; exacts [le_rfl, zero_le]) (le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal this))
  rw [wswap]
  exact ((val_pr E _ _ _).symm.trans ((val_draw E _ _ _ _).trans (tsum_congr fun u => congrArg _ (val_draw E _ _ _ _)))).symm
omit hE in
theorem at_blind {b : ℕ} (z : M.Coins) (hb : ∀ x j, {e | M.may (start z).pub x j e}.ncard ≤ b) (g x) :
    ∑ e, ∑' u, unif K u * at' E A z (HoldsAs u e) (·.Ends e) anyFound g x ≤
      8 * (q + n) * M.ν * (Fintype.card K : ℝ≥0∞)⁻¹ * (d + 1) * ∑ e, at' E A z (·.Holds e) (·.Ends e) anyFound g x +
      b * (8 * (q + n) * M.ν * (Fintype.card K : ℝ≥0∞)⁻¹) := by
  let cnt (e : M.E) (s : M.State) (c : M.Call G) : ℕ := if s.pub = (start z).pub then places e s c else 0
  have c0 (e s c) (h : ¬ strings c) : cnt e s c = 0 := by simp [cnt, places_zero e s c h]
  have sh (e s c) : ∑' u, unif K u * ind (fun u => s.pub = (start z).pub ∧ HoldsAs u e s c) u ≤ (Fintype.card K : ℝ≥0∞)⁻¹ * cnt e s c := by
    by_cases w : s.pub = (start z).pub
    · simpa only [cnt, w, true_and, if_true] using holds_share e s c
    · simp [ind, w]
  have one (e : M.E) := (found_apart (tab E g) (sure E g) (table M RG) (fun (a : α) _ => .ret a) (rest := (·.Ends e))
    (mine := fun u s c => s.pub = (start z).pub ∧ HoldsAs u e s c) (sh e)
    (hA.2 (start z).pub) A.start (start z) x).trans (mul_le_mul_right (tally_near _ _ _ (fun (a : α) _ => .ret a) (mine := (·.Holds e))
      (v := M.ν) (fun s c => by simp only [cnt]; split_ifs; exacts [places_le e s c, zero_le]) (c0 e) (hA.2 _) _ _ _) _)
  have sum := tally_sum (tab E g) (sure E g) (table M RG) (rest := fun e s c => s.Holds e c ∨ s.Ends e c) (hit := fun s c => ∃ e, s.Holds e c)
    (b := b * M.ν) (fun s c => by
      by_cases w : s.pub = (start z).pub
      · simpa only [cnt, if_pos w] using places_sum (w ▸ hb) c
      · simp [cnt, w]) c0 (fun e s c o => ⟨fun u => u.elim (⟨e, ·⟩) fun u => u.elim (fun ⟨e', _, u⟩ => ⟨e', u⟩)
      (by rintro (rfl | rfl) <;> cases o), fun ⟨e', u⟩ => (Classical.em (e' = e)).imp (fun w : e' = e => w ▸ u) fun ne => .inl ⟨e', ne, u⟩⟩) (hA.2 (start z).pub) A.start (start z) x
  rw [show Textbook.M A.start = 1 by rw [Textbook.M, hA.1, ENNReal.ofReal_one], mul_one] at sum
  refine (Finset.sum_le_sum fun e _ => (le_of_eq (tsum_congr fun u => congrArg _ (same_keys hA z
    (fun s w c => ⟨(and_iff_right w.2).symm, .rfl⟩) _ g x))).trans (one e)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right sum _) le_rfl) _).trans (le_of_eq ?_)
  simp only [at', run]
  push_cast; ring
theorem blindly_sum {b : ℕ} (hb : ∀ pub, Distinct pub → ∀ x j, {e | M.may pub x j e}.ncard ≤ b) : let η : ℝ := 8 * (q + n) * M.ν / Fintype.card K
    ∑ e, blindly E A e ≤ .ofReal (η * (d + 1)) * ∑ e, .ofReal (accepts E A e true) + .ofReal (b * η) := by
  intro η
  have eη : ENNReal.ofReal η = 8 * (q + n) * M.ν * (Fintype.card K : ℝ≥0∞)⁻¹ := by
    have : η = ((8 * (q + n) * M.ν : ℕ) : ℝ) / Fintype.card K := by simp [η]
    rw [this, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
    push_cast; rfl
  have h0 : 0 ≤ η := by positivity
  rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_mul (Nat.cast_nonneg b), eη, ENNReal.ofReal_natCast,
    ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_natCast,
    Finset.sum_congr rfl fun e _ => accepts_true hA hE e, ← wsum_fin, ← wsum_mul, ← psum_const (unif M.Coins) (b * _), ← wsum_add]
  refine (wsum_fin _ _).ge.trans (wsum_le fun z _ => le_trans ?_ (add_le_add (mul_le_mul_right (Finset.sum_le_sum
    (f := fun e => found E A z (·.Holds e) (·.Ends e)) fun e _ => ?_) _) le_rfl))
  swap
  · split_ifs; swap; · exact le_rfl
    unfold found; split_ifs; exacts [avg_le_one _ (ind_le _), zero_le]
  by_cases ds : Distinct (start z).pub
  swap; · simp [found, ds]
  simp only [found, if_pos ds]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ =>
    (val_draw E _ (unif K) (fun u => (run A z (HoldsAs u e) (·.Ends e)).shadow A.start) anyFound).symm)) (mix₂ (fun _ => unif M.Y) hE _
    (fun e => ⟨(run A z (·.Holds e) (·.Ends e)).shadow A.start, anyFound⟩) _ _ fun E hE g x => ?_)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) ((at_blind hA z (hb _ ds) g x).trans_eq ?_)
  · exact (Quantum.mean_draw _ _ _ _ _).trans (tsum_congr fun u => congrArg _ (at_run hA hE z _ _ _ g x))
  · rw [Finset.sum_congr rfl fun e _ => at_run hA hE z (·.Holds e) (·.Ends e) anyFound g x]
omit hA hE

theorem tables : Tables := fun K _ _ _ _ _ M E A _ q d h hA hE => core hA hE (by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have one : (1 : ℝ) ≤ Fintype.card M.E := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨e⟩)
  have := (accepts_false hA hE e).trans (add_le_add le_rfl (blindly_le hA hE e))
  rw [← ENNReal.ofReal_add (div_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity))] at this
  rw [advantage_eq, Finset.card_univ]; linarith)
theorem named : Named := by
  intro K _ _ _ _ _ M E A _ q d h hA hE b hb n η hη
  refine core hA hE ?_
  have h0 : 0 ≤ η := by positivity
  have s (c) : 0 ≤ ∑ e, accepts E A e c := Finset.sum_nonneg fun e _ => accepts_nonneg e c
  have nn : 0 ≤ n * (n - 1) / Fintype.card K := div_nonneg (by
    rcases Nat.eq_zero_or_pos (Fintype.card M.E) with u | u
    · simp [n, u]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (Nat.one_le_cast.2 u))) (Nat.cast_nonneg _)
  have := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => accepts_false hA hE e).trans
    ((Finset.sum_add_distrib.trans_le (add_le_add le_rfl (blindly_sum hA hE hb))))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_div_assoc,
    ← ENNReal.ofReal_sum_of_nonneg fun e _ => accepts_nonneg e _, ← ENNReal.ofReal_sum_of_nonneg fun e _ => accepts_nonneg e _,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (s _)) (by positivity),
    ← ENNReal.ofReal_add nn (add_nonneg (mul_nonneg (by positivity) (s _)) (by positivity)),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg nn (add_nonneg (mul_nonneg (by positivity) (s _)) (by positivity)))] at this
  rw [le_div_iff₀ (sub_pos.2 hη)]
  simp only [advantage_eq, Finset.sum_sub_distrib]
  linarith
theorem counts : Counts := by
  intro K G α RG _ _ M E A a q d h hA _ e
  refine ⟨⟨hA.1, fun i z _ => ?_⟩, fun N hN i z _ => ?_⟩
  · dsimp only; split_ifs
    · trivial
    swap; · trivial
    · exact caps_watch _ _ _ _ (hA.2 _) (fun f s u =>
        plain_served (host_pointwise _ _ _ fun y hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) u s) _
  · dsimp only; split_ifs
    · trivial
    swap; · trivial
    · refine calls_watch _ _ _ _ _ _ (Law.calls_map.2 (serve_calls (fun c s => ?_) (hN _) _))
      cases c with
      | hash p x => simp only [host]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
      | «open» b c =>
        simp only [host]
        cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c with
        | none => refine Law.calls_map.2 ?_; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
        | some e => trivial
      | other y => exact ⟨le_rfl, fun _ => trivial⟩
      | _ => trivial
/-- A string never reaches an entry under a hidden symbol. -/
theorem untouched {K : Type} {M : Box K} {s : M.State} {x j k e} (h : s.symbol x j (.str k) = .inl e) : e ∈ s.seen := by
  simp only [State.symbol] at h
  cases hp : pickOne fun e => e ∈ s.seen ∧ M.may s.pub x j e ∧ s.key e = k with
  | none => rw [hp] at h; cases h
  | some e' => rw [hp] at h; cases h; exact (pick_some hp).1
end Adaptive.Tables
