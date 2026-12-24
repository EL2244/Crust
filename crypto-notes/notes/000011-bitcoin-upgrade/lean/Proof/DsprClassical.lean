import Spec.Dspr
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
/-! The classical bound of Appendix H. -/
set_option linter.unusedSectionVars false
open Sylvanite Sylvanite.Privacy Sylvanite.Hidden ENNReal Classical Finset
namespace Upgrade.Dspr

section table
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

/-- The entries of `L`, and `H` elsewhere. -/
def lay (L : X → Option Y) (H : X → Y) (x : X) : Y := (L x).getD (H x)

/-- `L` with an entry at `x`, which is `v` if there was none. -/
noncomputable def fix (L : X → Option Y) (x : X) (v : Y) : X → Option Y := Function.update L x (some ((L x).getD v))

/-- Looking at one entry of the table. -/
theorem ex_look (L : X → Option Y) (x : X) (φ : Y → (X → Y) → ℝ≥0∞) :
    Ex (PMF.uniformOfFintype (X → Y)) (fun H => φ (lay L H x) (lay L H)) =
    Ex (PMF.uniformOfFintype Y) fun v => Ex (PMF.uniformOfFintype (X → Y)) fun H =>
      φ ((L x).getD v) (lay (fix L x v) H) := by
  rw [ex_update (M := fun _ => Y) x, ex_comm]
  congr 1; funext v; congr 1; funext H
  congr 1
  · simp [lay]
  · funext z
    by_cases e : z = x
    · subst e; simp [lay, fix]
    · simp [lay, fix, e]

/-- The chance that one uniform hash misses a given value. -/
noncomputable abbrev miss (Y : Type) [Fintype Y] : ℝ≥0∞ := 1 - (Fintype.card Y : ℝ≥0∞)⁻¹

theorem ex_ne (y : Y) : Ex (PMF.uniformOfFintype Y) (fun v => if v ≠ y then 1 else 0) = miss Y := by
  have a := Pr_add_not (PMF.uniformOfFintype Y) (· = y)
  have b : Pr (PMF.uniformOfFintype Y) (· = y) = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    simp
  rw [b, pr_eq_ex] at a
  exact ENNReal.eq_sub_of_add_eq' one_ne_top (by rw [add_comm]; convert a)

theorem ex_miss (Z : Finset X) (y : Y) :
    Ex (PMF.uniformOfFintype (X → Y)) (fun H => if ∀ z ∈ Z, H z ≠ y then 1 else 0) = miss Y ^ Z.card := by
  induction Z using Finset.induction_on with
  | empty => simp [ex_const]
  | insert x Z hx ih =>
    rw [ex_update (M := fun _ => Y) x, card_insert_of_notMem hx, pow_succ, ← ih, ← ex_mul_const]
    congr 1; funext H
    rw [← ex_ne y, mul_comm, ← ex_mul_const]
    congr 1; funext v
    have : (∀ z ∈ insert x Z, Function.update H x v z ≠ y) ↔ v ≠ y ∧ ∀ z ∈ Z, H z ≠ y := by
      rw [forall_mem_insert, Function.update_self]
      exact and_congr_right fun _ => forall₂_congr fun z hz => by
        rw [Function.update_of_ne (by rintro rfl; exact hx hz)]
    simp only [this]
    by_cases a : v = y <;> by_cases b : ∀ z ∈ Z, H z ≠ y <;> simp [a, b]
end table

variable {S T M Y : Type} [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y] (D : Finset M)

/-- The result of a run. -/
noncomputable def verdict (H : S × T × M → Y) (P : S) (o : Option (T × M) × State T M) : Option Bool :=
  o.1.bind fun x => if x ∈ o.2.targets then some (decide (Lone D H P x.1 x.2)) else none

/-- The chance of `E` from the state `s`. -/
noncomputable def chance {α : Type} (H : S × T × M → Y) (P : S) (A : Comp (Call S T M) (Answer S Y) α) (s : State T M)
    (E : α × State T M → Prop) : ℝ≥0∞ := Pr (A.run (fun c s => pure (answer D H P c s)) s) E

theorem pr_game (A : Attacker S T M Y) (E : Option Bool → Prop) :
    Pr (game D A) E = Ex (PMF.uniformOfFintype S) fun P => Ex (PMF.uniformOfFintype (S × T × M → Y)) fun H =>
      chance D H P A {} fun o => E (verdict D H P o) := by
  rw [ex_comm]
  simp only [game, bind, pr_bind_ex, chance]
  congr! 4 with H P
  rw [pr_eq_ex]
  congr! 2 with o
  rw [pr_eq_ex]; exact ex_pure _ _

theorem chance_query {α : Type} (H : S × T × M → Y) (P : S) (c : Call S T M)
    (k : Answer S Y c → Comp (Call S T M) (Answer S Y) α) (s : State T M) (E) :
    chance D H P (.query c k) s E = chance D H P (k (answer D H P c s).1) (answer D H P c s).2 E := by
  simp only [chance, Comp.run_query]; rw [show ∀ x, (pure x : PMF _) = PMF.pure x from fun _ => rfl, PMF.pure_bind]

/-- The messages other than `m` whose hashes under `P` and `t` are in `L`. -/
noncomputable def seen (L : S × T × M → Option Y) (P : S) (t : T) (m : M) : Finset M :=
  {m' ∈ D.erase m | L (P, t, m') ≠ none}

theorem seen_fix (L : S × T × M → Option Y) (P : S) (t : T) (m : M) (x v) :
    seen D (fix L x v) P t m ⊆ insert x.2.2 (seen D L P t m) := by
  intro m' h
  by_cases e : (P, t, m') = x
  · subst e; simp
  · rw [seen, mem_filter, fix, Function.update_of_ne e] at h
    exact mem_insert_of_mem (mem_filter.2 h)

theorem seen_fix_of (L : S × T × M → Option Y) (P : S) {t t' : T} {m m' : M} (v) (h : t = t' → m = m') :
    seen D (fix L (P, t', m') v) P t m = seen D L P t m := by
  refine filter_congr fun z hz => ?_
  rw [fix, Function.update_of_ne]
  rintro ⟨⟩
  exact (mem_erase.1 hz).1 (h rfl).symm

/-- A target is lone only if all unseen hashes miss. -/
theorem ex_lone (L : S × T × M → Option Y) (P : S) (t : T) (m : M) :
    Ex (PMF.uniformOfFintype (S × T × M → Y)) (fun H => if Lone D (lay L H) P t m then 1 else 0)
      ≤ miss Y ^ (D.card - 1 - (seen D L P t m).card) := by
  have := ex_look L (P, t, m) fun y H => if ∀ m' ∈ D, H (P, t, m') = y → m' = m then 1 else 0
  refine ((le_of_eq (by congr!)).trans this.le).trans (ex_le_of_le _ fun v _ => ?_)
  let Z := (D.erase m \ seen D L P t m).image fun m' => (P, t, m')
  have c : D.card - 1 - (seen D L P t m).card ≤ Z.card := by
    rw [card_image_of_injective _ fun a b e => by simpa using e]
    exact le_trans (Nat.sub_le_sub_right pred_card_le_card_erase _) (le_card_sdiff _ _)
  refine le_trans ?_ (pow_le_pow_right_of_le_one' tsub_le_self c)
  rw [← ex_miss Z ((L (P, t, m)).getD v)]
  refine ex_mono _ fun H _ => ?_
  split_ifs with a b
  · rfl
  · refine absurd (fun z hz e => ?_) b
    obtain ⟨m', h', rfl⟩ := mem_image.1 hz
    simp only [seen, mem_sdiff, mem_filter, mem_erase, not_and, not_not] at h'
    refine h'.1.1 (a m' h'.1.2 ?_)
    rw [lay, fix, Function.update_of_ne (by simp [h'.1.1]), h'.2 h'.1]; exact e
  all_goals simp

/-- Under a target's tweak, or an unused one, at most `u` other hashes have been seen. -/
def Inv (L : S × T × M → Option Y) (P : S) (s : State T M) (u : ℕ) : Prop :=
  (∀ x ∈ s.targets, x.1 ∈ s.tweaks) ∧ ∀ t m, (t, m) ∈ s.targets ∨ t ∉ s.tweaks → (seen D L P t m).card ≤ u

theorem right_le_run (P : S) (q : ℕ) (A : Attacker S T M Y) : ∀ n u L s, A.Cost cost n → n + u ≤ q → Inv D L P s u →
    Ex (PMF.uniformOfFintype (S × T × M → Y)) (fun H => chance D (lay L H) P A s fun o => verdict D (lay L H) P o = some true)
      ≤ Ex (PMF.uniformOfFintype (S × T × M → Y)) (fun H => chance D (lay L H) P A s fun o => verdict D (lay L H) P o ≠ none)
        * miss Y ^ (D.card - 1 - q) := by
  induction A with
  | pure a =>
    intro n u L s _ hq inv
    simp only [chance, Comp.run_pure, pr_eq_ex, ex_pure, verdict]
    rcases a with _ | ⟨t, m⟩
    · simp [ex_const]
    by_cases h : (t, m) ∈ s.targets
    · simp only [Option.bind_some, h, ite_true, Option.some.injEq, decide_eq_true_eq, ne_eq, reduceCtorEq,
        not_false_eq_true, ex_const, one_mul]
      refine le_trans (le_of_eq (by congr!)) ((ex_lone D L P t m).trans (pow_le_pow_right_of_le_one' tsub_le_self ?_))
      have := inv.2 t m (.inl h); omega
    · simp [h, ex_const]
  | sample p k ih =>
    intro n u L s c hq inv
    simp only [chance, Comp.run_sample, pr_bind_ex]
    rw [ex_comm, ex_comm _ p, ← ex_mul_const]
    exact ex_mono _ fun b _ => ih b n u L s (c.of_sample b) hq inv
  | query c k ih =>
    intro n u L s hc hq inv
    obtain ⟨h1, h2⟩ := hc.of_query
    simp only [chance_query]
    have look : ∀ x (κ : Y → Attacker S T M Y) s', (∀ y v, Ex (PMF.uniformOfFintype (S × T × M → Y)) (fun H => chance D (lay (fix L x v) H) P (κ y) s' fun o => verdict D (lay (fix L x v) H) P o = some true)
      ≤ Ex (PMF.uniformOfFintype (S × T × M → Y)) (fun H => chance D (lay (fix L x v) H) P (κ y) s' fun o => verdict D (lay (fix L x v) H) P o ≠ none)
        * miss Y ^ (D.card - 1 - q)) → Ex (PMF.uniformOfFintype (S × T × M → Y)) (fun H => chance D (lay L H) P (κ (lay L H x)) s' fun o => verdict D (lay L H) P o = some true)
      ≤ Ex (PMF.uniformOfFintype (S × T × M → Y)) (fun H => chance D (lay L H) P (κ (lay L H x)) s' fun o => verdict D (lay L H) P o ≠ none)
        * miss Y ^ (D.card - 1 - q) := fun x κ s' h => by
      rw [ex_look L x fun y H => chance D H P (κ y) s' fun o => verdict D H P o = some true,
        ex_look L x fun y H => chance D H P (κ y) s' fun o => verdict D H P o ≠ none, ← ex_mul_const]
      exact ex_mono _ fun v _ => h _ v
    cases c with
    | query x =>
      refine look x k s fun y v => ih y _ (u + 1) _ s (h2 y) (by simp only [cost] at h1 ⊢; omega) ⟨inv.1, fun t m h => ?_⟩
      exact (card_le_card (seen_fix D L P t m x v)).trans ((card_insert_le _ _).trans (by have := inv.2 t m h; omega))
    | reveal => exact ih P _ u L _ (h2 P) (by omega) inv
    | request t m =>
      by_cases r : s.revealed ∨ ∃ m', (t, m') ∈ s.targets
      · simp only [answer, ite_eq_left r]; exact ih none _ u L s (h2 _) (by omega) inv
      simp only [answer, ite_eq_right r]
      refine look (P, t, m) (fun y => k (some y)) _ fun y v => ih _ _ u _ _ (h2 _) (by omega)
        ⟨fun x h => List.mem_cons_of_mem _ (inv.1 x h), fun t' m' h => ?_⟩
      rw [seen_fix_of]
      · exact inv.2 _ _ (h.imp_right fun a b => a (List.mem_cons_of_mem _ b))
      · rintro rfl
        exact h.elim (fun a => (r (.inr ⟨_, a⟩)).elim) fun a => (a List.mem_cons_self).elim
    | target t m =>
      by_cases r : s.revealed ∨ t ∈ s.tweaks ∨ m ∉ D
      · simp only [answer, ite_eq_left r]; exact ih none _ u L s (h2 _) (by omega) inv
      simp only [answer, ite_eq_right r]
      have f : t ∉ s.tweaks := fun a => r (.inr (.inl a))
      refine look (P, t, m) (fun y => k (some y)) _ fun y v => ih _ _ u _ _ (h2 _) (by omega)
        ⟨fun x h => ?_, fun t' m' h => ?_⟩
      · rcases List.mem_cons.1 h with rfl | h
        exacts [List.mem_cons_self, List.mem_cons_of_mem _ (inv.1 x h)]
      rcases h with h | h
      · rcases List.mem_cons.1 h with g | g
        · cases g; rw [seen_fix_of _ _ _ _ fun _ => rfl]; exact inv.2 _ _ (.inr f)
        · rw [seen_fix_of]
          · exact inv.2 _ _ (.inl g)
          · rintro rfl; exact (f (inv.1 _ g)).elim
      · rw [seen_fix_of]
        · exact inv.2 _ _ (.inr fun b => h (List.mem_cons_of_mem _ b))
        · rintro rfl; exact (h List.mem_cons_self).elim

theorem pr_point {α : Type} (p : PMF α) (a : α) : Pr p (· = a) = p a := by
  rw [Pr_eq_tsum]; simp

theorem pr_claim (p : PMF (Option Bool)) : Pr p (· ≠ none) = p (some true) + p (some false) := by
  rw [Pr_eq_tsum]; simp [Fintype.sum_option]

theorem claim_le_one (p : PMF (Option Bool)) : (p (some true)).toReal + (p (some false)).toReal ≤ 1 := by
  rw [← toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ← pr_claim]
  exact toReal_le_of_le_ofReal zero_le_one (by rw [ofReal_one]; exact Pr_le_one _ _)

theorem right_add_wrong (A : Attacker S T M Y) : right D A + wrong D A ≤ 1 := claim_le_one _

theorem miss_toReal : (miss Y).toReal = 1 - 1 / Fintype.card Y := by
  rw [miss, toReal_sub_of_le (by simp [Nat.one_le_iff_ne_zero]) one_ne_top]; simp

theorem two_exp_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 2 * Real.exp (x - 1) - 1 ≤ x := by
  have c := convexOn_exp.2 (Set.mem_univ (-1)) (Set.mem_univ 0) (sub_nonneg.2 h1) h0 (by ring)
  have e : Real.exp (-1) ≤ 1 / 2 := by have := Real.exp_neg_one_lt_d9; linarith
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, mul_neg, neg_sub] at c
  nlinarith

theorem two_exp_neg {x : ℝ} (h : x ≤ 0.3) : 2 * Real.exp (x - 1) ≤ 1 := by
  have a : Real.exp (x - 1) ≤ Real.exp (-Real.log 2) := by
    have := Real.log_two_lt_d9; exact Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log two_pos] at a; linarith

/-- What a claim gains, if it is right with probability at most `(1 - 1/N) ^ (d - 1 - q)`. -/
theorem gain_le (p : PMF (Option Bool)) {d q : ℕ} (hd : Fintype.card Y ≤ d)
    (h : Pr p (· = some true) ≤ Pr p (· ≠ none) * miss Y ^ (d - 1 - q)) :
    (p (some true)).toReal - (p (some false)).toReal ≤ (q + 1) / Fintype.card Y ∧
      ((q + 1 : ℝ) ≤ 0.3 * Fintype.card Y → (p (some true)).toReal ≤ (p (some false)).toReal) := by
  rw [pr_point, pr_claim] at h
  have h := toReal_mono (mul_ne_top (by simp [PMF.apply_ne_top]) (pow_ne_top (by simp))) h
  rw [toReal_mul, toReal_pow, miss_toReal, toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at h
  have s := claim_le_one p
  have r0 : 0 ≤ (p (some true)).toReal := toReal_nonneg
  have w0 : 0 ≤ (p (some false)).toReal := toReal_nonneg
  generalize (p (some true)).toReal = R at *
  generalize (p (some false)).toReal = W at *
  have hN : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have x0 : (0 : ℝ) ≤ (q + 1) / Fintype.card Y := by positivity
  have key : (q + 1 : ℝ) / Fintype.card Y ≤ 1 → R ≤ (R + W) * Real.exp ((q + 1) / Fintype.card Y - 1) := fun h1 => by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have n1 : (1 : ℝ) / Fintype.card Y ≤ 1 := by
      rw [div_le_one hN]; exact_mod_cast Fintype.card_pos
    have le : q + 1 ≤ Fintype.card Y := by rw [div_le_one hN] at h1; exact_mod_cast h1
    refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.sub_sub, Nat.cast_sub (by omega)]
    have : (Fintype.card Y : ℝ) ≤ d := by exact_mod_cast hd
    push_cast; field_simp; linarith
  constructor
  · rcases le_total ((q + 1 : ℝ) / Fintype.card Y) 1 with h1 | h1
    · have := two_exp_le x0 h1; have := key h1; nlinarith
    · linarith
  · intro h3
    have h3 : (q + 1 : ℝ) / Fintype.card Y ≤ 0.3 := by rwa [div_le_iff₀ hN]
    have := two_exp_neg h3; have := key (by linarith); nlinarith

theorem classical (A : Attacker S T M Y) (q : ℕ) (hD : Fintype.card Y ≤ D.card) (h : A.Cost cost q) :
    right D A - wrong D A ≤ (q + 1) / Fintype.card Y ∧
      ((q + 1 : ℝ) ≤ 0.3 * Fintype.card Y → right D A ≤ wrong D A) := by
  refine gain_le (game D A) hD ?_
  rw [pr_game, pr_game, ← ex_mul_const]
  exact ex_mono _ fun P _ => right_le_run D P q A q 0 (fun _ => none) {} h le_rfl ⟨by simp, by simp [seen]⟩

end Upgrade.Dspr
