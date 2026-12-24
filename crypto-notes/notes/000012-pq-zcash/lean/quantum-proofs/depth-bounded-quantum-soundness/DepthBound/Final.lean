import DepthBound.Sums
/-! Theorem 1 for attackers with diagonal queries. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last Wit W : Type} {h R : ℕ} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype W]
  {F : Format Pos X Sym Dg Y h R} {B : ∀ r, F.Pre r → Finset Y} (C : Core W X Y) {T D : ℕ} {p ε : ℝ}

theorem roots_le {ι : Type} (I : Finset ι) {b : ι → ℝ} (b0 : ∀ i ∈ I, 0 ≤ b i) :
    (∑ i ∈ I, √(b i)) ^ 2 ≤ I.card * ∑ i ∈ I, b i :=
  sq_sum_le_card_mul_sum_sq.trans (le_of_eq (by rw [sum_congr rfl fun i hi => Real.sq_sqrt (b0 i hi)]))
omit [Nonempty Y] in
theorem compressed_union (ψ : (X → Y) → W → ℂ) {ι : Type} (I : Finset ι) {E : W → DB X Y → Prop}
    {E' : ι → W → DB X Y → Prop} (k : ∀ w Γ, E w Γ → ∃ i ∈ I, E' i w Γ) :
    compressed ψ E ≤ ∑ i ∈ I, compressed ψ (E' i) := by
  unfold compressed
  rw [sum_comm (s := I)]
  refine sum_le_sum fun w _ => ?_
  rw [sum_comm (s := I)]
  refine sum_le_sum fun Γ _ => ?_
  split_ifs with c
  · obtain ⟨i, hi, e⟩ := k w Γ c
    refine le_trans (le_of_eq (if_pos e).symm) (single_le_sum (f := fun i => if E' i w Γ then ‖amp ψ w Γ‖ ^ 2 else 0)
      (fun _ _ => by positivity) hi)
  · positivity
omit [Nonempty Y] in
theorem compressed_nonneg (ψ : (X → Y) → W → ℂ) (E : W → DB X Y → Prop) : 0 ≤ compressed ψ E := by
  unfold compressed; positivity
omit [Nonempty Y] in
theorem compressed_or (ψ : (X → Y) → W → ℂ) {E E1 E2 : W → DB X Y → Prop} (k : ∀ w Γ, E w Γ → E1 w Γ ∨ E2 w Γ) :
    compressed ψ E ≤ compressed ψ E1 + compressed ψ E2 := by
  simpa using compressed_union ψ (univ : Finset Bool) (E := E) (E' := fun b => if b then E1 else E2) fun w Γ e =>
    (k w Γ e).elim (fun a => ⟨true, mem_univ _, a⟩) fun a => ⟨false, mem_univ _, a⟩

omit [Fintype Y] [Nonempty Y] in
theorem ent_off {A : Finset X} {Γ Γ' : DB X Y} (o : Off A Γ Γ') : ent A Γ = ent A Γ' :=
  congrArg card (filter_congr fun x _ => and_congr_right fun n => by rw [o x n])
omit [Fintype Y] [Nonempty Y] in
theorem ent_le (A : Finset X) (Γ : DB X Y) : ent A Γ ≤ (univ.filter fun x => Γ x ≠ none).card :=
  card_le_card fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
theorem ite_sum_le {ι : Type} (I : Finset ι) (E : ι → Prop) {i : DecidablePred E} {c : ℝ} (c0 : 0 ≤ c)
    (u : ∀ a b, E a → E b → a = b) : (∑ a ∈ I, if E a then c else 0) ≤ c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left c0 ?_
  exact_mod_cast card_le_one.2 fun a ha b hb => u a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
theorem upto_le {k : ℕ → ℕ} {s S : ℕ} (l : s < S) : ∑ s' ∈ range s, k s' + k s ≤ ∑ s' ∈ range S, k s' := by
  rw [← sum_range_succ]; exact sum_le_sum_of_subset (range_mono l)

variable (fl : F.Flat p) (small : T * p ≤ 1 / 2 ^ 20) (q : ∀ w, ∑ s ∈ range C.S, C.wid s w ≤ T)

include fl q in
/-- Collisions: one group for the d-th nonempty batch. -/
theorem cl_le (d : ∀ w, ((range C.S).filter fun s => C.wid s w ≠ 0).card ≤ D) :
    compressed C.final (fun _ Γ => CL F Γ) ≤ 12 * D * T ^ 2 * p := by
  have p0 := fl.nonneg
  let part : ℕ → W → X → ℕ := fun _ _ _ => 0
  let E : ℕ → ℕ → ℕ → W → Prop := fun s j γ w =>
    j = 0 ∧ C.Nth s γ w
  have ks : ∀ s j w, (C.sub part s j w).card ≤ C.wid s w := fun s j w => (card_filter_le _ _).trans (C.ask_le s w)
  have acc := C.accumulate part (m := 1) (fun _ _ _ _ => one_pos) (Z := CL F) (fun ⟨_, _, _, _, _, _, a, _⟩ => nomatch a)
    (range D) E (fun s j γ w w' e => by simp only [E, C.nth_log s γ w w' e])
    (fun s hs j hj w ne => (C.nth_cover d hs (C.sub_wid part ne)).imp fun _ k => ⟨mem_range.2 k.1, by omega, k.2⟩)
    (fun _ _ _ _ _ a b => a.2.2.symm.trans b.2.2) (fun _ _ _ _ _ _ a b => ⟨C.nth_once a.2 b.2, a.1.trans b.1.symm⟩)
    (fun s j w Γ => (C.sub part s j w).card * p * (6 * ent (C.sub part s j w) Γ + 12 * ((C.sub part s j w).card - 1 : ℕ)))
    (fun _ _ _ _ => by positivity) (fun _ _ _ _ _ o => by rw [ent_off o])
    fun s _ j _ w Γ0 => grow_cl (fun x _ => C.u_good s w x) fl Γ0
  rw [← Real.sq_sqrt (compressed_nonneg _ _)]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) acc 2).trans ((roots_le _ fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => C.fex_nonneg _ _ _ _ _ fun _ _ => by positivity).trans ?_)
  rw [card_range, show (12 : ℝ) * D * T ^ 2 * p = D * (12 * T * p * T) by ring, sum_comm]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun s hs => ?_) (C.fex_budget (fun _ _ => True) (fun _ _ => True) part C.S
    (f := fun s w => 12 * T * p * C.wid s w) (fun _ _ => by positivity) 
    (fun s t lt w' w k => by simp only [C.keep t w' w k s lt]) (fun w => ?_) (by positivity))) (Nat.cast_nonneg _)
  · simp only [range_one, sum_singleton, C.fex_sum]
    refine C.fex_mono _ _ part fun w Γ ne => ?_
    have e := C.fentries _ _ part ne
    rw [show C.done part s 0 w = ∅ from filter_false_of_mem fun _ _ => lt_irrefl _, card_empty, add_zero] at e
    have t : 6 * ent (C.sub part s 0 w) Γ + 12 * ((C.sub part s 0 w).card - 1) ≤ 12 * T := by
      have := ent_le (C.sub part s 0 w) Γ
      have := ks s 0 w
      have := (upto_le (k := fun s => C.wid s w) (mem_range.1 hs)).trans (q w)
      omega
    have t' : (6 * ent (C.sub part s 0 w) Γ + 12 * ((C.sub part s 0 w).card - 1 : ℕ) : ℝ) ≤ 12 * T := by exact_mod_cast t
    have k : ((C.sub part s 0 w).card : ℝ) ≤ C.wid s w := by exact_mod_cast ks s 0 w
    refine (ite_sum_le _ (fun γ => E s 0 γ w) (by positivity) fun _ _ a b => a.2.2.symm.trans b.2.2).trans ?_
    calc _ ≤ C.wid s w * p * (12 * T) := by gcongr
      _ = _ := by ring
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast q w) (by positivity)

include fl small q in
/-- One query at a time: one group for each query. -/
theorem bad_le (few : ∀ r τ, ((B r τ).card : ℝ) ≤ ε * Fintype.card Y) :
    compressed C.final (fun _ Γ => Bad F B F.Names (fun _ => True) Γ) ≤ 6 * T ^ 2 * ε + 6.02 * T ^ 3 * p := by
  have p0 := fl.nonneg
  have e0 := eps_nonneg few
  let part : ℕ → W → X → ℕ := fun s w x => if k : x ∈ C.ask s w then (C.ask s w).equivFin ⟨x, k⟩ else 0
  have pl : ∀ s w, ∀ x ∈ C.ask s w, part s w x < (C.ask s w).card := fun s w x hx => by simp only [part, dif_pos hx, Fin.is_lt]
  have pi : ∀ s w, Set.InjOn (part s w) (C.ask s w) := fun s w x hx x' hx' e => by
    simp only [part, dif_pos (mem_coe.1 hx), dif_pos (mem_coe.1 hx')] at e
    exact congrArg Subtype.val ((C.ask s w).equivFin.injective (Fin.ext e))
  let E : ℕ → ℕ → ℕ → W → Prop := fun s j γ w => j < C.wid s w ∧ ∑ s' ∈ range s, C.wid s' w + j = γ
  have lo : ∀ s j γ, C.LogOnly s (E s j γ) := fun s j γ w w' e => by
    simp only [E, e s le_rfl, sum_congr rfl fun s' (hs : s' ∈ range s) => e s' (mem_range.1 hs).le]
  have once : ∀ s j s' j' γ w, E s j γ w → E s' j' γ w → s = s' ∧ j = j' := fun s j s' j' γ w a b => by
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    rcases lt_trichotomy s s' with l | rfl | l
    · have := upto_le (k := fun s => C.wid s w) l; omega
    · omega
    · have := upto_le (k := fun s => C.wid s w) l; omega
  have acc := C.accumulate part (m := Fintype.card X) (fun s w x hx => (pl s w x hx).trans_le (card_le_univ _))
    (Z := Bad F B F.Names fun _ => True) (fun a => by
      rcases a with ⟨_, _, _, _, _, _, a, _⟩ | ⟨_, _, _, _, _, a, _⟩ <;> exact nomatch a) (range T) E lo
    (fun s hs j _ w ⟨x, hx⟩ => by
      have := (mem_filter.1 hx).2 ▸ (pl s w x (mem_filter.1 hx).1).trans_le (C.ask_le s w)
      have := (upto_le (k := fun s => C.wid s w) hs).trans (q w)
      exact ⟨_, mem_range.2 (by omega), by assumption, rfl⟩)
    (fun _ _ _ _ _ a b => a.2.symm.trans b.2) once
    (fun s j w Γ => 6 * ε + 12.03 * ent (C.sub part s j w) Γ * p)
    (fun _ _ _ _ => by positivity) (fun _ _ _ _ _ o => by rw [ent_off o])
    fun s hs j _ w Γ0 => grow_bad (fun x _ => C.u_good s w x) fl links_plain few (card_le_one.2 fun x hx x' hx' =>
      pi s w (mem_filter.1 hx).1 (mem_filter.1 hx').1 ((mem_filter.1 hx).2.trans (mem_filter.1 hx').2.symm))
      (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_filter_le _ _).trans ((C.ask_le s w).trans
        (le_add_self.trans ((upto_le (k := fun s => C.wid s w) hs).trans (q w)))))) p0) small) Γ0
  rw [← Real.sq_sqrt (compressed_nonneg _ _)]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) acc 2).trans ((roots_le _ fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => C.fex_nonneg _ _ _ _ _ fun _ _ => by positivity).trans ?_)
  have g : ∀ n : ℕ, ∑ γ ∈ range n, (6 * ε + 12.03 * γ * p) ≤ 6 * n * ε + 6.02 * n ^ 2 * p := fun n => by
    have : ∑ γ ∈ range n, (6 * ε + 12.03 * γ * p) = 6 * n * ε + 6.015 * (n ^ 2 - n) * p := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) p0
    have := mul_nonneg (sq_nonneg (n : ℝ)) p0
    nlinarith
  rw [card_range, show (6 : ℝ) * T ^ 2 * ε + 6.02 * T ^ 3 * p = T * (6 * T * ε + 6.02 * T ^ 2 * p) by ring]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun γ _ => ?_).trans (g T)) (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum fun s _ => ?_) (C.fex_budget (fun _ _ => True) (fun _ _ => True) part C.S
    (f := fun s w => ∑ j ∈ range (Fintype.card X), if E s j γ w then 6 * ε + 12.03 * γ * p else 0)
    (fun _ _ => by positivity) (fun s t lt w' w k => by simp only [fun j => (lo s j γ).kept C t lt w' w k])
    (fun w => ?_) (by positivity))
  · rw [← C.fex_sum]
    refine sum_le_sum fun j _ => le_trans (C.fex_mono _ _ part fun w Γ ne => ?_)
      (C.fex_step _ _ part s j (f := fun w => if E s j γ w then 6 * ε + 12.03 * γ * p else 0) fun _ => by positivity)
    split_ifs with c
    · have dn : (C.done part s j w).card ≤ j := (card_le_card_of_injOn (t := range j) (part s w)
        (fun x hx => mem_coe.2 (mem_range.2 (mem_filter.1 hx).2))
        ((pi s w).mono (coe_subset.2 (filter_subset _ _)))).trans_eq (card_range j)
      have : ent (C.sub part s j w) Γ ≤ γ := by
        have := ent_le (C.sub part s j w) Γ
        have := C.fentries _ _ part ne
        have := c.2
        omega
      gcongr
    · rfl
  · rw [← sum_product']
    exact ite_sum_le _ (fun a : ℕ × ℕ => E a.1 a.2 γ w) (by positivity) fun _ _ a b =>
      Prod.ext (once _ _ _ _ _ _ a b).1 (once _ _ _ _ _ _ a b).2

variable {P : Iop F Last Wit} {ct : Pos → Y → Y} (ht : ∀ a y, F.dig (ct a y) = F.dig y) (log : W → Finset (X × Y))
  (lc : ∀ w, (log w).card ≤ T) (tr : ∀ H w, C.final H w ≠ 0 → ∀ q ∈ log w, F.short ct H q.1 = q.2)
include fl ht lc tr in
theorem missing_le : compressed C.final (fun w Γ => ∃ q ∈ log w, F.shortDB ct Γ q.1 ≠ some q.2) ≤ 2 * T * p :=
  (compressed_mono _ fun _ _ ⟨q, a, n⟩ => ⟨q, a, fun ⟨y, b, c⟩ => n (by rw [Format.shortDB, b, Option.map_some, c])⟩).trans
    (logged_in _ (fun H => C.state_le H _) log lc fl.nonneg (fun q => short_thin fl ht (F.pos q.1) q.2) tr)
include fl ht lc tr in
/-- Lemmas 7 and 8 together. -/
theorem lost_le [Fintype Pos] (l : (P.wide ct).Lucky ε B) : compressed C.final (fun w Γ => P.Lost (log w) (F.shortDB ct Γ))
    ≤ compressed C.final (fun _ Γ => Bad F B F.Names (fun _ => True) Γ) + 2 * T * p :=
  (compressed_or _ (E2 := fun w Γ => ∃ q ∈ log w, F.shortDB ct Γ q.1 ≠ some q.2) fun _ _ ⟨_, a, m, f⟩ =>
    or_iff_not_imp_right.2 fun n => fail_bad_short ht links_plain l a.opens
      (fun b hb => by_contra fun c => n ⟨_, m b hb, c⟩) f fun _ _ => trivial).trans
    (add_le_add le_rfl (missing_le C fl ht log lc tr))

variable [Fintype Pos] (re : (P.wide ct).RoundErrors ε)
include fl small q ht re lc tr
theorem core_a (d : ∀ w, ((range C.S).filter fun s => C.wid s w ≠ 0).card ≤ D) :
    compressed C.final (fun w Γ => P.Lost (log w) (F.shortDB ct Γ)) ≤ boundA (Fintype.card Pos) h D T ε p := by
  obtain ⟨B, l⟩ := re
  have p0 := fl.nonneg
  refine (lost_le C fl ht log lc tr l).trans (add_le_add ?_ le_rfl)
  refine (compressed_or _ (E1 := fun _ Γ => CL F Γ) (E2 := fun _ Γ => ∃ r, G F B F.Names (fun _ => True) r Γ) fun _ _ a => a).trans ?_
  have c := cl_le C fl q d
  have u := compressed_union C.final univ (E := fun _ Γ => ∃ r, G F B F.Names (fun _ => True) r Γ) (E' := fun r _ Γ => G F B F.Names (fun _ => True) r Γ)
    fun _ _ ⟨r, a⟩ => ⟨r, mem_univ _, a⟩
  have r := pow_le_pow_left₀ (Real.sqrt_nonneg _) (rounds_le C fl small q d l.few) 2
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => compressed_nonneg _ _)] at r
  have h1 : (21 * (h - 1 : ℕ) + 12 : ℝ) ≤ 27 * h := by
    have := (F.cls F.root).pos
    exact_mod_cast (by omega : 21 * (h - 1) + 12 ≤ 27 * h)
  have n : (0 : ℝ) ≤ D * T ^ 2 * p := by positivity
  have hb : (6.03 * Fintype.card Pos + 21 * (h - 1 : ℕ)) * D * T ^ 2 * p + 12 * D * T ^ 2 * p
      ≤ (6.03 * Fintype.card Pos + 27 * h : ℝ) * D * T ^ 2 * p := by nlinarith
  have s1 := Real.sq_sqrt (show (0 : ℝ) ≤ (6.03 * Fintype.card Pos + 21 * (h - 1 : ℕ)) * D * T ^ 2 * p by positivity)
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ (6.03 * Fintype.card Pos + 27 * h) * D * T ^ 2 * p by positivity)
  have m := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((le_add_of_nonneg_right (by positivity)).trans hb))
    (Real.sqrt_nonneg (6 * D * T * ε))
  nlinarith
theorem core_b : compressed C.final (fun w Γ => P.Lost (log w) (F.shortDB ct Γ)) ≤ boundB T ε p := by
  obtain ⟨B, l⟩ := re
  exact (lost_le C fl ht log lc tr l).trans (add_le_add (bad_le C fl small q l.few) le_rfl)

end DepthBound
