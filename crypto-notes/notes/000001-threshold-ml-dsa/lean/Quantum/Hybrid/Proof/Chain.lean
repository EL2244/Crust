import Quantum.Hybrid.Proof.Three
import Quantum.Proof.LooksTop
/-! # Hash chains, by levels

Level k holds the databases with two equal heads or with a witness that has k unrecorded cells at least. A value with
which a classical call enters level k made a first clash, or it leaves a higher level at that call. So the weights that
the levels pay for are bounded by their own yields. -/
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset
namespace Common.Walk.LinkRun
open Compressed Quantum.Hybrid
variable {C V B T : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B]
variable {Γ : HashChain.Game Unit C V T} {z : HashChain.Sizes} {Rc E : DB C V} {j : C} {u : V} {k c d n m : ℕ} {ε : ℝ}

/-- The unrecorded cells of a witness. -/
def free (Rc : DB C V) (W : Finset (C × V)) : ℕ := (W.filter fun a => Rc a.1 = none).card
/-- The game whose witnesses have k unrecorded cells at least. -/
def level (Γ : HashChain.Game Unit C V T) (Rc : DB C V) (k : ℕ) : HashChain.Game Unit C V T :=
  { Γ with wit := fun w W x => Γ.wit w W x ∧ k ≤ free Rc W }
theorem level_ok (hΓ : Γ.Ok z) (Rc : DB C V) (k : ℕ) : (level Γ Rc k).Ok z :=
  ⟨hΓ.spread, hΓ.few, hΓ.parts, fun w W x h => hΓ.last w W x h.1, fun w W x h => hΓ.one w W x h.1,
    fun w W x h => hΓ.rest w W x h.1, fun w W x h => hΓ.linked w W x h.1, fun w D x r a b c e =>
      le_trans (MeasureTheory.OuterMeasure.mono _ (by rintro _ ⟨W, hW, h⟩; exact ⟨W, hW, h.1⟩)) (hΓ.rare w D x r a b c e)⟩
abbrev Lv (Γ : HashChain.Game Unit C V T) (k : ℕ) (Rc : DB C V) : DB C V → Prop := Bad (level Γ Rc k) fun _ => True
theorem free_put (W : Finset (C × V)) : free (Rc.put j u) W ≤ free Rc W :=
  card_le_card fun _ ha => mem_filter.2 ⟨(mem_filter.1 ha).1, (open_of_put (mem_filter.1 ha).2).1⟩
theorem free_lt (hj : Rc j = none) {W : Finset (C × V)} (h : (j, u) ∈ W) : free (Rc.put j u) W < free Rc W :=
  card_lt_card ⟨fun _ ha => mem_filter.2 ⟨(mem_filter.1 ha).1, (open_of_put (mem_filter.1 ha).2).1⟩,
    fun s => (open_of_put (mem_filter.1 (s (mem_filter.2 ⟨h, hj⟩))).2).2 rfl⟩
theorem Lv.down {k' : ℕ} {Rc' D : DB C V} (h : Lv Γ k Rc D) (hk : ∀ W, k ≤ free Rc W → k' ≤ free Rc' W) : Lv Γ k' Rc' D :=
  h.imp id fun ⟨W, hW, x, a, b⟩ => ⟨W, hW, x, ⟨a.1, hk W a.2⟩, b⟩
/-- A witness that stands at level k after the call stood one level higher before it. -/
theorem Lv.up (hΓ : Γ.Ok z) (hj : Rc j = none) (hE : E j = none) (h0 : ¬ Lv Γ k Rc E) (hc : ¬ Cl Γ (E.put j u)) {i : ℕ}
    (hi : k ≤ i) (h : Lv Γ i (Rc.put j u) (E.put j u)) : Lv Γ (i + 1) Rc (E.put j u) ∧ i + 1 ≤ z.R + z.l := by
  obtain ⟨W, hW, x, a, -⟩ := h.resolve_left hc
  have mem : (j, u) ∈ W := by_contra fun hn => h0 (.inr ⟨W, fun b hb => ((mem_put hE).1 (hW hb)).resolve_left
    fun e => hn (e ▸ hb), x, ⟨a.1, hi.trans (a.2.trans (free_put W))⟩, trivial⟩)
  have lt : i + 1 ≤ free Rc W := lt_of_le_of_lt a.2 (free_lt hj mem)
  exact ⟨.inr ⟨W, hW, x, ⟨a.1, lt⟩, trivial⟩, lt.trans ((card_filter_le _ _).trans (card_wit hΓ a.1))⟩
/-- The values that stay at level k, and those that leave it. -/
def stays (Γ : HashChain.Game Unit C V T) (k : ℕ) (Rc : DB C V) (j : C) (E : DB C V) : Set V :=
  {u | ¬ Lv Γ k Rc E ∧ Lv Γ k (Rc.put j u) (E.put j u)}
def leaves (Γ : HashChain.Game Unit C V T) (k : ℕ) (Rc : DB C V) (j : C) (E : DB C V) : Set V :=
  {u | ¬ Lv Γ k Rc E ∧ Lv Γ k Rc (E.put j u) ∧ ¬ Lv Γ k (Rc.put j u) (E.put j u)}
abbrev mark (Γ : HashChain.Game Unit C V T) : C → V → T := fun _ y => Γ.head y
theorem stays_cover (hΓ : Γ.Ok z) (hj : Rc j = none) (hE : E j = none) (h : u ∈ stays Γ k Rc j E) :
    u ∈ outside (mark Γ) (fun _ _ => True) (meets (mark Γ) (fun _ => True) j) E ∨
      ∃ i ∈ range (z.R + z.l), u ∈ leaves Γ (i + 1) Rc j E := by
  by_cases hc : Cl Γ (E.put j u)
  · have h1 : ¬ ClashOn (mark Γ) (fun _ _ => True) E := fun ⟨a, ha, b, hb, r₁, r₂, _⟩ => h.1 (.inl ⟨a, ha, b, hb, r₁, r₂⟩)
    obtain ⟨a, ha, e⟩ := mem_image.1 (new_clash hE (fun c => h.1 (.inl c)) hc)
    exact .inl (by rw [outside, if_neg h1]; exact ⟨a, ha, trivial, e.symm⟩)
  · have first := Lv.up hΓ hj hE h.1 hc le_rfl h.2
    obtain ⟨i, hi, top⟩ := exists_max_image ((range (z.R + z.l)).filter fun i => k ≤ i ∧ Lv Γ (i + 1) Rc (E.put j u)) id
      ⟨k, mem_filter.2 ⟨mem_range.2 first.2, le_rfl, first.1⟩⟩
    obtain ⟨hi, ki, li⟩ := mem_filter.1 hi
    refine .inr ⟨i, hi, fun a => h.1 (a.down fun W w => by omega), li, fun a => ?_⟩
    have next := Lv.up hΓ hj hE h.1 hc (ki.trans (Nat.le_succ i)) a
    have := top (i + 1) (mem_filter.2 ⟨mem_range.2 next.2, by omega, next.1⟩)
    simp at this
theorem chance_union (S S' : Set V) : (chance (S ∪ S') : ℝ) ≤ chance S + chance S' := by
  simp only [chance_eq, ← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) card_pos'.le
  by_cases a : u ∈ S <;> by_cases b : u ∈ S' <;> simp [a, b]
/-- The chance that a classical call pays for. -/
def price (Γ : HashChain.Game Unit C V T) (μ ε : ℝ) (j : C) (Ψ : St B C V) : ℝ :=
  μ * nrm Ψ + ε * if (Γ.part () j).isSome then nrm Ψ else 0
theorem plan_level (hΓ : Γ.Ok z) (hε : 0 ≤ ε) (hz : ∀ r < z.R, z.ε r ≤ ε) (k : ℕ) :
    Plan (B := B) (fun _ => True) (fun x => (Γ.part () x).isSome) (fun D => k = 0 ∧ Γ.Wins () (entries D)) c n m (Lv Γ k)
      (√ε + √(((z.R + z.l) * z.ν + 2) * (c + n) * z.γ)) 0
      (fun Rc j Ψ => price Γ ((z.ν + 1) * (c + n) * z.γ) ε j Ψ +
        2 * √(weight Rc j (stays Γ k Rc j) Ψ * price Γ ((z.ν + 1) * (c + n) * z.γ) ε j Ψ))
      fun Rc j Ψ => weight Rc j (leaves Γ k Rc j) Ψ := by
  have g := gamma_nonneg hΓ
  refine ⟨⟨by positivity, le_rfl, fun _ j Ψ => ⟨?_, weight_nonneg _ _⟩, fun _ _ => weight_zero _⟩,
    not_bad_start (level_ok hΓ _ k), fun Rc D h hD => ?_, fun Rc _ => ?_, fun Rc j Ψ hj hR hA hT _ => ?_⟩
  · have := nrm_nonneg Ψ
    unfold price; split_ifs <;> positivity
  · obtain ⟨rfl, h⟩ := h
    refine Bad.mono (p := fun _ => True) ?_ (entries_mono hD) fun _ => id
    exact h.elim .inl fun ⟨W, hW, x, h⟩ => .inr ⟨W, hW, x, ⟨h, Nat.zero_le _⟩, trivial⟩
  · rw [block_all]; simpa using rate_bad (p := fun _ => True) Rc (c + n) (level_ok hΓ Rc k) hε hz
  · set e : ℝ := (z.ν + 1) * (c + n) * z.γ + if (Γ.part () j).isSome then ε else 0 with he
    have e0 : 0 ≤ e := by rw [he]; split_ifs <;> positivity
    have pe : price Γ ((z.ν + 1) * (c + n) * z.γ) ε j Ψ = e * nrm Ψ := by rw [he, price]; split_ifs <;> ring
    have := call_three (Lv Γ k Rc) (fun v => Lv Γ k (Rc.put j v)) Rc j c (fun _ => ∅) (stays Γ k Rc j) (leaves Γ k Rc j)
      0 e hj le_rfl e0 (fun E hE _ hL => ?_) Ψ hA hT
    · rw [Real.sqrt_zero] at this
      rwa [pe, show weight Rc j (stays Γ k Rc j) Ψ * (e * nrm Ψ) = e * weight Rc j (stays Γ k Rc j) Ψ * nrm Ψ by ring]
    by_cases h : Lv Γ k Rc E
    · exact .inl ⟨h, fun u => h.mono (entries_put hE) fun _ => id, Set.eq_empty_of_forall_notMem fun u hu => hu.1 h,
        Set.eq_empty_of_forall_notMem fun u hu => hu.1 h⟩
    have back (u) (a : Lv Γ k (Rc.put j u) (E.put j u)) : Lv Γ k Rc (E.put j u) := a.down fun W w => w.trans (free_put W)
    refine .inr ⟨by simp, by simp, Set.disjoint_left.2 fun u a b => b.2.2 a.2, ?_, fun u a => .inr ⟨h, a⟩, chance_empty.le, ?_⟩
    · rintro u ((a | a) | a)
      exacts [a.elim, back u a.2, a.2.1]
    · refine (chance_mono fun u hu => ?_).trans ((chance_union (near Γ E) _).trans (add_le_add
        (chance_near hΓ hR hL Set.Subset.rfl) (chance_last (level_ok hΓ Rc k) hε hz hE fun c => h (.inl c))))
      exact (enters (level_ok hΓ Rc k) hE h (fun _ => id) (back u hu.2)).imp id fun a => a.2
theorem fit_off {pt : C → Bool} (t : Run B C V) : ∀ (Ψ : St B C V) c d n m, t.Fit pt Ψ c d n m → t.Fit (fun _ => false) Ψ c d n 0 := by
  induction t with
  | stop => exact fun _ _ _ _ _ _ => trivial
  | call j next ih => exact fun _ _ _ _ _ h => h.imp id fun h => ⟨h.1, le_rfl, fun v => ih v _ _ _ _ _ (h.2.2 v)⟩
  | step r k mm f next ih => exact fun _ _ _ _ _ h => h.imp id fun h => ⟨h.1, h.2.1, fun o => ih o _ _ _ _ _ (h.2.2 o)⟩
theorem total_sum {ι : Type} (s : Finset ι) (φ : ι → DB C V → C → St B C V → ℝ) (t : Run B C V) (Ψ : St B C V) (Rc : DB C V) :
    t.total (fun Rc j Ψ => ∑ i ∈ s, φ i Rc j Ψ) Ψ Rc = ∑ i ∈ s, t.total (φ i) Ψ Rc := by
  induction t generalizing Ψ Rc with
  | stop => simp [Run.total]
  | call j next ih =>
    simp only [Run.total, ih, sum_add_distrib]
    rw [sum_comm]; split_ifs <;> simp
  | step r k m f next ih => simp only [Run.total, ih]; rw [sum_comm]
theorem total_first {φ φ' : DB C V → C → St B C V → ℝ} (h : ∀ Rc j Ψ, Rc j = none → φ Rc j Ψ ≤ φ' Rc j Ψ) (t : Run B C V) :
    ∀ Ψ Rc, t.total φ Ψ Rc ≤ t.total φ' Ψ Rc := by
  induction t with
  | stop => intro Ψ Rc; exact le_rfl
  | call j next ih =>
    intro Ψ Rc
    refine add_le_add ?_ (sum_le_sum fun v _ => ih v _ _)
    split_ifs with e
    exacts [h _ _ _ e, le_rfl]
  | step r k m f next ih => intro Ψ Rc; exact sum_le_sum fun o _ => ih o _ _
theorem weight_many {ι : Type} (s : Finset ι) {L L₀ : DB C V → Set V} {L' : ι → DB C V → Set V}
    (h : ∀ E u, E j = none → u ∈ L E → u ∈ L₀ E ∨ ∃ i ∈ s, u ∈ L' i E) (Ψ : St B C V) :
    weight Rc j L Ψ ≤ weight Rc j L₀ Ψ + 1 * ∑ i ∈ s, weight Rc j (L' i) Ψ := by
  simp only [weight, one_mul]
  rw [sum_comm (s := s), ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm (s := s), ← sum_add_distrib]
  refine sum_le_sum fun E _ => ?_
  rw [sum_comm (s := s), ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have nn (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2 else 0 := by split_ifs <;> positivity
  by_cases a : E j = none ∧ u ∈ L E
  · rw [if_pos a]
    rcases h E u a.1 a.2 with e | ⟨i, hi, e⟩
    · rw [if_pos ⟨a.1, e⟩]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => nn _)
    · refine le_add_of_nonneg_of_le (nn _) (le_trans (le_of_eq ?_) (single_le_sum (f := fun i =>
        if E j = none ∧ u ∈ L' i E then ‖comp (angle Rc) (Ψ b) (E.put j u)‖ ^ 2 else 0) (fun _ _ => nn _) hi))
      rw [if_pos ⟨a.1, e⟩]
  · rw [if_neg a]; exact add_nonneg (nn _) (sum_nonneg fun _ _ => nn _)
/-- The fixed point: g bounds the root of each yield, and the yields bound g. -/
theorem fixed_point {g x y : ℝ} {L : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : g ≤ x + √(y ^ 2 + 2 * y * (√5 * x + y + √L * g))) (hg : 0 ≤ g) :
    g ≤ 8 / 3 * x + 2 * √(L + 3) * y := by
  set r := √(L : ℝ); set β := √((L : ℝ) + 3)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r ^ 2 = L := Real.sq_sqrt (Nat.cast_nonneg _)
  have β0 : 0 ≤ β := Real.sqrt_nonneg _
  have β2 : β ^ 2 = L + 3 := Real.sq_sqrt (by positivity)
  have rβ : r ≤ β := Real.sqrt_le_sqrt (by linarith)
  have five : √(5 : ℝ) ≤ 9 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have key : 9 / 4 + r ≤ 5 / 3 * β := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (r - 5 / 4)]
  by_cases c : g ≤ x + r * y
  · nlinarith [mul_le_mul_of_nonneg_right rβ hy, mul_nonneg β0 hy]
  have s := pow_le_pow_left₀ (by nlinarith [mul_nonneg r0 hy]) (sub_le_iff_le_add'.2 h) 2
  rw [Real.sq_sqrt (by positivity)] at s
  have xy := mul_nonneg hx hy
  have t : (g - x - r * y) ^ 2 ≤ (β * y + 5 / 3 * x) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right five xy, mul_le_mul_of_nonneg_right key xy, sq_nonneg x]
  have := (abs_le_of_sq_le_sq' t (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_right rβ hy]
theorem clash_le {c d n m ν L γ ε N : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hn : 0 ≤ n) (hm : 0 ≤ m) (hν : 0 ≤ ν) (hL : 0 ≤ L)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hN : 0 ≤ N) : √5 * (2 * √(2 * d * c * (c + n) * (γ * N))) + √(n * c * (γ * N)) ≤
    √5 * (2 * √(d * c) * (√ε + √((L * ν + 2) * ((c + n) * γ))) * √N) + √(n * (ν + 1) * ((c + n) * γ) + m * ε) * √N := by
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) ?_
  · have e : √(2 * d * c * (c + n) * (γ * N)) = √(d * c) * √(2 * ((c + n) * γ)) * √N := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
    have a : √(2 * ((c + n) * γ)) ≤ √ε + √((L * ν + 2) * ((c + n) * γ)) :=
      le_add_of_nonneg_of_le (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by gcongr; exact le_add_of_nonneg_left (by positivity)))
    rw [e, ← mul_assoc, ← mul_assoc]
    gcongr
  · rw [← Real.sqrt_mul (by positivity), ← mul_assoc]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hN)
    have : 0 ≤ n * (ν * ((c + n) * γ) + n * γ) + m * ε := by positivity
    nlinarith
/-- The join of the levels. -/
theorem levels {w K x y : ℝ} {L : ℕ} (Y : ℕ → ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (K0 : 0 ≤ K) (Y0 : ∀ i, 0 ≤ Y i) (hK : √K ≤ √5 * x + y)
    (hw : √w ≤ x + √(y ^ 2 + 2 * y * √(K + ∑ i ∈ range L, Y i)))
    (hY : ∀ i, √(Y i) ≤ x + √(y ^ 2 + 2 * y * √(K + ∑ i ∈ range L, Y i))) : w ≤ (8 / 3 * x + 2 * √(L + 3) * y) ^ 2 := by
  have S0 : 0 ≤ ∑ i ∈ range L, Y i := sum_nonneg fun _ _ => Y0 _
  generalize hS : ∑ i ∈ range L, Y i = S at *
  set g := x + √(y ^ 2 + 2 * y * √(K + S)) with hg
  have g1 : 0 ≤ g := by positivity
  have hSg : √S ≤ √(L : ℝ) * g := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← hS]
    exact (sum_le_card_nsmul _ _ (g ^ 2) fun i _ => (Real.sqrt_le_iff.1 (hY i)).2).trans (by rw [card_range, nsmul_eq_mul])⟩
  refine (Real.sqrt_le_iff.1 (hw.trans (fixed_point hx hy ?_ g1))).2
  refine hg.le.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))))
  refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (add_le_add hK hSg)
  nlinarith [Real.sq_sqrt K0, Real.sq_sqrt S0, mul_nonneg (Real.sqrt_nonneg K) (Real.sqrt_nonneg S)]
theorem price_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (hε : 0 ≤ ε) (j : C) (Ψ : St B C V) : 0 ≤ price Γ μ ε j Ψ := by
  have := nrm_nonneg Ψ
  unfold price; split_ifs <;> positivity
variable (t : Run B C V) (ψ : B → ℂ)
theorem price_total {μ : ℝ} (hμ : 0 ≤ μ) (hε : 0 ≤ ε) (hs : t.Sound fun _ => True)
    (hc : t.Fit (fun x => (Γ.part () x).isSome) (start ψ) c d n m) :
    t.total (fun _ j Ψ => price Γ μ ε j Ψ) (start ψ) (fun _ => none) ≤ (n * μ + m * ε) * nrm (start ψ : St B C V) := by
  have a := total_count μ 0 hμ le_rfl t hs _ (fun _ => none) c d n m hc
  have b := mul_le_mul_of_nonneg_left (total_weight t hs _ (fun _ => none) c d n m hc) hε
  simp only [mul_zero, add_zero] at a
  simp only [price]
  rw [Walk.total_lin]
  linarith
theorem chain_run (hΓ : Γ.Ok z) (hε : 0 ≤ ε) (hz : ∀ r < z.R, z.ε r ≤ ε) (hψ : ∑ b, ‖ψ b‖ ^ 2 ≤ 1)
    (hs : t.Sound fun _ => True) (hc : t.Fit (fun x => (Γ.part () x).isSome) (start ψ) c d n m) :
    t.chance ψ (fun D => Γ.Wins () (entries D)) ≤ chainValue z ε c d n m := by
  have g0 := gamma_nonneg hΓ
  have N0 : 0 ≤ nrm (start ψ : St B C V) := nrm_nonneg _
  have μ0 : 0 ≤ (z.ν + 1) * (c + n) * z.γ := by positivity
  have hK := (Real.sqrt_le_iff.2 ⟨by positivity, clash_weight (f := mark Γ) t ψ g0 (fun _ _ _ _ => chance_head hΓ _) hs
    (fit_off t _ _ _ _ _ hc)⟩).trans (clash_le (m := m) (ν := z.ν) (L := z.R + z.l) (Nat.cast_nonneg c) (Nat.cast_nonneg d)
      (Nat.cast_nonneg n) (Nat.cast_nonneg m) (Nat.cast_nonneg _) (by positivity) g0 hε N0)
  have he : t.total (fun _ j Ψ => price Γ ((z.ν + 1) * (c + n) * z.γ) ε j Ψ) (start ψ) (fun _ => none) ≤
      (√(n * (z.ν + 1) * ((c + n) * z.γ) + m * ε) * √(nrm (start ψ : St B C V))) ^ 2 :=
    (price_total t ψ μ0 hε hs hc).trans (le_of_eq (by rw [mul_pow, Real.sq_sqrt N0, Real.sq_sqrt (by positivity)]; ring))
  have tw (L : DB C V → C → DB C V → Set V) := total_nonneg (fun Rc j Ψ => weight_nonneg' Rc j (L Rc j) Ψ) t (start ψ) fun _ => none
  have lev (k) := (walk (plan_level (c := c) (n := n) (m := m) hΓ hε hz k) t ψ hs hc).trans (add_le_add
    (le_of_eq (b := 2 * √(d * c) * (√ε + √(((z.R + z.l) * z.ν + 2) * ((c + n) * z.γ))) * √(nrm (start ψ : St B C V)))
      (by rw [mul_assoc _ (c + n : ℝ) z.γ]; ring))
    ((Real.sqrt_le_sqrt ((Walk.total_lin _ _ _ _).le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (total_cs (fun _ _ _ => weight_nonneg _ _) (fun _ j Ψ => price_nonneg μ0 hε j Ψ) t _ _) zero_le_two)))).trans
      (cost_le (a := √(t.total (fun Rc j Ψ => weight Rc j (outside (mark Γ) (fun _ _ => True) (meets (mark Γ) (fun _ => True) j)) Ψ)
        (start ψ) (fun _ => none) + ∑ i ∈ range (z.R + z.l), t.total (fun Rc j Ψ => weight Rc j (leaves Γ (i + 1) Rc j) Ψ)
          (start ψ) fun _ => none)) (total_nonneg (fun _ j Ψ => price_nonneg μ0 hε j Ψ) t _ _) (Real.sqrt_nonneg _) (by positivity) (by
        rw [Real.sq_sqrt (add_nonneg (tw _) (sum_nonneg fun _ _ => tw _)), ← total_sum,
          ← one_mul (Run.total (fun Rc j Ψ => ∑ i ∈ _, _) _ _ _), ← Walk.total_lin]
        exact total_first (fun Rc j Ψ hj => weight_many _ (fun E u hE hu => stays_cover hΓ hj hE hu) Ψ) t _ _) he)))
  have w := levels _ (by positivity) (by positivity) (tw _) (fun i => tw _) hK
    ((Real.sqrt_le_sqrt (le_add_of_nonneg_right (tw _))).trans (lev 0))
    fun i => (Real.sqrt_le_sqrt (le_add_of_nonneg_left (win_nonneg _ t _ _))).trans (lev (i + 1))
  simp only [true_and] at w
  refine chance_of_win t ψ _ (sq_nonneg _) hψ (w.trans (le_of_eq ?_))
  generalize nrm (start ψ : St B C V) = N at *
  obtain ⟨r, r0, rfl⟩ : ∃ r, 0 ≤ r ∧ N = r ^ 2 := ⟨√N, Real.sqrt_nonneg _, (Real.sq_sqrt N0).symm⟩
  rw [chainValue, Real.sqrt_sq r0]
  push_cast; ring
theorem hashChainHybrid : HashChainHybrid := by
  intro Q α R A o k q d h z n m ε hA hε hz W X Y T _ _ Γ H hΓ hH
  refine Linked.of_recorded A hA hΓ H (fun _ c => c matches .ask _) (fun _ _ e => e) (fun _ _ => True) (fun _ _ _ => trivial)
    (.inl rfl) hH _ (sq_nonneg _) fun w F B _ r ψ hψ hs hf => ?_
  exact_mod_cast chain_run r ψ (Linked.cut_ok hΓ w F) hε hz hψ hs hf
end Common.Walk.LinkRun
