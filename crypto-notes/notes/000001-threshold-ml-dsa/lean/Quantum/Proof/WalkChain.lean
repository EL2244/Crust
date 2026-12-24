import Quantum.Proof.WalkCall
import Quantum.Proof.WalkRun
import Quantum.Proof.WalkChainEdges
/-! # HashChain on a finite run

The walk runs twice. The first run follows the databases with a clash or a witness whose last point is not recorded, and
bounds the weight that leaves this set at recorded calls. The second follows all databases that win, and pays in squares
at a recorded call in a part. -/
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

namespace LinkRun
variable {T : Type} {Γ : HashChain.Game Unit C V T} {z : HashChain.Sizes} {Rc E : DB C V} {j : C} {u : V} {p p' : C → Prop}
theorem weight_nonneg (L : DB C V → Set V) (Ψ : St B C V) : 0 ≤ weight Rc j L Ψ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
theorem weight_mono {L L' : DB C V → Set V} (h : ∀ E, E j = none → L E ⊆ L' E) (Ψ : St B C V) :
    weight Rc j L Ψ ≤ weight Rc j L' Ψ := by
  refine sum_le_sum fun b _ => sum_le_sum fun E _ => sum_le_sum fun u _ => ?_
  by_cases c : E j = none ∧ u ∈ L E
  · rw [if_pos c, if_pos ⟨c.1, h E c.1 c.2⟩]
  · rw [if_neg c]; split_ifs <;> positivity
theorem weight_empty (Ψ : St B C V) : weight Rc j (fun _ => ∅) Ψ = 0 := by simp [weight]
theorem weight_zero (L : DB C V → Set V) : weight Rc j L (0 : St B C V) = 0 := by simp [weight, comp]
theorem total_lin (a b : ℝ) (φ φ' : DB C V → C → St B C V → ℝ) (t : Run B C V) (Ψ : St B C V) (Rc : DB C V) :
    t.total (fun Rc j Ψ => a * φ Rc j Ψ + b * φ' Rc j Ψ) Ψ Rc = a * t.total φ Ψ Rc + b * t.total φ' Ψ Rc := by
  induction t generalizing Ψ Rc with
  | stop => simp [Run.total]
  | call j next ih => simp only [Run.total, ih, sum_add_distrib, ← mul_sum]; split_ifs <;> ring
  | step r k m f next ih => simp only [Run.total, ih, sum_add_distrib, ← mul_sum]
theorem total_none (t : Run B C V) (Ψ : St B C V) (Rc : DB C V) : t.total (fun _ _ _ => 0) Ψ Rc = 0 := by
  simpa using total_lin 0 0 (fun _ _ _ => 0) (fun _ _ _ => 0) t Ψ Rc
theorem win_false (t : Run B C V) (Ψ : St B C V) (Rc : DB C V) : t.win (fun _ => False) Ψ Rc = 0 := by
  induction t generalizing Ψ Rc with
  | stop => simp [Run.win, ind]
  | call j next ih => simp [Run.win, ih]
  | step r k m f next ih => simp [Run.win, ih]
theorem not_bad_start (hΓ : Γ.Ok z) : ¬ Bad Γ p (fun _ => none) := by
  rintro (⟨a, ha, _⟩ | ⟨W, hW, x, h, _⟩)
  · cases mem_entries.1 ha
  · obtain ⟨y, hy⟩ := (hΓ.last () W x h).1
    cases mem_entries.1 (hW hy)
/-- The values whose head is that of an entry of E, or is named by a point of E. -/
def near (Γ : HashChain.Game Unit C V T) (E : DB C V) : Set V := {u | Γ.head u ∈ heads Γ E ∪ named Γ E}
theorem chance_near (hΓ : Γ.Ok z) {c n m : ℕ} {pt : C → Bool} (hR : ∀ v, Small pt n m (Rc.put j v)) (hL : Loose Rc E c)
    {S : Set V} (hS : S ⊆ near Γ E) : (chance S : ℝ) ≤ (z.ν + 1) * (c + n) * z.γ := by
  have hE : E.AtMost (c + n) := atMost_of_loose (atMost_of_put (hR (Classical.arbitrary V)).1) hL (by omega)
  refine (row_le hΓ (k := c + n + (c + n) * z.ν) fun u hu =>
    ⟨hS hu, (card_union_le _ _).trans (add_le_add (card_heads hE) (card_named hΓ hE))⟩).trans (le_of_eq ?_)
  push_cast; ring
/-- A value that enters is near, or it ends a witness at j. -/
theorem enters (hΓ : Γ.Ok z) (hE : E j = none) (h0 : ¬ Bad Γ p E) (hp : ∀ x, p' x → p x) (h : Bad Γ p' (E.put j u)) :
    u ∈ near Γ E ∨ (p' j ∧ ∃ W ⊆ entries (E.put j u), Γ.wit () W j) := by
  rcases h with h | ⟨W, hW, x, h, hx⟩
  · exact .inl (mem_union_left _ (new_clash hE (fun c => h0 (.inl c)) h))
  · by_cases e : x = j
    · subst e; exact .inr ⟨hx, W, hW, h⟩
    · exact .inl (mem_union_right _ (new_named hΓ hE hW h (fun s => h0 (.inr ⟨W, s, x, h, hp x hx⟩)) e))
theorem open_of_put {x : C} (h : (Rc.put j u) x = none) : Rc x = none ∧ x ≠ j := by
  by_cases e : x = j
  · subst e; simp [DB.put] at h
  · exact ⟨by simpa [DB.put, e] using h, e⟩
/-- The values with which the database leaves the first set once j is recorded. -/
def gone (Γ : HashChain.Game Unit C V T) (Rc : DB C V) (j : C) (E : DB C V) : Set V :=
  {u | Bad Γ (Rc · = none) (E.put j u) ∧ ¬ Bad Γ (Rc.put j u · = none) (E.put j u)}
theorem gone_empty (hΓ : Γ.Ok z) (hE : E j = none) (h : Bad Γ (Rc · = none) E) : gone Γ Rc j E = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u hu => hu.2 ?_
  rcases h with h | ⟨W, hW, x, h, hx⟩
  · exact Bad.mono (p := fun _ => False) (.inl h) (entries_put hE) nofun
  · obtain ⟨y, hy⟩ := (hΓ.last () W x h).1
    have e : x ≠ j := ne_of_mem hE (hW hy)
    exact .inr ⟨W, hW.trans (entries_put hE), x, h, by simpa [DB.put, e] using hx⟩
variable {c n m : ℕ} {ε : ℝ}
theorem block_all (Rc : DB C V) : block (fun _ => True) Rc = Rc := by funext c; simp [block]
theorem plan_first (hΓ : Γ.Ok z) (hε : 0 ≤ ε) (hz : ∀ r < z.R, z.ε r ≤ ε) (pt : C → Bool) :
    Plan (B := B) (fun _ => True) pt (fun _ => False) c n m (fun Rc => Bad Γ (Rc · = none))
      (√ε + √(((z.R + z.l) * z.ν + 2) * (c + n) * z.γ)) √((z.ν + 1) * (c + n) * z.γ) (fun _ _ _ => 0)
      fun Rc j Ψ => weight Rc j (gone Γ Rc j) Ψ := by
  have g := gamma_nonneg hΓ
  refine ⟨⟨by positivity, by positivity, fun _ _ _ => ⟨le_rfl, weight_nonneg _ _⟩, fun _ _ => weight_zero _⟩,
    not_bad_start hΓ, fun _ _ h => h.elim, fun Rc _ => ?_, fun Rc j Ψ hj hR hA hT _ => ?_⟩
  · rw [block_all]; simpa using rate_bad (p := (Rc · = none)) Rc (c + n) hΓ hε hz
  · have := call_three (Bad Γ (Rc · = none)) (fun v => Bad Γ (Rc.put j v · = none)) Rc j c
      (fun E => {u | Bad Γ (Rc.put j u · = none) (E.put j u)}) (fun _ => ∅) (gone Γ Rc j)
      ((z.ν + 1) * (c + n) * z.γ) 0 hj (by positivity) le_rfl (fun E hE _ hL => ?_) Ψ hA hT
    · simpa using this
    by_cases h : Bad Γ (Rc · = none) E
    · exact .inl ⟨h, fun u => h.mono (entries_put hE) fun _ => id, rfl, gone_empty hΓ hE h⟩
    refine .inr ⟨by simp, Set.disjoint_left.2 fun u a b => b.2 a, by simp, ?_, fun u a => .inl a,
      chance_near hΓ hR hL fun u hu => ?_, chance_empty.le⟩
    · rintro u ((a | a) | a)
      exacts [Bad.mono a Subset.rfl fun x hx => (open_of_put hx).1, a.elim, a.1]
    · exact (enters hΓ hE h (fun x hx => (open_of_put hx).1) hu).resolve_right fun a => (open_of_put a.1).2 rfl
theorem plan_second (hΓ : Γ.Ok z) (hε : 0 ≤ ε) (hz : ∀ r < z.R, z.ε r ≤ ε) :
    Plan (B := B) (fun _ => True) (fun x => (Γ.part () x).isSome) (fun D => Γ.Wins () (entries D)) c n m
      (fun _ => Bad Γ fun _ => True)
      (√ε + √(((z.R + z.l) * z.ν + 2) * (c + n) * z.γ)) √((z.ν + 1) * (c + n) * z.γ)
      (fun Rc j Ψ => ε * (if (Γ.part () j).isSome then nrm Ψ else 0) +
        2 * √ε * if (Γ.part () j).isSome then √(weight Rc j (gone Γ Rc j) Ψ * nrm Ψ) else 0) fun _ _ _ => 0 := by
  have g := gamma_nonneg hΓ
  refine ⟨⟨by positivity, by positivity, fun _ _ Ψ => ⟨?_, le_rfl⟩, fun _ _ => rfl⟩,
    not_bad_start hΓ, fun Rc D h hD => ?_, fun Rc _ => ?_, fun Rc j Ψ hj hR hA hT _ => ?_⟩
  · have := nrm_nonneg Ψ
    split_ifs <;> positivity
  · refine Bad.mono (p := fun _ => True) ?_ (entries_mono hD) fun _ => id
    exact h.elim .inl fun ⟨W, hW, x, h⟩ => .inr ⟨W, hW, x, h, trivial⟩
  · rw [block_all]; simpa using rate_bad (p := fun _ => True) Rc (c + n) hΓ hε hz
  · set e : ℝ := if (Γ.part () j).isSome then ε else 0 with he
    have e0 : 0 ≤ e := by rw [he]; split_ifs; exacts [hε, le_rfl]
    set L : DB C V → Set V := fun E => {u | ¬ Bad Γ (fun _ => True) E ∧ Bad Γ (fun _ => True) (E.put j u) ∧ u ∉ near Γ E}
      with hLd
    have ends : ∀ E u, E j = none → u ∈ L E → ∃ W ⊆ entries (E.put j u), Γ.wit () W j := fun E u hE hu =>
      ((enters hΓ hE hu.1 (fun _ => id) hu.2.1).resolve_left hu.2.2).2
    have wl : weight Rc j L Ψ ≤ weight Rc j (gone Γ Rc j) Ψ := by
      refine weight_mono (fun E hE u hu => And.intro ?_ fun a => ?_) Ψ
      · obtain ⟨W, hW, h⟩ := ends E u hE hu
        exact .inr ⟨W, hW, j, h, hj⟩
      · exact (enters hΓ hE hu.1 (fun _ _ => trivial) a).elim hu.2.2 fun a => (open_of_put a.1).2 rfl
    have := call_three (Bad Γ fun _ => True) (fun _ => Bad Γ fun _ => True) Rc j c
      (fun E => {u | Bad Γ (fun _ => True) (E.put j u) ∧ u ∈ near Γ E}) L (fun _ => ∅)
      ((z.ν + 1) * (c + n) * z.γ) e hj (by positivity) e0 (fun E hE _ hL => ?_) Ψ hA hT
    · rw [weight_empty] at this
      refine this.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_right ?_ _)) _)
      have n0 := nrm_nonneg Ψ
      rw [he]
      split_ifs
      · rw [mul_assoc, Real.sqrt_mul hε, mul_assoc 2]
        gcongr
      · simp
    by_cases h : Bad Γ (fun _ => True) E
    · exact .inl ⟨h, fun u => h.mono (entries_put hE) fun _ => id,
        Set.eq_empty_of_forall_notMem fun u hu => hu.1 h, rfl⟩
    refine .inr ⟨Set.disjoint_left.2 fun u a b => b.2.2 a.2, by simp, by simp, ?_, fun u a => ?_,
      chance_near hΓ hR hL fun u hu => hu.2, le_trans (chance_mono fun u hu => ends E u hE hu)
        (chance_last hΓ hε hz hE fun c => h (.inl c))⟩
    · rintro u ((a | a) | a)
      exacts [a.1, a.2.1, a.elim]
    · by_cases b : u ∈ near Γ E
      exacts [.inl ⟨a, b⟩, .inr ⟨h, a, b⟩]
end LinkRun

open LinkRun
variable {T : Type} {c d n m : ℕ} (t : Run B C V) (ψ : B → ℂ)
theorem link_run (Γ : HashChain.Game Unit C V T) (z : HashChain.Sizes) (ε : ℝ) (hΓ : Γ.Ok z) (hε : 0 ≤ ε)
    (hz : ∀ r < z.R, z.ε r ≤ ε) (hψ : ∑ b, ‖ψ b‖ ^ 2 ≤ 1) (hs : t.Sound fun _ => True)
    (hc : t.Fit (fun x => (Γ.part () x).isSome) (start ψ) c d n m) :
    t.chance ψ (fun D => Γ.Wins () (entries D)) ≤ linkRoot z c d n m ε ^ 2 := by
  have w1 := walk (plan_first hΓ hε hz _) t ψ hs hc
  have w2 := walk (plan_second hΓ hε hz) t ψ hs hc
  obtain ⟨m1, m2⟩ := total_marked t (start ψ) (fun _ => none) hs hc (fun Rc j Ψ => weight Rc j (gone Γ Rc j) Ψ)
    fun _ _ _ => weight_nonneg _ _
  have eA : 2 * (√ε + √(((z.R + z.l) * z.ν + 2) * (c + n) * z.γ)) * √(d * c) + n * √((z.ν + 1) * (c + n) * z.γ) =
      linkGain z c d n ε := by unfold linkGain; ring
  have A0 : 0 ≤ linkGain z c d n ε := by unfold linkGain; positivity
  rw [eA, win_false, total_none, zero_add, Real.sqrt_zero, add_zero] at w1
  rw [eA, total_none, add_zero, total_lin] at w2
  have hM : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  have hN : nrm (start ψ : St B C V) ≤ Fintype.card (C → V) := by
    simp only [nrm, start, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    exact mul_le_of_le_one_right hM.le hψ
  have N0 := nrm_nonneg (start ψ : St B C V)
  unfold Run.chance linkRoot
  generalize linkGain z c d n ε = A at *
  generalize nrm (start ψ : St B C V) = N at *
  have y : √(t.total (fun Rc j Ψ => weight Rc j (gone Γ Rc j) Ψ) (start ψ) (fun _ => none) * (m * N)) ≤ A * √m * N := by
    rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_mul (by positivity)]
    calc _ ≤ A * √N * (√m * √N) := by gcongr
      _ = A * √m * (√N * √N) := by ring
      _ = _ := by rw [Real.mul_self_sqrt N0]
  have k0 : 0 ≤ m * ε + 2 * A * √(m * ε) := by positivity
  have k := (add_le_add (mul_le_mul_of_nonneg_left m1 hε)
    (mul_le_mul_of_nonneg_left (m2.trans y) (show 0 ≤ 2 * √ε by positivity))).trans
    (show _ ≤ (m * ε + 2 * A * √(m * ε)) * N from le_of_eq (by rw [Real.sqrt_mul (by positivity)]; ring))
  have w := (Real.sqrt_le_iff.1 (w2.trans (add_le_add_right (Real.sqrt_le_sqrt k) _))).2
  rw [Real.sqrt_mul k0, ← add_mul, mul_pow, Real.sq_sqrt N0] at w
  rw [div_le_iff₀ hM]
  exact w.trans (mul_le_mul_of_nonneg_left hN (sq_nonneg _))
end Common.Walk
