import SpongeIndiffStatements
/-! The statement of sponge_simulator with the construction, the cost and the bound left open, and variants for which it is false. -/
open Finset Matrix Classical SpongeIndiff SpongeIndiffResults
open QueryEngine (pm UniM)
open QueryEngine.IdealPermModel (Bits)
noncomputable section
namespace SpongeIndiffBroken
/-- Some unitary simulator, with any memory and any access to F, keeps every plan's advantage against the construction f within δ of its cost. -/
def Passes (r c ℓ : ℕ) [NeZero ℓ] (f : Equiv.Perm (Bits r × Bits c) → Str (Bits r) ℓ → Bits r)
    (cost : ∀ {W}, Query W (Bits r) (Bits c) ℓ → ℕ) (δ : ℕ → ℝ) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (m : M) (S : (Str (Bits r) ℓ → Bits r) → Addr (Bits r) (Bits c) → Matrix (_ × M) (_ × M) ℂ),
    (∀ F q, UniM (S F q)) ∧ ∀ (W : Type) [Fintype W] (p : Plan (Regs W (Bits r) (Bits c) ℓ) (Query W (Bits r) (Bits c) ℓ)) i, nm i = 1 →
      ∀ E, |pr (world p i f perm ()) E - pr (world p i (fun F => F) S m) E| ≤ δ (p.cost cost)

variable {r c ℓ : ℕ}
/-- The sponge passes, by sponge_simulator. -/
theorem sponge_passes [NeZero ℓ] (c1 : 1 ≤ c) : Passes r c ℓ sponge Query.cost (delta 22 r c) := by
  obtain ⟨K, O, _, _, k, o, name, V, u, -, -, h⟩ := sponge_simulator (r := r) (ℓ := ℓ) c1
  have a : ∀ F q, UniM (query (C := Bits c) F (name q)) := fun F q => QueryEngine.pm_uni fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e => by
    obtain ⟨rfl, rfl, rfl, e⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
    rw [add_right_cancel e]
  have m := @QueryEngine.IdealPermModel.RegisterAdd.mul ((Bits r × Bits c) × K × O × Bits r) _
  exact ⟨_, inferInstance, (k, o, 0), _, fun F q => m (m (a F q) (u q)) (a F q), fun W _ p i hi E => (((h W p i hi).1 22 (.inl rfl)).2 E).2⟩

/-- Add the hashes of w and w' to the first output. -/
def both [NeZero ℓ] (w w' : Str (Bits r) ℓ) : Plan (Regs Unit (Bits r) (Bits c) ℓ) (Query Unit (Bits r) (Bits c) ℓ) :=
  .ask (.cons w.1.length (fun _ => w) (fun _ => le_rfl) fun _ i => decide (i.1 + 1 = w.1.length)) <|
  .ask (.cons w'.1.length (fun _ => w') (fun _ => le_rfl) fun _ i => decide (i.1 + 1 = w'.1.length)) .stop

theorem pre_full (w : Str (Bits r) ℓ) {i : ℕ} (h : i + 1 = w.1.length) : w.pre i = w :=
  Subtype.ext (by simp [Str.pre, h])

theorem sum_sel (g : Str (Bits r) ℓ → Bits r) (w : Str (Bits r) ℓ) :
    ∑ i : Fin ℓ, (if decide (i.1 + 1 = w.1.length) = true ∧ i.1 < w.1.length then g (w.pre i) else 0) = g w := by
  have p := List.length_pos_iff.2 w.2.1
  have q := w.2.2
  rw [sum_eq_single ⟨w.1.length - 1, by omega⟩ (fun i _ n => if_neg fun h => n (Fin.ext (by have := of_decide_eq_true h.1; simp only; omega)))
    (by simp), if_pos ⟨decide_eq_true (by simp only; omega), by simp only; omega⟩, pre_full w (by simp only; omega)]

/-- The plan ends with outputs that add up to 0 exactly when the two hashes agree. -/
theorem pr_both [NeZero ℓ] {Ω M : Type} [Fintype Ω] [Fintype M] (w w' : Str (Bits r) ℓ) (f : Ω → Str (Bits r) ℓ → Bits r) S (m : M) :
    pr (world (both (c := c) w w') start f S m) (fun a => ∑ i, a.2.2 i = 0) = (∑ ω, if f ω w = f ω w' then (1 : ℝ) else 0) / Fintype.card Ω := by
  have s : (fun x : Regs Unit (Bits r) (Bits c) ℓ × M => if x.2 = m then start x.1 else 0) = dirac (((), 0, 0), m) :=
    funext fun x => by by_cases a : x.2 = m <;> simp [start, dirac, Prod.ext_iff, a]
  simp only [world, both, Plan.state, Query.mat, s, pm_pt, pr_dens]
  refine congrArg (· / _) (sum_congr rfl fun ω _ => ?_)
  rw [sum_pt fun x : Regs Unit (Bits r) (Bits c) ℓ × M => ∑ i, x.1.2.2 i = 0]
  simp only [addF, Pi.zero_apply, zero_add, sum_add_distrib, sum_sel]
  congr 1
  exact propext ⟨fun h => by rw [← add_zero (f ω w), ← ZModModule.add_self (f ω w'), ← add_assoc, h, zero_add],
    fun h => h ▸ ZModModule.add_self _⟩

/-- A construction that always gives two strings the same hash fails every bound below 1 - 2^-r at the cost of two queries, whatever the simulator. -/
theorem collision_fails [NeZero ℓ] {f : Equiv.Perm (Bits r × Bits c) → Str (Bits r) ℓ → Bits r} {cost : ∀ {W}, Query W (Bits r) (Bits c) ℓ → ℕ} {δ}
    {w w' : Str (Bits r) ℓ} (ne : w' ≠ w) (same : ∀ π, f π w = f π w') (small : δ ((both w w').cost cost) < 1 - 1 / 2 ^ r) : ¬ Passes r c ℓ f cost δ := by
  rintro ⟨M, _, m, S, -, h⟩
  have := h Unit (both w w') start start_unit fun a => ∑ i, a.2.2 i = 0
  rw [pr_both, pr_both, guess w _ (fun F => F w') (fun _ => Iff.rfl) fun F x => by simp [Pi.single_eq_of_ne ne], div_right_comm,
    div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at this
  simp only [same, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  rw [div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at this
  have := (le_abs_self _).trans this
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at this
  linarith

/-- The string of the blocks a and b. -/
def pair (a b : Bits r) : Str (Bits r) (ℓ + 2) := ⟨[b, a], by simp, by simp⟩
theorem pair_cost (a b a' b' : Bits r) : (both (c := c) (ℓ := ℓ + 2) (pair a b) (pair a' b')).cost Query.cost = 6 := rfl
theorem pair_ne {a b a' b' : Bits r} (h : a ≠ a') : (pair a b : Str _ (ℓ + 2)) ≠ pair a' b' := fun e => by
  have := congrArg (·.1) e; simp [pair, h] at this

/-- The blocks are added up, and the permutation is applied once. -/
def once (π : Equiv.Perm (Bits r × Bits c)) (w : Str (Bits r) ℓ) : Bits r := (π (w.1.sum, 0)).1
/-- Each block replaces the outer part, and the inner part is cleared. -/
def forget (π : Equiv.Perm (Bits r × Bits c)) (w : Str (Bits r) ℓ) : Bits r := (w.1.foldr (fun m _ => π (m, 0)) 0).1
/-- The last block is not absorbed. -/
def early (π : Equiv.Perm (Bits r × Bits c)) (w : Str (Bits r) ℓ) : Bits r := (π (absorb π w.1.tail)).1

variable {δ : ℕ → ℝ} (small : δ 6 < 1 - 1 / 2 ^ r) {a : Bits r} (a0 : a ≠ 0)
include small a0
theorem once_fails : ¬ Passes r c (ℓ + 2) once Query.cost δ :=
  collision_fails (w := pair 0 a) (pair_ne a0 (b := 0)) (fun π => by simp [once, pair]) small
theorem forget_fails : ¬ Passes r c (ℓ + 2) forget Query.cost δ :=
  collision_fails (w := pair 0 0) (pair_ne a0 (b := 0)) (fun π => rfl) small
theorem early_fails : ¬ Passes r c (ℓ + 2) early Query.cost δ :=
  collision_fails (w := pair 0 0) (w' := pair 0 a) (fun e => by have := congrArg (·.1) e; simp [pair, a0] at this) (fun π => rfl) small
omit small a0

theorem absorb_zeros (π : Equiv.Perm (Bits r × Bits c)) : ∀ k, absorb π (List.replicate k 0) = (π ^ k) 0
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, absorb, absorb_zeros π k, pow_succ', Equiv.Perm.mul_apply, Prod.mk_zero_zero, add_zero]
/-- If a construction query costs 1 at any length, the sponge itself fails once the cap is above (2^(r+c))!: zero blocks bring the state back. -/
theorem flat_cost_fails [NeZero ℓ] (long : (2 ^ (r + c)).factorial < ℓ) (small : δ 2 < 1 - 1 / 2 ^ r) :
    ¬ Passes r c ℓ sponge (fun _ => 1) δ := by
  have n : Fintype.card (Equiv.Perm (Bits r × Bits c)) = (2 ^ (r + c)).factorial := by simp [Fintype.card_perm, pow_add]
  refine collision_fails (w := .one 0) (w' := ⟨List.replicate ((2 ^ (r + c)).factorial + 1) 0, by simp, by simpa using long⟩)
    (fun e => ?_) (fun π => ?_) small
  · simpa [Str.one, Nat.factorial_ne_zero] using congrArg (·.1.length) e
  · simp only [sponge]; rw [absorb_zeros, pow_succ, ← n, pow_card_eq_one, one_mul]; simp [Str.one, absorb, Prod.mk_zero_zero]

/-- The bound cannot go below 2^-c - 2^-r at cost 4. -/
theorem capacity_term_fails (small : δ 4 < 1 / 2 ^ c - 1 / 2 ^ r) : ¬ Passes r c (ℓ + 2) sponge Query.cost δ := by
  rintro ⟨M, _, m, S, -, h⟩
  obtain ⟨A, E, k, a, b⟩ := capacity_needed (r := r) (c := c) (ℓ := ℓ) (fun F ad => atAddr ad (S F)) m
  have := (le_abs_self _).trans (h _ (.ofList A.prog A.uni) A.init A.unit E)
  rw [← (world_ofList A).1, ← (world_ofList A).2.2, ofList_cost, b] at this
  change _ ≤ δ A.cost at this
  rw [k] at this
  linarith

/-- Ask for the inverse of 0, then for the hash of its outer part. -/
def invert [NeZero ℓ] : Plan (Regs (Bits r) (Bits r) (Bits c) ℓ) (Query (Bits r) (Bits r) (Bits c) ℓ) :=
  .ofList [(.prim fun _ => some (true, 0), pm fun a => (a.1 + a.2.1.1, a.2)), (.cons 1 .one (fun _ => le_rfl) fun _ _ => true, pm fun a => a)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨QueryEngine.pm_uni fun ⟨_, _⟩ ⟨_, _⟩ h => by obtain ⟨a, rfl⟩ := Prod.mk.inj h; exact Prod.ext (add_right_cancel a) rfl,
      QueryEngine.pm_uni fun _ _ h => h⟩)

theorem pr_invert [NeZero ℓ] {Ω M : Type} [Fintype Ω] [Fintype M] (f : Ω → Str (Bits r) ℓ → Bits r)
    (S : Ω → Addr (Bits r) (Bits c) → Matrix (_ × M) (_ × M) ℂ) (m : M) :
    pr (world (invert (c := c)) (dirac (0, 0, 0)) f S m) (fun a => a.2.2 0 = 0) =
      (∑ ω, ∑ x : (Bits r × Bits c) × M, if f ω (.one x.1.1) = 0 then ‖S ω (some (true, 0)) x (0, m)‖ ^ 2 else 0) / Fintype.card Ω := by
  have s : (fun x : Regs (Bits r) (Bits r) (Bits c) ℓ × M => if x.2 = m then dirac (0, 0, 0) x.1 else 0) = dirac ((0, 0, 0), m) :=
    funext fun ⟨y, n⟩ => by by_cases a : n = m <;> simp [dirac, a]
  have l : ∀ σ : Regs (Bits r) (Bits r) (Bits c) ℓ → _, lft (pm σ) = pm fun x : _ × M => (σ x.1, x.2) := fun σ => by
    ext x y; simp only [lft, pm, of_apply, Prod.ext_iff (x := x), ← ite_and, and_comm]; congr
  rw [world, invert, ofList_state f fun ω ad => atAddr ad (S ω)]
  simp only [run, Query.mat, s, lft_id, pr_dens]
  refine congrArg (· / _) (sum_congr rfl fun ω _ => ?_)
  have i1 : Function.Injective fun x : Regs (Bits r) (Bits r) (Bits c) ℓ × M => (addF (f ω) .one (fun _ _ => true) x.1, x.2) :=
    fun ⟨⟨_, _, d⟩, _⟩ ⟨⟨_, _, d'⟩, _⟩ h => by
      obtain ⟨h, rfl⟩ := Prod.mk.inj h; obtain ⟨rfl, h⟩ := Prod.mk.inj h; obtain ⟨rfl, h⟩ := Prod.mk.inj h
      rw [show d = d' from funext fun i => add_right_cancel (congrFun h i)]
  have i2 : Function.Injective fun x : Regs (Bits r) (Bits r) (Bits c) ℓ × M => ((x.1.1 + x.1.2.1.1, x.1.2), x.2) := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by
    obtain ⟨h, rfl⟩ := Prod.mk.inj h; obtain ⟨a, rfl⟩ := Prod.mk.inj h; exact Prod.ext (Prod.ext (add_right_cancel a) rfl) rfl
  rw [sum_pm i1 fun x => x.1.2.2 0 = 0, l]
  refine (sum_pm i2 (fun x => (addF (f ω) .one (fun _ _ => true) x.1).2.2 0 = 0) _).trans ?_
  simp only [Fintype.sum_prod_type (α₁ := Regs _ _ _ _), Fintype.sum_prod_type (α₁ := Bits r) (α₂ := _ × (Fin ℓ → _)),
    Fintype.sum_prod_type (α₁ := Bits r × Bits c)]
  have v : ∀ w z y n, (atAddr (fun _ : Bits r => some (true, 0)) (S ω) *ᵥ dirac ((0, 0, 0), m)) ((w, z, y), n) =
      if w = 0 ∧ y = (0 : Fin ℓ → Bits r) then S ω (some (true, 0)) (z, n) (0, m) else 0 := fun w z y n => by
    rw [mulVec, dotProduct, sum_eq_single ((0, 0, 0), m) (fun y _ n => by simp [dirac, n]) (by simp)]; simp [atAddr, dirac]
  have e : ∀ a : Regs (Bits r) (Bits r) (Bits c) ℓ, (addF (f ω) .one (fun _ _ => true) a).2.2 0 = a.2.2 0 + f ω (.one a.1) := fun a => by
    simp only [addF]; rw [if_pos ⟨trivial, Nat.one_pos⟩]; rfl
  simp only [v, e]
  rw [sum_eq_single 0 (fun w _ n => by simp [n]) (by simp)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single 0 (fun w _ n => by simp [n]) (by simp)]
  exact sum_congr rfl fun n _ => by simp

/-- At least a quarter of all functions take no single block to 0. -/
theorem no_zero [NeZero ℓ] (r0 : 0 < r) : (Fintype.card (Str (Bits r) ℓ → Bits r) : ℝ) / 4 ≤
    ∑ F : Str (Bits r) ℓ → Bits r, if ∀ m, F (.one m) ≠ 0 then 1 else 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero r0.ne'
  set T : Finset (Str (Bits (r + 1)) ℓ) := univ.image .one
  have N : (Fintype.card (Bits (r + 1)) : ℝ) = 2 ^ (r + 1) := by simp
  have e : (univ.filter fun F : Str (Bits (r + 1)) ℓ → Bits (r + 1) => ∀ m, F (.one m) ≠ 0) = Fintype.piFinset fun w => if w ∈ T then univ.erase 0 else univ := by
    ext F; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h w => by split_ifs with t; exacts [by obtain ⟨m, -, rfl⟩ := mem_image.1 t; simp [h m], mem_univ _],
      fun h m => by simpa [T] using h (.one m)⟩
  have p : ∀ w, (((if w ∈ T then univ.erase 0 else univ : Finset (Bits (r + 1))).card : ℕ) : ℝ) = 2 ^ (r + 1) * if w ∈ T then 1 - 1 / 2 ^ (r + 1) else 1 := fun w => by
    split_ifs
    · rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_pred Fintype.card_pos, N]; field_simp
    · rw [card_univ, N, mul_one]
  have h : (1 : ℝ) / 2 ^ (r + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
  have b := one_add_mul_le_pow (a := -(1 / 2 ^ (r + 1) : ℝ)) (by linarith) (2 ^ r)
  rw [show 1 + ((2 ^ r : ℕ) : ℝ) * -(1 / 2 ^ (r + 1)) = 1 / 2 by push_cast; field_simp; ring, ← sub_eq_add_neg] at b
  rw [sum_boole, e, Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun w _ => p w, prod_mul_distrib, prod_const, prod_ite_mem, univ_inter, prod_const,
    Fintype.card_fun, Nat.cast_pow, N, card_univ, div_eq_mul_one_div]
  gcongr
  calc (1 : ℝ) / 4 = 1 / 2 * (1 / 2) := by norm_num
    _ ≤ (1 - 1 / 2 ^ (r + 1)) ^ (2 ^ r + 2 ^ r) := by rw [pow_add]; gcongr
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by simp) (card_image_le.trans (by simp [pow_succ, mul_two]))

/-- With no capacity, an inverse query finds a block that hashes to 0. No simulator answers it with an error below 1/4, even at a cap of one block. -/
theorem inverse_query_fails [NeZero ℓ] (r0 : 0 < r) (small : δ 2 < 1 / 4) : ¬ Passes r 0 ℓ sponge Query.cost δ := by
  rintro ⟨M, _, m, S, u, h⟩
  have := (le_abs_self _).trans (h _ invert (dirac (0, 0, 0)) (by rw [← sq_eq_sq₀ (nm0 _) one_pos.le, nm_sq, one_pow]; exact (sum_pt (fun _ => True) _).trans (if_pos trivial)) fun a => a.2.2 0 = 0)
  have a : ∀ π : Equiv.Perm (Bits r × Bits 0), ∑ x : _ × Unit, (if sponge (ℓ := ℓ) π (.one x.1.1) = 0 then ‖perm π (some (true, 0)) x (0, ())‖ ^ 2 else 0) = 1 := fun π => by
    have : sponge (ℓ := ℓ) π (.one (π.symm 0).1) = 0 := by
      have e : (0 : Bits r × Bits 0) + ((π.symm 0).1, 0) = π.symm 0 := Prod.ext (zero_add _) (Subsingleton.elim _ _)
      exact congrArg Prod.fst ((congrArg π e).trans (π.apply_symm_apply 0))
    rw [sum_eq_single (π.symm 0, ()) (fun x _ n => by simp [perm, pm, ans, n]) (by simp)]
    simp [perm, pm, ans, this]
  have b : ∀ F : Str (Bits r) ℓ → Bits r, ∑ x : _ × M, (if F (.one x.1.1) = 0 then ‖S F (some (true, 0)) x (0, m)‖ ^ 2 else 0)
      ≤ 1 - if ∀ m, F (.one m) ≠ 0 then 1 else 0 := fun F => by
    split_ifs with z
    · simp [z]
    have := congrArg Complex.re (congrFun (congrFun (u F (some (true, 0))).1 (0, m)) (0, m))
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re,
      one_apply_eq, Complex.one_re] at this
    rw [sub_zero, ← this]
    exact sum_le_sum fun x _ => by split_ifs; exacts [le_rfl, by positivity]
  have n : (0 : ℝ) < Fintype.card (Str (Bits r) ℓ → Bits r) := Nat.cast_pos.2 Fintype.card_pos
  have d := (div_le_iff₀ n).2 (show _ ≤ 3 / 4 * _ from (sum_le_sum (s := univ) fun F _ => b F).trans (by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; linarith [no_zero (ℓ := ℓ) r0]))
  rw [pr_invert, pr_invert, sum_congr rfl fun π _ => a π, sum_const, card_univ, nsmul_eq_mul, mul_one,
    div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at this
  change _ ≤ δ 2 at this
  linarith

/-- At the sizes of SHAKE256, the sponge passes with the bound of Theorem 1, and every variant fails, the flat cost only for a very large cap. -/
theorem shake256_variants : Passes 1088 512 (ℓ + 2) sponge Query.cost (delta 22 1088 512) ∧
    ¬ Passes 1088 512 (ℓ + 2) once Query.cost (delta 22 1088 512) ∧
    ¬ Passes 1088 512 (ℓ + 2) forget Query.cost (delta 22 1088 512) ∧
    ¬ Passes 1088 512 (ℓ + 2) early Query.cost (delta 22 1088 512) ∧
    ¬ Passes 1088 512 (ℓ + 2) sponge Query.cost (delta 0 1088 512) ∧
    ((2 ^ (1088 + 512)).factorial < ℓ + 2 → ¬ Passes 1088 512 (ℓ + 2) sponge (fun _ => 1) (delta 22 1088 512)) := by
  have mono : ∀ s ≤ 2 ^ 128, delta 22 1088 512 s < 1 - 1 / 2 ^ 1088 := fun s h => by
    have a : delta 22 1088 512 s ≤ delta 22 1088 512 (2 ^ 128) := by unfold delta; gcongr
    have b : (1 : ℝ) / 2 ^ 1088 ≤ 1 / 2 ^ 1 := by gcongr <;> norm_num
    have d := shake256_bound.2.2.1
    generalize (1 : ℝ) / 2 ^ 1088 = x at *
    generalize delta 22 1088 512 (2 ^ 128) = y at *
    linarith
  have one : (fun _ => 1 : Bits 1088) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  exact ⟨sponge_passes (by norm_num), once_fails (mono 6 (by norm_num)) one, forget_fails (mono 6 (by norm_num)) one,
    early_fails (mono 6 (by norm_num)) one, capacity_term_fails shake256_bound.2.2.2, fun h => flat_cost_fails h (mono 2 (by norm_num))⟩
end SpongeIndiffBroken
#print axioms SpongeIndiffBroken.sponge_passes
#print axioms SpongeIndiffBroken.collision_fails
#print axioms SpongeIndiffBroken.inverse_query_fails
#print axioms SpongeIndiffBroken.shake256_variants
