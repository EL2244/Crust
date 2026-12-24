import Refine.Nilas.Proof.Game.Blocks
/-! # The crate's draws, read as the sampler of specs/nilas.md reads them -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Common Rust nilas Function
open ShortLived.Draw (num signed pair)

theorem thresholds_eq : thresholds = ShortLived.Draw.thresholds := rfl
theorem base_eq (u : ℕ) : base u = signed u := by
  have : ShortLived.Draw.size (u / 2) = (thresholds.filter fun c => decide (u / 2 < c)).length := by
    have e : thresholds = (List.range 143).map fun i => ShortLived.Draw.thresholds.getD i 0 := by decide +kernel
    rw [e, List.filter_map, List.length_map]; rfl
  simp only [base, signed, this]
theorem number_ofFn {n : ℕ} (v : Fin n → Fin 256) : number (List.ofFn v) = ∑ i, (v i).val * 256 ^ i.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, number_cons, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
theorem word_first (s : ℕ → Fin 256) {n a : ℕ} (h : a + 16 ≤ n) : word128 (first s n) a = num fun b => s (a + b) := by
  rw [word128, num, ← number_ofFn]
  refine congrArg number (List.ext_getElem (by simp [first]; omega) fun i h1 h2 => ?_)
  simp only [first, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
theorem getD_first (s : ℕ → Fin 256) {n j : ℕ} (h : j < n) : (first s n).getD j 0 = s j := by
  simp [first, List.getD_eq_getElem?_getD, h]

/-- The weights of a Rust row are those of the row of specs/nilas.md. -/
theorem weights_of {w : Std.Array I32 6#usize} {ws : List ℕ} (h : inUse w = ws.map (↑)) :
    used (weights w) = ws.length ∧ ws.length ≤ 6 ∧
      ∀ m : Fin ws.length, weights w ⟨m.val % 6, Nat.mod_lt _ (by norm_num)⟩ = (ws.get m : ℤ) := by
  have len : w.val.length = 6 := w.property
  have e : List.ofFn (weights w) = w.val.map (·.val) :=
    List.ext_getElem (by simp [len]) fun i h1 h2 => by
      have : i < w.val.length := by simpa using h2
      rw [List.getElem_ofFn, List.getElem_map, weights, getElem!_pos w.val i this]
  have pre : ws.map (↑) <+: w.val.map (·.val) := h ▸ List.takeWhile_prefix _
  have le : ws.length ≤ 6 := by simpa [len] using pre.length_le
  refine ⟨by rw [used, e]; exact (congrArg List.length h).trans (List.length_map _), le, fun m => ?_⟩
  have hm : m.val < 6 := m.isLt.trans_le le
  have := pre.getElem (i := m.val) (by simp)
  have hw : m.val < w.val.length := by omega
  simp only [List.getElem_map] at this
  simp only [weights, Nat.mod_eq_of_lt hm, List.get_eq_getElem, this, getElem!_pos w.val m.val hw]
theorem drawnVec_first {w : Std.Array I32 6#usize} {ws : List ℕ} (h : inUse w = ws.map (↑)) (s : ℕ → Fin 256) {n a N : ℕ}
    (hN : a + 4096 * ws.length * n ≤ N) : drawnVec n (weights w) (first s N) a =
      fun i => coef ws fun m b => s (place a ws.length i.val m b) := by
  obtain ⟨hu, -, hw⟩ := weights_of h
  funext i
  rw [drawnVec, drawn, hu, Finset.sum_range, coef]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := place_lt (a := a) i.isLt m.isLt (show 15 < 16 by norm_num)
  rw [hw, base_eq, word_first s (by unfold place at this; omega)]
  rfl

/-- The share, the opening and the hedge that fresh bytes give under a row. -/
def shareOf (row : ShortLived.Row) (D : Fresh) : Common.Pair × Seed × Dig :=
  ((fun i => coef row.s1 fun m b => stream D (place 112 row.s1.length i.val m b),
    fun i => coef row.s2 fun m b => stream D (place (112 + 4096 * row.s1.length * 5) row.s2.length i.val m b)),
    fun j => stream D j, fun j => stream D (48 + j))
/-- The nonce and the opening that fresh bytes give under a row. -/
def nonceOf (row : ShortLived.Row) (D : Fresh) : Common.Pair × Seed :=
  ((fun i => coef row.y1 fun m b => stream D (place 48 row.y1.length i.val m b),
    fun i => coef row.y2 fun m b => stream D (place (48 + 4096 * row.y1.length * 5) row.y2.length i.val m b)),
    fun j => stream D j)
theorem drawing_draw (O : Oracles) (seed : Dig) (D : Fresh) {l : Bytes} (h : l = label "nilas/draw-share" ∨ l = label "nilas/draw-nonce")
    (x y z : Bytes) : (drawing O seed D).g l (List.ofFn seed ++ x ++ y ++ z) = stream D := by
  unfold drawing stream
  exact if_pos ⟨h, by rw [List.append_assoc, List.append_assoc]; exact List.prefix_append _ _⟩
attribute [local irreducible] stream
variable {w : params.Row} {row : ShortLived.Row}
theorem shareDraw_drawing (h : RowIs w row) (O : Oracles) (D : Fresh) (seed lasting hl i) :
    shareDraw (drawing O seed D) w (List.ofFn seed) lasting hl i = shareOf row D := by
  obtain ⟨-, h1, h2, -⟩ := h
  have e := drawing_draw O seed D (.inl rfl)
  simp only [shareDraw, e, (weights_of h1).1, (weights_of h2).1]
  rw [drawnVec_first h1 _ (by omega), drawnVec_first h2 _ le_rfl]
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · exact getD_first _ (by have := j.isLt; omega)
  · exact getD_first _ (by have := j.isLt; omega)
theorem nonceDraw_drawing (h : RowIs w row) (O : Oracles) (D : Fresh) (seed hedge kid made) :
    nonceDraw (drawing O seed D) w (List.ofFn seed) hedge kid made = nonceOf row D := by
  obtain ⟨-, -, -, h1, h2, -⟩ := h
  have e := drawing_draw O seed D (.inr rfl)
  simp only [nonceDraw, e, (weights_of h1).1, (weights_of h2).1]
  rw [drawnVec_first h1 _ (by omega), drawnVec_first h2 _ le_rfl]
  exact Prod.ext rfl (funext fun j => getD_first _ (by have := j.isLt; omega))

theorem pair_bind {α : Type} (ws ws' : List ℕ) (f : Common.Pair → PMF α) : (pair ws ws').bind f =
    (each _ fun _ => ShortLived.Draw.value ws).bind fun s => (each _ fun _ => ShortLived.Draw.value ws').bind fun s' => f (s, s') := by
  show (PMF.bind _ fun s => PMF.bind _ fun s' => PMF.pure (s, s')).bind f = _
  simp only [PMF.bind_bind, PMF.pure_bind]
theorem head_law : (unif (Fin 112 → Fin 256)).map (fun v => ((fun j => v ⟨j.val, by have := j.isLt; omega⟩ : Seed),
    (fun j => v ⟨48 + j.val, by have := j.isLt; omega⟩ : Dig))) = (unif Seed).bind fun op => (unif Dig).map (op, ·) := by
  rw [← unif_prod, ← unif_map_equiv ((Equiv.arrowCongr (finSumFinEquiv (m := 48) (n := 64)).symm (.refl (Fin 256))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _))]
  rfl
theorem shareOf_law (h : RowIs w row) : (unif Fresh).map (shareOf row) =
    row.share.bind fun s => (unif Seed).bind fun op => (unif Dig).map fun hedge => (s, op, hedge) := by
  have h1 := (weights_of h.2.1).2.1
  have h2 := (weights_of h.2.2.1).2.1
  have e := congrArg (PMF.map fun u : Common.Pair × (Fin 112 → Fin 256) => (u.1,
    ((fun j => u.2 ⟨j.val, by have := j.isLt; omega⟩ : Seed), (fun j => u.2 ⟨48 + j.val, by have := j.isLt; omega⟩ : Dig))))
    (blocks_law (N := 270448) (a := 112) 5 6 row.s1 row.s2 h1 h2 (by omega))
  rw [PMF.map_comp] at e
  refine Eq.trans e ?_
  rw [ShortLived.Row.share, pair_bind, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [PMF.map_bind]
  refine congrArg _ (funext fun s' => ?_)
  have := congrArg (PMF.map fun x : Seed × Dig => ((s, s'), x)) head_law
  rw [PMF.map_comp, PMF.map_bind] at this
  simp only [PMF.map_comp] at this ⊢
  exact this
theorem nonceOf_law (h : RowIs w row) : (unif Fresh).map (nonceOf row) =
    row.nonce.bind fun y => (unif Seed).map fun op => (y, op) := by
  have h1 := (weights_of h.2.2.2.1).2.1
  have h2 := (weights_of h.2.2.2.2.1).2.1
  rw [ShortLived.Row.nonce, pair_bind]
  exact blocks_law (N := 270448) (a := 48) 5 6 row.y1 row.y2 h1 h2 (by omega)

/-! ## The draws as the reduction reads them -/
theorem drawnVec_list {ws : List ℕ} (hu : used (fun m => (ws.getD m 0 : ℤ)) = ws.length) (h6 : ws.length ≤ 6) (D : Fresh)
    {n a : ℕ} (hN : a + 4096 * ws.length * n ≤ 270448) : drawnVec n (fun m => (ws.getD m 0 : ℤ)) (List.ofFn D) a =
      fun i => coef ws fun m b => stream D (place a ws.length i.val m b) := by
  have e : List.ofFn D = first (stream D) 270448 := congrArg List.ofFn (funext fun i => (stream_of_lt D i.isLt).symm)
  funext i
  rw [drawnVec, drawn, hu, Finset.sum_range, coef, e]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := place_lt (a := a) i.isLt m.isLt (show 15 < 16 by norm_num)
  have hm : m.val % 6 = m.val := Nat.mod_eq_of_lt (m.isLt.trans_le h6)
  rw [base_eq, word_first _ (by unfold place at this; omega)]
  simp only [hm, List.getD_eq_getElem _ _ m.isLt]
  rfl
theorem rows_used : ∀ w ∈ ShortLived.rows, ∀ ws ∈ [w.s1, w.s2, w.y1, w.y2],
    used (fun m => (ws.getD m 0 : ℤ)) = ws.length ∧ ws.length ≤ 6 := by decide
theorem fix_stream {N : ℕ} (D : Fin N → Fin 256) : fix 48 (List.ofFn D) = fun j : Fin 48 => stream D j := by unfold stream; rfl
theorem shareFrom_eq {Y : Setting} (ok : Y.Ok) (D : Fresh) : Y.shareFrom D = ((shareOf Y.row D).1, (shareOf Y.row D).2.1) := by
  have h := rows_used _ (List.mem_of_find?_eq_some ok)
  obtain ⟨h1, l1⟩ := h Y.row.s1 (by simp)
  obtain ⟨h2, l2⟩ := h Y.row.s2 (by simp)
  simp only [drawnFrom]
  rw [drawnVec_list h1 l1 D (by omega), drawnVec_list h2 l2 D (by omega), fix_stream]; rfl
theorem nonceFrom_eq {Y : Setting} (ok : Y.Ok) (D : Fresh) : Y.nonceFrom D = nonceOf Y.row D := by
  have h := rows_used _ (List.mem_of_find?_eq_some ok)
  obtain ⟨h1, l1⟩ := h Y.row.y1 (by simp)
  obtain ⟨h2, l2⟩ := h Y.row.y2 (by simp)
  simp only [drawnFrom]
  rw [drawnVec_list h1 l1 D (by omega), drawnVec_list h2 l2 D (by omega), fix_stream]; rfl
theorem shareFrom_law {Y : Setting} (ok : Y.Ok) (h : RowIs w Y.row) : (unif Fresh).map Y.shareFrom =
    Y.row.share.bind fun s => (unif Seed).map fun op => (s, op) := by
  have e := congrArg (PMF.map fun d : Common.Pair × Seed × Dig => (d.1, d.2.1)) (shareOf_law h)
  rw [PMF.map_comp] at e
  refine (congrArg (PMF.map · _) (funext (shareFrom_eq ok))).trans (e.trans ?_)
  simp only [PMF.map_bind, PMF.map_comp]
  have one : ∀ {α β : Type} (p : PMF α) (f : α → β) (b : β), (∀ x, f x = b) → p.map f = PMF.pure b := fun p f b h => by
    rw [show f = fun _ => b from funext h]; exact PMF.map_const p b
  exact congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun op => one _ _ _ fun _ => rfl))

section Keeping
variable {α β : Type} [Fintype α] (f : α → β)
open Classical in
theorem mem_keeping {π : Equiv.Perm α} (h : π ∈ (keeping f).support) (x : α) : f (π x) = f x := by
  exact (Finset.mem_filter.1 ((PMF.mem_support_uniformOfFinset_iff _ _).1 h)).2 x
open Classical in
theorem keeping_mul {σ : Equiv.Perm α} (h : ∀ x, f (σ x) = f x) : (keeping f).map (· * σ) = keeping f := by
  ext π
  rw [PMF.map_apply, tsum_eq_single (π * σ⁻¹) fun τ hτ => by
    rw [if_neg fun e => hτ (by rw [e, mul_inv_cancel_right])], if_pos (inv_mul_cancel_right ..).symm]
  have : (∀ x, f ((π * σ⁻¹) x) = f x) ↔ ∀ x, f (π x) = f x :=
    ⟨fun k x => by simpa [h] using k (σ x), fun k x => by
      rw [Equiv.Perm.mul_apply, k, ← h]; simp⟩
  refine (PMF.uniformOfFinset_apply _ _).trans (Eq.trans ?_ (PMF.uniformOfFinset_apply _ _).symm)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, this]
variable [Nonempty α]
open Classical in
/-- A uniform value, read back through a permutation that keeps it, gives a uniform point. -/
theorem keeping_law : ((keeping f).bind fun π => (unif α).map fun x => π (invFun f (f x))) = unif α := by
  have one (x : α) : (keeping f).map (fun π => π (invFun f (f x))) = (keeping f).map fun π => π x := by
    have k := keeping_mul f (σ := Equiv.swap x (invFun f (f x))) fun y => by
      have e : f (invFun f (f x)) = f x := invFun_eq ⟨x, rfl⟩
      rcases eq_or_ne y x with rfl | h1
      · rw [Equiv.swap_apply_left, e]
      rcases eq_or_ne y (invFun f (f x)) with rfl | h2
      · rw [Equiv.swap_apply_right, e]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    nth_rewrite 1 [← k]
    rw [PMF.map_comp]
    refine congrArg (PMF.map · (keeping f)) (funext fun π => ?_)
    simp
  calc _ = (unif α).bind fun x => (keeping f).map fun π => π (invFun f (f x)) := PMF.bind_comm ..
    _ = (keeping f).bind fun π => (unif α).map π := by simp only [one]; exact PMF.bind_comm ..
    _ = _ := by simp only [unif_map_equiv]; exact PMF.bind_const ..
/-- A uniform point on one side, and on the other a permutation and the value at a uniform point. -/
theorem coupled_keeping {γ δ : Type} {R : γ → δ → Prop} {F : α → PMF γ} {G : Equiv.Perm α → β → PMF δ}
    (h : ∀ π x, π (invFun f (f x)) = x → Coupled R 1 0 (F x) (G π (f x))) :
    Coupled R 1 0 ((unif α).bind F) ((keeping f).bind fun π => ((unif α).map f).bind (G π)) := by
  intro φ φ' h1 hφ
  rw [one_mul, add_zero]
  nth_rewrite 1 [← keeping_law f]
  simp only [mean_bind, mean_map]
  refine mean_mono _ fun π hπ => mean_mono _ fun x _ => ?_
  have e : f (π (invFun f (f x))) = f x := (mem_keeping f hπ _).trans (invFun_eq ⟨x, rfl⟩)
  simpa [e] using h π (π (invFun f (f x))) (by rw [e]) φ φ' h1 hφ
end Keeping

theorem drawLaws : DrawLaws := fun O _ _ h =>
  ⟨fun seed lasting hl i => (congrArg (PMF.map · _) (funext fun D => shareDraw_drawing h O D seed lasting hl i)).trans
    (shareOf_law h), fun seed hedge kid made =>
    (congrArg (PMF.map · _) (funext fun D => nonceDraw_drawing h O D seed hedge kid made)).trans (nonceOf_law h)⟩
end Refine.Nilas.Code
