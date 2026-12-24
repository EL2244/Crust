import Refine.Nilas.Proof.Game.Laws
import RangeKeys.Proof.Sampler
/-! # The draw at a corruption has the law of fresh bytes given their values -/
noncomputable section
namespace Refine.Nilas.Code
open Common Classical Function
open RangeKeys.Sampler (Block Blocks shapeOf back)
open scoped ENNReal

theorem map_at {α β : Type} (p : PMF α) {f : α → β} (hf : Injective f) {a : α} {b : β} (e : b = f a) : p.map f b = p a := by
  rw [PMF.map_apply]
  refine (tsum_eq_single a fun y h => ?_).trans ?_
  · exact if_neg fun c => h (hf (c.symm.trans e))
  · exact if_pos e
theorem map_off {α β : Type} (p : PMF α) {f : α → β} {b : β} (e : ∀ a, b ≠ f a) : p.map f b = 0 := by
  rw [PMF.map_apply]; exact ENNReal.tsum_eq_zero.2 fun a => if_neg (e a)
theorem joint_apply {α β : Type} (P : PMF α) (K : α → PMF β) (a : α) (b : β) :
    (P.bind fun a => (K a).map (a, ·)) (a, b) = P a * K a b := by
  rw [PMF.bind_apply, tsum_eq_single a fun a' h => by rw [map_off _ fun y e => h (congrArg Prod.fst e).symm, mul_zero],
    map_at _ (Prod.mk_right_injective a) rfl]
theorem byteAt_place {n k a u : ℕ} [NeZero (n * 256)] [NeZero k] (hu : u ≤ k) (h6 : u ≤ 6) (x : Fin (n * 256) → Fin k → Block)
    (i : Fin (n * 256)) (m : Fin k) (hm : m.val < u) (b : Fin 16) : byteAt a u x (place a u i.val m.val b.val) = x i m b := by
  have hb := b.isLt
  have e : 256 * ((place a u i.val m.val b.val - a) / (4096 * u)) + (place a u i.val m.val b.val - a) % 4096 / 16 = i.val ∧
      (place a u i.val m.val b.val - a) % (4096 * u) / 4096 = m.val ∧ (place a u i.val m.val b.val - a) % 16 = b.val := by
    unfold place
    generalize i.val = i at *; generalize m.val = m at *; generalize b.val = b at *
    interval_cases u <;> omega
  unfold byteAt
  dsimp only
  rw [e.1, e.2.1]
  rw [show Fin.ofNat _ i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt), show Fin.ofNat _ m.val = m from Fin.ext (Nat.mod_eq_of_lt m.isLt),
    show Fin.ofNat 16 _ = b from Fin.ext e.2.2]
/-- The blocks that the bytes `D` hold, and those of `x` past the weights. -/
def blocksAt {n k : ℕ} (a u : ℕ) (D : Fresh) (x : Fin n → Fin k → Block) (i : Fin n) (m : Fin k) : Block :=
  if m.val < u then fun b => stream D (place a u i.val m.val b.val) else x i m
theorem byteAt_blocksAt {n k a u j : ℕ} [NeZero (n * 256)] [NeZero k] (hu : u ≤ k) (h6 : u ≤ 6) (D : Fresh)
    (x : Fin (n * 256) → Fin k → Block) (h1 : a ≤ j) (h2 : j < a + 4096 * u * n) : byteAt a u (blocksAt a u D x) j = stream D j := by
  have e : (j - a) % (4096 * u) / 4096 < u ∧ 256 * ((j - a) / (4096 * u)) + (j - a) % 4096 / 16 < n * 256 ∧
      place a u (256 * ((j - a) / (4096 * u)) + (j - a) % 4096 / 16) ((j - a) % (4096 * u) / 4096) ((j - a) % 16) = j := by
    unfold place
    clear hu
    interval_cases u <;> omega
  unfold byteAt blocksAt
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt e.2.1, Nat.mod_eq_of_lt (e.1.trans_le hu), if_pos e.1, e.2.2]

attribute [local irreducible] stream fill blocksAt byteAt
section Fill
variable {a u₁ u₂ : ℕ} (h₁ : u₁ ≤ 5) (h₂ : u₂ ≤ 4) (ha : 48 ≤ a) (b : Blocks) (op : Seed) (R : Fresh)
include h₁ h₂ ha
theorem fill_one (ha' : a ≤ 112) (i : Fin (5 * 256)) (m : Fin 5) (hm : m.val < u₁) (c : Fin 16) :
    stream (fill a u₁ u₂ b op R) (place a u₁ i.val m.val c.val) = b.1 i m c := by
  have l := place_lt (a := a) i.isLt hm c.isLt
  have l' := le_place a u₁ i.val m.val c.val
  rw [stream_of_lt _ (by omega), fill]
  dsimp only
  rw [dif_neg (by omega), if_pos ⟨l', l⟩, byteAt_place h₁ (by omega) _ _ _ hm]
theorem fill_two (ha' : a ≤ 112) (i : Fin (6 * 256)) (m : Fin 4) (hm : m.val < u₂) (c : Fin 16) :
    stream (fill a u₁ u₂ b op R) (place (a + 4096 * u₁ * 5) u₂ i.val m.val c.val) = b.2 i m c := by
  have l := place_lt (a := a + 4096 * u₁ * 5) i.isLt hm c.isLt
  have l' := le_place (a + 4096 * u₁ * 5) u₂ i.val m.val c.val
  rw [stream_of_lt _ (by omega), fill]
  dsimp only
  rw [dif_neg (by omega), if_neg (by omega), if_pos ⟨l', l⟩, byteAt_place h₂ (by omega) _ _ _ hm]
omit h₁ h₂ ha in
theorem fill_op (j : Fin 48) : stream (fill a u₁ u₂ b op R) j.val = op j := by
  rw [stream_of_lt _ (by have := j.isLt; omega), fill]
  exact dif_pos j.isLt
omit b op R in
theorem fill_law (ha' : a ≤ 112) : (unif (Blocks × Seed × Fresh)).map (fun v => fill a u₁ u₂ v.1 v.2.1 v.2.2) = unif Fresh := by
  have inv : Involutive fun v : Blocks × Seed × Fresh => (((blocksAt a u₁ v.2.2 v.1.1, blocksAt (a + 4096 * u₁ * 5) u₂ v.2.2 v.1.2),
      fun j => stream v.2.2 j.val, fill a u₁ u₂ v.1 v.2.1 v.2.2) : Blocks × Seed × Fresh) := fun ⟨b, op, R⟩ => by
    refine Prod.ext (Prod.ext (funext fun i => funext fun m => ?_) (funext fun i => funext fun m => ?_))
      (Prod.ext (funext fun j => fill_op b op R j) (funext fun j => ?_))
    · by_cases c : m.val < u₁
      · dsimp only; rw [blocksAt, if_pos c]; exact funext (fill_one h₁ h₂ ha b op R ha' i m c)
      · dsimp only; rw [blocksAt, if_neg c, blocksAt, if_neg c]
    · by_cases c : m.val < u₂
      · dsimp only; rw [blocksAt, if_pos c]; exact funext (fill_two h₁ h₂ ha b op R ha' i m c)
      · dsimp only; rw [blocksAt, if_neg c, blocksAt, if_neg c]
    · have e := stream_of_lt R j.isLt
      dsimp only
      rw [fill]
      dsimp only
      split_ifs with c1 c2 c3
      · exact e
      · exact (byteAt_blocksAt h₁ (by omega) R _ c2.1 c2.2).trans e
      · exact (byteAt_blocksAt h₂ (by omega) R _ c3.1 c3.2).trans e
      · rw [fill, dif_neg c1, if_neg c2, if_neg c3]
  have third : ∀ {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ],
      (unif (α × β × γ)).map (fun v => v.2.2) = unif γ := by
    intros
    simp only [unif_prod, PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]
    exact PMF.map_id _
  have := congrArg (PMF.map fun v => v.2.2) (unif_map_equiv inv.toPerm)
  rwa [PMF.map_comp, third] at this
end Fill
theorem coef_blocks {k : ℕ} (ws : List ℕ) (h : ws.length ≤ k) (x : Fin k → Block) :
    coef ws (fun m => x (m.castLE h)) = RangeKeys.Sampler.coef ws x := by
  rw [coef, RangeKeys.Sampler.coef]
  refine Finset.sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn (fun _ _ => Finset.mem_univ _) (fun j _ c => ?_)
    fun m _ => by rw [Fin.val_castLE, List.getD_eq_getElem _ _ m.isLt]; rfl
  rw [List.getD_eq_default _ _ (not_lt.1 fun l => c ⟨⟨j.val, l⟩, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩), Nat.cast_zero, zero_mul]
theorem unif_three {α β γ δ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (F : α × β × γ → δ) :
    (unif (α × β × γ)).map F = (unif α).bind fun x => (unif β).bind fun y => (unif γ).map fun z => F (x, y, z) := by
  simp only [unif_prod, PMF.map_bind, PMF.map_comp, comp_def]
theorem given_joint {α β γ : Type} (p : PMF α) (f : α → β) (K : β → PMF α) (hK : ∀ x, K (f x) = given p (f · = f x))
    (G : β → α → PMF γ) : (p.bind fun x => G (f x) x) = (p.map f).bind fun y => (K y).bind (G y) := by
  nth_rewrite 1 [← RangeKeys.Sampler.disint p f]
  rw [PMF.bind_bind]
  refine Common.bind_congr_support _ fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  rw [hK]
  refine Common.bind_congr_support _ fun x' h => ?_
  rw [given_passes (test := (f · = f x)) (event_ne_zero_iff.2 ⟨x, rfl, hx⟩) h]

theorem joint_parts {B S R V D : Type} (p : PMF B) (q : PMF S) (r : PMF R) (f : B → V) (K : V → PMF B)
    (hK : ∀ x, K (f x) = given p (f · = f x)) (F : B → S → R → D) : (p.bind fun b => q.bind fun o => r.map fun z => ((f b, o), F b o z)) =
      ((p.map f).bind fun s => q.map (s, ·)).bind fun v => ((K v.1).bind fun b => r.map (F b v.2)).map (v, ·) := by
  rw [given_joint p f K hK fun s b => q.bind fun o => r.map fun z => ((s, o), F b o z), PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_map, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun op => ?_)
  simp only [comp_def, PMF.map_bind, PMF.map_comp]
theorem mem_unif {α : Type} [Fintype α] [Nonempty α] (x : α) : x ∈ (unif α).support := PMF.mem_support_uniformOfFintype x
theorem mem_range_unif {α β : Type} [Fintype α] [Nonempty α] {f : α → β} {v} (h : v ∈ Set.range f) : v ∈ ((unif α).map f).support :=
  let ⟨x, e⟩ := h; (PMF.mem_support_map_iff ..).2 ⟨x, mem_unif x, e⟩
theorem do_map {α β γ : Type} (p : PMF α) (q : PMF β) (F : α → β → γ) :
    (do let b ← p; let r ← q; pure (F b r) : PMF γ) = p.bind fun b => q.map (F b) := rfl
/-- **Fresh bytes with their values** are values and then `backFrom`. -/
theorem back_joint {a : ℕ} (w₁ w₂ : List ℕ) (h₁ : w₁.length ≤ 5) (h₂ : w₂.length ≤ 4) (ha : 48 ≤ a) (ha' : a ≤ 112)
    (f : Fresh → Common.Pair × Seed) (hf : ∀ D, f D = ((fun i : Fin (5 * 256) => coef w₁ fun m b => stream D (place a w₁.length i.val m b),
      fun i : Fin (6 * 256) => coef w₂ fun m b => stream D (place (a + 4096 * w₁.length * 5) w₂.length i.val m b)), fun j : Fin 48 => stream D j)) :
    ∃ Q : PMF (Common.Pair × Seed), (unif Fresh).map (fun D => (f D, D)) = Q.bind fun v => (backFrom a w₁ w₂ v).map (v, ·) := by
  refine ⟨((unif Blocks).map (shapeOf w₁ w₂)).bind fun s => (unif Seed).map (s, ·), ?_⟩
  have read (b op R) : f (fill a w₁.length w₂.length b op R) = (shapeOf w₁ w₂ b, op) := by
    refine (hf _).trans (Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext (fill_op b op R)))
    · rw [RangeKeys.Sampler.shape_fst, ← coef_blocks w₁ h₁]
      exact congrArg (coef w₁) (funext fun m => funext (fill_one h₁ h₂ ha b op R ha' i (m.castLE h₁) m.isLt))
    · rw [RangeKeys.Sampler.shape_snd, ← coef_blocks w₂ h₂]
      exact congrArg (coef w₂) (funext fun m => funext (fill_two h₁ h₂ ha b op R ha' i (m.castLE h₂) m.isLt))
  have e (v : Common.Pair × Seed) : backFrom a w₁ w₂ v = (back w₁ w₂ v.1).bind fun b =>
    (unif Fresh).map (fill a w₁.length w₂.length b v.2) := do_map _ _ _
  refine (congrArg (PMF.map _) (fill_law h₁ h₂ ha ha').symm).trans ((PMF.map_comp ..).trans ((unif_three _).trans ?_))
  refine Eq.trans ?_ ((joint_parts (unif Blocks) (unif Seed) (unif Fresh) (shapeOf w₁ w₂) (back w₁ w₂)
    (fun x => RangeKeys.Sampler.back_eq _ _ _ ⟨x, rfl⟩) (fill a w₁.length w₂.length)).trans ?_)
  · exact congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun op => congrArg (PMF.map · _)
      (funext fun R => congrArg (·, _) (read b op R))))
  · exact congrArg (PMF.bind _) (funext fun v => congrArg (PMF.map _) (e v).symm)

theorem kernel_eq {α β : Type} {P Q : PMF α} {K K' : α → PMF β}
    (h : (P.bind fun a => (K a).map (a, ·)) = Q.bind fun a => (K' a).map (a, ·)) {v : α} (hv : v ∈ P.support) : K v = K' v := by
  have one : ∀ (P : PMF α) (K : α → PMF β), (P.bind fun a => (K a).map (a, ·)).map Prod.fst = P := fun P K => by
    simp only [PMF.map_bind, PMF.map_comp, comp_def, show ∀ a : α, (fun _ : β => a) = const _ a from fun _ => rfl,
      PMF.map_const, PMF.bind_pure]
  obtain rfl : P = Q := by rw [← one P K, h, one]
  ext b
  have := congrArg (· (v, b)) h
  simp only [joint_apply] at this
  exact (ENNReal.mul_right_inj hv (PMF.apply_ne_top _ _)).1 this
def readAt {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (v : β) : PMF α := (keeping f).map fun π => π (invFun f v)
theorem keeping_joint {α β : Type} [Fintype α] [Nonempty α] (f : α → β) : (unif α).map (fun x => (f x, x)) =
    ((unif α).map f).bind fun v => (readAt f v).map (v, ·) := by
  unfold readAt
  nth_rewrite 1 [← keeping_law f]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def]
  refine Eq.trans ?_ (PMF.bind_comm (keeping f) (unif α) fun π x => PMF.pure (f x, π (invFun f (f x))))
  refine Common.bind_congr_support _ fun π hπ => congrArg (PMF.map · _) (funext fun x => ?_)
  rw [(mem_keeping f hπ _).trans (invFun_eq ⟨x, rfl⟩)]
theorem keeping_is {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (K : β → PMF α) {Q : PMF β}
    (e : (unif α).map (fun x => (f x, x)) = Q.bind fun v => (K v).map (v, ·)) {v} (hv : v ∈ Set.range f) :
    readAt f v = K v := by
  have m := mem_range_unif hv
  have j := keeping_joint f
  rw [e] at j
  exact kernel_eq j.symm m
theorem back_eq {a : ℕ} (w₁ w₂ : List ℕ) (h₁ : w₁.length ≤ 5) (h₂ : w₂.length ≤ 4) (ha : 48 ≤ a) (ha' : a ≤ 112)
    (f : Fresh → Common.Pair × Seed) (hf : ∀ D, f D = ((fun i : Fin (5 * 256) => coef w₁ fun m b => stream D (place a w₁.length i.val m b),
      fun i : Fin (6 * 256) => coef w₂ fun m b => stream D (place (a + 4096 * w₁.length * 5) w₂.length i.val m b)), fun j : Fin 48 => stream D j))
    {v} (hv : v ∈ Set.range f) : (keeping f).map (fun π => π (invFun f v)) = backFrom a w₁ w₂ v := by
  obtain ⟨Q, e⟩ := back_joint w₁ w₂ h₁ h₂ ha ha' f hf
  exact keeping_is f (backFrom a w₁ w₂) e hv
/-- **The written draw is the draw of the permutation**, at each value that fresh bytes can give. -/
theorem shareBack_eq {Y : Setting} (ok : Y.Ok) {v} (hv : v ∈ Set.range Y.shareFrom) :
    (keeping Y.shareFrom).map (fun π => π (invFun Y.shareFrom v)) = Y.shareBack v := by
  have h := RangeKeys.Sampler.rows_short _ (List.mem_of_find?_eq_some ok)
  exact back_eq _ _ h.1 h.2.1 (by omega) le_rfl _ (shareFrom_eq ok) hv
theorem nonceBack_eq {Y : Setting} (ok : Y.Ok) {v} (hv : v ∈ Set.range Y.nonceFrom) :
    (keeping Y.nonceFrom).map (fun π => π (invFun Y.nonceFrom v)) = Y.nonceBack v := by
  have h := RangeKeys.Sampler.rows_short _ (List.mem_of_find?_eq_some ok)
  exact back_eq _ _ h.2.2.1 h.2.2.2 le_rfl (by omega) _ (nonceFrom_eq ok) hv
theorem readAt_given {α β : Type} [Fintype α] [Nonempty α] (f : α → β) {v} (hv : v ∈ Set.range f) :
    readAt f v = given (unif α) (f · = v) := by
  refine keeping_is f (fun y => given (unif α) (f · = y)) (Q := (unif α).map f) ?_ hv
  exact given_joint (unif α) f (fun y => given (unif α) (f · = y)) (fun _ => rfl) fun y x => PMF.pure (y, x)
theorem drawsBack : DrawsBack := fun Y ok =>
  ⟨fun _ hv => (shareBack_eq ok hv).symm.trans (readAt_given Y.shareFrom hv),
    fun _ hv => (nonceBack_eq ok hv).symm.trans (readAt_given Y.nonceFrom hv), fun O seed D r ⟨m, e, h, _⟩ =>
    have h : RowIs r Y.row := Option.some.inj (e.symm.trans ok) ▸ h
    ⟨fun _ _ _ => by rw [shareDraw_drawing h, shareFrom_eq ok], fun _ _ _ => by rw [nonceDraw_drawing h, nonceFrom_eq ok]⟩⟩
end Refine.Nilas.Code
