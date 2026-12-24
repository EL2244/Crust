import Refine.MoulinUnaided.Proof.Engine.HoldsOps
import Refine.MoulinUnaided.Proof.Engine.Params
/-! # Loops that push or overwrite, and small facts on the engine's constants -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
variable {σ α β : Type}
/-- A loop that pushes one value at each turn. -/
theorem push_loop [Inhabited α] (val : σ → List α) (R : ℕ → α → Prop) (K : σ → Prop)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : K s) {post : β → Prop}
    (hs : ∀ (i : Usize) it it' t, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → K t →
      (val t).length = (val s).length + (i.val - a.val) →
      body (it, t) ⦃ r => ∃ t' x, r = .cont (it', t') ∧ val t' = val t ++ [x] ∧ R i x ∧ K t' ⦄)
    (hd : ∀ it it' t l, nextOf it = ok (none, it') → K t → val t = val s ++ l → l.length = b.val - a.val →
      (∀ i < b.val - a.val, R (a + i) l[i]!) → body (it, t) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k t => a.val ≤ k ∧ K t ∧ ∃ l, val t = val s ++ l ∧ l.length = k - a.val ∧ ∀ i < k - a.val, R (a + i) l[i]!)
    _ a b s hab ⟨le_rfl, h0, [], by simp, by simp, by simp⟩ ?_ fun it it' t e ⟨_, k, l, h1, h2, h3⟩ => hd it it' t l e k h1 h2 h3
  rintro i it it' t hi e ⟨h, k, l, h1, h2, h3⟩
  refine spec_mono (hs i it it' t h hi e k (by rw [h1, List.length_append, h2])) ?_
  rintro _ ⟨t', x, rfl, e1, r, k'⟩
  refine ⟨t', rfl, by omega, k', l ++ [x], by rw [e1, h1, List.append_assoc], by simp; omega, fun j hj => ?_⟩
  by_cases c : j < l.length
  · rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left c, ← getElem!_pos l j c]; exact h3 j (by omega)
  · have : j = l.length := by omega
    subst this; rw [show a.val + l.length = i.val by omega]; simpa using r
/-- A loop that overwrites place i at turn i, where the old value still stands. -/
theorem set_loop [Inhabited α] (val : σ → List α) (R : ℕ → α → Prop) (K : σ → Prop)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (b : Usize) (s : σ) (hb : b.val = (val s).length) (h0 : K s) {post : β → Prop}
    (hs : ∀ (i : Usize) it it' t, i.val < b.val → nextOf it = ok (some i, it') → K t → (val t).length = b.val →
      (val t)[i.val]! = (val s)[i.val]! → body (it, t) ⦃ r => ∃ t' x, r = .cont (it', t') ∧ val t' = (val t).set i x ∧ R i x ∧ K t' ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → K t → (val t).length = b.val → (∀ i < b.val, R i (val t)[i]!) →
      body (it, t) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k t => K t ∧ (val t).length = b.val ∧ (∀ i < k, R i (val t)[i]!) ∧ ∀ i, k ≤ i → (val t)[i]! = (val s)[i]!)
    _ _ b s (by simp) ⟨h0, hb.symm, by simp, fun _ _ => rfl⟩ ?_ fun it it' t e h => hd it it' t e h.1 h.2.1 h.2.2.1
  rintro i it it' t hi e ⟨k, h1, h2, h3⟩
  refine spec_mono (hs i it it' t hi e k h1 (h3 _ le_rfl)) ?_
  rintro _ ⟨t', x, rfl, e1, r, k'⟩
  refine ⟨t', rfl, k', by simp [e1, h1], fun j hj => ?_, fun j hj => ?_⟩ <;> rw [e1]
  · by_cases c : j = i.val
    · subst c; simpa [h1, hi] using r
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD]; exact h2 j (by omega)
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]; exact h3 j (by omega)
theorem push_val (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 2 ^ 31) : alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  have := usize_big; step*
theorem base_val : ring.BASE.val = 128 := by simp [ring.BASE]
theorem lengths_eq : engine.lattice.LENGTHS = ok (Array.make 4#usize [6144#usize, 32768#usize, 16384#usize, 5376#usize]) := by
  have : engine.lattice.LENGTHS ⦃ a => a = Array.make 4#usize [6144#usize, 32768#usize, 16384#usize, 5376#usize] ⦄ := by
    unfold engine.lattice.LENGTHS engine.params.RANK ring.ESCROW ring.N ring.BASE
    rw [counts.2.2.2.2]; step*
    exact Std.Array.ext _ _ (by simp; scalar_tac)
  obtain ⟨r, e, h⟩ := spec_imp_exists this; rw [e, h]
theorem low_base : engine.params.LOW = ok 42#usize ∧ 42#usize * ring.BASE = ok 5376#usize :=
  ⟨counts.2.2.2.2, eq_ok (by unfold ring.BASE; step*)⟩
/-- A part of a vector of elements, modulo a factor of its modulus. -/
theorem holds_slice [Ext] {r m m' d n v} (hd : Stride d) (h : Holds r m d n v) (hm : Within m' m) (a k : Usize) {s t : ℕ}
    (ha : a.val = 16384 / d * s) (hk : k.val = 16384 / d * t) (le : s + t ≤ n) (hn : 16384 / d * n < 2 ^ 26) :
    ring.residues.Residues.slice r m' a k ⦃ o => Holds o m' d t fun i => v (s + i) ⦄ := by
  refine spec_mono (slice_spec h.res hm a k (by rw [ha, hk, ← mul_add]; exact Nat.mul_le_mul_left _ le) hn) fun o ho =>
    ⟨hk ▸ Residues.eq ho fun i _ => ?_, fun i hi => h.inside _ (by omega)⟩
  unfold coefs; rw [ha, Nat.mul_add_div hd.pos, Nat.mul_add_mod]
theorem short_of {l d n x b} (hd : Stride d) (h : Ints l (16384 / d * n) x) (hb : ∀ i, |x i| ≤ (b : ℕ)) : Short l d n (elem d x) b := by
  refine ⟨⟨h.1, fun i hi => by rw [coefs_elem hd, h.2 i hi]⟩, fun k _ => in_elem hd _ _, fun k _ => Moulin.Engine.size_le_iff.2 fun i => ?_⟩
  unfold elem; rw [co_poly]; split
  · have := hb (16384 / d * k + i / d); rw [abs_le] at this; omega
  · simp
/-- The names of the draws. -/
theorem names : ∀ s ∈ ["rk", "sk", "uk", "ck", "cn", "e0", "e1", "e2", "e3", "e4", "e5", "nz", "ym", "gm", "lk", "fk"],
    bytes (Rust.toStr s).val = ascii s := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    rw [toStr_bytes _ (by decide)] <;> decide
theorem signers_facts (D : Scene G) : (signers D).length = D.T ∧ (signers D).Nodup ∧ ∀ i, i ∈ signers D ↔ i ∈ D.t.old :=
  ⟨length_sort _, sort_nodup _ _, fun _ => mem_sort _⟩
end Refine.MoulinUnaided.Engine
