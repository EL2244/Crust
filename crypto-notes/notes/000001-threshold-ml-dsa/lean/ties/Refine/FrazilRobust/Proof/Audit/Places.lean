import Refine.FrazilRobust.Proof.Audit.Sets
/-! # The places of keys in the list of all keys -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open seed_engine (Abort)
open frazil_robust.letter (Reader)
open Refine.SeedEngine.Batch.Proof.Codes (unpack_some unpack_pack unpackQ_some unpackQ_pack unpackBits_some chunks chunk_length kBytes_kOf)

/-- The number of the pair a < b among n members, and the place of key i of the member with rank r. -/
def pairAt (n a b : ℕ) : ℕ := a * (2 * n - a - 1) / 2 + b - a - 1
def placeAt (n r i : ℕ) : ℕ := if i = 0 then r else if i ≤ r then n + pairAt n (i - 1) r else n + pairAt n r i

theorem pairs_count : ∀ n ≤ 32, (pairsOf (List.range n)).map (fun e => pairAt n e.1 e.2) = List.range (n * (n - 1) / 2) ∧
    n + n * (n - 1) / 2 = n * (n + 1) / 2 := by decide +kernel
theorem mem_pairs' {a b : ℕ} (n s : ℕ) : (a, b) ∈ pairsOf (List.range' s n) ↔ s ≤ a ∧ a < b ∧ b < s + n := by
  induction n generalizing s with
  | zero => simp [pairsOf]; omega
  | succ n ih => simp [List.range'_succ, pairsOf, ih]; omega
theorem mem_pairs {a b n : ℕ} : (a, b) ∈ pairsOf (List.range n) ↔ a < b ∧ b < n := by rw [List.range_eq_range', mem_pairs']; omega
theorem pairs_map {f : ℕ → ℕ} (l : List ℕ) : pairsOf (l.map f) = (pairsOf l).map (Prod.map f f) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [pairsOf, ih, Function.comp_def]
variable {n a b r i : ℕ}
theorem pairs_length (h : n ≤ 32) : (pairsOf (List.range n)).length = n * (n - 1) / 2 := by simpa using congrArg List.length (pairs_count n h).1
theorem pairs_get (h : n ≤ 32) {k : ℕ} (hk : k < (pairsOf (List.range n)).length) :
    pairAt n (pairsOf (List.range n))[k].1 (pairsOf (List.range n))[k].2 = k := by
  have := List.getElem_of_eq (pairs_count n h).1 (i := k) (by simpa using hk)
  rwa [List.getElem_map, List.getElem_range] at this
theorem pairs_at (h : n ≤ 32) (ha : a < b) (hb : b < n) : ∃ hk : pairAt n a b < (pairsOf (List.range n)).length, (pairsOf (List.range n))[pairAt n a b] = (a, b) := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem (mem_pairs.2 ⟨ha, hb⟩)
  have := pairs_get h hk
  rw [e] at this
  exact this ▸ ⟨hk, e⟩
/-- A list with one entry for each member and one for each pair, read at a place. -/
theorem at_place {α : Type} [Inhabited α] (h : n ≤ 32) (hr : r < n) (hi : i < n) (f : ℕ → α) (g : ℕ × ℕ → α) :
    placeAt n r i < n * (n + 1) / 2 ∧ ((List.range n).map f ++ (pairsOf (List.range n)).map g)[placeAt n r i]! =
      if i = 0 then f r else if i ≤ r then g (i - 1, r) else g (r, i) := by
  have pair {a b : ℕ} (ha : a < b) (hb : b < n) : n + pairAt n a b < n * (n + 1) / 2 ∧
      ((List.range n).map f ++ (pairsOf (List.range n)).map g)[n + pairAt n a b]! = g (a, b) := by
    obtain ⟨hk, e⟩ := pairs_at h ha hb
    refine ⟨by rw [← (pairs_count n h).2, ← pairs_length h]; omega, ?_⟩
    rw [List.getElem!_append_right _ _ _ (by simp), getElem!_pos _ _ (by simpa using hk)]
    simp [e]
  unfold placeAt
  split
  · exact ⟨by rw [← (pairs_count n h).2]; omega, by rw [List.getElem!_append_left _ _ _ (by simpa using hr), getElem!_pos _ _ (by simpa using hr)]; simp⟩
  · split
    · exact pair (by omega) hr
    · exact pair (by omega) hi
theorem place_onto (h : n ≤ 32) {k : ℕ} (hk : k < n * (n + 1) / 2) : ∃ r < n, ∃ i < n, placeAt n r i = k := by
  by_cases c : k < n
  · exact ⟨k, c, 0, by omega, rfl⟩
  · have l : k - n < (pairsOf (List.range n)).length := by rw [pairs_length h]; have := (pairs_count n h).2; omega
    have m := mem_pairs.1 (List.getElem_mem l)
    exact ⟨_, m.1.trans m.2, _, m.2, by rw [placeAt, if_neg (by omega), if_neg (by omega)]; exact (congrArg _ (pairs_get h l)).trans (by omega)⟩

theorem place_spec (n r i : Usize) (h : n.val ≤ 32) (hr : r.val < n.val) (hi : i.val < n.val) :
    audit.place n r i ⦃ x => x.val = placeAt n.val r.val i.val ⦄ := by
  have big := usize_big
  unfold audit.place placeAt
  refine spec_bind (Pₘ := fun o : Usize => i.val ≠ 0 → o.val = if i.val ≤ r.val then i.val - 1 else i.val) ?_ fun o ho => ?_
  · split <;> rename_i c <;> refine (spec_ok _).2 fun z => ?_
    · have := i.hBounds
      rw [if_pos (by scalar_tac), core.num.Usize.wrapping_sub_val_eq, size_eq, show (1#usize : Usize).val = 1 from rfl,
        show i.val + (2 ^ UScalarTy.Usize.numBits - 1) = i.val - 1 + 2 ^ UScalarTy.Usize.numBits by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg (by scalar_tac)]
  refine spec_bind (Pₘ := fun z : Usize × Usize => z.1.val = min o.val r.val ∧ z.2.val = max o.val r.val) ?_ fun ⟨a, b⟩ ⟨ha, hb⟩ => ?_
  · split <;> rw [spec_ok] <;> dsimp only <;> scalar_tac
  dsimp only at ha hb
  simp only [Std.uncurry_apply_pair]
  split <;> rename_i c
  · simp [c]
  have z : i.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
  replace ho := ho z
  have ab : a.val < b.val ∧ b.val < n.val := by split at ho <;> omega
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have := Nat.mul_le_mul (show a.val ≤ 32 by omega) (show i3.val ≤ 64 by omega)
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  have : i9.val = n.val + pairAt n.val a.val b.val := by rw [pairAt, show 2 * n.val - a.val - 1 = i3.val by omega, ← e4]; omega
  rw [this, if_neg z]
  split at ho <;> rename_i d <;> simp only [d, if_true, if_false] <;> congr 2 <;> omega

theorem note_spec (keys claims : Slice seed_engine.k.K) (n r : Usize) (h : n.val ≤ 32) (hr : r.val < n.val) (lk : keys.val.length = n.val * (n.val + 1) / 2)
    (lc : claims.val.length = n.val) {A : Prop} {E : ℕ → K} (hE : A → ∀ i < n.val, elK claims.val[i]! = E (placeAt n.val r.val i)) :
    audit.note keys claims n r ⦃ o => o.val.length = keys.val.length ∧
      (A → ∀ k, (elK keys.val[k]! = E k ∨ ∃ i < n.val, placeAt n.val r.val i = k) → elK o.val[k]! = E k) ⦄ := by
  unfold audit.note audit.note_loop
  refine index_loop _ (fun g (o : Slice seed_engine.k.K) => o.val.length = keys.val.length ∧
    (A → ∀ k, (elK keys.val[k]! = E k ∨ ∃ i < g, placeAt n.val r.val i = k) → elK o.val[k]! = E k)) _ _ _ _ (by simp)
    ⟨rfl, fun _ k c => c.resolve_right (by simp)⟩ ?_ ?_
  · rintro i it it' o hi nx ⟨h1, h2⟩
    have lt := (at_place h hr hi id Prod.fst).1
    simp only [audit.note_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget claims i (by omega)]
    refine spec_bind (place_spec n r i h hr hi) fun x hx => ?_
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by simp [hz, h1], fun a k c => ?_⟩
    rw [hz, Slice.set_val_eq]
    by_cases e : x.val = k
    · rw [← e, set_same (by omega), hE a _ hi, hx]
    · rw [set_other _ e]
      refine h2 a k (c.imp_right fun ⟨j, hj, ej⟩ => ⟨j, ?_, ej⟩)
      by_contra u
      exact e (by rw [hx, ← ej, show j = i.val by omega])
  · rintro it it' o nx h
    simp only [audit.note_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem differs_spec (keys claims : Slice seed_engine.k.K) (n r : Usize) (h : n.val ≤ 32) (hr : r.val < n.val)
    (lk : keys.val.length = n.val * (n.val + 1) / 2) (lc : claims.val.length = n.val) :
    audit.differs keys claims n r ⦃ b => (b = false ↔ ∀ i < n.val, elK claims.val[i]! = elK keys.val[placeAt n.val r.val i]!) ⦄ := by
  unfold audit.differs audit.differs_loop
  refine index_loop _ (fun g (b : Bool) => b = false ↔ ∀ i < g, elK claims.val[i]! = elK keys.val[placeAt n.val r.val i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' b hi nx hb
    have lt := (at_place h hr hi id Prod.fst).1
    simp only [audit.differs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget claims i (by omega)]
    refine spec_bind (place_spec n r i h hr hi) fun x hx => ?_
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (eqK_spec claims.val[i.val]! keys.val[x.val]!)
    rw [sget keys x (by omega), bind_tc_ok, ne_of_eq _ ec, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [Bool.or_eq_false_iff, hb, Bool.not_eq_false', hc, hx, Nat.forall_lt_succ_right]⟩
  · rintro it it' b nx h
    simp only [audit.differs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.FrazilRobust.Proof.Values
