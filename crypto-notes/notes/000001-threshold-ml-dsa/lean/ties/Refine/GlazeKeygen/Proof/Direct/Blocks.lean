import Refine.GlazeKeygen.Proof.Worker
/-! # Blocks of polynomials, and the loop over jobs -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo.Sto (vget vmut sget aget bang_set)
open ControlFlow

namespace Blk
section
variable {T : Type} [Inhabited T]
theorem bang_slice (v : List T) (a b j : ℕ) (h : j < b - a) : (List.slice a b v)[j]! = v[a + j]! := by
  simp only [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos h]
theorem bang_put (v s : List T) (a j : ℕ) (h : a + s.length ≤ v.length) :
    (v.setSlice! a s)[j]! = if a ≤ j ∧ j < a + s.length then s[j - a]! else v[j]! := by
  split
  · rename_i c; exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
  · rename_i c
    by_cases d : j < a
    · exact List.getElem!_setSlice!_prefix _ _ _ _ d
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)
variable (v s : List (Std.Array T 256#usize))
theorem at_slice (a b e : ℕ) (h : e < 256 * (b - a)) : at' (List.slice a b v) e = at' v (256 * a + e) := by
  rw [at', at', bang_slice _ _ _ _ (by omega), show (256 * a + e) / 256 = a + e / 256 by omega, show (256 * a + e) % 256 = e % 256 by omega]
theorem at_drop (a e : ℕ) : at' (v.drop a) e = at' v (256 * a + e) := by
  rw [at', at', show (256 * a + e) / 256 = a + e / 256 by omega, show (256 * a + e) % 256 = e % 256 by omega]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
theorem at_put (a e : ℕ) (h : a + s.length ≤ v.length) :
    at' (v.setSlice! a s) e = if 256 * a ≤ e ∧ e < 256 * (a + s.length) then at' s (e - 256 * a) else at' v e := by
  rw [at', bang_put _ _ _ _ h]
  split_ifs with c d d
  · rw [at', show (e - 256 * a) / 256 = e / 256 - a by omega, show (e - 256 * a) % 256 = e % 256 by omega]
  · omega
  · omega
  · rfl
end
/-- v holds n blocks of p polynomials, and value e of block x meets R x e. -/
def Blocks {T : Type} [Inhabited T] (R : ℕ → ℕ → T → Prop) (v : List (Std.Array T 256#usize)) (p n : ℕ) : Prop :=
  v.length = n * p ∧ ∀ x < n, ∀ e < 256 * p, R x e (at' v (256 * (x * p) + e))
section
variable {T : Type} [Inhabited T] {R R' S : ℕ → ℕ → T → Prop} {v s : List (Std.Array T 256#usize)} {p n : ℕ}
theorem Blocks.imp (h : Blocks R v p n) (f : ∀ x < n, ∀ e < 256 * p, ∀ t, R x e t → R' x e t) : Blocks R' v p n :=
  ⟨h.1, fun x hx e he => f x hx e he _ (h.2 x hx e he)⟩
theorem Blocks.fits (h : Blocks R v p n) {a c : ℕ} (hc : a + c ≤ n) : (a + c) * p ≤ v.length := h.1 ▸ Nat.mul_le_mul_right p hc
theorem Blocks.sub (h : Blocks R v p n) (a c : ℕ) (hc : a + c ≤ n) {i j : ℕ} (hi : i = a * p) (hj : j = (a + c) * p) (hs : s = List.slice i j v) :
    Blocks (fun x => R (a + x)) s p c := by
  have := h.fits hc
  subst hi hj hs
  rw [add_mul] at this ⊢
  refine ⟨by simp only [List.slice_length]; omega, fun x hx e he => ?_⟩
  have : (x + 1) * p ≤ c * p := Nat.mul_le_mul_right p hx
  rw [add_mul] at this
  rw [at_slice _ _ _ _ (by omega), show 256 * (a * p) + (256 * (x * p) + e) = 256 * ((a + x) * p) + e by ring]
  exact h.2 _ (by omega) e he
theorem Blocks.put (h : Blocks R v p n) (a c : ℕ) (hc : a + c ≤ n) (hs : Blocks S s p c) {i : ℕ} (hi : i = a * p)
    (h1 : ∀ x < c, ∀ e < 256 * p, ∀ t, S x e t → R' (a + x) e t)
    (h2 : ∀ x < n, x < a ∨ a + c ≤ x → ∀ e < 256 * p, ∀ t, R x e t → R' x e t) : Blocks R' (v.setSlice! i s) p n := by
  have f := h.fits hc
  subst hi
  rw [add_mul] at f
  refine ⟨by rw [List.length_setSlice!, h.1], fun x hx e he => ?_⟩
  rw [at_put _ _ _ _ (by rw [hs.1]; exact f), hs.1]
  rcases lt_or_ge x a with l | l
  · have : (x + 1) * p ≤ a * p := Nat.mul_le_mul_right p l
    rw [add_mul] at this
    rw [if_neg (by omega)]; exact h2 x hx (.inl l) e he _ (h.2 x hx e he)
  rcases lt_or_ge x (a + c) with u | u
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le l
    have : (y + 1) * p ≤ c * p := Nat.mul_le_mul_right p (by omega)
    rw [add_mul] at this
    rw [add_mul, if_pos (by omega), show 256 * (a * p + y * p) + e - 256 * (a * p) = 256 * (y * p) + e by omega]
    exact h1 y (by omega) e he _ (hs.2 y (by omega) e he)
  · have : (a + c) * p ≤ x * p := Nat.mul_le_mul_right p u
    rw [add_mul] at this
    rw [if_neg (by omega)]; exact h2 x hx (.inr u) e he _ (h.2 x hx e he)
theorem one_iff : Blocks R v p 1 ↔ v.length = p ∧ ∀ e < 256 * p, R 0 e (at' v e) := by simp [Blocks]
theorem Blocks.fill (z : T) (h : v = .replicate (n * p) (Array.repeat 256#usize z)) (f : ∀ x < n, ∀ e < 256 * p, R x e z) : Blocks R v p n := by
  subst h
  refine ⟨List.length_replicate, fun x hx e he => ?_⟩
  have : (x + 1) * p ≤ n * p := Nat.mul_le_mul_right p hx
  rw [add_mul] at this
  rw [at', getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; omega), List.getElem_replicate, Array.repeat_val,
    getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; exact Nat.mod_lt _ (by decide)), List.getElem_replicate]
  exact f x hx e he
/-- Each place lies in one block. -/
theorem place (p n e : ℕ) (h : e < 256 * (n * p)) : ∃ x < n, ∃ r < 256 * p, e = 256 * (x * p) + r ∧ e / (256 * p) = x ∧ e % (256 * p) = r := by
  have hp : 0 < 256 * p := by
    rcases Nat.eq_zero_or_pos p with rfl | g
    · simp at h
    · omega
  refine ⟨_, Nat.div_lt_of_lt_mul (by linarith), _, Nat.mod_lt _ hp, ?_, rfl, rfl⟩
  have := Nat.div_add_mod e (256 * p)
  linarith
theorem holds_iff {ty} {v : List (Std.Array (IScalar ty) 256#usize)} {F : ℕ → V} :
    Holds v (n * p) (stack p F) ↔ Blocks (fun x e (t : IScalar ty) => t.val = F x e) v p n := by
  refine and_congr_right' ⟨fun h x hx e he => ?_, fun h e he => ?_⟩
  · have : (x + 1) * p ≤ n * p := Nat.mul_le_mul_right p hx
    rw [add_mul] at this
    dsimp only
    rw [h _ (by omega), stack, show 256 * (x * p) + e = e + 256 * p * x by ring, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt he, Nat.mod_eq_of_lt he, zero_add]
  · obtain ⟨x, hx, r, hr, e1, e2, e3⟩ := place p n e he
    rw [stack, e2, e3, e1]; exact h x hx r hr
end

theorem parts_spec (i : Usize) : part_count i ⦃ n => 1 ≤ n.val ∧ n.val ≤ 2 ^ 20 ⦄ := by
  have most : PARTS ⦃ y => y.val = 2 ^ 8 ⦄ := by
    unfold PARTS
    step as ⟨y, e, _⟩
    · cases System.Platform.numBits_eq <;> simp [*]
    · rw [e]; cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
  unfold part_count
  split
  · simp
  · refine spec_bind most fun top et => ?_
    split
    · exact spec_mono most fun y ey => by omega
    · exact (spec_ok _).2 (by scalar_tac)
theorem pass_count_spec [pingo.Keys] {x c} (h : IsClass x c) (i : Usize) : rests.pass_count x i ⦃ n => 1 ≤ n.val ∧ n.val ≤ 2 ^ 20 ⦄ := by
  have hz := h.facts.sizes
  have hm : 1 ≤ c.m := Nat.le_add_left ..
  unfold rests.pass_count
  step with IsClass.n h as ⟨n, en⟩
  step as ⟨n1, e1, _⟩
  step with IsClass.m h as ⟨m, em⟩
  step as ⟨m1, e2, _⟩
  step with choose_spec n1 m1 (by omega) (by omega) as ⟨b, _⟩
  step as ⟨most, _⟩
  split <;> simpa only [bind_tc_ok] using parts_spec _
/-- The jobs run in turn, and give all values or the refusal. -/
theorem each_loop {T R : Type} (body : Span × Vec T × Vec R × Option Abort → Result (ControlFlow (Span × Vec T × Vec R × Option Abort) (Vec R × Option Abort)))
    (job : T → Result (core.result.Result R Abort)) (d : core.default.Default T) (z : T) (hz : d.default = ok z) (items : Vec T)
    (Q : ℕ → R → Prop) (bad : ℕ → Prop) (err : Abort)
    (hs : ∀ i it it' x all refused, nextOf it = ok (some i, it') → body (it, x, all, refused) = do
      let (y, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) x i
      let (w, y') ← core.mem.take d y
      let r ← job w
      let (refused', all') ← rests.noted r all refused
      ok (cont (it', back y', all', refused')))
    (hd : ∀ it it' x all refused, nextOf it = ok (none, it') → body (it, x, all, refused) = ok (done (all, refused)))
    (hj : ∀ w (h : w < items.val.length), job items.val[w] ⦃ r => if bad w then r = .Err err else ∃ y, r = .Ok y ∧ Q w y ⦄) :
    loop body (⟨0#usize, items.len⟩, items, alloc.vec.Vec.new R, none) ⦃ r =>
      if ∃ w < items.val.length, bad w then r.2 = some err else r.2 = none ∧ List.Forall₂ Q (range items.val.length) r.1.val ⦄ := by
  refine index_loop _ (fun k (s : Vec T × Vec R × Option Abort) => s.1.val.length = items.val.length ∧ (∀ w, k ≤ w → s.1.val[w]? = items.val[w]?) ∧
    s.2.1.val.length ≤ k ∧ if ∃ w < k, bad w then s.2.2 = some err else s.2.2 = none ∧ List.Forall₂ Q (range k) s.2.1.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨x, all, refused⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < items.val.length := by simpa using hi
    dsimp only at h1 h2 h3 h4
    rw [hs i it it' x all refused e]
    step as ⟨y, back, ey, eb⟩
    simp only [core.mem.take, hz, bind_tc_ok, uncurry_apply_pair]
    have : y = items.val[i.val] := by
      have := h2 _ le_rfl
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at this
      exact ey.trans (Option.some.inj this)
    refine spec_bind (this ▸ hj _ hi) fun r hr => ?_
    have keep (w) (hw : i.val + 1 ≤ w) : (back z).val[w]? = items.val[w]? := by
      rw [eb, ← h2 w (by omega)]; simp only [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_ne (by omega)
    have len : (back z).val.length = items.val.length := by simp [eb, h1]
    split at hr
    · rename_i b
      subst hr
      simp only [rests.noted, lift, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, len, keep, by dsimp only; omega, ?_⟩
      rw [if_pos ⟨_, Nat.lt_succ_self _, b⟩]
      split at h4
      · rw [h4]; rfl
      · rw [h4.1]; rfl
    · rename_i b
      obtain ⟨y, rfl, q⟩ := hr
      simp only [rests.noted, bind_assoc, bind_tc_ok, uncurry_apply_pair]
      step as ⟨all', ea⟩
      refine ⟨_, rfl, len, keep, by simp [ea]; omega, ?_⟩
      have : (∃ w < i.val + 1, bad w) ↔ ∃ w < i.val, bad w := by rw [Nat.exists_lt_succ_right]; simp [b]
      simp only [this]
      split
      · rename_i c; rwa [if_pos c] at h4
      · rename_i c
        rw [if_neg c] at h4
        exact ⟨h4.1, by rw [ea, List.range_succ]; exact List.rel_append h4.2 (.cons q .nil)⟩
  · rintro it it' ⟨x, all, refused⟩ e ⟨-, -, -, h4⟩
    rw [hd it it' x all refused e]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h4⟩
end Blk

end Refine.GlazeKeygen
