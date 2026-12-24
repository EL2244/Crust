import Refine.GlazeKeygen.Proof.Defs
/-! # Loops over tables of polynomials -/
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
open ControlFlow
open Refine.Pingo.Sto (cell cell_set sget aget vget bang_set hcast32)

section
variable {T : Type} [Inhabited T]
theorem at_cell (v : List (Std.Array T 256#usize)) (e : ℕ) : at' v e = cell v (e / 256) (e % 256) := rfl
theorem at_row (v : List (Std.Array T 256#usize)) (j : ℕ) {c : ℕ} (hc : c < 256) : at' v (256 * j + c) = cell v j c := by
  rw [at_cell, show (256 * j + c) / 256 = j by omega, show (256 * j + c) % 256 = c by omega]
theorem at_of_rows {v u : List (Std.Array T 256#usize)} {e a : ℕ} (h : v[e / 256]! = u[a + e / 256]!) : at' v e = at' u (256 * a + e) := by
  rw [at', at', h, show (256 * a + e) / 256 = a + e / 256 by omega, show (256 * a + e) % 256 = e % 256 by omega]
theorem at_slice (v : List (Std.Array T 256#usize)) {a b e : ℕ} (hb : b ≤ v.length) (he : 256 * a + e < 256 * b) :
    at' (v.slice a b) e = at' v (256 * a + e) := at_of_rows (List.getElem!_slice _ _ _ _ (by omega))
theorem at_drop (v : List (Std.Array T 256#usize)) (a e : ℕ) : at' (v.drop a) e = at' v (256 * a + e) :=
  at_of_rows (by simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop])
theorem at_put (v s : List (Std.Array T 256#usize)) (a e : ℕ) (h : a + s.length ≤ v.length) :
    at' (v.setSlice! a s) e = if 256 * a ≤ e ∧ e < 256 * (a + s.length) then at' s (e - 256 * a) else at' v e := by
  split
  · rw [at', at', List.getElem!_setSlice!_middle _ _ _ _ (by omega), show (e - 256 * a) / 256 = e / 256 - a by omega,
      show (e - 256 * a) % 256 = e % 256 by omega]
  · rw [at', at', List.getElem!_setSlice!_same _ _ _ _ (by omega)]
abbrev Rows (T : Type) := Slice (Std.Array T 256#usize)
/-- A loop that writes each value of row j once. -/
theorem row_loop (body : Span × Rows T → Result (ControlFlow (Span × Rows T) (Rows T))) (s : Rows T) (j : Usize) (hj : j.val < s.val.length) (Q : ℕ → T → Prop)
    (hs : ∀ (c : Usize) it it' (x : Rows T), c.val < 256 → nextOf it = ok (some c, it') → x.val.length = s.val.length → cell x.val j.val c.val = cell s.val j.val c.val →
      body (it, x) ⦃ r => ∃ v y, Q c.val v ∧ r = cont (it', y) ∧ y.val = x.val.set j.val ((x.val[j.val]!).set c v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, 256#usize⟩, s) ⦃ r => r.val.length = s.val.length ∧ ∀ a, ∀ b < 256,
      if a = j.val then Q b (cell r.val a b) else cell r.val a b = cell s.val a b ⦄ := by
  refine index_loop body (fun k (r : Rows T) => r.val.length = s.val.length ∧ ∀ a, ∀ b < 256,
    if a = j.val ∧ b < k then Q b (cell r.val a b) else cell r.val a b = cell s.val a b) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' x hc e ⟨h1, h2⟩
    have hc : c.val < 256 := hc
    refine spec_mono (hs c it it' x hc e h1 (by simpa using h2 j.val c.val hc)) ?_
    rintro _ ⟨v, y, hv, rfl, hy⟩
    refine ⟨_, rfl, by rw [hy, List.length_set, h1], fun a b hb => ?_⟩
    rw [hy, cell_set _ _ _ (by omega) hc]
    have := h2 a b hb
    by_cases p : a = j.val ∧ b = c.val
    · obtain ⟨rfl, rfl⟩ := p; simpa using hv
    · rw [if_neg p]; simpa only [show (a = j.val ∧ b < c.val + 1) ↔ (a = j.val ∧ b < c.val) by omega] using this
  · rintro it it' x e ⟨h1, h2⟩
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun a b hb => by simpa [hb] using h2 a b hb⟩
/-- A loop that runs such a loop on each row. -/
theorem grid_loop (body : Span × Rows T → Result (ControlFlow (Span × Rows T) (Rows T))) (inner : Rows T → Usize → Result (Rows T)) (s : Rows T)
    (Q : ℕ → T → Prop) (hs : ∀ j it it' x, nextOf it = ok (some j, it') → body (it, x) = (do let y ← inner x j; ok (cont (it', y))))
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x))
    (hi : ∀ (x : Rows T) (j : Usize), j.val < s.val.length → x.val.length = s.val.length → (∀ b < 256, cell x.val j.val b = cell s.val j.val b) →
      inner x j ⦃ r => r.val.length = x.val.length ∧ ∀ a, ∀ b < 256, if a = j.val then Q (256 * j.val + b) (cell r.val a b) else cell r.val a b = cell x.val a b ⦄) :
    loop body (⟨0#usize, s.len⟩, s) ⦃ r => r.length = s.length ∧ ∀ e < 256 * s.length, Q e (at' r.val e) ⦄ := by
  refine index_loop body (fun k (r : Rows T) => r.val.length = s.val.length ∧ ∀ a, ∀ b < 256,
    if a < k then Q (256 * a + b) (cell r.val a b) else cell r.val a b = cell s.val a b) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' x hj e ⟨h1, h2⟩
    rw [hs j it it' x e]
    refine spec_bind (hi x j hj h1 fun b hb => by simpa using h2 j.val b hb) ?_
    rintro y ⟨g1, g2⟩
    refine (spec_ok _).2 ⟨_, rfl, g1.trans h1, fun a b hb => ?_⟩
    have u := g2 a b hb; have v := h2 a b hb
    by_cases p : a = j.val
    · subst p; simpa using u
    · rw [if_neg p] at u; rw [u]; simpa only [show (a < j.val + 1) ↔ (a < j.val) by omega] using v
  · rintro it it' x e ⟨h1, h2⟩
    rw [hd it it' x e]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun e he => ?_⟩
    have := h2 (e / 256) (e % 256) (by omega)
    rwa [if_pos (show e / 256 < s.len.val by have : s.len.val = s.length := rfl; omega), show 256 * (e / 256) + e % 256 = e by omega] at this
theorem smut (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, b, e, f⟩; exact ⟨by rw [e, getElem!_pos], fun y => by rw [f]; simp⟩
theorem lent (v : alloc.vec.Vec T) : lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ := by
  exact (spec_ok _).2 ⟨rfl, fun _ => rfl⟩
end
theorem bmod_add_left (a b : ℤ) (n : ℕ) : (a + b.bmod n).bmod n = (a + b).bmod n := Int.add_bmod_bmod ..
variable [pingo.Keys]
theorem add_times_spec («to» : Slice Ints) (b : I64) («from» : Slice Short) (h : «to».length ≤ «from».length) : rests.add_times «to» b «from» ⦃ r =>
    r.length = «to».length ∧ ∀ e < 256 * «to».length, (at' r.val e).val = ((at' «to».val e).val + (at' «from».val e).val * b.val).bmod (2 ^ 64) ⦄ := by
  unfold rests.add_times rests.add_times_loop0
  refine grid_loop _ (fun x j => rests.add_times_loop0_loop0 ⟨0#usize, 256#usize⟩ x b «from» j) _
    (fun e (v : I64) => v.val = ((at' «to».val e).val + (at' «from».val e).val * b.val).bmod (2 ^ 64))
    (fun j it it' x e => by simp only [rests.add_times_loop0.body, e, bind_tc_ok]; rfl) (fun it it' x e => by simp only [rests.add_times_loop0.body, e, bind_tc_ok]; rfl) ?_
  intro x j hj hx hc
  unfold rests.add_times_loop0_loop0
  refine row_loop _ x j (by omega) (fun c v => v.val = ((at' «to».val (256 * j.val + c)).val + (at' «from».val (256 * j.val + c)).val * b.val).bmod (2 ^ 64)) ?_ fun it it' x e => ?_
  swap; · simp only [rests.add_times_loop0_loop0.body, e, bind_tc_ok]; rfl
  intro c it it' y c1 e l1 c2
  simp only [rests.add_times_loop0_loop0.body, e, bind_tc_ok, lift]
  step with sget y j (by omega) as ⟨a, ea⟩
  step with aget a c c1 as ⟨u, eu⟩
  step with sget «from» j (by simp at h; omega) as ⟨a1, e1⟩
  step with aget a1 c c1 as ⟨w, ew⟩
  step with smut y j (by omega) as ⟨a2, back, e2, e3⟩
  step as ⟨a3, e4⟩
  refine ⟨_, _, ?_, rfl, by rw [e3, e4, e2]⟩
  rw [at_row _ _ c1, at_row _ _ c1, ← hc _ c1, ← c2, core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_mul_val_eq, bmod_add_left,
    show (IScalar.cast .I64 w).val = w.val by scalar_tac, eu, ea, ew, e1]
  rfl
theorem add_short_spec («to» «from» : Slice Short) (h : «to».length ≤ «from».length) : rests.add_short «to» «from» ⦃ r =>
    r.length = «to».length ∧ ∀ e < 256 * «to».length, (at' r.val e).val = ((at' «to».val e).val + (at' «from».val e).val).bmod (2 ^ 32) ⦄ := by
  unfold rests.add_short rests.add_short_loop0
  refine grid_loop _ (fun x j => rests.add_short_loop0_loop0 ⟨0#usize, 256#usize⟩ x «from» j) _
    (fun e (v : I32) => v.val = ((at' «to».val e).val + (at' «from».val e).val).bmod (2 ^ 32))
    (fun j it it' x e => by simp only [rests.add_short_loop0.body, e, bind_tc_ok]; rfl) (fun it it' x e => by simp only [rests.add_short_loop0.body, e, bind_tc_ok]; rfl) ?_
  intro x j hj hx hc
  unfold rests.add_short_loop0_loop0
  refine row_loop _ x j (by omega) (fun c v => v.val = ((at' «to».val (256 * j.val + c)).val + (at' «from».val (256 * j.val + c)).val).bmod (2 ^ 32)) ?_ fun it it' x e => ?_
  swap; · simp only [rests.add_short_loop0_loop0.body, e, bind_tc_ok]; rfl
  intro c it it' y c1 e l1 c2
  simp only [rests.add_short_loop0_loop0.body, e, bind_tc_ok, lift]
  step with sget y j (by omega) as ⟨a, ea⟩
  step with aget a c c1 as ⟨u, eu⟩
  step with sget «from» j (by simp at h; omega) as ⟨a1, e1⟩
  step with aget a1 c c1 as ⟨w, ew⟩
  step with smut y j (by omega) as ⟨a2, back, e2, e3⟩
  step as ⟨a3, e4⟩
  refine ⟨_, _, ?_, rfl, by rw [e3, e4, e2]⟩
  rw [at_row _ _ c1, at_row _ _ c1, ← hc _ c1, ← c2, core.num.I32.wrapping_add_val_eq, eu, ea, ew, e1]
  rfl
theorem add_long_spec («to» «from» : Slice Ints) (h : «to».length ≤ «from».length) : rests.add_long «to» «from» ⦃ r =>
    r.length = «to».length ∧ ∀ e < 256 * «to».length, (at' r.val e).val = ((at' «to».val e).val + (at' «from».val e).val).bmod (2 ^ 64) ⦄ := by
  unfold rests.add_long rests.add_long_loop0
  refine grid_loop _ (fun x j => rests.add_long_loop0_loop0 ⟨0#usize, 256#usize⟩ x «from» j) _
    (fun e (v : I64) => v.val = ((at' «to».val e).val + (at' «from».val e).val).bmod (2 ^ 64))
    (fun j it it' x e => by simp only [rests.add_long_loop0.body, e, bind_tc_ok]; rfl) (fun it it' x e => by simp only [rests.add_long_loop0.body, e, bind_tc_ok]; rfl) ?_
  intro x j hj hx hc
  unfold rests.add_long_loop0_loop0
  refine row_loop _ x j (by omega) (fun c v => v.val = ((at' «to».val (256 * j.val + c)).val + (at' «from».val (256 * j.val + c)).val).bmod (2 ^ 64)) ?_ fun it it' x e => ?_
  swap; · simp only [rests.add_long_loop0_loop0.body, e, bind_tc_ok]; rfl
  intro c it it' y c1 e l1 c2
  simp only [rests.add_long_loop0_loop0.body, e, bind_tc_ok, lift]
  step with sget y j (by omega) as ⟨a, ea⟩
  step with aget a c c1 as ⟨u, eu⟩
  step with sget «from» j (by simp at h; omega) as ⟨a1, e1⟩
  step with aget a1 c c1 as ⟨w, ew⟩
  step with smut y j (by omega) as ⟨a2, back, e2, e3⟩
  step as ⟨a3, e4⟩
  refine ⟨_, _, ?_, rfl, by rw [e3, e4, e2]⟩
  rw [at_row _ _ c1, at_row _ _ c1, ← hc _ c1, ← c2, core.num.I64.wrapping_add_val_eq, eu, ea, ew, e1]
  rfl
theorem settle_spec (x : Slice Ints) (h : ∀ e < 256 * x.length, |(at' x.val e).val| < 2 ^ 50) : rests.settle x ⦃ r =>
    r.length = x.length ∧ ∀ e < 256 * x.length, (at' r.val e).val = (((at' x.val e).val : Fq).val : ℤ) ⦄ := by
  unfold rests.settle rests.settle_loop0
  refine grid_loop _ (fun y j => rests.settle_loop0_loop0 ⟨0#usize, 256#usize⟩ y j) _
    (fun e (v : I64) => v.val = (((at' x.val e).val : Fq).val : ℤ))
    (fun j it it' x e => by simp only [rests.settle_loop0.body, e, bind_tc_ok]; rfl) (fun it it' x e => by simp only [rests.settle_loop0.body, e, bind_tc_ok]; rfl) ?_
  intro z j hj hx hc
  unfold rests.settle_loop0_loop0
  refine row_loop _ z j (by omega) (fun c v => v.val = (((at' x.val (256 * j.val + c)).val : Fq).val : ℤ)) ?_ fun it it' x e => ?_
  swap; · simp only [rests.settle_loop0_loop0.body, e, bind_tc_ok]; rfl
  intro c it it' y c1 e l1 c2
  simp only [rests.settle_loop0_loop0.body, e, bind_tc_ok, lift]
  step with sget y j (by omega) as ⟨a, ea⟩
  step with aget a c c1 as ⟨u, eu⟩
  have v : u = at' x.val (256 * j.val + c.val) := by rw [at_row _ _ c1, ← hc _ c1, ← c2, eu, ea]; rfl
  have b := h (256 * j.val + c.val) (by simp only [Slice.length]; omega)
  rw [← v] at b ⊢
  step with Mldsa.reduce_signed_spec u (by rw [abs_lt] at b; omega) as ⟨w, ew⟩
  step with smut y j (by omega) as ⟨a2, back, e2, e3⟩
  step as ⟨a3, e4⟩
  exact ⟨_, _, by rw [hcast32, ew, ZMod.val_intCast], rfl, by rw [e3, e4, e2]⟩
theorem numbers_spec (n : Usize) : rests.numbers n ⦃ v => nats v.val = range n.val ⦄ := by
  unfold rests.numbers rests.numbers_loop
  refine index_loop _ (fun k (v : Vec Usize) => nats v.val = range k) _ _ _ _ (by simp) (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' v hi e h
    simp only [rests.numbers_loop.body, e, bind_tc_ok]
    have l : v.val.length = i.val := by simpa [nats] using congrArg List.length h
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [List.range_succ, ← h, hw]; simp [nats]⟩
  · intro it it' v e h
    simp only [rests.numbers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem part_spec (hw : Words64) (count w parts : Usize) (hc : count.val ≤ 2 ^ 40) (h : w.val < parts.val) (hp : parts.val ≤ 2 ^ 20) : rests.part count w parts ⦃ r =>
    r.1.val = count.val * w.val / parts.val ∧ r.2.val = count.val * (w.val + 1) / parts.val ∧ r.1.val ≤ r.2.val ∧ r.2.val ≤ count.val ⦄ := by
  have big := Pingo.Words64.max hw
  have b1 : count.val * (w.val + 1) ≤ 2 ^ 40 * 2 ^ 20 := Nat.mul_le_mul hc (by omega)
  have b2 : count.val * w.val ≤ count.val * (w.val + 1) := Nat.mul_le_mul_left _ (by omega)
  unfold rests.part
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step as ⟨d, ed⟩
  step as ⟨f, ef⟩
  rw [eb, ef, ea, ed, ec]
  exact ⟨rfl, rfl, Nat.div_le_div_right b2, Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right _ h)⟩
omit [pingo.Keys] in
theorem rounded_spec (y : U64) (Y : ℤ) (h : (y.val : ℤ) ≡ Y [ZMOD 2 ^ 64]) (hY : |Y| < 2 ^ 62) : rests.rounded y ⦃ r => r.val = -((2 ^ 29 - Y) / 2 ^ 30) ⦄ := by
  have w : class.WEIGHT.val = 30 := by simp [class.WEIGHT]
  rw [abs_lt] at hY
  unfold rests.rounded
  step as ⟨a, ea⟩
  step as ⟨b, eb, _⟩
  simp only [lift, bind_tc_ok]
  have vb : b.val = 2 ^ 29 := by rw [eb, ea, w]; simp [U64.size, U64.numBits]
  have v : (UScalar.hcast .I64 (core.num.U64.wrapping_sub b y)).val = 2 ^ 29 - Y := by
    rw [UScalar.hcast_val_eq, core.num.U64.wrapping_sub_val_eq, vb]
    have := y.hBounds
    obtain ⟨c, hc⟩ := h.dvd
    simp only [UScalar.size, UScalarTy.numBits, IScalarTy.numBits, Int.bmod] at *
    split <;> omega
  step as ⟨c, ec, _⟩
  rw [v, w, Int.shiftRight_eq_div_pow] at ec
  simp only [core.num.I64.wrapping_neg, spec_ok]
  show (-c.bv).toInt = _
  rw [BitVec.toInt_neg, show c.bv.toInt = c.val from rfl, ec]
  exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)

end Refine.GlazeKeygen
