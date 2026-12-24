import Refine.SeedEngine.Proof.CheckBits.Column
import Refine.SeedEngine.Proof.CheckBits.Turn
import Refine.SeedEngine.Proof.CheckBits.Shift
import Refine.SeedEngine.Proof.CheckBits.Sums
/-! # One place of a fold of groups -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} {s : store.Store} {x : Mem}

theorem repeat_at {T : Type} [Inhabited T] {N : Usize} (v : T) {j : ℕ} (h : j < N.val) : (Array.repeat N v).val[j]! = v := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h)]; simp
theorem factors_spec (W : Words64) (hP : Check.All.Base P) (M : Usize) (hM : M.val = deg P) (a : Slice k.K) (ha : a.val.length = 8) (scale : k.K) :
    check.bits.factors M P a scale ⦃ f => Factored M.val f (elsK a.val) (elK scale) ⦄ := by
  have hm := hP.deg_bounds
  unfold check.bits.factors
  refine spec_bind (powers_spec W hP M hM) fun z hz => ?_
  step as ⟨n, hn⟩
  unfold check.bits.factors_loop
  refine spec_bind (fill_loop _ (fun j v => elK v = (elsK a.val).getD (j / M.val) 0 * zeta M.val ^ (j % M.val) * elK scale)
    _ _ _ (by simp) (by show _ ≤ 64; omega) ?_ ?_) ?_
  · intro j it it' y _ hj e _ _
    have h8 : j.val / M.val < 8 := Nat.div_lt_of_lt_mul (by omega)
    have hc : j.val % M.val < M.val := Nat.mod_lt _ (by omega)
    simp only [check.bits.factors_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step with Gaps.read_slice as ⟨k1, h1⟩
    step as ⟨c, hc'⟩
    step with Gaps.read_array as ⟨k2, h2⟩
    step as ⟨k3, h3⟩
    step as ⟨k4, h4⟩
    step as ⟨y', hy⟩
    exact ⟨k4, by rw [h4, h3, h1, h2, hz _ (by omega), hc', hi, elsK_getD _ (by omega)], by rw [hy]⟩
  · intro it it' y e
    simp [check.bits.factors_loop.body, e]
  · rintro l ⟨h1, h2⟩
    refine spec_bind (transpose_spec l l) ?_
    rintro ⟨u, p⟩ hp
    exact (spec_ok _).2 ⟨fun j hj => h1 j (by simp) (by omega), fun j hj hj' => (h2 j (.inr (by omega))).trans (repeat_at _ hj'), hp⟩
theorem new_spec : check.bits.Room.new ⦃ r => Tabled r.tables ⦄ := by
  unfold check.bits.Room.new
  refine (spec_ok _).2 fun j hj => ?_
  dsimp only
  rw [repeat_at _ hj]
  exact repeat_at _ (by simp)
/-- A sum over the planes of eight blocks. -/
theorem planes_eight {m : ℕ} (hm : 0 < m) (y : List k.K) (l : ℕ) (w : ℕ → K) (f : ℕ → K) (a : List K) (scale : K)
    (hf : ∀ i < 8, ∀ c < m, f (m * i + c) = w i * (a.getD ((m * i + c) / m) 0 * zeta m ^ ((m * i + c) % m) * scale)) :
    ∑ j ∈ range (8 * m), B y[j]! l * f j = scale * ∑ i ∈ range 8, a.getD i 0 * (w i * pt m y (m * i) l) := by
  rw [mul_comm 8, sum_blocks, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [pt, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hc : c < m := by simpa using hc
  rw [hf i (by simpa using hi) c hc, Nat.mul_add_div hm, Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, add_zero]
  ring
theorem roomAdd_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (g : check.Groups k.K)
    (hg : Fine P x g) (r : check.bits.Room) (ht : Tabled r.tables) (i : Usize) (f : check.bits.Factors) {a : List K} {scale : K}
    (hf : Factored M.val f a scale) (start : Bool) :
    check.bits.Room.add M r s g i f start ⦃ r' => Tabled r'.tables ∧ ∀ l < 256,
      rowSum r'.left.rows l = (if start then 0 else rowSum r.left.rows l) + scale * onceL g x a i.val l ∧
      rowSum r'.right.rows l = (if start then 0 else rowSum r.right.rows l) + scale * onceR g x a i.val l ⦄ := by
  have hm := hP.deg_bounds
  have hd : Degree M.val := hM ▸ hP.degree
  unfold check.bits.Room.add
  refine spec_bind (Pₘ := fun keep => keep = if start then 0#u64 else core.num.U64.MAX) (by split <;> simp) fun keep hk => ?_
  step as ⟨s0, h0⟩
  step as ⟨s1, b1, h1, hb1⟩
  step as ⟨s2, b2, h2, hb2⟩
  step as ⟨s3, b3, h3, hb3⟩
  have l0 : s0.val = f.list.val := by rw [h0]; simp
  have l1 : s1.val.length = 64 := by rw [h1]; simp
  have l2 : s2.val.length = 64 := by rw [h2]; simp
  have l3 : s3.val.length = 64 := by rw [h3]; simp
  refine spec_bind (column_spec W hP hs M hM g hg i s0 s1 s2 s3 (by rw [l0]; simp; omega) (by omega) (by omega) (by omega)) ?_
  rintro ⟨s4, s5, s6⟩ ⟨⟨c1, c2, c3⟩, c4, c5⟩
  have e4 : (b1 s4).val = s4.val := by rw [hb1]; exact Array.from_slice_val _ _ (c1.trans l1)
  have e5 : (b2 s5).val = s5.val := by rw [hb2]; exact Array.from_slice_val _ _ (c2.trans l2)
  have e6 : (b3 s6).val = s6.val := by rw [hb3]; exact Array.from_slice_val _ _ (c3.trans l3)
  refine spec_bind (transpose_spec _ _) ?_
  rintro ⟨u, p⟩ hp
  refine spec_bind (add_spec W M hd r.left r.tables p (b2 s5) (b1 s4) keep start hk ht hp fun j hj hj' => ?_) ?_
  · rw [e4, (c4 j hj).1, h1]; exact repeat_at _ hj'
  rintro ⟨s7, t1⟩ ⟨p1, p2⟩
  refine spec_bind (add_spec W M hd r.right t1 f.picks (b3 s6) f.list keep start hk p1 hf.picks hf.zero) ?_
  rintro ⟨s8, t2⟩ ⟨p3, p4⟩
  have lt : ∀ n < 8, ∀ c < M.val, M.val * n + c < 8 * M.val := fun n hn c hc => by nlinarith
  refine (spec_ok _).2 ⟨p3, fun l hl => ⟨?_, ?_⟩⟩
  · rw [p2 l hl, e4, e5, planes_eight (by omega) _ l (fun n => wAt g n i.val) _ a scale fun n hn c hc => by
      rw [(c5 n hn).1 c hc, l0, hf.list _ (lt n hn c hc)], onceL]
    congr 2
    exact sum_congr rfl fun n hn => by rw [((c5 n (by simpa using hn)).2 l hl).1]
  · rw [p4 l hl, e6, planes_eight (by omega) _ l (fun _ => 1) _ a scale fun n hn c hc => by
      rw [hf.list _ (lt n hn c hc), one_mul], onceR]
    congr 2
    exact sum_congr rfl fun n hn => by rw [((c5 n (by simpa using hn)).2 l hl).2, one_mul]
theorem roomTake_spec (r : check.bits.Room) (u v : Slice k.K) (hu : u.val.length = 256) (hv : v.val.length = 256) :
    check.bits.Room.take r u v ⦃ r' u' v' => r'.tables = r.tables ∧ u'.val.length = 256 ∧ v'.val.length = 256 ∧
      ∀ l < 256, elK u'.val[l]! = gen ^ l * rowSum r.left.rows l ∧ elK v'.val[l]! = rowSum r.right.rows l ⦄ := by
  unfold check.bits.Room.take
  refine spec_bind (turn_spec _) fun a ha => ?_
  refine spec_bind (shift_spec _) fun b hb => ?_
  refine spec_bind (take_spec _ _ hu) fun c hc => ?_
  refine spec_bind (turn_spec _) fun d hd => ?_
  refine spec_bind (take_spec _ _ hv) fun e he => ?_
  exact (spec_ok _).2 ⟨rfl, hc.1, he.1, fun l hl => ⟨by rw [hc.2 l hl, hb l hl, ha l hl], by rw [he.2 l hl, hd l hl]⟩⟩

end Refine.SeedEngine.Batch.Proof.Bits
