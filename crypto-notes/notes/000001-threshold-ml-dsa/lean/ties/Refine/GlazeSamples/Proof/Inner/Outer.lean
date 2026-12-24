import Refine.GlazeSamples.Proof.Inner.Back
import Refine.GlazeLasting.Proof.Meaning
import Refine.MoulinCore.Proof.Secret
/-! # The inner products -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Outer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset Own
open MoulinUnaided.Ring (big)

/-- Coefficient t of the sum over u of a_u x_u, over the integers. -/
def conv (k : ℕ) (a : ℕ → ℕ) (x : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ u ∈ range k, ∑ s ∈ range 256, (a (256 * u + s) : ℤ) * if s ≤ t then x (256 * u + (t - s)) else -x (256 * u + (256 + t - s))
theorem ntt_conv (k : ℕ) (a : ℕ → ℕ) (x : ℕ → ℤ) {i : ℕ} (hi : i < 256) : ntt (fun t => (conv k a x t : W)) i =
    ∑ u ∈ range k, ntt (fun t => (x (256 * u + t) : W)) i * ntt (fun t => (a (256 * u + t) : W)) i := by
  have h : (rho ^ (2 * Fips204.bitRev8 i + 1)) ^ 256 = -1 := by rw [← pow_mul, mul_comm, pow_mul, rho_half, pow_succ, pow_mul]; simp
  simp only [ntt, GlazeLasting.Ring.level_last _ hi, conv, Int.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_mul, mul_comm (∑ _ ∈ _, _), ← GlazeLasting.Ring.at_root h (fun s => (a (256 * u + s) : W)) fun t => (x (256 * u + t) : W)]
  simp only [sum_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_neg]
theorem conv_lt {k : ℕ} {a : ℕ → ℕ} {x : ℕ → ℤ} (hk : k ≤ 39) (ha : ∀ j, a j < 2 ^ 176) (hx : ∀ j, |x j| ≤ 2 ^ 24) (t : ℕ) : |conv k a x t| < 2 ^ 214 := by
  have one (u s : ℕ) : |(a (256 * u + s) : ℤ) * if s ≤ t then x (256 * u + (t - s)) else -x (256 * u + (256 + t - s))| ≤ 2 ^ 176 * 2 ^ 24 := by
    rw [abs_mul, Nat.abs_cast]
    refine mul_le_mul (by exact_mod_cast (ha _).le) ?_ (abs_nonneg _) (by positivity)
    split
    · exact hx _
    · rw [abs_neg]; exact hx _
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (256 * (2 ^ 176 * 2 ^ 24)) fun u _ =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun s _ => one u s).trans (by simp)))).trans_lt ?_
  have : (k : ℤ) ≤ 39 := by exact_mod_cast hk
  rw [card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_lt (by norm_num)

theorem count_spec (parts : Slice inner.Part) (h : Small (spans parts.val)) (w : Long) :
    inner.inner_loop0 ⟨0#usize, Slice.len parts⟩ parts 0#usize ⦃ r => r.val = (places (spans parts.val)).length ⦄ := by
  have big := w
  unfold inner.inner_loop0
  refine index_loop _ (fun k (r : Usize) => r.val = (places (spans (parts.val.take k))).length) _ _ _ _ (by simp) (by simp [places, spans]) ?_ ?_
  · intro p it it' r hp e I
    have hp : p.val < parts.val.length := by simpa using hp
    have few := (places_prefix parts.val (p.val + 1)).length_le.trans h.2.1
    rw [places_take hp, List.length_append, List.length_range'] at few ⊢
    simp only [inner.inner_loop0.body, e, bind_tc_ok]
    refine spec_bind (at_spec parts p hp) fun q eq => ?_
    rw [← eq] at few ⊢
    step as ⟨x, hx⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' r e I
    simp only [inner.inner_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
theorem filled {T : Type} (I : core.clone.Clone T) (x : T) (h : I.clone x = ok x) (n : Usize) : alloc.vec.from_elem I x n ⦃ r => r.val = List.replicate n.val x ⦄ :=
  spec_mono (alloc.vec.from_elem_spec I x n h) fun _ h => h.1
theorem batch_zero : ∃ b, inner.primes.Batch.Insts.CoreDefaultDefault.default = ok b := by
  simp [inner.primes.Batch.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]
theorem pairs_zero : ∃ b, inner.primes.Pairs.Insts.CoreDefaultDefault.default = ok b := by
  simp [inner.primes.Pairs.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]

theorem inner_spec [Wide.Laws] (w : Long) {v : inner.Vectors} {V : ℕ → List ℕ} {m x} (parts : Slice inner.Part) (xs : Slice I32)
    (H : Holds v fun e u => ntt fun t => (((V v.numbers.val[e]!.val)[256 * u + t]! : ℕ) : W)) (hV : ∀ e < v.numbers.val.length, ∀ j : ℕ, (V v.numbers.val[e]!.val)[j]! < 2 ^ 176)
    (hs : Small (spans parts.val)) (hn : ∀ y ∈ places (spans parts.val), y / 256 ∈ nats v.numbers.val) (hx : Short xs.val v.rank.val m x) :
    inner.inner v parts xs ⦃ r => Tags.Bigs r.val (m * (places (spans parts.val)).length) (table V v.rank.val (spans parts.val) x) ⦄ := by
  have nD := degree_val; have nG := group_val; have nB := batch_val; have big' := w; have rk := H.rank
  obtain ⟨⟨lx, ex⟩, hm, bx⟩ := hx
  have ex (j) (h : j < 256 * v.rank.val * m) : xs.val[j]!.val = x j := by rw [getElem!_pos xs.val j (by omega)]; exact ex j _
  have sx : ∀ y ∈ xs.val, |y.val| ≤ 2 ^ 24 := fun y my => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem my
    rw [← getElem!_pos xs.val j hj, ex j (by omega)]; exact bx j (by omega)
  have sx' (j : ℕ) : |xs.val[j]!.val| ≤ 2 ^ 24 := by
    by_cases c : j < xs.val.length
    · exact sx _ (by rw [getElem!_pos xs.val j c]; exact List.getElem_mem c)
    · rw [getElem!_neg xs.val j c]; decide
  unfold inner.inner
  refine spec_bind (pieces_spec w _ parts hs (by rwa [deref_val])) fun ⟨ps, read⟩ G => spec_bind (count_spec parts hs w) fun n hn' => ?_
  rw [deref_val] at G
  dsimp only at G
  set L := places (spans parts.val) with hL
  have few : L.length ≤ 2 ^ 20 := hs.2.1
  have lc : n.val = (cells ps.val).length := by rw [hn', G.list, List.length_map]
  have lr := G.chain.le.trans G.short
  have : m * L.length ≤ 2 ^ 10 * 2 ^ 20 := Nat.mul_le_mul hm few
  step as ⟨i2, q2⟩
  rw [nD] at q2
  step as ⟨c, qc⟩
  rw [Slice.len_val, Slice.length, lx, q2, Nat.mul_div_cancel_left _ (by omega)] at qc
  obtain ⟨b, eb⟩ := batch_zero; obtain ⟨p, ep⟩ := pairs_zero
  simp only [eb, ep, bind_tc_ok, Refine.Moulin.secret_new]
  refine spec_bind (filled _ b rfl _) fun four e4 => ?_
  step as ⟨i3, q3⟩
  refine spec_bind (filled _ _ rfl _) fun out eo => ?_
  step as ⟨i4, q4⟩
  refine spec_bind (filled _ p rfl _) fun hat eh => spec_bind totals_zero fun t0 z0 => ?_
  step as ⟨i6, q6⟩
  refine spec_bind (filled _ t0 rfl _) fun sums es => ?_
  step as ⟨g, hg⟩
  rw [nB, qc] at hg; rw [nD, nG] at q4; rw [nD] at q6; rw [qc, hn'] at q3
  unfold inner.inner_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec inner.primes.Batch × alloc.vec.Vec moulin_mpc.ring.int192.I192 × alloc.vec.Vec inner.primes.Pairs ×
    alloc.vec.Vec inner.primes.Totals) => s.1.val.length = 256 ∧ s.2.2.1.val.length = 256 * 13 ∧ Sum s.2.2.2.val read.val.length 0 0 ∧
    Filled s.2.1.val (m * L.length) L.length (min (4 * k) m) L.length fun a d => table V v.rank.val (spans parts.val) x (a + L.length * d)) _ _ _ _ (by simp)
    ⟨by rw [e4, List.length_replicate, nD], by rw [eh, List.length_replicate, q4], ⟨by simp [es, q6], fun e he i hi => by
      rw [es, getElem!_pos _ _ (by simp [q6]; omega), List.getElem_replicate]; exact z0⟩, by simp [eo, q3], by simp⟩ ?_ ?_
  · rintro r it it' ⟨f, o, h, s⟩ hr e ⟨I, J, K, M⟩
    dsimp only at I J K M
    simp only [inner.inner_loop1.body, e, bind_tc_ok, Refine.Moulin.secret_deref_mut, lift, alloc.vec.Vec.deref_mut]
    step as ⟨a, ha⟩
    rw [nB] at ha
    step as ⟨i1, q1⟩
    refine spec_bind (Pₘ := fun z : Usize => z.val = min i1.val 4) ?_ fun cnt hc => ?_
    · split
      · next d => have : i1.val < inner.BATCH.val := d; step as ⟨z, hz⟩; omega
      · next d => have : ¬ i1.val < inner.BATCH.val := d; exact (spec_ok _).2 (by omega)
    refine spec_bind (summed_spec w H _ xs a _ _ _ (by rw [deref_val]; exact G.held) (by rw [deref_val]; omega) hm lx sx (by omega) I J (by rwa [deref_val]))
      fun ⟨f', h', s'⟩ ⟨r1, r2, r3⟩ => ?_
    rw [deref_val] at r3
    have up : L.length * (a.val + cnt.val) ≤ L.length * m := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_comm _ m] at up
    step as ⟨i, qi⟩
    rw [hn'] at qi
    refine spec_bind (vec_from_mut o i (by rw [M.1]; omega)) fun ⟨y, back⟩ ⟨⟨y1, _⟩, y3⟩ => ?_
    refine spec_bind (joined_all w (n := v.rank.val) (z := fun e d => conv v.rank.val (fun j => (V v.numbers.val[read.val[e]!.val]!.val)[j]!)
      fun j => xs.val[256 * v.rank.val * col m a.val d + j]!.val) _ cnt n _ _ y (by rw [deref_val]; exact G.chain) (by omega) (by omega) (by omega)
      (by rwa [deref_val]) (by rw [hn', y1, M.1]; omega) rfl r1 (fun e he d t => ?_) ⟨r3.1, fun e he j hj d hd k => ?_⟩) fun ⟨s'', f'', y'⟩ ⟨u1, u2, u3, u4⟩ => ?_
    · exact conv_lt rk.2 (hV _ (G.held _ (by rw [getElem!_pos read.val e he]; exact List.getElem_mem he))) (fun _ => sx' _) t
    · have := r3.2 e he j hj d hd k
      beta_reduce
      rw [ntt_conv _ _ _ hj]
      simpa only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc] using this
    · obtain ⟨b1, b2⟩ := y3 y' (u3.trans y1)
      rw [deref_val, hn'] at u4
      refine (spec_ok _).2 ⟨_, rfl, u2, r2, u1, b1.trans M.1, fun j hj d hd => ?_⟩
      dsimp only at *
      rw [b2, M.1]
      by_cases lo : d < a.val
      · have : L.length * (d + 1) ≤ L.length * a.val := Nat.mul_le_mul_left _ lo
        rw [if_neg (by rw [Nat.mul_add] at this; omega)]; exact M.2 j hj d (by omega)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 lo)
        have : L.length * (d + 1) ≤ L.length * cnt.val := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this ⊢
        rw [if_pos (by omega), show j + (L.length * a.val + L.length * d) - i.val = j + L.length * d by omega, u4 j hj d (by omega), ← Nat.mul_add, table, ← hL,
          Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, zero_add, col, if_pos (by omega)]
        have hj' : j < (cells ps.val).length := by omega
        have cv := (cells_vector G.chain _ (List.getElem_mem hj')).2
        have lj : L[j]! = 256 * v.numbers.val[read.val[(cells ps.val)[j].1]!.val]!.val + (cells ps.val)[j].2 := by
          rw [G.list, getElem!_pos _ _ (by simpa using hj'), List.getElem_map]
        rw [value, lj, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt cv, Nat.mod_eq_of_lt cv, add_zero, getElem!_pos (cells ps.val) j hj', conv]
        congr 1
        refine sum_congr rfl fun u hu => sum_congr rfl fun s hs => ?_
        have hu := mem_range.1 hu; have hs := mem_range.1 hs
        have : 256 * v.rank.val * (a.val + d + 1) ≤ 256 * v.rank.val * m := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at this
        split <;> rw [ex _ (by omega)]
  · rintro it it' ⟨f, o, h, s⟩ e ⟨-, -, -, M⟩
    simp only [inner.inner_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, M.1, fun i hi => ?_⟩
    have lt : i < m * L.length := M.1 ▸ hi
    have pos : 0 < L.length := Nat.pos_of_ne_zero fun z => by simp [z] at lt
    have := M.2 (i % L.length) (Nat.mod_lt _ pos) (i / L.length) (by have := (Nat.div_lt_iff_lt_mul pos).2 lt; omega)
    beta_reduce at this
    rw [Nat.mod_add_div, getElem!_pos o.val i hi] at this
    exact this

end Refine.GlazeSamples.Inner.Outer
