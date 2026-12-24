import Refine.GlazeJoined.Proof.Prove.Text
/-! # The words of the witness agree with the integers of the text -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

attribute [local irreducible] shellT kcT fT
theorem adjoined_small {κ : List ℤ} {e : ℕ} (h : ∀ v ∈ κ, |v| < 2 ^ e) : Glaze.Small e (adjoined κ) := by
  have g (t : ℕ) : |κ[t]!| < 2 ^ e := by
    by_cases c : t < κ.length
    · rw [getElem!_pos κ t c]; exact h _ (List.getElem_mem c)
    · rw [getElem!_neg κ t c]; simp
  refine Glaze.small_iff.2 fun j hj => ?_
  rw [adjoined, Vector.getElem_ofFn]
  split_ifs
  · exact g _
  · simp
  · rw [abs_neg]; exact g _
theorem fT_le (s : Input) (x : Leaf) (B : ℤ) (hs : ∀ t : ℕ, |s.rotation[t]!| ≤ 2 ^ 15) (ha : ∀ t : ℕ, |x.a[t]!| ≤ B) (t : ℕ) :
    |(fT s x)[t]!| ≤ 257 * (2 ^ 15 * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (ha 0)
  unfold fT
  by_cases c : t < 257
  · rw [getElem!_pos _ t (by simpa using c), List.getElem_map]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 15 * B) fun i _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_mul (hs _) (ha _) (abs_nonneg _) (by norm_num)
  · rw [getElem!_neg _ t (by simpa using c)]; simp; positivity
theorem sqrt_facts (x : ℤ) : 0 ≤ x.sqrt ∧ (0 ≤ x → x.sqrt ^ 2 ≤ x ∧ x < (x.sqrt + 1) ^ 2) ∧ (x < 0 → x.sqrt = 0) := by
  refine ⟨Int.sqrt_nonneg x, fun h => ?_, fun h => by simp [Int.sqrt, Int.toNat_of_nonpos h.le]⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  simp only [Int.sqrt_natCast]
  exact ⟨by exact_mod_cast Nat.sqrt_le' n, by exact_mod_cast Nat.lt_succ_sqrt' n⟩

theorem values_agree {b : Block} {s : Input} {x : Leaf} (hf : s.Formed) (norm lo hi room inner pad f6 n1 slack radius N S c19 nn sh : I64)
    (hN : N.val = s.row.N1 ∧ S.val = s.row.slack) (hc : c19.val = 2 ^ 19 ∧ nn.val = 4101 ^ 2) (base : Base b x radius.val) (la : x.a.length = 257)
    (hn : norm.val = Glaze.sq x.a) (hl : lo.val = low[shellT s x]! ∧ hi.val = high[shellT s x]! ∧ Low32 lo hi) (hr : room.val = roomT b s)
    (hk : Glaze.sq (kcT b s) ≤ 2 ^ 58) (hp : pad.val = room.val.sqrt) (h6 : f6.val = (fT s x)[256]!)
    (hi' : Glaze.sq (kcT b s) ≤ s.row.b ^ 2 → Glaze.sq x.a ≤ 4101 ^ 2 →
      inner.val = ∑ t ∈ range 256, (kcT b s)[t]! * (fT s x)[t]! ∧ |inner.val| ≤ 2 ^ 60 ∧ |f6.val| ≤ 2 ^ 36)
    (h1 : n1.val = (core.num.I64.wrapping_add (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)) c19).val >>> (20 : ℕ))
    (hs : slack.val = (s.score - x.e (Fin.ofNat 4 s.attempt) - (s.row.C - radius.val * (s.row.m0 * n1.val + s.row.m1 * radius.val) : ℤ)).valMinAbs)
    (hh : sh.val = (n1.val <<< (20 : ℕ)).bmod I64.size) :
    let y := core.num.I64.wrapping_sub room (core.num.I64.wrapping_mul pad pad)
    let v := ints [core.num.I64.wrapping_sub nn norm, 0#i64, core.num.I64.wrapping_sub radius lo, core.num.I64.wrapping_sub hi radius, y,
      core.num.I64.wrapping_sub (core.num.I64.wrapping_add pad pad) y, core.num.I64.wrapping_add n1 N,
      core.num.I64.wrapping_add (core.num.I64.wrapping_sub (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)) sh) c19,
      core.num.I64.wrapping_add slack S]
    v[0]! = (valsT b s x radius.val)[0]! ∧ v[4]! = (valsT b s x radius.val)[4]! ∧ (0 ≤ v[0]! → 0 ≤ v[4]! →
      v = valsT b s x radius.val ∧ (∀ m < 9, |v[m]!| < 2 ^ 62) ∧ n1.val = n1T b s x ∧ Glaze.sq x.a ≤ 4101 ^ 2) := by
  intro y v
  obtain ⟨-, -, r0, r1, ra, -⟩ := base
  obtain ⟨-, -, -, -, -, -, -, b0, b1, -, s0, s1, n0, n2, -⟩ := hf
  have sa := sq_le x.a (2 ^ 13) fun v m => by have := ra v m; rw [abs_le]; omega
  rw [la] at sa
  have sk := (sq_le (kcT b s) _ fun v m => List.single_le_sum (l := (kcT b s).map (|·|)) (by simp) _ (List.mem_map_of_mem m)).1
  have bb : 0 ≤ s.row.b ^ 2 ∧ s.row.b ^ 2 ≤ 45200 ^ 2 := ⟨sq_nonneg _, by nlinarith⟩
  have rm : room.val = s.row.b ^ 2 - Glaze.sq (kcT b s) := hr
  obtain ⟨q0, q1, q2⟩ := sqrt_facts room.val
  rw [← hp] at q0 q1 q2
  have pp : pad.val ≤ 45200 ∧ pad.val * pad.val ≤ 45200 ^ 2 := by
    rcases lt_or_ge room.val 0 with c | c
    · rw [q2 c]; norm_num
    · have := (q1 c).1; exact ⟨by nlinarith, by nlinarith⟩
  have p0 := mul_self_nonneg pad.val
  have m1 := mul64 pad pad (by rw [abs_lt]; omega)
  have vy : y.val = room.val - pad.val * pad.val := by rw [← m1]; exact sub64 _ _ (by rw [m1, abs_lt]; omega)
  have v0 := sub64 nn norm (by rw [abs_lt]; omega)
  have e0 : v[0]! = (core.num.I64.wrapping_sub nn norm).val := rfl
  have e4 : v[4]! = y.val := rfl
  refine ⟨by rw [e0, v0, hc.2, hn]; rfl, by rw [e4, vy, hp, hr, ← pow_two]; rfl, fun g0 g4 => ?_⟩
  obtain ⟨i1, i2, i3⟩ := hi' (by omega) (by omega)
  obtain ⟨l1, l2, l3, l4⟩ := hl
  have m2 := abs_le.1 (show |pad.val * f6.val| ≤ 2 ^ 52 by
    rw [abs_mul]; exact (mul_le_mul (b := 2 ^ 16) (by rw [abs_le]; omega) i3 (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have i2 := abs_le.1 i2
  have m3 := mul64 pad f6 (by rw [abs_lt]; omega)
  have a1 := add64 inner (core.num.I64.wrapping_mul pad f6) (by rw [m3, abs_lt]; omega)
  have vi : (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)).val = innerT b s x := by rw [a1, m3, i1, h6, hp, hr]; rfl
  rw [add64 (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)) c19 (by rw [abs_lt]; omega), shr_eq, hc.1] at h1
  have vn : n1.val = n1T b s x := by rw [h1, vi]; rfl
  rw [shl64 _ _ (by rw [abs_lt]; omega)] at hh
  have bs : |slack.val| < 2 ^ 44 := by
    rw [hs, ← Int.natCast_natAbs]; exact_mod_cast (ZMod.natAbs_valMinAbs_le _).trans_lt (by decide)
  have bs := abs_lt.1 bs
  have v2 := sub64 radius lo (by rw [abs_lt]; omega)
  have v3 := sub64 hi radius (by rw [abs_lt]; omega)
  have a5 := add64 pad pad (by rw [abs_lt]; omega)
  have v5 := sub64 (core.num.I64.wrapping_add pad pad) y (by rw [abs_lt]; omega)
  have v6 := add64 n1 N (by rw [abs_lt]; omega)
  have a7 := sub64 (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)) sh (by rw [abs_lt]; omega)
  have v7 := add64 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add inner (core.num.I64.wrapping_mul pad f6)) sh) c19 (by rw [abs_lt]; omega)
  have v8 := add64 slack S (by rw [abs_lt]; omega)
  refine ⟨?_, fun m hm => ?_, vn, by omega⟩
  · simp only [v, ints, List.map_cons, List.map_nil, valsT, v0, v2, v3, v5, v6, v7, v8, a5, a7, vy, hh, hc.1, hc.2, hn, l1, l2, ← hr, ← hp, ← vn,
      ← vi, hN.1, hN.2, slackT, ← hs, pow_two pad.val, two_mul pad.val, mul_comm n1.val (2 ^ 20)]
    rfl
  · rw [abs_lt]
    interval_cases m <;> simp only [v, ints, List.map_cons, List.getElem!_cons_succ, List.getElem!_cons_zero] <;> first | omega | decide

end Refine.GlazeJoined.Prover
