import Mathlib.Tactic
import Sylvanite.Gen.Sample
import Sylvanite.Spec.Sample
import Sylvanite.Spec.Lemmas.Eqns.Spec.Sample
/-! The base sampler of sample.rs computes `Spec.Sample.base`. -/
open Aeneas Aeneas.Std sylvanite_core Sylvanite.Spec.Sample

set_option maxRecDepth 8192

namespace Sylvanite.Impl.Sample

theorem FAST_val : sample_table.FAST.val.map (·.val) = fastTable := by
  unfold sample_table.FAST; decide +kernel

theorem SLOW_val : sample_table.SLOW.val.map (·.val) = slowTable := by
  unfold sample_table.SLOW; decide +kernel

theorem fast_lt : ∀ t ∈ fastTable, t < 2 ^ 31 := by decide +kernel
theorem slow_lt : ∀ t ∈ slowTable, t < 2 ^ 127 := by decide +kernel
theorem fast_length : fastTable.length = 96 := by decide +kernel
theorem slow_length : slowTable.length = 255 := by decide +kernel

theorem fastMag_le (u : ℕ) : fastMag u ≤ 96 := fast_length ▸ List.countP_le_length
theorem slowMag_le (u : ℕ) : slowMag u ≤ 255 := slow_length ▸ List.countP_le_length

theorem countP_take_succ (l : List ℕ) (u j : ℕ) (h : j < l.length) :
    (l.take (j + 1)).countP (· ≤ u) = (l.take j).countP (· ≤ u) + if l[j] ≤ u then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.countP_append]; simp [List.countP_cons]

@[step] theorem fast_mag_spec (u : U32) (hu : u.val < 2 ^ 31) :
    sample.fast_mag u ⦃ r => r.val = fastMag u.val ⦄ := by
  unfold sample.fast_mag
  have hl : sample.fast_mag_loop u 0#u32 0#usize ⦃ b => b.val + fastMag u.val = 96 ⦄ := by
    unfold sample.fast_mag_loop
    apply loop.spec_decr_nat (fun (p : U32 × Usize) => 96 - p.2.val)
      (fun p => p.2.val ≤ 96 ∧ p.1.val + (fastTable.take p.2.val).countP (· ≤ u.val) = p.2.val)
    · rintro ⟨b, j⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold sample.fast_mag_loop.body
      split
      · have hj : j.val < 96 := by scalar_tac
        have hj' : j.val < fastTable.length := fast_length ▸ hj
        step as ⟨t, ht⟩
        have e : t.val = fastTable[j.val] := by simp only [ht, ← FAST_val, List.getElem_map]
        have hlt := fast_lt _ (List.getElem_mem hj')
        step as ⟨d, hd⟩
        have hd' : d.val = (u.val + (2 ^ 32 - t.val)) % 2 ^ 32 := by
          rw [hd]; simp [U32.size, U32.numBits]
        step as ⟨s, hs, _⟩
        rw [Nat.shiftRight_eq_div_pow] at hs
        step as ⟨b1, hb1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1, countP_take_succ _ _ _ hj']
        split_ifs <;> omega
      · have : j.val = 96 := by scalar_tac
        simp only [WP.spec_ok]
        rw [this, List.take_of_length_le fast_length.le] at h2
        exact h2
    · simp
  step with hl as ⟨b, hb⟩
  step as ⟨r, hr⟩
  omega

@[step] theorem slow_mag_spec (u : U128) (hu : u.val < 2 ^ 127) :
    sample.slow_mag u ⦃ r => r.val = slowMag u.val ⦄ := by
  unfold sample.slow_mag
  have hl : sample.slow_mag_loop u 0#u128 0#usize ⦃ b => b.val + slowMag u.val = 255 ⦄ := by
    unfold sample.slow_mag_loop
    apply loop.spec_decr_nat (fun (p : U128 × Usize) => 255 - p.2.val)
      (fun p => p.2.val ≤ 255 ∧ p.1.val + (slowTable.take p.2.val).countP (· ≤ u.val) = p.2.val)
    · rintro ⟨b, j⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold sample.slow_mag_loop.body
      split
      · have hj : j.val < 255 := by scalar_tac
        have hj' : j.val < slowTable.length := slow_length ▸ hj
        step as ⟨t, ht⟩
        have e : t.val = slowTable[j.val] := by simp only [ht, ← SLOW_val, List.getElem_map]
        have hlt := slow_lt _ (List.getElem_mem hj')
        step as ⟨d, hd⟩
        have hd' : d.val = (u.val + (2 ^ 128 - t.val)) % 2 ^ 128 := by
          rw [hd]; simp [U128.size, U128.numBits]
        step as ⟨s, hs, _⟩
        rw [Nat.shiftRight_eq_div_pow] at hs
        step as ⟨b1, hb1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1, countP_take_succ _ _ _ hj']
        split_ifs <;> omega
      · have : j.val = 255 := by scalar_tac
        simp only [WP.spec_ok]
        rw [this, List.take_of_length_le slow_length.le] at h2
        exact h2
    · simp
  step with hl as ⟨b, hb⟩
  step as ⟨r, hr⟩
  omega

/-- The pool as one integer, a byte per entry, the first in the low byte. -/
def pack (p : List ℕ) : ℕ := p.foldr (fun m a => a * 256 + m) 0

theorem pack_head {p : List ℕ} (h : ∀ m ∈ p, m ≤ 255) : pack p % 256 = p.headD 0 := by
  cases p with
  | nil => rfl
  | cons m p => have := h m (by simp); simp only [pack, List.foldr_cons, List.headD_cons]; omega

theorem pack_tail {p : List ℕ} (h : ∀ m ∈ p, m ≤ 255) : pack p / 256 = pack p.tail := by
  cases p with
  | nil => rfl
  | cons m p => have := h m (by simp); simp only [pack, List.foldr_cons, List.tail_cons]; omega

theorem pool_le : ∀ (c : List (BitVec 64)), ∀ m ∈ pool c, m ≤ 255
  | [] => by simp [pool]
  | [_] => by simp [pool]
  | _ :: _ :: r => by
    simp only [pool, List.forall_mem_cons]; exact ⟨slowMag_le _, pool_le r⟩

@[step] theorem fill_pool_spec (coins : Slice U64) (h : 32 ≤ coins.length) :
    sample.fill_pool coins ⦃ r => r.val = pack (pool ((coins.val.map (·.bv)).take 32)) ⦄ := by
  unfold sample.fill_pool sample.fill_pool_loop
  apply loop.spec_decr_nat (fun (p : U128 × Usize) => p.2.val)
    (fun p => p.2.val ≤ 16 ∧ p.1.val < 256 ^ (16 - p.2.val) ∧
      p.1.val = pack (pool (((coins.val.map (·.bv)).take 32).drop (2 * p.2.val))))
  · rintro ⟨q, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold sample.fill_pool_loop.body
    split
    · step*
      · have := i9.hBounds
        rw [u_post, Nat.shiftRight_eq_div_pow]; scalar_tac
      have hi : i.val = i1.val + 1 := by omega
      have b4 : i4.val < 2 ^ 64 := i4.bv.isLt
      have b7 : i7.val < 2 ^ 64 := i7.bv.isLt
      have e5 : i5.val = i4.val := by
        rw [i5_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (b4.trans (by decide))
      have e8 : i8.val = i7.val := by
        rw [i8_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (b7.trans (by decide))
      have sz : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
      have e9 : i9.val = i4.val * 2 ^ 64 + i7.val := by
        rw [i9_post, UScalar.val_or, i6_post, e5, e8, sz, Nat.mod_eq_of_lt,
          ← Nat.shiftLeft_add_eq_or_of_lt b7, Nat.shiftLeft_eq]
        rw [Nat.shiftLeft_eq]; omega
      have hm := slowMag_le u.val
      have hq : 256 ^ (16 - i1.val) = 256 ^ (16 - i.val) * 256 := by
        rw [← pow_succ]; congr 1; omega
      have hq' : 256 ^ (16 - i.val) ≤ 256 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e1 : pool1.val = q.val * 256 + slowMag u.val := by
        rw [pool1_post, UScalar.val_or, i10_post, i11_post, sz, Nat.mod_eq_of_lt,
          ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
        rw [Nat.shiftLeft_eq]; omega
      refine ⟨by omega, by omega, ?_, by omega⟩
      have hl : ((coins.val.map (·.bv)).take 32).length = 32 := by simp; omega
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), pool, pack,
        List.foldr_cons, ← pack, show 2 * i1.val + 1 + 1 = 2 * i.val by omega, ← h3, e1, u_post, e9,
        Nat.shiftRight_eq_div_pow, i4_post, i7_post]
      simp [i3_post, i2_post]
    · have : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      simpa [this] using h3
  · refine ⟨le_rfl, by simp, ?_⟩
    rw [List.drop_of_length_le (by simp)]; rfl

theorem select_toNat (a b m : BitVec 128) (c : Prop) [Decidable c]
    (h : m = if c then BitVec.allOnes 128 else 0) :
    (a &&& ~~~m ||| b &&& m).toNat = if c then b.toNat else a.toNat := by
  subst h; split_ifs <;> simp only [BitVec.not_allOnes, BitVec.and_zero, BitVec.and_allOnes,
    BitVec.zero_or, BitVec.ofNat_eq_ofNat, BitVec.not_zero, BitVec.or_zero]

theorem hcast_i32 {ty : UScalarTy} (x : UScalar ty) (h : x.val ≤ 255) :
    (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)

@[step] theorem base_step_spec (x : U32) (q : U128) :
    sample.base_step x q ⦃ a r =>
      a.val = signed x.val (if fastMag (x.val / 2) = 96 then q.val % 256 else fastMag (x.val / 2)) ∧
      r.val = if fastMag (x.val / 2) = 96 then q.val / 256 else q.val ⦄ := by
  unfold sample.base_step
  have := fastMag_le (x.val / 2)
  step as ⟨i, hi, _⟩
  have hx : x.val < 2 ^ 32 := by scalar_tac
  rw [Nat.shiftRight_eq_div_pow, pow_one] at hi
  step as ⟨f, hf⟩
  rw [hi] at hf
  rw [← hf] at this ⊢
  step as ⟨i1, h1⟩
  step as ⟨i2, h2, _⟩
  rw [Nat.shiftRight_eq_div_pow] at h2
  iterate 9 step
  have e4 : i4.val = i2.val := by rw [i4_post, i3_post]; simp
  have e5 : i5.val = f.val := by rw [i5_post]; simp
  have e8 : i8.val = q.val % 256 := by
    rw [i8_post, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod q.val 8
  have hv : hit.val = (2 ^ 128 - i4.val) % 2 ^ 128 := by rw [hit_post]; simp [U128.size, U128.numBits]
  have hb : hit.bv = if f.val = 96 then BitVec.allOnes 128 else 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [UScalar.bv_toNat, hv]
    split_ifs
    · rw [show i4.val = 1 by omega]; rfl
    · rw [show i4.val = 0 by omega]; rfl
  have e10 : i10.val = if f.val = 96 then q.val % 256 else f.val := by
    have : i10.bv = i5.bv &&& ~~~hit.bv ||| i8.bv &&& hit.bv := by
      refine i10_post1.trans ?_
      rw [i9_post1, i7_post1, i6_post]; rfl
    rw [show i10.val = i10.bv.toNat from rfl, this, select_toNat _ _ _ _ hb, ← e8]
    split_ifs
    exacts [rfl, e5]
  have b10 : i10.val ≤ 255 := by rw [e10]; split_ifs <;> omega
  step as ⟨mag, hmag⟩
  have em : mag.val = i10.val := by rw [hmag, hcast_i32 _ b10]
  step as ⟨i11, h11⟩
  step as ⟨i12, _, h12⟩
  step as ⟨i13, h13, _⟩
  step as ⟨i14, _, h14⟩
  step as ⟨r, _, hr⟩
  have er : r.val = if f.val = 96 then q.val / 256 else q.val := by
    have : r.bv = q.bv &&& ~~~hit.bv ||| i13.bv &&& hit.bv := by
      refine hr.trans ?_
      rw [h14, h12, h11]; rfl
    rw [show r.val = r.bv.toNat from rfl, this, select_toNat _ _ _ _ hb]
    rw [Nat.shiftRight_eq_div_pow] at h13
    split_ifs
    exacts [h13, rfl]
  step as ⟨i15, h15, _⟩
  have e15 : i15.val = x.val % 2 := by
    rw [h15, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod x.val 1
  step as ⟨i16, h16⟩
  step as ⟨sg, hsg⟩
  have es : sg.val = i15.val := by rw [hsg, h16, hcast_i32 _ (by omega)]
  step as ⟨i17, h17⟩
  step as ⟨i18, h18⟩
  have h18' : i18.val = 1 ∨ i18.val = -1 := by omega
  have hb1 : I32.min ≤ mag.val * i18.val ∧ mag.val * i18.val ≤ I32.max := by
    have m1 : I32.min = -2147483648 := by simp [I32.min, I32.numBits]
    have m2 : I32.max = 2147483647 := by simp [I32.max, I32.numBits]
    rcases h18' with h | h <;> rw [h] <;> omega
  obtain ⟨hb1, hb2⟩ := hb1
  step as ⟨a, ha⟩
  refine ⟨?_, er⟩
  rw [← e10, ha, em, h18, h17, es, e15, signed]
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;> simp [h]

/-- What is left of the pool after one sample. -/
def poolNext (x : ℕ) (p : List ℕ) : List ℕ := if fastMag (x / 2) = 96 then p.tail else p

theorem base_step_pool (x : U32) (q : U128) (p : List ℕ) (hp : ∀ m ∈ p, m ≤ 255)
    (hq : q.val = pack p) :
    sample.base_step x q ⦃ a r => |a.val| ≤ 255 ∧ r.val = pack (poolNext x.val p) ∧
      (∀ m ∈ poolNext x.val p, m ≤ 255) ∧
      ∀ xs, baseRun (x.val :: xs) p = a.val :: baseRun xs (poolNext x.val p) ⦄ := by
  step as ⟨a, r, ha, hr⟩
  have := fastMag_le (x.val / 2)
  refine ⟨?_, ?_, ?_, fun xs => ?_⟩
  · rw [ha, signed, abs_le]; split_ifs <;> omega
  · rw [hr, hq, poolNext]; split_ifs
    exacts [pack_tail hp, rfl]
  · rw [poolNext]; split_ifs
    exacts [fun m hm => hp m (List.mem_of_mem_tail hm), hp]
  · rw [ha, hq, baseRun, poolNext, pack_head hp]; split_ifs <;> rfl

theorem take_set_set {α} (l : List α) (n : ℕ) (a b : α) (h : n + 1 < l.length) :
    ((l.set n a).set (n + 1) b).take (n + 2) = l.take n ++ [a, b] := by
  rw [List.take_succ_eq_append_getElem (by simpa), List.take_succ_eq_append_getElem (by simp; omega)]
  simp [List.take_set_of_le]

@[step] theorem base_fill_spec (coins : Slice U64) (out : Slice I32) (k : ℕ)
    (ho : out.length = 2 * k) (hc : 32 + k ≤ coins.length) :
    sample.base_fill coins out ⦃ r => r.length = out.length ∧
      r.val.map (·.val) = base ((coins.val.map (·.bv)).take (32 + k)) ∧
      ∀ x ∈ r.val, |x.val| ≤ 255 ⦄ := by
  unfold sample.base_fill
  step as ⟨q0, hq0⟩
  step as ⟨n, hn⟩
  have hn : n.val = k := by scalar_tac
  set ws := (coins.val.map (·.bv)).take (32 + k) with hws
  have hl : ws.length = 32 + k := by simp [hws]; omega
  unfold sample.base_fill_loop
  apply loop.spec_decr_nat (fun (s : Slice I32 × U128 × Usize) => k - s.2.2.val)
    (fun s => s.2.2.val ≤ k ∧ s.1.length = out.length ∧
      (∀ x ∈ s.1.val.take (2 * s.2.2.val), |x.val| ≤ 255) ∧
      ∃ p, (∀ m ∈ p, m ≤ 255) ∧ s.2.1.val = pack p ∧
        (s.1.val.take (2 * s.2.2.val)).map (·.val) ++ baseRun (halves (ws.drop (32 + s.2.2.val))) p
          = base ws)
  · rintro ⟨o, q, i⟩ ⟨h1, h2, h3, p, hp, hq, h4⟩
    dsimp only at h1 h2 h3 hq h4 ⊢
    unfold sample.base_fill_loop.body
    split
    · have hi : i.val < k := by scalar_tac
      have pw : sample.POOL_WORDS.val = 32 := by unfold sample.POOL_WORDS; rfl
      step as ⟨i1, hi1⟩
      step as ⟨w, hw⟩
      step as ⟨lo, hlo⟩
      step with base_step_pool lo q p hp hq as ⟨a, q1, ba, hq1, hp1, ra⟩
      step as ⟨i3, hi3, _⟩
      step as ⟨up, hup⟩
      step with base_step_pool up q1 _ hp1 hq1 as ⟨b, q2, bb, hq2, hp2, rb⟩
      step as ⟨i5, hi5⟩
      step as ⟨o1, ho1⟩
      step as ⟨i6, hi6⟩
      step as ⟨o2, ho2⟩
      step as ⟨i7, hi7⟩
      have bw : w.val < 2 ^ 64 := w.bv.isLt
      have elo : lo.val = w.val % 2 ^ 32 := by rw [hlo, UScalar.cast_val_eq]; rfl
      have eup : up.val = w.val / 2 ^ 32 := by
        rw [hup, UScalar.cast_val_eq, hi3, Nat.shiftRight_eq_div_pow]
        exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
      have ht : o2.val.take (2 * i7.val) = o.val.take (2 * i.val) ++ [a, b] := by
        rw [ho2, ho1, Slice.set_val_eq, Slice.set_val_eq, hi6, hi5, hi7]
        exact take_set_set _ _ _ _ (show 2 * i.val + 1 < o.length by omega)
      have hd : ws.drop (32 + i.val) = w.bv :: ws.drop (32 + i7.val) := by
        rw [List.drop_eq_getElem_cons (by omega), hi7]
        simp [hws, hw, hi1, pw, add_assoc]
      refine ⟨by omega, by simp [ho2, ho1, h2], ?_, ⟨_, hp2, hq2, ?_⟩, by omega⟩
      · rw [ht]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (hx | rfl | rfl)
        exacts [h3 x hx, ba, bb]
      · rw [← h4, ht, hd, halves, show w.bv.toNat = w.val from rfl, ← elo, ← eup, ra, rb]; simp
    · have hi : i.val = k := by scalar_tac
      simp only [WP.spec_ok]
      rw [hi, List.take_of_length_le (by scalar_tac)] at h3 h4
      rw [List.drop_of_length_le hl.le] at h4
      exact ⟨h2, by simpa [halves, baseRun] using h4, h3⟩
  · refine ⟨by simp, rfl, by simp, _, pool_le _, hq0, ?_⟩
    simp [base, hws, List.take_take]

end Sylvanite.Impl.Sample
