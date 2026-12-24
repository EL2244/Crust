import Refine.GlazeJoined.Proof.Steer.Base
/-! # The hashes of all choices -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

variable (pos x : ℕ → ℕ)
/-- What the moves below m that the choice names add to byte j. -/
def mask (ch j : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => mask ch j m ^^^ if ch.testBit m ∧ pos m = j then x m else 0
variable {pos x}
theorem mask_congr {ch ch' j : ℕ} (h : ∀ n, pos n = j → (ch.testBit n ↔ ch'.testBit n)) (m : ℕ) : mask pos x ch j m = mask pos x ch' j m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [mask, mask, ih]; exact congrArg _ (if_congr (and_congr_left (h m)) rfl rfl)
theorem mask_set {ch ch' n : ℕ} (j : ℕ) (h0 : ¬ ch.testBit n) (h : ∀ i, ch'.testBit i ↔ ch.testBit i ∨ i = n) (m : ℕ) :
    mask pos x ch' j m = mask pos x ch j m ^^^ if n < m ∧ pos n = j then x n else 0 := by
  induction m with
  | zero => simp [mask]
  | succ m ih =>
    rw [mask, mask, ih]
    simp only [h]
    by_cases c : m = n
    · subst c; simp [h0]
    · rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm (if n < m ∧ _ then _ else _)]
      simp only [c, or_false, show n < m + 1 ↔ n < m by omega]
variable (pos x) in
/-- The first a bytes of the input under a choice. -/
def flipped (inp : ℕ → ℕ) (ch a : ℕ) : Bytes := (List.range a).map fun j => .ofNat 256 (inp j ^^^ mask pos x ch j 10)
theorem bit_spec (c n : Usize) (hn : n.val < 32) : (c >>> n : Result Usize) ⦃ i => (i &&& 1#usize) = 1#usize ↔ c.val.testBit n.val ⦄ := by
  have : n.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨i, ei⟩
  have a : (i &&& 1#usize).val = i.val % 2 := Scalar.and_low (k := 1) (by simp)
  have b : c.val.testBit n.val = true ↔ i.val % 2 = 1 := by
    rw [ei, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true_iff
  rw [b, ← a]
  exact ⟨fun e => by rw [e]; simp, fun e => UScalar.eq_of_val_eq (by simpa using e)⟩
theorem one_shl (n : Usize) (hn : n.val < 32) : (1#usize <<< n : Result Usize) ⦃ i => i.val = 2 ^ n.val ⦄ := by
  have : n.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨i, ei⟩
  rw [ei, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by simp only [Usize.size, Usize.numBits, UScalarTy.numBits]; exact Nat.pow_lt_pow_right (by decide) this)

variable {flips : Slice (Usize × U8)} (hf : flips.val.length = 10 ∧ ∀ n < 10, (flips.val[n]!).1.val = pos n ∧ (flips.val[n]!).2.val = x n)
include hf
theorem here_spec (a b : Usize) : steer.hashes_loop0_loop0 ⟨0#usize, flips.len⟩ flips a b (alloc.vec.Vec.new Usize) ⦃ v =>
    nats v.val = (List.range 10).filter fun n => a.val ≤ pos n ∧ pos n < b.val ⦄ := by
  have big := usize_big
  unfold steer.hashes_loop0_loop0
  refine index_loop _ (fun m (v : Vec Usize) => nats v.val = (List.range m).filter fun n => a.val ≤ pos n ∧ pos n < b.val) _ _ _ _ (by simp) rfl ?_ ?_
  · intro n it it' v hn e h
    have hn : n.val < 10 := by simpa [hf.1] using hn
    have lv : v.val.length ≤ n.val := by
      have := congrArg List.length h
      exact (by simpa [nats] using this : v.val.length = _) ▸ (List.length_filter_le _ _).trans (by simp)
    simp only [steer.hashes_loop0_loop0.body, e, bind_tc_ok, List.range_succ, List.filter_append, ← h]
    step with slice_read flips n (by omega) as ⟨p, y, ep⟩
    have gp : p.val = pos n.val := by rw [← (hf.2 _ hn).1, ← ep]
    split
    · rename_i c
      have c : a.val ≤ p.val := c
      step with slice_read flips n (by omega) as ⟨p', y', ep'⟩
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ep.trans ep'.symm)
      split
      · rename_i d
        have d : p.val < b.val := d
        step as ⟨v', ev⟩
        exact ⟨_, rfl, by rw [ev, List.filter_cons_of_pos (by simp; omega)]; simp [nats]⟩
      · rename_i d
        have d : ¬ p.val < b.val := d
        exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simp; omega)]; simp⟩
    · rename_i c
      have c : ¬ a.val ≤ p.val := c
      exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simp; omega)]; simp⟩
  · intro it it' v e h
    simp only [steer.hashes_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hf.1] using h⟩
theorem block_spec (a : Usize) (w : ℕ) (here : Vec Usize) (hh : (nats here.val).Nodup ∧ ∀ n ∈ nats here.val, n < 10 ∧ a.val ≤ pos n ∧ pos n < a.val + w)
    (part : Usize) (block : Vec U8) (lb : block.val.length = w) :
    steer.hashes_loop0_loop1_loop0 ⟨0#usize, here.len⟩ flips a here part block 0#usize ⦃ y bits => y.val.length = w ∧
      (∀ t < w, (y.val[t]!).val = (block.val[t]!).val ^^^ mask pos x bits.val (a.val + t) 10) ∧
      ∀ n, bits.val.testBit n ↔ ∃ i < here.val.length, (nats here.val)[i]! = n ∧ part.val.testBit i ⦄ := by
  have lh : here.val.length ≤ 10 := by
    have := (List.subperm_of_subset hh.1 fun n hn => List.mem_range.2 (hh.2 n hn).1).length_le
    simpa [nats] using this
  have zero (j m) : mask pos x 0 j m = 0 := by induction m with | zero => rfl | succ m ih => simp [mask, ih]
  unfold steer.hashes_loop0_loop1_loop0
  refine index_loop _ (fun j (s : Vec U8 × Usize) => s.1.val.length = w ∧
    (∀ t < w, (s.1.val[t]!).val = (block.val[t]!).val ^^^ mask pos x s.2.val (a.val + t) 10) ∧
    ∀ n, s.2.val.testBit n ↔ ∃ i < j, (nats here.val)[i]! = n ∧ part.val.testBit i) _ _ _ _ (by simp) ⟨lb, fun t _ => by simp [zero], by simp⟩ ?_ ?_
  · rintro j it it' ⟨y, bits⟩ hj e ⟨a1, a2, a3⟩
    have hj : j.val < here.val.length := by simpa using hj
    dsimp only at a1 a2 a3
    simp only [steer.hashes_loop0_loop1_loop0.body, e, bind_tc_ok, lift]
    step with bit_spec part j (by omega) as ⟨i, ei⟩
    split
    · rename_i c
      have gn : (nats here.val)[j.val]! = (here.val[j.val]!).val := by
        rw [getElem!_pos _ j.val (by simpa [nats] using hj), getElem!_pos _ j.val hj]; simp [nats]
      obtain ⟨n1, n2, n3⟩ := hh.2 (nats here.val)[j.val]! (by rw [getElem!_pos _ j.val (by simpa [nats] using hj)]; exact List.getElem_mem _)
      rw [gn] at n1 n2 n3
      step with vec_read here j hj as ⟨n, en⟩
      rw [← en] at n1 n2 n3 gn
      step with slice_read flips n (by omega) as ⟨p, d, ep⟩
      step with vec_read here j hj as ⟨n', en'⟩
      obtain rfl := en.trans en'.symm
      step with slice_read flips n (by omega) as ⟨p', d', ep'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ep.trans ep'.symm)
      have gp : p.val = pos n.val ∧ d.val = x n.val := by have := hf.2 _ n1; rwa [← ep] at this
      step as ⟨i6, e6⟩
      step as ⟨i7, back, e7, eb⟩
      step with vec_read here j hj as ⟨n', en'⟩
      obtain rfl := en.trans en'.symm
      step with one_shl n (by omega) as ⟨i10, e10⟩
      have bit (i) : (bits ||| i10).val.testBit i ↔ bits.val.testBit i ∨ i = n.val := by
        rw [UScalar.val_or, e10, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff, eq_comm (a := n.val)]
      have fresh : ¬ bits.val.testBit n.val := fun b => by
        obtain ⟨i, h1, h2, -⟩ := (a3 _).1 b
        rw [← gn, getElem!_pos _ i (by simp [nats]; omega), getElem!_pos _ j.val (by simpa [nats] using hj)] at h2
        have := (List.Nodup.getElem_inj_iff hh.1).1 h2
        omega
      refine ⟨_, rfl, by rw [eb]; simpa using a1, fun t ht => ?_, fun m => ?_⟩
      · dsimp only
        rw [mask_set _ fresh bit, ← Nat.xor_assoc, ← a2 t ht, eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
        by_cases d : t = i6.val
        · rw [if_pos d, if_pos ⟨n1, by omega⟩, UScalar.val_xor, e7, gp.2, d, getElem!_pos]
        · rw [if_neg d, if_neg (by omega), Nat.xor_zero]
      · dsimp only
        rw [bit, a3]
        exact ⟨fun h => h.elim (fun ⟨i, h1, h2⟩ => ⟨i, by omega, h2⟩) fun h => ⟨j.val, by omega, h ▸ gn, ei.1 c⟩, fun ⟨i, h1, h2, h3⟩ =>
          if d : i = j.val then .inr (by rw [← h2, d, gn]) else .inl ⟨i, by omega, h2, h3⟩⟩
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, a1, a2, fun m => (a3 m).trans ⟨fun ⟨i, h1, h2⟩ => ⟨i, by omega, h2⟩, fun ⟨i, h1, h2, h3⟩ => ⟨i, ?_, h2, h3⟩⟩⟩
      have : i ≠ j.val := fun d => c (ei.2 (d ▸ h3))
      omega
  · rintro it it' ⟨y, bits⟩ e h
    simp only [steer.hashes_loop0_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

end Refine.GlazeJoined.Steers
