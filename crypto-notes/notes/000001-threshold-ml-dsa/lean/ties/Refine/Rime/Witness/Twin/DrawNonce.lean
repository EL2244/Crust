import Refine.Rime.Witness.Twin.Draw
import Refine.Rime.Witness.Twin.DrawTables
/-! # The sampler of nonces on natural numbers

A string of five blocks is one number. Bits that lie s places apart are cut out by a mask and added up by a remainder. -/
namespace RimeTwin
open Common Finset Fips204.Twin Rime.Lemmas.Sampler
open Fips204.Pack (joined pow256)
open Fips204 (joined_digit joined_lt)
open Rime (Strings gaussianSample)
set_option exponentiation.threshold 6000

/-! ## Bits that lie apart -/
theorem bit_joined {s n : ℕ} {v : ℕ → ℕ} (hs : 0 < s) (h : ∀ i < n, v i < 2 ^ s) (p : ℕ) :
    (joined s v n).testBit p = (decide (p / s < n) && (v (p / s)).testBit (p % s)) := by
  by_cases c : p / s < n
  · rw [← joined_digit h c, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.mod_add_div, decide_eq_true c,
      decide_eq_true (Nat.mod_lt _ hs)]; rfl
  · rw [decide_eq_false c, Nat.testBit_lt_two_pow ((joined_lt n h).trans_le (Nat.pow_le_pow_right two_pos
      ((Nat.mul_le_mul_left s (not_lt.1 c)).trans (Nat.mul_div_le p s))))]; rfl
/-- A mask of n bits that lie s places apart. -/
def comb (s n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul s n)) 1) (Nat.sub (Nat.pow 2 s) 1)
theorem comb_eq {s : ℕ} (hs : 0 < s) (n : ℕ) : comb s n = joined s (fun _ => 1) n := by
  have := Nat.geomSum_eq (m := 2 ^ s) (Nat.one_lt_two_pow hs.ne') n
  simp only [joined, one_mul, pow_mul, this]
  show (2 ^ (s * n) - 1) / (2 ^ s - 1) = _
  rw [pow_mul]
def gather (x a M r : ℕ) : ℕ := Nat.mod (Nat.land (Nat.shiftRight x a) M) r
theorem gather_eq {s n c r : ℕ} (hs : 0 < s) (hc : 2 ^ s ≡ c [MOD r]) (small : ∑ t ∈ range n, c ^ t < r) (x a : ℕ) :
    gather x a (comb s n) r = ∑ t ∈ range n, (x.testBit (a + s * t)).toNat * c ^ t := by
  have two : 1 < 2 ^ s := Nat.one_lt_two_pow hs.ne'
  have cut : x >>> a &&& comb s n = joined s (fun t => (x.testBit (a + s * t)).toNat) n := Nat.eq_of_testBit_eq fun p => by
    rw [Nat.testBit_and, comb_eq hs, bit_joined hs fun _ _ => two, bit_joined hs fun _ _ => (Bool.toNat_le _).trans_lt two,
      Nat.testBit_shiftRight]
    by_cases z : p % s = 0
    · rw [z, show s * (p / s) = p by have := Nat.div_add_mod p s; omega]
      cases x.testBit (a + p) <;> cases decide (p / s < n) <;> rfl
    · have o (y : ℕ) (hy : y ≤ 1) : y.testBit (p % s) = false :=
        Nat.testBit_lt_two_pow (hy.trans_lt (Nat.one_lt_two_pow z))
      rw [o _ le_rfl, o _ (Bool.toNat_le _)]; simp
  have same (k : ℕ) : joined s (fun t => (x.testBit (a + s * t)).toNat) k ≡ ∑ t ∈ range k, (x.testBit (a + s * t)).toNat * c ^ t [MOD r] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Fips204.Pack.joined_succ, sum_range_succ, pow_mul]; exact ih.add ((hc.pow k).mul_left _)
  show (x >>> a &&& comb s n) % r = _
  rw [cut, same n, Nat.mod_eq_of_lt (lt_of_le_of_lt (sum_le_sum fun t _ => ?_) small)]
  exact (Nat.mul_le_mul_right _ (Bool.toNat_le _)).trans_eq (one_mul _)
theorem list_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) : ((List.range k).map f).sum = ∑ t ∈ range k, f t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem powers_lt (k : ℕ) : ∑ t ∈ range k, 2 ^ t < 2 ^ k := Nat.geomSum_lt le_rfl fun _ => mem_range.1
theorem field_eq (x a : ℕ) {k : ℕ} (hk : k ≤ 36) {pos : ℕ → ℕ} (h : ∀ t, pos t = a + 44 * t) :
    bitsNat x.testBit pos k = gather x a (comb 44 k) 8796093022207 := by
  rw [gather_eq (c := 2) (by omega) (by decide) ((powers_lt k).trans_le ((Nat.pow_le_pow_right two_pos hk).trans (by decide))), bitsNat, list_sum]
  exact sum_congr rfl fun t _ => by rw [h]; cases x.testBit _ <;> simp
/-- The fair bits of a lane, level by level. -/
noncomputable def ladN (x s r : ℕ) (m : List ℕ) : ℕ → ℕ :=
  m.rec (fun _ => 0) fun c _ f a => Nat.add (gather x a (comb s c) r) (Nat.mul 2 (now (Nat.add a (Nat.mul s c)) f))
theorem ladN_eq {s r : ℕ} (hs : 0 < s) (hr : 2 ^ s ≡ 1 [MOD r]) (x : ℕ) (m : List ℕ) (hm : ∀ c ∈ m, c < r) (a : ℕ) {bit : ℕ → Bool}
    (hb : ∀ i, bit i = x.testBit (a + s * i)) : ladSum m bit = ladN x s r m a := by
  induction m generalizing a bit with
  | nil => rfl
  | cons c m ih =>
    have e : ladN x s r (c :: m) a = gather x a (comb s c) r + 2 * now (a + s * c) (ladN x s r m) := rfl
    rw [e, now_eq, Nat.cast_add, Nat.cast_mul, ← ih (fun d hd => hm d (.tail _ hd)) (a + s * c) (bit := fun i => bit (c + i))
      (fun i => by rw [hb, mul_add, add_assoc]), gather_eq (c := 1) hs hr (by simpa using hm c (.head _)), ladSum, ladSum, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    · simp only [pow_zero, one_mul, List.getD_cons_zero, List.take_zero, List.sum_nil, zero_add, list_sum, hb, one_pow, mul_one]
      push_cast
      exact sum_congr rfl fun t _ => by cases x.testBit (a + s * t) <;> simp
    · refine Eq.trans ?_ (List.sum_map_mul_left ..)
      refine congrArg (List.sum (α := ℤ)) (List.map_congr_left fun l _ => ?_)
      simp only [Function.comp, Nat.succ_eq_add_one, List.getD_cons_succ, List.take_succ_cons, List.sum_cons, add_assoc, pow_succ]
      push_cast; ring

/-! ## One value -/
/-- The high bits of lane g do not tie, and its value is y less 2^19. The fair bits begin at place a and lie s places apart. -/
noncomputable def laneIs (T : ℕ) (m : List ℕ) (top h s r M N x g a y : ℕ) : Bool :=
  now (gather x g M 8796093022207) fun i => now (gather x (Nat.add 396 g) N 8796093022207) fun hi => now (dig 44 T i) fun e =>
  now (Nat.mod e 68719476736) fun H => !Nat.beq hi H && now (Nat.mul top (cond (Nat.blt hi H) i (Nat.div e 68719476736))) fun v =>
  now (Nat.add (ladN x s r m a) 524288) fun l =>
    cond (x.testBit (Nat.add 352 g)) (Nat.beq (Nat.add (Nat.add y h) v) l) (Nat.beq (Nat.add y h) (Nat.add l v))
theorem laneIs_spec {B m} {T top h s r x g a y : ℕ} (hB : Tabled B T m) (ht : top = 2 ^ m.length) (hh : half m = h) (hs : 0 < s) (hr : 2 ^ s ≡ 1 [MOD r])
    (hm : ∀ c ∈ m, c < r) {bit : ℕ → Bool} (hb : ∀ i, bit i = x.testBit (a + s * i))
    (e : laneIs T m top h s r (comb 44 8) (comb 44 36) x g a y = true) :
    2 ^ B.m.length * (magOf B (idxOf x.testBit g) (hiOf x.testBit g) (loOf x.testBit g) : ℤ) * (1 - 2 * if x.testBit (352 + g) then 1 else 0) +
      ladSum B.m bit - half B.m = (y : ℤ) - 524288 ∧ (hiOf x.testBit g : ℤ) ≠ Int.fdiv (B.thr.getD (idxOf x.testBit g) 0) (2 ^ 60) := by
  have lo : loOf x.testBit g < 2 ^ 60 := by
    rw [loOf, list_sum]; exact lt_of_le_of_lt (sum_le_sum fun t _ => by split_ifs <;> simp) (powers_lt 60)
  have ix : idxOf x.testBit g < 256 := by
    rw [idxOf, bitsNat, list_sum]; exact lt_of_le_of_lt (sum_le_sum fun t _ => by split_ifs <;> simp) (powers_lt 8)
  simp only [laneIs, now_eq, Nat.add_eq, Nat.mul_eq] at e
  rw [← field_eq x g (by omega) (pos := fun t => 44 * t + g) fun t => add_comm .., ← field_eq x (396 + g) le_rfl
    (pos := fun t => 396 + 44 * t + g) fun t => by omega, ← idxOf, ← hiOf] at e
  obtain ⟨e₁, e₂, e₃⟩ := hB
  generalize idxOf _ g = i at *
  generalize hiOf _ g = hi at *
  generalize loOf _ g = w at *
  have len : B.thr.length = 256 := by simpa using congrArg List.length e₂
  have thr : B.thr.getD i 0 / 2 ^ 60 = ((dig 44 T i % 2 ^ 36 : ℕ) : ℤ) := by
    have := congrArg (·[i]?) e₂
    simp only [List.getElem?_map, List.getElem?_range ix, List.getElem?_eq_getElem (len ▸ ix), Option.map_some, Option.some.injEq] at this
    rw [List.getD_eq_getElem _ _ (len ▸ ix), ← this, Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
  have al : B.al.getD i 0 = dig 44 T i / 2 ^ 36 := by
    rw [e₃, List.getD_eq_getElem _ _ (by simpa using ix), List.getElem_map, List.getElem_range]
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num), e₁, ladN_eq hs hr x m hm a hb, hh, magOf, al, thr]
  generalize B.thr.getD i 0 = t at *
  generalize dig 44 T i = d at *
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, Bool.cond_eq_ite, Nat.blt_eq,
    show ∀ a b, Nat.div a b = a / b from fun _ _ => rfl, show ∀ a b, Nat.mod a b = a % b from fun _ _ => rfl] at e
  obtain ⟨n, e⟩ := e
  refine ⟨?_, by omega⟩
  rw [if_congr (show ((hi * 2 ^ 60 + w : ℕ) : ℤ) < t ↔ hi < d % 68719476736 by omega) rfl rfl, show (2 : ℤ) ^ m.length = top by rw [ht]; simp,
    show 2 ^ 36 = 68719476736 from rfl, ← Nat.cast_mul]
  generalize top * _ = v at *
  split_ifs at e ⊢ <;> rw [Nat.beq_eq] at e <;> omega

/-! ## The whole vector -/
/-- Y holds the nonce of the key and the label. -/
noncomputable def nonceIs (key label : Bytes) (Y : ℕ) : Bool := Nat.beq (len key) 32 && Nat.beq (len label) 64 &&
  now (afterKey key) fun st => now (lastBlock 2 label) fun tl => now (comb 44 8) fun M => now (comb 44 36) fun N =>
  allN 64 fun i => now (mk 1088 (fun b => blockN st tl (5 * i + b)) 5) fun x => allN 44 fun g =>
    now (dig 20 Y (256 * (g / 4) + 64 * (g % 4) + i)) fun y => cond (Nat.blt g 20)
      (laneIs wideTable wideLevels 4096 17582 20 1048575 M N x g (Nat.add 2289 g) y)
      (laneIs narrowTable narrowLevels 1024 4876 24 16777215 M N x g (Nat.add 3609 g) y)
theorem nonceIs_spec {key label : Bytes} {Y : ℕ} (h : nonceIs key label Y = true) :
    gaussianSample (32 * 222800000, 1) (222800000, 1) (fun i => blockOf key 2 i label) = some (nonceOf Y) := by
  simp only [nonceIs, now_eq, len_eq, Bool.and_eq_true, Nat.beq_eq, allN_iff, mk_eq, Bool.cond_eq_ite, Nat.blt_eq, Nat.add_eq] at h
  obtain ⟨⟨hk, hl⟩, h⟩ := h
  have bit (i : ℕ) (hi : i < 64) : Strings.bit (fun i : Fin 320 => blockOf key 2 i label) i =
      (joined 1088 (fun b => blockN (afterKey key) (lastBlock 2 label) (5 * i + b)) 5).testBit := funext fun p => by
    rw [bit_joined (by omega) fun _ _ => blockN_lt .., Strings.bit]
    split
    · rw [block_eq hk hl 2 (by dsimp only; omega), pow256, show ∀ z, z % 256 = z % 2 ^ 8 from fun _ => rfl, Nat.testBit_mod_two_pow,
        Nat.testBit_div_two_pow, decide_eq_true (show p % 8 < 8 by omega), decide_eq_true (show p / 1088 < 5 by omega)]
      dsimp only
      rw [show p / 8 / 136 = p / 1088 by omega, show p % 8 + 8 * (p / 8 % 136) = p % 1088 by omega]
    · rw [decide_eq_false (by omega)]; rfl
  have w := wide_tabled
  have n := narrow_tabled
  rw [gaussianSample]
  dsimp only
  generalize blk (32 * 222800000) 1 = b₁ at *
  generalize blk 222800000 1 = b₂ at *
  have all (i : ℕ) (hi : i < 64) (g : ℕ) (hg : g < 44) : value (Strings.bit (fun i : Fin 320 => blockOf key 2 i label) i) b₁ b₂ g =
      ((dig 20 Y (256 * (g / 4) + 64 * (g % 4) + i) : ℤ) - 524288, false) := by
    have e := h i hi g hg
    rw [bit i hi]
    generalize joined _ _ _ = x at *
    by_cases c : g < 20
    · rw [if_pos c] at e
      obtain ⟨a, b⟩ := laneIs_spec (top := 4096) (h := 17582) (s := 20) (r := 1048575) (a := 2289 + g) w (by decide) (by decide) (by omega)
        (by decide) (by decide) (bit := ladBit x.testBit b₁.m.sum g) (fun r => by rw [ladBit, if_pos c, add_right_comm]) e
      simp only [value, if_pos c, a, b, decide_false]
    · rw [if_neg c] at e
      obtain ⟨a, b⟩ := laneIs_spec (top := 1024) (h := 4876) (s := 24) (r := 16777215) (a := 3609 + g) n (by decide) (by decide) (by omega)
        (by decide) (by decide) (bit := ladBit x.testBit b₁.m.sum g) (fun r => by
          rw [ladBit, if_neg c, w.1, show wideLevels.sum = 67 from rfl, show 2289 + 20 * 67 + 24 * r + g - 20 = 3609 + g + 24 * r by omega]) e
      simp only [value, if_neg c, a, b, decide_false]
  generalize Strings.bit _ = X at *
  have fine : (sampleVec X b₁ b₂).2 = false := List.any_eq_false.2 fun i hi => by
    rw [ties, List.filter_eq_nil_iff.2 fun g hg => by rw [all i (List.mem_range.1 hi) g (List.mem_range.1 hg)]; exact Bool.false_ne_true]; decide
  have get (k : ℕ) (hk : k < 2816) : (sampleVec X b₁ b₂).1.getD k 0 = (dig 20 Y k : ℤ) - 524288 := by
    rw [sampleVec, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range, all _ (by omega) _ (by omega)]
    dsimp only
    congr 3; omega
  rw [fine, if_neg Bool.false_ne_true]
  refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
  · have := k.2
    dsimp only
    rw [get _ (by omega), nonceOf, pairOf]; simp [ints]
  · have := k.2
    dsimp only
    rw [get _ (by omega), nonceOf, pairOf]; simp [ints]
end RimeTwin
