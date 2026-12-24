import Proof.Lanes.CutSound
import Isa.Sym.SlicesSound
/-! # Soundness of the reading of fields -/
namespace PQ.Lanes
open Isa Isa.Sym

variable {α : Nat → Int} {σ : Nat → W}

theorem bits_nonneg {x lo len : Nat} {s : Bool} (h : 0 ≤ bits x lo len s) : bits x lo len s = (sl x lo len : Nat) := by
  have := sl_lt x lo len
  simp only [bits, sl] at *
  generalize x >>> lo % 2 ^ len = y at *
  generalize 2 ^ len = p at *
  split at h <;> rename_i c <;> simp only [c] <;> first | omega | rfl

theorem sl_split (x lo m n : Nat) : sl x lo (m + n) = sl x lo m + 2 ^ m * sl x (lo + m) n := by
  simp only [sl, Nat.pow_add, Nat.shiftRight_add]
  rw [Nat.mod_mul, Nat.shiftRight_eq_div_pow (x >>> lo) m]

theorem pieces_sound {id w : Nat} {sg : Bool} {lo hi : Int} (h0 : 0 ≤ lo)
    (h : ∀ t, (t + 1) * w ≤ 64 → lo ≤ bits (σ id).toNat (t * w) w sg ∧ bits (σ id).toNat (t * w) w sg ≤ hi) :
    ∀ n t sh, t * w + n * w ≤ 64 → (pieces id w sg lo hi n (t * w) sh).Ok (anchor σ) ∧
      (pieces id w sg lo hi n (t * w) sh).sum (anchor σ) = 2 ^ sh * (sl (σ id).toNat (t * w) (n * w) : Nat)
  | 0, t, sh, _ => ⟨trivial, by simp [pieces, Ts.sum, sl, Nat.mod_one]⟩
  | n + 1, t, sh, c => by
    have e : (n + 1) * w = w + n * w := by ring
    have e' : Nat.add (t * w) w = (t + 1) * w := by simp [Nat.add_mul]
    obtain ⟨a, b⟩ := pieces_sound h0 h n (t + 1) (Nat.add sh w) (by rw [← e']; simp only [Nat.add_eq]; omega)
    have r := h t (by rw [← e']; simp only [Nat.add_eq]; omega)
    have k := anchor_key σ id sg (show t * w + w ≤ 64 by omega)
    unfold pieces
    rw [e']
    refine ⟨⟨k ▸ r, a⟩, ?_⟩
    rw [Ts.sum, b, k, bits_nonneg (h0.trans r.1), e, sl_split, p2_eq, ← e']
    simp only [Nat.add_eq]; push_cast; ring

theorem inpSlice_good {id w : Nat} {sg : Bool} {rlo rhi : Int} {lo len : Nat} {ex : Bool} (hl : lo + len ≤ 64)
    (h : ∀ t, (t + 1) * w ≤ 64 → rlo ≤ bits (σ id).toNat (t * w) w sg ∧ bits (σ id).toNat (t * w) w sg ≤ rhi) :
    (inpSlice id w sg rlo rhi lo len ex).Good (anchor σ) (sl (σ id).toNat lo len) len ex := by
  have raw := good_raw (α := anchor σ) (ex := ex) ((anchor_key σ id false hl).trans (bits_u ..)) (sl_lt ..)
  unfold inpSlice
  dsimp only
  have le : Nat.div lo w * w ≤ lo := Nat.div_mul_le_self lo w
  generalize Nat.div lo w = t at *
  generalize Nat.sub _ t = n
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  cases c : Nat.ble (t * w + n * w) 64 && Nat.ble (lo + len) (t * w + n * w)
  · exact raw
  · simp only [Bool.and_eq_true, Nat.ble_eq] at c
    have e : sl (σ id).toNat lo len = sl (sl (σ id).toNat (t * w) (n * w)) (lo - t * w) len := by
      rw [sl_sl _ _ _ _ _ (by omega), Nat.add_sub_cancel' le]
    have z : ∀ x : Nat, 2 ^ (0 - 0 / 2 % 128) * anchor σ 0 = (x % 2 ^ 0 : Nat) := fun x => by simp [anchor_zero, Nat.mod_one]
    simp only [Bool.cond_true]
    cases o : Nat.beq n 1
    · simp only [Bool.cond_false]
      cases g : ineg rlo
      · obtain ⟨a, b⟩ := pieces_sound (ineg_false.1 g) h n t 0 c.1
        rw [e]
        have lt := sl_lt (σ id).toNat (t * w) (n * w)
        refine Sl.cut_good ⟨lt, (sl (σ id).toNat (t * w) (n * w) : Nat), ⟨a, by rw [b]; simp, Int.natCast_nonneg _, ?_⟩, by simp⟩ rfl c.1 (by omega) (z _)
        have : ((sl (σ id).toNat (t * w) (n * w) : Nat) : Int) < 2 ^ (n * w) := by exact_mod_cast lt
        simp only [p2_eq]; omega
      · exact raw
    · obtain rfl := beq_true o
      rw [Nat.one_mul] at *
      have r := h t (by rw [Nat.add_mul]; omega)
      have k := anchor_key σ id sg c.1
      rw [e]
      refine Sl.cut_good ⟨sl_lt .., _, Val.one_at (k ▸ r.1) (k ▸ r.2), ?_⟩ rfl c.1 (by omega) (z _)
      rw [k]
      cases g : ineg rlo
      · rw [bits_nonneg ((ineg_false.1 g).trans r.1)]; simp
      · exact bits_cong ..

theorem Sl.Is.low {s : Sl} {y len : Nat} (h : s.Is α y) (hy : y < 2 ^ len) (hk : Nat.ble len s.k = true) :
    ∃ V, s.v.At α V ∧ (y : Int) = V % 2 ^ len := by
  obtain ⟨_, V, a, b⟩ := h
  exact ⟨V, a, by rw [← mod_cong b (ble_true hk), Nat.mod_eq_of_lt hy]⟩

theorem known_eq {s : Sl} {y len v : Nat} (h : s.Is α y) (hy : y < 2 ^ len) (e : s.known len = some v) : y = v := by
  unfold Sl.known at e
  cases c : Nat.ble len s.k && ieq s.v.lo s.v.hi <;> rw [c] at e <;> cases e
  simp only [Bool.and_eq_true, ieq_iff] at c
  obtain ⟨V, a, b⟩ := h.low hy c.1
  have : V = s.v.lo := by have := a.lo; have := a.hi; omega
  rw [p2_eq, ← this, ← b]; rfl

theorem tern_testBit (imm a b c i : Nat) (hi : i < 64) :
    (tern imm a b c).testBit i = ternAt imm (a.testBit i) (b.testBit i) (c.testBit i) := by
  have := tern_bit imm (.ofNat 64 a) (.ofNat 64 b) (.ofNat 64 c) i hi
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and] at this
  exact this

theorem ternLow_bit (imm a b c i : Nat) {len : Nat} (h : len ≤ 64) :
    (ternLow imm a b c len).testBit i = (decide (i < len) && ternAt imm (a.testBit i) (b.testBit i) (c.testBit i)) := by
  show (tern imm a b c % 2 ^ len).testBit i = _
  rw [Nat.testBit_mod_two_pow]
  by_cases c : i < len
  · rw [tern_testBit _ _ _ _ _ (by omega)]
  · simp [c]

theorem ternLow_lt (imm a b c len : Nat) : ternLow imm a b c len < 2 ^ len := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem sl_tern (imm a b c : Nat) {lo len : Nat} (h : lo + len ≤ 64) :
    sl (tern imm a b c) lo len = ternLow imm (sl a lo len) (sl b lo len) (sl c lo len) len :=
  Nat.eq_of_testBit_eq fun i => by
    rw [ternLow_bit _ _ _ _ _ (by omega)]
    simp only [sl_bit]
    by_cases c : i < len
    · rw [tern_testBit _ _ _ _ _ (by omega)]; simp [c]
    · simp [c]

theorem eq_of_bits {a b len : Nat} (ha : a < 2 ^ len) (hb : b < 2 ^ len) (h : ∀ i, i < len → a.testBit i = b.testBit i) : a = b :=
  Nat.eq_of_testBit_eq fun i => by
    by_cases c : i < len
    · exact h i c
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_lt c)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem top_bit {x l : Nat} (h : x < 2 ^ (l + 1)) : x = 2 ^ l * (x.testBit l).toNat + x % 2 ^ l := by
  have := Nat.div_add_mod x (2 ^ l)
  have d : x / 2 ^ l < 2 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact h)
  rw [Nat.toNat_testBit, Nat.mod_eq_of_lt d]; omega

theorem bitOne_is {s r : Sl} {x y g0 g1 len : Nat} (h : s.Is α x) (hx : x < 2 ^ len) (hy : y < 2 ^ len) (h0 : g0 < 2 ^ len)
    (h1 : g1 < 2 ^ len) (hb : ∀ i, i < len → y.testBit i = if x.testBit i then g1.testBit i else g0.testBit i)
    (e : bitOne s g0 g1 len = some r) : r.Is α y := by
  unfold bitOne at e
  cases c : Nat.beq g0 g1 <;> rw [c] at e
  swap
  · cases e
    obtain rfl := beq_true c
    obtain rfl : y = g0 := eq_of_bits hy h0 fun i hi => by rw [hb i hi]; simp
    exact (good_const (ex := false) hy (le_refl _)).is
  cases k : Nat.ble len s.k <;> rw [k] at e
  · cases e
  obtain ⟨V, hV, m⟩ := h.low hx k
  have p := two_pos len
  have pc : ((2 ^ len : Nat) : Int) = 2 ^ len := by push_cast; rfl
  have xV : (2 : Int) ^ len ∣ x - V := m ▸ dvd_mod_sub _ _
  cases g : s.v.isMask <;> rw [g] at e
  swap
  · cases e
    refine ⟨hy, _, (Val.const_at _).add (hV.scale _), ?_⟩
    rcases hV.mask g with rfl | rfl
    · obtain rfl : x = 0 := by simpa using m
      obtain rfl : y = g0 := eq_of_bits hy h0 fun i hi => by rw [hb i hi]; simp
      simp
    · rw [show (-1 : Int) = (2 ^ len - 1) + 2 ^ len * (-1) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)] at m
      obtain rfl : x = 2 ^ len - 1 := by omega
      obtain rfl : y = g1 := eq_of_bits hy h1 fun i hi => by rw [hb i hi]; simp [hi]
      simp
  cases t : Nat.beq (Nat.succ (Nat.add g0 g1)) (Nat.pow 2 len) <;> rw [t] at e
  · cases e
  have t : g0 + g1 + 1 = 2 ^ len := beq_true t
  cases z : Nat.beq g0 0 <;> rw [z] at e
  swap
  · cases e
    obtain rfl := beq_true z
    obtain rfl : g1 = 2 ^ len - 1 := by omega
    obtain rfl : y = x := eq_of_bits hy hx fun i hi => by rw [hb i hi]; simp [hi]
    exact ⟨hy, V, hV, xV⟩
  cases z : Nat.beq g1 0 <;> rw [z] at e
  swap
  · cases e
    obtain rfl := beq_true z
    obtain rfl : g0 = 2 ^ len - 1 := by omega
    obtain rfl : y = 2 ^ len - (x + 1) := eq_of_bits hy (by omega) fun i hi => by
      rw [hb i hi, Nat.testBit_two_pow_sub_succ hx]; simp [hi]
    refine ⟨hy, _, (Val.const_at _).sub hV, ?_⟩
    have : ((2 ^ len - (x + 1) : Nat) : Int) - (p2 len - 1 - V) = -(x - V) := by rw [p2_eq]; omega
    exact this ▸ xV.neg_right
  cases z : Nat.beq (Nat.mul 2 g0) (Nat.pow 2 len) <;> rw [z] at e <;> cases e
  have z : 2 * g0 = 2 ^ len := beq_true z
  obtain ⟨l, rfl⟩ : ∃ l, len = l + 1 := ⟨len - 1, by cases len; omega; rfl⟩
  have e2 : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ ..
  obtain rfl : g0 = 2 ^ l := by omega
  obtain rfl : g1 = 2 ^ l - 1 := by omega
  have lw : y % 2 ^ l = x % 2 ^ l := eq_of_bits (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _)) fun i hi => by
    simp only [Nat.testBit_mod_two_pow, hb i (by omega), Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
    simp [hi, show l ≠ i by omega]
  have tp := hb l (by omega)
  simp only [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_self, Nat.lt_irrefl, decide_false] at tp
  have a := top_bit hx
  have b := top_bit hy
  refine ⟨hy, _, hV.add (Val.const_at _), ?_⟩
  have : (2 : Int) ^ (l + 1) ∣ (y : Int) - (x + (2 ^ l : Nat)) := by
    rw [← pc, e2]
    cases u : x.testBit l <;> simp only [u, tp, Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, ite_true, ite_false] at a b
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by omega⟩
  have := this.add xV
  convert this using 1
  simp only [Int.ofNat_eq_natCast]; ring

theorem apart_sound {a : Sl} {below : Nat → Sl} {x y len : Nat} (ha : a.Is α x) (hx : x < 2 ^ len)
    (hb : ∀ j, j ≤ len → (below j).Is α (y % 2 ^ j)) (e : apart a below len = true) : ∃ j c, x < 2 ^ j ∧ y = 2 ^ j * c := by
  unfold apart at e
  split at e
  · rename_i j s
    simp only [Bool.and_eq_true, Nat.blt_eq] at e
    unfold Sl.size at s
    cases c : Nat.ble len a.k && a.v.fitsU len <;> rw [c] at s <;> cases s
    simp only [Bool.and_eq_true] at c
    obtain ⟨V, hV, m⟩ := ha.low hx c.1
    rw [hV.modU c.2] at m
    refine ⟨_, y / 2 ^ (a.v.hi.toNat.log2 + 1), lt_of_le_of_lt (show x ≤ a.v.hi.toNat by have := hV.hi; omega) Nat.lt_log2_self, ?_⟩
    have z := e.2
    unfold Sl.isZero at z
    split at z
    · rename_i v k
      have := known_eq (hb _ e.1.le) (Nat.mod_lt _ (Nat.two_pow_pos _)) k
      have h2 := Nat.div_add_mod y (2 ^ (a.v.hi.toNat.log2 + 1))
      rw [beq_true z] at this
      simp only [Nat.succ_eq_add_one] at this
      omega
    · cases z
  · cases e

theorem apart_bits {x y j c i : Nat} (hx : x < 2 ^ j) (hy : y = 2 ^ j * c) :
    (x + y).testBit i = (x.testBit i || y.testBit i) ∧ (x.testBit i && y.testBit i) = false := by
  subst hy
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul]
  by_cases h : i < j
  · simp [h, Nat.not_le_of_lt h]
  · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_lt h)
    simp [h, Nat.le_of_not_lt h, Nat.testBit_lt_two_pow (show x < 2 ^ i by omega)]

theorem apart_sum {imm x y z len : Nat} (hl : len ≤ 64) (hx : x < 2 ^ len) (hy : y < 2 ^ len) (hi : imm = 0xfc ∨ imm = 0x3c)
    (h : ∀ i, (x + y).testBit i = (x.testBit i || y.testBit i) ∧ (x.testBit i && y.testBit i) = false) :
    ternLow imm x y z len = x + y :=
  Nat.eq_of_testBit_eq fun i => by
    rw [ternLow_bit _ _ _ _ _ hl, (h i).1]
    have := (h i).2
    by_cases c : i < len
    · revert this
      rcases hi with rfl | rfl <;> cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> simp [c, ternAt] <;> decide
    · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_lt c)
      simp [c, Nat.testBit_lt_two_pow (show x < 2 ^ i by omega), Nat.testBit_lt_two_pow (show y < 2 ^ i by omega)]

theorem bitSlice_is {imm : Nat} {a b c r : Sl} {fa fb : Nat → Sl} {x y z len : Nat} (hl : len ≤ 64)
    (ha : a.Is α x) (hb : b.Is α y) (hc : c.Is α z) (hx : x < 2 ^ len) (hy : y < 2 ^ len) (hz : z < 2 ^ len)
    (la : ∀ j, j ≤ len → (fa j).Is α (x % 2 ^ j)) (lb : ∀ j, j ≤ len → (fb j).Is α (y % 2 ^ j))
    (e : bitSlice imm a b c fa fb len = some r) : r.Is α (ternLow imm x y z len) := by
  have ones : ∀ i, i < len → (Nat.pred (Nat.pow 2 64)).testBit i = true := fun i hi => by
    show (2 ^ 64 - 1).testBit i = true
    rw [Nat.testBit_two_pow_sub_one]; simp; omega
  unfold bitSlice at e
  dsimp only at e
  split at e
  · rename_i u v w k1 k2 k3
    cases e
    rw [known_eq ha hx k1, known_eq hb hy k2, known_eq hc hz k3]
    exact (good_const (ex := false) (ternLow_lt ..) (le_refl _)).is
  · rename_i v w _ k2 k3
    refine bitOne_is ha hx (ternLow_lt ..) (ternLow_lt ..) (ternLow_lt ..) (fun i hi => ?_) e
    rw [known_eq hb hy k2, known_eq hc hz k3]
    simp only [ternLow_bit _ _ _ _ _ hl, ones i hi, Nat.zero_testBit]; cases x.testBit i <;> rfl
  · rename_i u w k1 _ k3
    refine bitOne_is hb hy (ternLow_lt ..) (ternLow_lt ..) (ternLow_lt ..) (fun i hi => ?_) e
    rw [known_eq ha hx k1, known_eq hc hz k3]
    simp only [ternLow_bit _ _ _ _ _ hl, ones i hi, Nat.zero_testBit]; cases y.testBit i <;> rfl
  · rename_i u v k1 k2 _
    refine bitOne_is hc hz (ternLow_lt ..) (ternLow_lt ..) (ternLow_lt ..) (fun i hi => ?_) e
    rw [known_eq ha hx k1, known_eq hb hy k2]
    simp only [ternLow_bit _ _ _ _ _ hl, ones i hi, Nat.zero_testBit]; cases z.testBit i <;> rfl
  · cases t : (Nat.beq imm 0xfc || Nat.beq imm 0x3c) && (apart a fb len || apart b fa len) <;> rw [t] at e <;> cases e
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at t
    have s : ternLow imm x y z len = x + y := apart_sum hl hx hy t.1 fun i => by
      rcases t.2 with t | t
      · obtain ⟨j, d, p, q⟩ := apart_sound ha hx lb t; exact apart_bits p q
      · obtain ⟨j, d, p, q⟩ := apart_sound hb hy la t
        have := apart_bits (i := i) p q
        rwa [Nat.add_comm, Bool.or_comm, Bool.and_comm] at this
    obtain ⟨_, A, a1, a2⟩ := ha
    obtain ⟨_, B, b1, b2⟩ := hb
    refine ⟨ternLow_lt .., _, a1.add b1, ?_⟩
    rw [s, show ((x + y : Nat) : Int) - (A + B) = (x - A) + (y - B) by push_cast; ring]
    cases k : Nat.ble a.k b.k
    · exact ((pow_dvd_pow 2 (ble_false k).le).trans a2).add b2
    · exact a2.add ((pow_dvd_pow 2 (ble_true k)).trans b2)

theorem sl_cons_high (y z n lo len : Nat) (hy : y < 2 ^ n) (h : n ≤ lo) : sl (y + 2 ^ n * z) lo len = sl z (lo - n) len :=
  Nat.eq_of_testBit_eq fun i => by
    rw [sl_bit, sl_bit, Nat.add_comm y, Nat.testBit_two_pow_mul_add _ hy, ite_eq_right (by omega), show lo + i - n = lo - n + i by omega]

theorem sl_cons_low (y z n lo len : Nat) (hy : y < 2 ^ n) (h : lo + len ≤ n) : sl (y + 2 ^ n * z) lo len = sl y lo len :=
  Nat.eq_of_testBit_eq fun i => by
    rw [sl_bit, sl_bit, Nat.add_comm y, Nat.testBit_two_pow_mul_add _ hy]
    by_cases c : i < len
    · rw [ite_eq_left (by omega)]
    · simp [c]

theorem runs_at {get : Nat → Nat → Val} {v x y len : Nat} (hg : ∀ i n, i + n ≤ len → (get i n).At α (sl x i n : Nat))
    (hy : ∀ i, i < len → y.testBit i = (x.testBit i && v.testBit i)) :
    ∀ n r, n + r ≤ len → (runs get v n r).At α (sl y 0 n + 2 ^ n * sl x n r : Nat)
  | 0, r, h => by simpa [runs, sl, Nat.mod_one] using hg 0 r h
  | n + 1, r, h => by
    have bit : ∀ z, sl z n 1 = (z.testBit n).toNat := fun z => by rw [Nat.toNat_testBit, sl, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have s := sl_split y 0 n 1
    rw [Nat.zero_add, bit, hy n (by omega)] at s
    have tb : (v.testBit n).toNat = Nat.mod (Nat.shiftRight v n) 2 := (bit v).symm
    unfold runs
    cases c : Nat.beq (Nat.mod (Nat.shiftRight v n) 2) 1
    · have : v.testBit n = false := by
        cases t : v.testBit n
        · rfl
        · rw [← tb, t] at c; cases c
      rw [this, Bool.and_false] at s
      have a := runs_at hg hy n 0 (by omega)
      rw [show sl x n 0 = 0 by simp [sl, Nat.mod_one]] at a
      cases z : Nat.beq r 0
      · have := a.add ((hg (n + 1) r h).scale (p2 (n + 1)))
        rw [p2_eq] at this
        simp only [Bool.cond_false]
        rw [s]; exact_mod_cast this
      · obtain rfl := beq_true z
        rw [s, show sl x (n + 1) 0 = 0 by simp [sl, Nat.mod_one]]; exact a
    · have : v.testBit n = true := by
        cases t : v.testBit n
        · rw [← tb, t] at c; cases c
        · rfl
      rw [this, Bool.and_true] at s
      have a := runs_at hg hy n (r + 1) (by omega)
      rw [Nat.add_comm r 1, sl_split, bit] at a
      simp only [Bool.cond_true]
      rw [s, show sl y 0 n + 2 ^ n * (x.testBit n).toNat + 2 ^ (n + 1) * sl x (n + 1) r =
        sl y 0 n + 2 ^ n * ((x.testBit n).toNat + 2 ^ 1 * sl x (n + 1) r) by ring]
      rwa [Nat.succ_eq_add_one, Nat.add_comm r 1]

theorem runs_good {get : Nat → Nat → Val} {v x y lo len : Nat} {ex : Bool}
    (hg : ∀ i n, i + n ≤ len → (get i n).At α (sl x (lo + i) n : Nat))
    (hy : ∀ i, i < len → y.testBit (lo + i) = (x.testBit (lo + i) && v.testBit (lo + i))) :
    Sl.Good α ⟨runs get (v >>> lo) len 0, 64, len⟩ (sl y lo len) len ex := by
  have := runs_at (x := sl x lo len) (y := sl y lo len) (v := v >>> lo) (len := len)
    (fun i n h => by rw [sl_sl _ _ _ _ _ h]; exact hg i n h)
    (fun i h => by simp only [sl_bit, h, decide_true, Bool.true_and, Nat.testBit_shiftRight]; exact hy i h) len 0 (le_refl _)
  rw [show sl (sl x lo len) len 0 = 0 by simp [sl, Nat.mod_one], sl_sl _ _ _ _ _ (by omega)] at this
  exact good_exact this (sl_lt ..) (le_refl _)

theorem Ent.slice_good : ∀ {e : Ent} {x : Nat} (lo len : Nat) (ex : Bool), e.Is σ x → lo + len ≤ 64 →
    (e.slice lo len ex).Good (anchor σ) (sl x lo len) len ex
  | .num id s j k _ _, x, lo, len, ex, h, hl =>
    Sl.cut_good h.2.1 (L := 64) (by rw [h.1]; exact (Nat.mod_eq_of_lt (σ id).isLt).symm) (by omega) hl h.2.2.1
  | .inp .., x, lo, len, ex, h, hl => by obtain ⟨rfl, _, h⟩ := h; exact inpSlice_good hl h
  | .cst v, x, lo, len, ex, h, _ => by obtain rfl : x = v := h; exact good_const (sl_lt ..) (le_refl _)
  | .nil, x, lo, len, ex, h, _ => by
    obtain rfl : x = 0 := h
    rw [show sl 0 lo len = 0 by simp [sl]]; exact good_const (by decide) (Nat.zero_le _)
  | .cons e l n r, x, lo, len, ex, h, hl => by
    obtain ⟨hn, y, z, hy, hz, rfl⟩ := h
    have lt := sl_lt y l n
    unfold Ent.slice
    cases c : Nat.ble n lo
    · have c := ble_false c
      simp only [Bool.cond_false]
      cases d : Nat.ble (Nat.add lo len) n
      · have d : n < lo + len := ble_false d
        simp only [Bool.cond_false, Nat.add_eq, Nat.sub_eq]
        have A := fun b => Ent.slice_good (l + lo) (n - lo) b hy (by omega)
        have B := Ent.slice_good 0 (len - (n - lo)) ex hz (by omega)
        have s : sl (sl y l n + 2 ^ n * z) lo len = sl y (l + lo) (n - lo) + 2 ^ (n - lo) * sl z 0 (len - (n - lo)) := by
          conv => lhs; rw [show len = (n - lo) + (len - (n - lo)) by omega]
          rw [sl_split, sl_cons_low _ _ _ _ _ lt (by omega), sl_cons_high _ _ _ _ _ lt (by omega), sl_sl _ _ _ _ _ (by omega),
            show lo + (n - lo) - n = 0 by omega]
        rw [s]
        generalize r.slice 0 (len - (n - lo)) ex = b at *
        generalize sl z 0 (len - (n - lo)) = zb at *
        obtain ⟨bt, V, b1, b2⟩ := B.is
        cases t : Nat.beq b.top 0
        · have a := ((A true).exact rfl).1
          have al := sl_lt y (l + lo) (n - lo)
          generalize sl y (l + lo) (n - lo) = ya at *
          refine ⟨⟨?_, _, a.add (b1.scale _), ?_⟩, by have := B.top; simp only [Bool.cond_false]; omega, fun hx => ?_, ?_⟩
          · show _ < 2 ^ (n - lo + b.top)
            rw [Nat.pow_add]; nlinarith
          · rw [p2_eq, show ((ya + 2 ^ (n - lo) * zb : Nat) : Int) - (ya + 2 ^ (n - lo) * V) = 2 ^ (n - lo) * (zb - V) by push_cast; ring]
            cases k : Nat.ble 64 b.k
            · exact pow_add (2 : Int) _ _ ▸ mul_dvd_mul_left _ b2
            · exact ((pow_dvd_pow 2 (ble_true k)).trans b2).mul_left _
          · obtain ⟨b3, b4⟩ := B.exact hx
            refine ⟨?_, by simp [b4]⟩
            have := a.add (b3.scale (p2 (n - lo)))
            rw [p2_eq] at this ⊢
            exact_mod_cast this
          · have := B.few
            cases k : Nat.ble 64 b.k
            · have := ble_false k; exact .inr (show n - lo + b.k ≤ len by omega)
            · exact .inl rfl
        · rw [beq_true t] at bt
          obtain rfl : zb = 0 := by omega
          cases ex
          · cases Nat.beq (n - lo) 1
            · exact (A false).mono (by omega)
            · exact Sl.Good.mono ⟨(A true).is, (A true).top, nofun, (A true).few⟩ (by omega)
          · exact (A true).mono (by omega)
      · have d : lo + len ≤ n := ble_true d
        rw [sl_cons_low _ _ _ _ _ lt d, sl_sl _ _ _ _ _ d]
        exact Ent.slice_good _ _ _ hy (by simp only [Nat.add_eq]; omega)
    · rw [sl_cons_high _ _ _ _ _ lt (ble_true c)]
      exact Ent.slice_good _ _ _ hz (by simp only [Nat.sub_eq]; omega)
  | .bit id imm a b c, x, lo, len, ex, h, hl => by
    obtain ⟨hx, u, v, w, hu, hv, hw, e⟩ := h
    have k : anchor σ (key id lo len false) = (sl x lo len : Nat) := by rw [anchor_key σ id false hl, bits_u, hx]
    have low : ∀ {f : Ent} {t : Nat}, (∀ j, j ≤ len → (f.slice lo j false).Good (anchor σ) (sl t lo j) j false) →
        ∀ j, j ≤ len → (f.slice lo j false).Is (anchor σ) (sl t lo len % 2 ^ j) := fun {f t} h j hj => by
      rw [← sl_zero, sl_sl _ _ _ _ _ (by omega)]; exact (h j hj).is
    unfold Ent.slice
    dsimp only
    generalize (ex && lost _ len) = m
    split
    · rename_i s hs
      have := bitSlice_is (by omega) (Ent.slice_good lo len m hu hl).is (Ent.slice_good lo len m hv hl).is
        (Ent.slice_good lo len m hw hl).is (sl_lt ..) (sl_lt ..) (sl_lt ..)
        (low fun j hj => Ent.slice_good lo j false hu (by omega)) (low fun j hj => Ent.slice_good lo j false hv (by omega)) hs
      rw [← sl_tern _ _ _ _ hl, ← e] at this
      obtain ⟨lt, V, a1, a2⟩ := this
      have m := Nat.mod_eq_of_lt (sl_lt x lo len)
      have := lowBits_good (ex := ex) a1 a2 (raw := key id lo len false) (len := len) (by rw [m, k])
      rwa [m] at this
    · have t : ∀ x y z, ternAt 0xc0 x y z = (x && y) := by decide
      split
      · obtain rfl : u = _ := hu
        exact runs_good (fun i n h => ((Ent.slice_good (lo + i) n true hv (by omega)).exact rfl).1) fun i h => by
          rw [e, tern_testBit _ _ _ _ _ (by omega), t, Bool.and_comm]
      · obtain rfl : v = _ := hv
        exact runs_good (fun i n h => ((Ent.slice_good (lo + i) n true hu (by omega)).exact rfl).1) fun i h => by
          rw [e, tern_testBit _ _ _ _ _ (by omega), t]
      · exact good_raw k (sl_lt ..)

theorem Ent.slice_is {e : Ent} {x lo len : Nat} (ex : Bool) (h : e.Is σ x) (hl : lo + len ≤ 64) :
    (e.slice lo len ex).Is (anchor σ) ((x >>> lo) % 2 ^ len) ∧ (e.slice lo len ex).top ≤ len :=
  ⟨(slice_good lo len ex h hl).is, (slice_good lo len ex h hl).top⟩

theorem Ent.slice_exact {e : Ent} {x lo len : Nat} (h : e.Is σ x) (hl : lo + len ≤ 64) :
    (e.slice lo len true).v.At (anchor σ) ((x >>> lo) % 2 ^ len : Nat) := ((slice_good lo len true h hl).exact rfl).1

theorem signed_eq {x lo w : Nat} {V : Int} (h0 : 0 < w) (m : (2 : Int) ^ w ∣ (sl x lo w : Nat) - V)
    (a : -2 ^ (w - 1) ≤ V) (b : V < 2 ^ (w - 1)) : bits x lo w true = V := by
  obtain ⟨c, d⟩ := bits_range x lo w h0
  obtain ⟨t, ht⟩ := m.sub (bits_cong x lo w true)
  have e : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have p := two_pos (w - 1)
  rw [e] at ht
  have : t = 0 := by nlinarith
  subst this; linarith

theorem Ent.signed_at {e : Ent} {x lo w raw : Nat} (h : e.Is σ x) (hl : lo + w ≤ 64) (h0 : 0 < w)
    (hr : anchor σ raw = bits x lo w true) : (e.signed lo w raw).At (anchor σ) (bits x lo w true) := by
  have r := bits_range x lo w h0
  have R : (Val.one raw (-p2 (w - 1)) (p2 (w - 1) - 1)).At (anchor σ) (bits x lo w true) :=
    hr ▸ Val.one_at (by rw [hr, p2_eq]; exact r.1) (by rw [hr, p2_eq]; omega)
  obtain ⟨lt, V, hV, m⟩ := (slice_good lo w false h hl).is
  unfold Ent.signed
  dsimp only
  cases k : Nat.ble w (e.slice lo w false).k
  · simp only [Bool.cond_false]
    cases t : Nat.blt (e.slice lo w false).top w
    · exact R
    · have t : (e.slice lo w false).top < w := by simpa using t
      have : sl x lo w < 2 ^ (w - 1) := lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [signed_eq h0 (V := (sl x lo w : Nat)) (by simp) (by have := two_pos (w - 1); omega) (by exact_mod_cast this)]
      exact slice_exact h hl
  · have m := (pow_dvd_pow 2 (ble_true k)).trans m
    have fit : ∀ {v : Val}, v.At (anchor σ) V → v.fitsS w = true → v.At (anchor σ) (bits x lo w true) := fun a f => by
      rwa [signed_eq h0 m ((fitsS_iff.1 f).1.trans a.lo) (lt_of_le_of_lt a.hi (fitsS_iff.1 f).2)]
    simp only [Bool.cond_true]
    cases f : (e.slice lo w false).v.fitsS w
    · simp only [Bool.cond_false]
      cases g : (e.slice lo w false).v.tight.fitsS w
      · simp only [Bool.cond_false]
        split
        · rename_i u hu
          have a := ((hV.tight.add (Val.const_at _)).rem hu).add (Val.const_at (-p2 (w - 1)))
          have p := two_pos w
          have e2 : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
          have l := Int.emod_nonneg (V + p2 (w - 1)) (ne_of_gt p)
          have u := Int.emod_lt_of_pos (V + p2 (w - 1)) p
          rw [signed_eq h0 (V := (V + p2 (w - 1)) % 2 ^ w + -p2 (w - 1)) ?_ (by rw [p2_eq] at *; omega) (by rw [p2_eq] at *; omega)]
          · exact a
          · have := m.sub (dvd_mod_sub (V + p2 (w - 1)) w)
            convert this using 1; ring
        · exact R
      · exact fit hV.tight g
    · exact fit hV f

theorem Ent.field_at {e : Ent} {id lo len : Nat} (sg : Bool) (h : e.Is σ (σ id).toNat) (hl : lo + len ≤ 64)
    (h0 : 0 < len) : (e.field id lo len sg).At (anchor σ) (bits (σ id).toNat lo len sg) := by
  cases sg
  · rw [bits_u]; exact slice_exact h hl
  · exact signed_at h hl h0 (anchor_key σ id true hl)

end PQ.Lanes
