import Proof.Lanes.Entry
import Proof.Lanes.FormSound
import Mathlib.Tactic.NormNum
/-! # Soundness of the extraction of bit fields -/
namespace PQ.Lanes
open Isa

/-- Bits `lo .. lo+len-1`. -/
abbrev sl (x lo len : Nat) : Nat := (x >>> lo) % 2 ^ len

theorem sl_lt (x lo len : Nat) : sl x lo len < 2 ^ len := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem sl_bit (x lo len i : Nat) : (sl x lo len).testBit i = (decide (i < len) && x.testBit (lo + i)) := by
  simp [sl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem sl_sl (x off L a b : Nat) (h : a + b ≤ L) : sl (sl x off L) a b = sl x (off + a) b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [sl_bit, Nat.add_assoc]
  by_cases c : i < b <;> simp [c]; omega

theorem sl_zero (x len : Nat) : sl x 0 len = x % 2 ^ len := rfl

theorem bits_u (x lo len : Nat) : bits x lo len false = (sl x lo len : Nat) := by simp [bits]

theorem bits_len0 (x lo : Nat) (s : Bool) : bits x lo 0 s = 0 := by simp [bits, Nat.mod_one]

theorem bits_cong (x lo len : Nat) (s : Bool) : (2 : Int) ^ len ∣ (sl x lo len : Nat) - bits x lo len s := by
  unfold bits
  dsimp only
  split
  · exact ⟨1, by push_cast; ring⟩
  · simp

theorem bits_range (x lo len : Nat) (h : 0 < len) :
    -(2 : Int) ^ (len - 1) ≤ bits x lo len true ∧ bits x lo len true < 2 ^ (len - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, len = l + 1 := ⟨len - 1, by omega⟩
  have := sl_lt x lo (l + 1)
  have e : ((2 ^ l : Nat) : Int) = 2 ^ l := by push_cast; rfl
  have e2 : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ ..
  simp only [bits, Bool.true_and, decide_eq_true_eq, Nat.add_sub_cancel, ← e, sl] at *
  generalize x >>> lo % 2 ^ (l + 1) = y at *
  rw [e2] at *
  generalize 2 ^ l = p at *
  split <;> omega

theorem bits_wide (x lo len : Nat) (s : Bool) (h : len ≤ 64) : -p2 64 ≤ bits x lo len s ∧ bits x lo len s ≤ p2 64 := by
  have := sl_lt x lo len
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have e : p2 64 = 18446744073709551616 := rfl
  simp only [bits, sl, e] at *
  generalize x >>> lo % 2 ^ len = y at *
  generalize 2 ^ len = p at *
  split <;> omega

theorem key_parts (n : Nat) {lo len : Nat} (s : Bool) (h1 : lo < 64) (h2 : len ≤ 64) :
    key n lo len s / 16384 = n ∧ key n lo len s / 256 % 64 = lo ∧ key n lo len s / 2 % 128 = len ∧ (key n lo len s % 2 == 1) = s := by
  cases s <;> simp [key] <;> omega

theorem anchor_key (σ : Nat → W) (n : Nat) {lo len : Nat} (s : Bool) (h : lo + len ≤ 64) :
    anchor σ (key n lo len s) = bits (σ n).toNat lo len s := by
  by_cases c : lo < 64
  · obtain ⟨a, b, d, e⟩ := key_parts n s c (show len ≤ 64 by omega)
    rw [anchor, a, b, d, e]
  · obtain rfl : len = 0 := by omega
    have : key n lo 0 s / 2 % 128 = 0 := by cases s <;> simp [key] <;> omega
    rw [anchor, this, bits_len0, bits_len0]

theorem anchor_zero (σ : Nat → W) : anchor σ 0 = 0 := bits_len0 ..

theorem ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le (Nat.not_le_of_not_ble_eq_true (by simp [h]))
theorem ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem beq_true {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

variable {α : Nat → Int}

theorem two_pos (s : Nat) : (0 : Int) < 2 ^ s := by positivity

theorem mod_cong {x : Nat} {V : Int} {k len : Nat} (h : (2 : Int) ^ k ∣ x - V) (hl : len ≤ k) :
    ((x % 2 ^ len : Nat) : Int) = V % 2 ^ len := by
  push_cast
  exact (Int.emod_emod_of_dvd _ (dvd_refl _)).symm.trans
    ((Int.emod_emod_of_dvd _ (dvd_refl _)).trans (Int.emod_eq_emod_iff_emod_sub_eq_zero.2
      (Int.emod_eq_zero_of_dvd ((pow_dvd_pow 2 hl).trans h))))

theorem dvd_mod_sub (V : Int) (len : Nat) : (2 : Int) ^ len ∣ V % 2 ^ len - V := ⟨-(V / 2 ^ len), by rw [Int.emod_def]; ring⟩

theorem centre_cong (c : Int) (t : Nat) : (2 : Int) ^ t ∣ centre c t - c := by
  have := dvd_mod_sub (c + p2 (t - 1)) t
  rw [centre, p2_eq t]
  convert this using 1; ring

theorem Ts.centre_sound (t : Nat) : ∀ {a : Ts}, a.Ok α → (a.centre t).Ok α ∧ (2 : Int) ^ t ∣ (a.centre t).sum α - a.sum α
  | .nil, _ => ⟨trivial, by simp [Ts.centre]⟩
  | .cons c k lo hi r, h => by
    obtain ⟨a, b⟩ := Ts.centre_sound t h.2
    unfold Ts.centre
    cases e : even c t
    · refine ⟨⟨h.1, a⟩, ?_⟩
      have := ((centre_cong c t).mul_right (α k)).add b
      simp only [Bool.cond_false, Ts.sum]; convert this using 1; ring
    · refine ⟨a, ?_⟩
      have := b.sub ((even_iff.1 e).mul_right (α k))
      simp only [Bool.cond_true, Ts.sum]; convert this using 1; ring

theorem Val.At.rem {a r : Val} {A : Int} {j : Nat} (ha : a.At α A) (e : a.rem j = some r) : r.At α (A % 2 ^ j) := by
  unfold Val.rem at e
  split at e
  · rename_i x hx; cases e; exact (ha.split (h := x.1) (l := x.2) hx).2
  · dsimp only at e
    obtain ⟨ok, d, hd⟩ := Ts.centre_sound (Nat.add a.s j) ha.ok
    generalize a.ts.centre (Nat.add a.s j) = l at *
    generalize hh : (a.c + l.least) / p2 (Nat.add a.s j) = h at e
    cases c : ile (a.c - h * p2 (Nat.add a.s j) + l.most) (p2 (Nat.add a.s j) - 1) <;> rw [c] at e
    · cases e
    · cases e
      have c := ile_iff.1 c
      have l1 := Ts.least_le ok
      have l2 := Ts.le_most ok
      have l3 : h * p2 (Nat.add a.s j) ≤ a.c + l.least := hh ▸ Int.ediv_mul_le _ (ne_of_gt (p2_pos _))
      simp only [p2_eq, Nat.add_eq, pow_add] at c l3 hd ⊢
      have e1 : (A - (h - d) * 2 ^ j) * 2 ^ a.s = a.c - h * (2 ^ a.s * 2 ^ j) + l.sum α := by
        have := ha.eq; linear_combination this - hd
      have ps := two_pos a.s
      have lo : 0 ≤ A - (h - d) * 2 ^ j := by
        by_contra n; push Not at n; nlinarith
      have hi : A - (h - d) * 2 ^ j < 2 ^ j := by
        by_contra n; push Not at n; nlinarith
      have e2 : A % 2 ^ j = A - (h - d) * 2 ^ j := by
        rw [← Int.emod_eq_of_lt lo hi]; simp
      rw [e2]
      have a1 := ceil_le (s := a.s) (show a.c - h * (2 ^ a.s * 2 ^ j) + l.least ≤ _ by rw [e1]; linarith)
      have a2 := le_floor (s := a.s) (show _ ≤ a.c - h * (2 ^ a.s * 2 ^ j) + l.most by rw [e1]; linarith)
      rw [p2_eq] at a1 a2
      exact ⟨ok, e1, a1, a2⟩

theorem fitsU_iff {v : Val} {len : Nat} : v.fitsU len = true ↔ 0 ≤ v.lo ∧ v.hi < 2 ^ len := by
  simp only [Val.fitsU, Bool.and_eq_true, Bool.not_eq_true', ineg_false, ile_iff, p2_eq]; omega
theorem fitsS_iff {v : Val} {w : Nat} : v.fitsS w = true ↔ -2 ^ (w - 1) ≤ v.lo ∧ v.hi < 2 ^ (w - 1) := by
  simp only [Val.fitsS, Bool.and_eq_true, ile_iff, p2_eq]; omega
theorem isMask_iff {v : Val} : v.isMask = true ↔ -1 ≤ v.lo ∧ v.hi ≤ 0 := by
  simp only [Val.isMask, Bool.and_eq_true, ile_iff]

theorem Val.At.modU {v : Val} {V : Int} {len : Nat} (h : v.At α V) (f : v.fitsU len = true) : V % 2 ^ len = V :=
  Int.emod_eq_of_lt (le_trans (fitsU_iff.1 f).1 h.lo) (lt_of_le_of_lt h.hi (fitsU_iff.1 f).2)

theorem Val.At.mask {v : Val} {V : Int} (h : v.At α V) (f : v.isMask = true) : V = 0 ∨ V = -1 := by
  have := isMask_iff.1 f; have := h.lo; have := h.hi; omega

/-- What `slice` guarantees. -/
structure Sl.Good (α : Nat → Int) (s : Sl) (y len : Nat) (ex : Bool) : Prop where
  is : s.Is α y
  top : s.top ≤ len
  exact : ex = true → s.v.At α y ∧ 64 ≤ s.k
  few : s.k = 64 ∨ s.k ≤ len

theorem good_exact {v : Val} {y len top : Nat} {ex : Bool} (h : v.At α y) (hy : y < 2 ^ top) (ht : top ≤ len) :
    Sl.Good α ⟨v, 64, top⟩ y len ex := ⟨⟨hy, y, h, by simp⟩, ht, fun _ => ⟨h, le_refl _⟩, .inl rfl⟩

theorem good_const {v len top : Nat} {ex : Bool} (hy : v < 2 ^ top) (ht : top ≤ len) : (Sl.const v top).Good α v len ex :=
  good_exact (Val.const_at _) hy ht

theorem good_raw {k y len : Nat} {ex : Bool} (h : α k = y) (hy : y < 2 ^ len) : (Sl.raw k len).Good α y len ex := by
  refine good_exact (h ▸ Val.one_at (by omega) ?_) hy (le_refl _)
  have : (y : Int) < 2 ^ len := by exact_mod_cast hy
  rw [p2_eq]; omega

theorem Sl.Good.mono {s : Sl} {y l l' ex} (h : s.Good α y l ex) (hl : l ≤ l') : s.Good α y l' ex := 
  ⟨h.is, h.top.trans hl, h.exact, h.few.imp id (·.trans hl)⟩

theorem lowBits_good {v : Val} {V : Int} {x k len raw : Nat} {ex : Bool} (h : v.At α V) (hx : (2 : Int) ^ k ∣ x - V)
    (hr : α raw = (x % 2 ^ len : Nat)) : (lowBits v k len ex raw).Good α (x % 2 ^ len) len ex := by
  have lt : x % 2 ^ len < 2 ^ len := Nat.mod_lt _ (Nat.two_pow_pos _)
  have dm : (2 : Int) ^ len ∣ (x % 2 ^ len : Nat) - x := by push_cast; exact dvd_mod_sub _ _
  unfold lowBits
  cases c : Nat.ble len k
  · have c : k ≤ len := by have := Nat.not_le_of_not_ble_eq_true (by simp [c] : ¬ Nat.ble len k = true); omega
    cases ex
    · refine ⟨⟨lt, V, h, ?_⟩, le_refl _, nofun, .inr c⟩
      have := ((pow_dvd_pow 2 c).trans dm).add hx
      rwa [sub_add_sub_cancel] at this
    · exact good_raw hr lt
  · have m := mod_cong hx (Nat.le_of_ble_eq_true c)
    simp only [Bool.cond_true]
    cases f : v.fitsU len
    · cases ex
      · exact ⟨⟨lt, V, h, m ▸ dvd_mod_sub _ _⟩, le_refl _, nofun, .inr (le_refl _)⟩
      · simp only [Bool.cond_false, Bool.cond_true]
        cases g : v.isMask
        · simp only [Bool.cond_false]
          cases f2 : v.tight.fitsU len
          · simp only [Bool.cond_false]
            split
            · rename_i r e; exact good_exact (m ▸ h.tight.rem e) lt (le_refl _)
            · exact good_raw hr lt
          · exact good_exact (by rw [m, h.tight.modU f2]; exact h.tight) lt (le_refl _)
        · refine good_exact ?_ lt (le_refl _)
          have := h.scale (1 - p2 len)
          rw [m]; convert this using 1
          have p := two_pos len
          rcases h.mask g with rfl | rfl
          · simp
          · rw [p2_eq, show (-1 : Int) = (2 ^ len - 1) + 2 ^ len * (-1) by ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; ring
    · exact good_exact (by rw [m, h.modU f]; exact h) lt (le_refl _)

theorem Val.At.floor {v : Val} {V : Int} {j low : Nat} (h : v.At α V) (hl : 2 ^ (j - low / 2 % 128) * α low = V % 2 ^ j) (h0 : α 0 = 0) :
    (v.floor j low).At α (V / 2 ^ j) := by
  unfold Val.floor
  have p := two_pos j
  cases c : ieq (v.lo / p2 j) (v.hi / p2 j)
  · simp only [Bool.cond_false]
    cases g : v.isMask
    · simp only [Bool.cond_false]
      split
      · rename_i r e; exact (h.split (h := r.1) (l := r.2) e).1
      · refine h.over ?_
        cases z : Nat.beq low 0
        · have a := Int.emod_nonneg V (ne_of_gt p)
          have b := Int.emod_lt_of_pos V p
          simp only [Bool.cond_false]
          cases w : Nat.ble j (Nat.mod (Nat.div low 2) 128)
          · have w : low / 2 % 128 < j := ble_false w
            have e : (2 : Int) ^ j = 2 ^ (j - low / 2 % 128) * 2 ^ (low / 2 % 128) := by rw [← pow_add]; congr 1; omega
            have t := two_pos (j - low / 2 % 128)
            rw [← hl] at a b ⊢
            refine ⟨⟨⟨by nlinarith, ?_⟩, trivial⟩, by simp [Ts.sum, p2_eq]; exact .inl rfl, a, by simp only [Bool.cond_false, p2_eq]; omega⟩
            rw [e] at b
            have := lt_of_mul_lt_mul_left b t.le
            show _ ≤ p2 (low / 2 % 128) - 1
            rw [p2_eq]; omega
          · have w : j ≤ low / 2 % 128 := ble_true w
            rw [Nat.sub_eq_zero_of_le w, pow_zero, one_mul] at hl
            exact hl ▸ Val.one_at (hl ▸ a) (by rw [p2_eq]; omega)
        · rw [← hl, Nat.eq_of_beq_eq_true z, h0, mul_zero]; exact Val.const_at 0
    · have : V / 2 ^ j = V := by
        rcases h.mask g with rfl | rfl
        · simp
        · exact Int.ediv_eq_neg_one_of_neg_of_le (by decide) (by omega)
      rw [this]; exact h
  · have c := ieq_iff.1 c
    have a := Int.ediv_le_ediv p h.lo
    have b := Int.ediv_le_ediv p h.hi
    rw [p2_eq] at c ⊢
    rw [show V / 2 ^ j = v.lo / 2 ^ j by omega]; exact Val.const_at _

theorem shift_cong {x : Nat} {V : Int} {k j : Nat} (h : (2 : Int) ^ k ∣ x - V) (hj : j ≤ k) :
    (2 : Int) ^ (k - j) ∣ (x >>> j : Nat) - V / 2 ^ j := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  have : (x : Int) = V + 2 ^ j * (2 ^ (k - j) * d) := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]; linarith
  rw [Nat.shiftRight_eq_div_pow]; push_cast
  rw [this, Int.add_mul_ediv_left _ _ (ne_of_gt (two_pos j))]; ring

theorem own_low {n lo j : Nat} {v : Int} (hj : j ≤ 64) (h : α (key n lo j false) = v) :
    2 ^ (j - key n lo j false / 2 % 128) * α (key n lo j false) = v := by
  have : key n lo j false / 2 % 128 = j := by simp [key]; omega
  rw [this, Nat.sub_self, pow_zero, one_mul, h]

theorem Sl.cut_good {σ : Nat → W} {s : Sl} {x id off L lo len cutAt lowKey : Nat} {ex : Bool} (h : s.Is (anchor σ) x)
    (hx : x = sl (σ id).toNat off L) (hL : off + L ≤ 64) (hl : lo + len ≤ L) 
    (hk : 2 ^ (cutAt - lowKey / 2 % 128) * anchor σ lowKey = (x % 2 ^ cutAt : Nat)) :
    (s.cut id off lo len ex cutAt lowKey).Good (anchor σ) (sl x lo len) len ex := by
  obtain ⟨ht, V, hV, hd⟩ := h
  have high : ∀ i, s.top ≤ i → x.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) hi))
  unfold Sl.cut
  cases c : Nat.ble s.top lo
  · simp only [Bool.cond_false]
    generalize hn : (bif Nat.ble (Nat.add lo len) s.top then len else Nat.sub s.top lo) = n
    have hn : n ≤ len ∧ sl x lo len = sl x lo n := by
      cases e : Nat.ble (Nat.add lo len) s.top <;> simp only [e, Bool.cond_true, Bool.cond_false] at hn
      · have e : s.top < lo + len := ble_false e
        obtain rfl : n = s.top - lo := hn.symm
        refine ⟨by omega, Nat.eq_of_testBit_eq fun i => ?_⟩
        simp only [sl_bit]
        by_cases a : i < s.top - lo
        · simp [a, show i < len by omega]
        · simp [a, high (lo + i) (by omega)]
      · exact ⟨by omega, hn ▸ rfl⟩
    have ak : ∀ a b, a + b ≤ L → anchor σ (key id (off + a) b false) = (sl x a b : Nat) := fun a b hab => by
      rw [anchor_key σ id false (by omega), bits_u, hx, sl_sl _ _ _ _ _ hab]
    rw [hn.2]
    refine Sl.Good.mono ?_ hn.1
    cases z : Nat.beq lo 0
    · simp only [Bool.cond_false]
      cases g : Nat.ble s.k lo
      · have g : lo ≤ s.k := by have := Nat.not_le_of_not_ble_eq_true (by simp [g] : ¬ Nat.ble s.k lo = true); omega
        refine lowBits_good (hV.floor ?_ (anchor_zero σ)) (shift_cong hd g) (ak lo n (by omega))
        rw [← mod_cong hd g]
        cases e : Nat.beq lo cutAt
        · exact own_low (by omega) (ak 0 lo (by omega))
        · rw [Nat.eq_of_beq_eq_true e]; exact hk
      · exact good_raw (ak lo n (by omega)) (sl_lt ..)
    · obtain rfl := Nat.eq_of_beq_eq_true z
      cases y : Nat.beq n cutAt && Nat.beq lowKey 0
      swap
      · simp only [Bool.and_eq_true, Nat.beq_eq] at y
        rw [y.2, ← y.1, anchor_zero, mul_zero] at hk
        rw [show sl x 0 n = 0 by rw [sl_zero]; exact_mod_cast hk.symm]
        exact good_const (by decide) (Nat.zero_le _)
      refine lowBits_good hV hd ?_
      cases e : Nat.beq n cutAt && Nat.beq (Nat.mod (Nat.div lowKey 2) 128) n
      · exact ak 0 n (by omega)
      · simp only [Bool.and_eq_true, Nat.beq_eq] at e
        have e2 : lowKey / 2 % 128 = n := e.2
        rwa [e2, ← e.1, Nat.sub_self, pow_zero, one_mul] at hk
  · have : sl x lo len = 0 := Nat.eq_of_testBit_eq fun i => by
      simp [high (lo + i) (by have := Nat.le_of_ble_eq_true c; omega)]
    rw [this]; exact good_const (by decide) (Nat.zero_le _)

end PQ.Lanes
