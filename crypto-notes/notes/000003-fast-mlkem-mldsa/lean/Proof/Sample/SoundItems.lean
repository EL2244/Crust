import Proof.Sample.SoundBase
/-! # Candidates, acceptance and values -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym
variable {z : Scene} {w : Way} {K : Know}

theorem follows_bit (k : KOk z w K) : ∀ {l : List Slice} {p left}, follows K p left l = true →
    ∀ i, bit z.σ l i = (decide (i < left) && z.sb (8 * z.pos + p + i))
  | [], p, left, h, i => by
    have : left = 0 := by simpa [follows] using h
    simp [bit, this]
  | s :: r, p, left, h, i => by
    simp only [follows] at h
    split at h
    · cases h
    rename_i n hn
    split at h
    case h_2 => cases h
    rename_i o len e
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    simp only [bit, hn, Atom.eval, follows_bit k h.2]
    split
    · rw [k.src n o len e _ (by omega), show 8 * z.pos + o + (s.lo + i) = 8 * z.pos + p + i by omega]
      simp [show i < left by omega]
    · rw [show 8 * z.pos + (p + s.len) + (i - s.len) = 8 * z.pos + p + i by omega]
      congr 1; rw [decide_eq_decide]; omega

theorem cnd_bit (Z : z.Ok w) (t i : Nat) :
    (z.cnd w.g (z.t0 + t)).testBit i = (decide (i < w.g.bits) && z.sb (8 * z.pos + w.g.stride * t + i)) := by
  rw [Scene.cnd, win_bit, Nat.mul_add, Z.t0]; rfl

theorem isCand_bit (Z : z.Ok w) (k : KOk z w K) {t l} (h : isCand w K t l = true) (i : Nat) (hi : i < 64) :
    bit z.σ l i = (z.cnd w.g (z.t0 + t)).testBit i := by
  have := follows_bit k h i
  rw [bit_norm, bit_fit] at this
  rw [cnd_bit Z, ← this]; simp [hi]

theorem cnd_lt (t : Nat) : z.cnd w.g t < 2 ^ w.g.bits := win_lt ..

theorem isCand_toNat (Z : z.Ok w) (k : KOk z w K) {t l} (h : isCand w K t l = true) :
    (catEval z.σ l).toNat = z.cnd w.g (z.t0 + t) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, catEval_bit]
  by_cases hi : i < 64
  · simp [hi, isCand_bit Z k h i hi]
  · have := tidy_parts Z.tidy
    rw [cnd_bit Z]; simp [hi, show ¬ i < w.g.bits by omega]

theorem high_bit {x b : Nat} : x.testBit b = decide (2 ^ b ≤ x % 2 ^ (b + 1)) := by
  have p : 0 < 2 ^ b := Nat.two_pow_pos b
  have l : x % 2 ^ (b + 1) < 2 ^ (b + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [show x.testBit b = (x % 2 ^ (b + 1)).testBit b by simp [Nat.testBit_mod_two_pow]]
  by_cases c : 2 ^ b ≤ x % 2 ^ (b + 1)
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt c l]; simp [c]
  · rw [Nat.testBit_lt_two_pow (by omega)]; simp [c]

theorem ofBool_bit (b : Bool) : (W.ofBool b).getLsbD 0 = b := by cases b <;> rfl

theorem mod_add (x u P Q : Nat) (d : P ∣ Q) : (x + u) % Q % P = (x + u % P) % P := by
  rw [Nat.mod_mod_of_dvd _ d, Nat.add_mod_mod]

theorem threshold_sound {σ : Nat → W} {F bits q f s a} (hb : bits < 63) (hs : Stmt.Sat F σ f.node s)
    (h : threshold bits q f s = some a) (ha : (a.eval σ).toNat < 2 ^ bits) :
    (σ f.node).getLsbD f.bit = (decide ((a.eval σ).toNat < q) != f.neg) := by
  have b63 : 2 ^ bits < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) hb
  unfold threshold at h
  split at h
  · rename_i o a' u c
    split at h
    case isFalse => cases h
    rename_i k
    cases h
    simp only [Stmt.Sat] at hs
    rw [show Atom.eval σ (.c u) = u from rfl] at hs
    generalize a.eval σ = x at *
    have lu := u.isLt
    rw [hs]
    rcases k with ⟨k, h0, hu, hn⟩ | ⟨rfl, h1, h2, h3, h4, hn⟩ | ⟨rfl, h1, h2, h3, k⟩
    · rw [h0, hn, Bool.bne_false]
      rcases k with rfl | ⟨rfl, hq⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h1, h2⟩ <;> simp only [Op.eval, ofBool_bit, decide_eq_decide]
      · omega
      · rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]; omega
      · simp only [show (Atom.eval σ (.c 0)).toNat = 0 from rfl]; omega
      · have : 2 ^ bits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) h1
        simp only [show (Atom.eval σ (.c 0)).toNat = 0 from rfl]; omega
    · have p1 : 2 ^ bits ≤ 2 ^ f.bit := Nat.pow_le_pow_right (by decide) h1
      have d : 2 ^ (f.bit + 1) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 h2
      have p2 : 2 ^ (f.bit + 1) = 2 * 2 ^ f.bit := Nat.pow_succ'
      rw [hn, Bool.bne_false, ← BitVec.testBit_toNat, high_bit, decide_eq_decide]
      simp only [Op.eval, BitVec.toNat_sub]
      have e : (2 ^ 64 - u.toNat + x.toNat) % 2 ^ 64 % 2 ^ (f.bit + 1) = (2 ^ (f.bit + 1) - q + x.toNat) % 2 ^ (f.bit + 1) := by
        rw [Nat.mod_mod_of_dvd _ d]
        obtain ⟨c, hc⟩ := d
        have m := Nat.mod_add_div u.toNat (2 ^ (f.bit + 1))
        have : u.toNat / 2 ^ (f.bit + 1) + 1 ≤ c := by
          apply Nat.div_lt_of_lt_mul; omega
        obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le this
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hc
        rw [show 2 ^ 64 - u.toNat + x.toNat = (2 ^ (f.bit + 1) - q + x.toNat) + 2 ^ (f.bit + 1) * c' by omega, Nat.add_mul_mod_self_left]
      rw [e]
      by_cases c : x.toNat < q
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show 2 ^ (f.bit + 1) - q + x.toNat = (x.toNat - q) + 2 ^ (f.bit + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    · have p1 : 2 ^ bits ≤ 2 ^ f.bit := Nat.pow_le_pow_right (by decide) h1
      have d : 2 ^ (f.bit + 1) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 h2
      have p2 : 2 ^ (f.bit + 1) = 2 * 2 ^ f.bit := Nat.pow_succ'
      rw [← BitVec.testBit_toNat, high_bit]
      simp only [Op.eval, BitVec.toNat_add, mod_add _ _ _ _ d]
      generalize u.toNat % 2 ^ (f.bit + 1) = y at *
      rcases k with ⟨k, hn⟩ | ⟨k, hn⟩
      · rw [hn, Bool.bne_false, decide_eq_decide]
        by_cases c : x.toNat < q
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show x.toNat + y = (x.toNat - q) + 2 ^ (f.bit + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      · rw [hn, Bool.bne_true, Nat.mod_eq_of_lt (by omega), ← decide_not, decide_eq_decide]; omega
  · rename_i o u a' c _
    split at h
    case isFalse => cases h
    rename_i k
    cases h
    simp only [Stmt.Sat] at hs
    rw [show Atom.eval σ (.c u) = u from rfl] at hs
    generalize a.eval σ = x at *
    obtain ⟨k, h0, hu, hn⟩ := k
    rw [hs, h0, hn, Bool.bne_true, ← decide_not]
    rcases k with rfl | ⟨rfl, hq⟩ <;> simp only [Op.eval, ofBool_bit, decide_eq_decide]
    · omega
    · rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]; omega
  · cases h

theorem fix_ok {σ : Nat → W} {v : Vals} (h : v.Ok σ) {i lo len x} (hl : lo + len ≤ 64)
    (hx : ∀ j, j < len → (σ i).getLsbD (lo + j) = x.testBit j) : (fix v i lo len x).Ok σ := by
  refine h.set ?_
  rw [catEval_norm]
  refine catEval_ext fun j hj => ?_
  have lk := look_bit h (.n i)
  simp only [bit_append, total_fit, bit, bit_skip]
  split
  · rename_i c; rw [bit_fit, lk]; simp [c, Atom.eval]
  split
  · rename_i c
    simp only [Atom.eval, Nat.zero_add, BitVec.getLsbD_ofNat, ← hx _ c]
    rw [show lo + (j - lo) = j by omega]; simp [show j - lo < 64 by omega]
  · rw [lk, show lo + len + (j - lo - len) = j by omega]; rfl

theorem isLazy_val {x : Text} {β m0 σ} (X : x.Ok β m0 σ) {i} (h : isLazy x i = true) : σ i = W.ofBool ((σ i).getLsbD 0) := by
  obtain ⟨s, hs, e⟩ := (Option.any_eq_true _ _).1 h
  have := X.sat i s hs
  cases s <;> try cases e
  rename_i o a b c
  have : ∃ t, σ i = W.ofBool t := by
    rw [this]; cases o <;> first | (cases e; done) | exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := this
  rw [ht, ofBool_bit]

theorem setFlag_ok {x : Text} {β m0 σ} (X : x.Ok β m0 σ) {v : Vals} (h : v.Ok σ) {f : Flag} {b : Bool} (h64 : f.bit < 64)
    (e : (σ f.node).getLsbD f.bit = (b != f.neg)) : (setFlag x v f b).Ok σ := by
  unfold setFlag
  cases c : (isLazy x f.node && Nat.beq f.bit 0)
  · refine fix_ok h (by omega) fun j hj => ?_
    rw [show j = 0 by omega, Nat.add_zero, e]; cases (b != f.neg) <;> rfl
  · simp only [Bool.and_eq_true, Nat.beq_eq] at c
    refine h.set ?_
    rw [catEval_whole, isLazy_val X c.1, ← e, c.2]; rfl

theorem fixAll_ok (k : KOk z w K) {lo len} : ∀ {l v}, fixAll K lo len (win z.wd.m0 z.inp (8 * z.pos + lo) len) l = some v → v.Ok z.σ
  | [], _, h => by cases h; exact ok_nil
  | i :: r, v, h => by
    simp only [fixAll] at h
    split at h
    case h_2 => cases h
    rename_i o n u e1 e2
    split at h
    case isFalse => cases h
    rename_i c
    cases h
    refine fix_ok (fixAll_ok k e2) (by omega) fun j hj => ?_
    rw [k.src i o n e1 _ (by omega), win_bit, show 8 * z.pos + o + (lo - o + j) = 8 * z.pos + lo + j by omega]
    simp [hj, Scene.sb]

theorem catNat_fit_lt (σ : Nat → W) (l : List Slice) (n : Nat) : catNat σ (fit l n) < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [catNat_testBit, bit_fit]; simp [show ¬ i < n by omega]

theorem constIs_fit {σ : Nat → W} {l n y} (hn : n ≤ 64) (h : constIs (fit l n) y = true) : catNat σ (fit l n) = y := by
  unfold constIs at h
  split at h
  case h_2 => cases h
  rename_i u e
  have := const?_sound (σ := σ) e
  rw [catEval_norm] at this
  rw [← Nat.eq_of_beq_eq_true h, ← this, catEval, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (catNat_fit_lt ..) (Nat.pow_le_pow_right (by decide) hn))).symm

theorem catNat_congr_bit {σ : Nat → W} {l r : List Slice} (h : ∀ i, bit σ l i = bit σ r i) : catNat σ l = catNat σ r :=
  Nat.eq_of_testBit_eq fun i => by rw [catNat_testBit, catNat_testBit, h]

theorem allBelow_at {f : Nat → Bool} : ∀ {n}, allBelow f n = true → ∀ i, i < n → f i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, i, h => by
    simp only [allBelow, Bool.and_eq_true] at e
    by_cases c : i = n
    · exact c ▸ e.1
    · exact allBelow_at e.2 i (by omega)

def ValIs (z : Scene) (w : Way) (t : Nat) (val : List Slice) : Prop :=
  ∀ y, z.verdict (z.t0 + t) = some y → catNat z.σ (fit val (8 * w.g.entry)) = y

structure ItemIs (z : Scene) (w : Way) (t : Nat) (it : Item) : Prop where
  bit : it.flag.bit < 64
  flag : (z.σ it.flag.node).getLsbD it.flag.bit = ((z.verdict (z.t0 + t)).isSome != it.flag.neg)
  val : ValIs z w t it.val

theorem valueOk_sound (Z : z.Ok w) (k : KOk z w K) {t l} (hb : w.g.stride * (z.t0 + t + 1) ≤ 8 * z.total)
    (h : valueOk w K t l = true) : ValIs z w t l := by
  unfold valueOk at h
  split at h
  case h_2 => cases h
  rename_i q e
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  intro y hy
  rw [Z.cand _ hb, e, Rule.take] at hy
  split at hy
  case isFalse => cases hy
  cases hy
  have T := tidy_parts Z.tidy
  apply Nat.eq_of_testBit_eq
  intro i
  rw [catNat_testBit, bit_fit]
  by_cases c : i < 8 * w.g.entry
  · rw [isCand_bit Z k h.1 i (by omega)]; simp [c]
  · rw [cnd_bit Z]; simp [c, show ¬ i < w.g.bits by omega]

theorem take_below (q x : Nat) : ((Rule.below q).take x).isSome = decide (x < q) := by
  simp only [Rule.take]; split <;> simp [*]

theorem itemOk_sound (Z : z.Ok w) (k : KOk z w K) {t it} (hb : w.g.stride * (z.t0 + t + 1) ≤ 8 * z.total)
    (h : itemOk w K t it = true) : ItemIs z w t it := by
  have T := tidy_parts Z.tidy
  unfold itemOk at h
  rw [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h64, h⟩ := h
  split at h
  · rename_i cone q _ e
    rw [Bool.and_eq_true] at h
    refine ⟨h64, ?_, valueOk_sound Z k hb h.1⟩
    have h := h.2
    split at h
    case h_2 => cases h
    rename_i a ha
    obtain ⟨s, hs, ha⟩ := Option.bind_eq_some_iff.1 ha
    have c := isCand_toNat Z k h
    rw [look_sound (evalAll_ok Z.text cone ok_nil)] at c
    rw [threshold_sound T.2.2.1 (Z.text.sat _ _ hs) ha (c ▸ cnd_lt _), c, Z.cand _ hb, e, take_below]
  · rename_i nodes lo len cone _
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    have one := allBelow_at h.2 _ (win_lt z.wd.m0 z.inp (8 * z.pos + lo) len)
    unfold tryOne at one
    split at one
    · cases one
    rename_i v hv
    have ok := evalAll_ok Z.text cone (fixAll_ok k hv)
    have cn : (win z.wd.m0 z.inp (8 * z.pos + lo) len >>> (w.g.stride * t - lo)) % 2 ^ w.g.bits = z.cnd w.g (z.t0 + t) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [testBit_piece, win_bit, cnd_bit Z]
      by_cases c : i < w.g.bits
      · rw [show 8 * z.pos + lo + (w.g.stride * t - lo + i) = 8 * z.pos + w.g.stride * t + i by omega]
        simp [c, Scene.sb, show w.g.stride * t - lo + i < len by omega]
      · simp [c]
    simp only [cn, ← Z.cand _ hb, Bool.and_eq_true] at one
    refine ⟨h64, ?_, fun y hy => ?_⟩
    · have := congrArg (·.testBit 0) (constIs_fit (σ := z.σ) (by decide) one.1)
      simp only [catNat_testBit, bit_fit (n := 1), bit_skip, look_bit ok, Atom.eval, Nat.add_zero] at this
      simp only [Nat.zero_lt_one, decide_true, Bool.true_and] at this
      rw [this]
      generalize ((z.verdict (z.t0 + t)).isSome != it.flag.neg) = b
      cases b <;> rfl
    · have o2 := one.2
      rw [hy] at o2
      rw [← constIs_fit (σ := z.σ) (by omega) o2]
      exact catNat_congr_bit fun i => by rw [bit_fit, bit_fit, through_bit ok]
  · cases h

theorem itemsOk_sound (Z : z.Ok w) (k : KOk z w K) : ∀ {l : List Item} {t}, w.g.stride * (z.t0 + t + l.length) ≤ 8 * z.total →
    itemsOk w K t l = true → ∀ i it, l[i]? = some it → ItemIs z w (t + i) it
  | [], _, _, _, _, _, e => by cases e
  | a :: r, t, hb, h, i, it, e => by
    simp only [itemsOk, Bool.and_eq_true] at h
    simp only [List.length_cons] at hb
    cases i with
    | zero => cases e; exact itemOk_sound Z k (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hb) h.1
    | succ i =>
      have := itemsOk_sound Z k (t := t + 1) (by rw [show z.t0 + (t + 1) + r.length = z.t0 + t + (r.length + 1) by omega]; exact hb) h.2 i it e
      rwa [show t + 1 + i = t + (i + 1) by omega] at this

end PQ.Sample
