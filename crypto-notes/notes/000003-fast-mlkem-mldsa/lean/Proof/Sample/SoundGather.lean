import Proof.Sample.SoundItems
/-! # The accepted values in the lanes of a store -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym
variable {z : Scene} {w : Way} {K : Know}

def chosen (z : Scene) : Nat → List Item → List (List Slice)
  | _, [] => []
  | t, it :: r => if (z.verdict (z.t0 + t)).isSome then it.val :: chosen z (t + 1) r else chosen z (t + 1) r

theorem tail_at {P : Nat → Item → Prop} {a : Item} {r : List Item} {t : Nat} (h : ∀ i it, (a :: r)[i]? = some it → P (t + i) it) :
    ∀ i it, r[i]? = some it → P (t + 1 + i) it := fun i it e => by
  have := h (i + 1) it e
  rwa [show t + (i + 1) = t + 1 + i by omega] at this

theorem chosen_spec (Z : z.Ok w) : ∀ {l : List Item} {t}, (∀ i it, l[i]? = some it → ValIs z w (t + i) it.val) →
    z.S (z.t0 + t) + (chosen z t l).length = z.S (z.t0 + t + l.length) ∧
    ∀ j x, (chosen z t l)[j]? = some x → catNat z.σ (fit x (8 * w.g.entry)) = z.tgt (z.S (z.t0 + t) + j)
  | [], _, _ => ⟨rfl, fun _ _ e => by cases e⟩
  | a :: r, t, h => by
    obtain ⟨i1, i2⟩ := chosen_spec Z (tail_at (P := fun t it => ValIs z w t it.val) h)
    have st := Z.step (z.t0 + t)
    rw [show z.t0 + (t + 1) = z.t0 + t + 1 from rfl] at i1 i2
    rw [List.length_cons, show z.t0 + t + (r.length + 1) = z.t0 + t + 1 + r.length by omega, chosen]
    cases e : z.verdict (z.t0 + t) with
    | none =>
      simp only [e, Option.isSome_none, Bool.toNat_false, Nat.add_zero] at st
      rw [st] at i1 i2
      exact ⟨i1, i2⟩
    | some y =>
      simp only [e, Option.isSome_some, Bool.toNat_true] at st
      simp only [Option.isSome_some, ite_true, List.length_cons]
      refine ⟨by omega, fun j x hx => ?_⟩
      cases j with
      | zero => cases hx; rw [h 0 a rfl y e, Nat.add_zero, Z.tgt _ _ e]
      | succ j => rw [i2 j x hx, st]; congr 1; omega

theorem chosen_all : ∀ {l : List Item} {t}, (∀ i it, l[i]? = some it → (z.verdict (z.t0 + (t + i))).isSome = true) →
    chosen z t l = l.map (·.val)
  | [], _, _ => rfl
  | a :: r, t, h => by
    rw [chosen, ite_eq_left (show (z.verdict (z.t0 + t)).isSome = true from h 0 a rfl), chosen_all (tail_at (P := fun t _ => (z.verdict (z.t0 + t)).isSome = true) h)]; rfl

theorem cases_sound (Z : z.Ok w) {last} : ∀ {l : List Item} {t v got}, (∀ i it, l[i]? = some it → ItemIs z w (t + i) it) →
    Vals.Ok z.σ v → cases w last l v got = true → ∃ v', Vals.Ok z.σ v' ∧ last v' (got.reverse ++ chosen z t l) = true
  | [], _, v, _, _, ok, h => ⟨v, ok, by simpa [chosen, cases] using h⟩
  | a :: r, t, v, got, I, ok, h => by
    simp only [cases, Bool.and_eq_true] at h
    have i0 := I 0 a rfl
    have f := i0.flag
    rw [Nat.add_zero] at f
    rw [chosen]
    cases e : (z.verdict (z.t0 + t)).isSome <;> rw [e] at f
    · exact cases_sound Z (tail_at I) (setFlag_ok Z.text ok i0.bit f) h.1
    · simpa using cases_sound Z (tail_at I) (setFlag_ok Z.text ok i0.bit f) h.2

theorem lane_bit {σ v} (h : Vals.Ok σ v) (e s j i) : bit σ (lane e v s j) i = bit σ (lane e .nil s j) i := by
  simp only [lane, bit_fit (n := 8 * e), bit_skip, look_bit h, look_bit ok_nil]

theorem laneIs_sound {σ v} (h : Vals.Ok σ v) {e s j val} (c : laneIs e v s j val = true) :
    catNat σ (lane e .nil s j) = catNat σ (fit val (8 * e)) :=
  catNat_congr_bit fun i => by
    rw [← lane_bit h, ← bit_norm, eq_of_sameSlices c, bit_norm, bit_fit, bit_fit, through_bit h]

theorem lanesAre_sound {σ v} (h : Vals.Ok σ v) {e s} : ∀ {l j}, lanesAre e v s j l = true →
    ∀ i x, l[i]? = some x → catNat σ (lane e .nil s (j + i)) = catNat σ (fit x (8 * e))
  | [], _, _, _, _, e => by cases e
  | a :: r, j, c, i, x, e => by
    simp only [lanesAre, Bool.and_eq_true] at c
    cases i with
    | zero => cases e; exact laneIs_sound h c.1
    | succ i => rw [← lanesAre_sound h c.2 i x e]; congr 2; omega

/-- Lanes that hold the chosen values. -/
theorem lanes_of (Z : z.Ok w) {v} (h : Vals.Ok z.σ v) {s l t} (V : ∀ i it, l[i]? = some it → ValIs z w (t + i) (Item.val it))
    (c : lanesAre w.g.entry v s 0 (chosen z t l) = true) (j : Nat) (hj : z.S (z.t0 + t) + j < z.S (z.t0 + t + l.length)) :
    catNat z.σ (lane w.g.entry .nil s j) = z.tgt (z.S (z.t0 + t) + j) := by
  obtain ⟨a, b⟩ := chosen_spec Z V
  have lt : j < (chosen z t l).length := by omega
  have := lanesAre_sound h c j _ (List.getElem?_eq_getElem lt)
  rw [Nat.zero_add] at this
  rw [this, b j _ (List.getElem?_eq_getElem lt)]

theorem countOk_sound (Z : z.Ok w) (k : KOk z w K) {v} (h : Vals.Ok z.σ v) {var_ p c} (hp : z.γ var_ = (p : Nat))
    (e : countOk K v var_ p c = true) : z.σ c.1 = BitVec.ofInt 64 (ev z.γ 0 c.2) := by
  have ef : ev z.γ 0 (fadd c.2 (fmul (c.2.getD var_ 0) (fsub (cst p) (var var_)))) = ev z.γ 0 c.2 := by
    simp [ev_cst Z.one, hp]
  have lk : catEval z.σ (look v (.n c.1)) = z.σ c.1 := look_sound h _
  unfold countOk at e
  simp only [] at e
  split at e
  · rename_i u hu
    rw [← ef, same64_ev e, ev_cst Z.one, BitVec.ofInt_toInt, ofNorm_c (σ := z.σ) hu, lk]
  · rename_i j hj
    obtain ⟨f, hf, e⟩ := (Option.any_eq_true _ _).1 e
    rw [← ef, same64_ev e, ← k.forms j f hf, ofNorm_n (σ := z.σ) hj, lk]
  · cases e

theorem tableOk_sound {v} (h : Vals.Ok z.σ v) {j} (e : tableOk w v j = true) (l : Load) (hl : w.R.loads[j]? = some l) :
    l.Fine z.wd w.x.g z.σ := by
  unfold tableOk at e
  split at e
  case h_2 => cases e
  rename_i a size f b off al e1
  rw [e1] at hl; cases hl
  split at e
  case h_2 => cases e
  rename_i u hu
  have : a.eval z.σ = u := by rw [← look_sound h, const?_sound hu]
  simp only [Bool.and_eq_true, Nat.blt_eq] at e
  simp only [Load.Fine, this]
  exact ⟨e.1.1, e.1.2, e.2⟩

/-! ### Compression -/

theorem pop_succ : ∀ (t m : Nat), popAux (t + 1) m = popAux t m + (m.testBit t).toNat
  | 0, m => by
    simp only [popAux, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
  | t + 1, m => by
    rw [popAux, pop_succ t, popAux, testBit_half]; omega

theorem pop_high {m n : Nat} (h : ∀ i, n ≤ i → m.testBit i = false) : ∀ d, popAux (n + d) m = popAux n m
  | 0 => rfl
  | d + 1 => by rw [← Nat.add_assoc, pop_succ, h _ (by omega), pop_high h d]; rfl

theorem pop_le : ∀ t m, popAux t m ≤ t
  | 0, _ => Nat.le_refl _
  | t + 1, m => by rw [pop_succ]; have := pop_le t m; cases m.testBit t <;> simp <;> omega

theorem pdep_zero : ∀ n m, pdepAux n 0 m = 0
  | 0, _ => rfl
  | n + 1, m => by simp [pdepAux, pdep_zero n]

theorem pdep_pick : ∀ (n t m : Nat), t < n → m.testBit t = true → pdepAux n (2 ^ popAux t m) m = 2 ^ t
  | n + 1, 0, m, _, h => by
    have : m % 2 = 1 := by simpa [Nat.testBit_zero] using h
    simp [pdepAux, popAux, this, pdep_zero]
  | n + 1, t + 1, m, hn, h => by
    have ih := pdep_pick n t (m / 2) (by omega) (by rw [testBit_half]; exact h)
    rw [popAux, pdepAux]
    rcases Nat.mod_two_eq_zero_or_one m with e | e
    · rw [ite_eq_right (by omega), e, Nat.zero_add, ih, Nat.pow_succ']
    · rw [ite_eq_left e, e, Nat.add_comm 1, Nat.pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide), ih, Nat.pow_succ']
      omega

theorem tz_pow : ∀ (n t : Nat), t < n → tzAux n (2 ^ t) = t
  | n + 1, 0, _ => by simp [tzAux]
  | n + 1, t + 1, h => by
    rw [tzAux, Nat.pow_succ, ite_eq_right (by omega), Nat.mul_div_cancel _ (by decide), tz_pow n t (by omega)]; omega

theorem pop_find : ∀ (n m j : Nat), j < popAux n m → ∃ t, t < n ∧ m.testBit t = true ∧ popAux t m = j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m, j, h => by
    rw [pop_succ] at h
    by_cases c : j < popAux n m
    · obtain ⟨t, a, b⟩ := pop_find n m j c
      exact ⟨t, by omega, b⟩
    · cases e : m.testBit n <;> rw [e] at h <;> simp at h
      · omega
      · exact ⟨n, by omega, e, by omega⟩

theorem flagBits_bit : ∀ {l : List Item} {t}, (∀ i it, l[i]? = some it → ItemIs z w (t + i) it) → l.all (!·.flag.neg) = true →
    ∀ i, bit z.σ (flagBits l) i = (decide (i < l.length) && (z.verdict (z.t0 + t + i)).isSome)
  | [], _, _, _, _ => by simp [flagBits, bit]
  | a :: r, t, I, h, i => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [flagBits, bit, Atom.eval, flagBits_bit (tail_at I) h.2, List.length_cons]
    split
    · have := (I 0 a rfl).flag
      rw [h.1, Bool.bne_false] at this
      rw [show i = 0 by omega]; simpa using this
    · rw [show z.t0 + (t + 1) + (i - 1) = z.t0 + t + i by omega]
      congr 1; rw [decide_eq_decide]; omega

theorem isMask_bit (Z : z.Ok w) {l t cone a} (I : ∀ i it, l[i]? = some it → ItemIs z w (t + i) it) (h : isMask w l cone a = true) :
    l.length ≤ 64 ∧ ∀ i, (a.eval z.σ).toNat.testBit i = (decide (i < l.length) && (z.verdict (z.t0 + t + i)).isSome) := by
  simp only [isMask, Bool.and_eq_true, Nat.ble_eq] at h
  refine ⟨h.1.2, fun i => ?_⟩
  rw [BitVec.testBit_toNat, ← look_sound (evalAll_ok Z.text cone ok_nil), catEval_bit, ← bit_norm, eq_of_sameSlices h.2, bit_norm, bit_fit,
    flagBits_bit I h.1.1]
  by_cases c : i < l.length
  · simp [c, show i < 64 by omega]
  · simp [c]

theorem pop_S (Z : z.Ok w) {m n t} (h : ∀ i, m.testBit i = (decide (i < n) && (z.verdict (z.t0 + t + i)).isSome)) :
    ∀ i, i ≤ n → z.S (z.t0 + t) + popAux i m = z.S (z.t0 + t + i)
  | 0, _ => rfl
  | i + 1, hi => by
    rw [pop_succ, ← Nat.add_assoc, pop_S Z h i (by omega), h, ← Nat.add_assoc, Z.step]; simp [show i < n by omega]

theorem isOp_sat {x : Text} {β m0 σ} (X : x.Ok β m0 σ) {i o a b} (h : isOp x i o a b = true) :
    σ i = o.eval (a.eval σ) (b.eval σ) 0 := by
  obtain ⟨s, hs, e⟩ := (Option.any_eq_true _ _).1 h
  have := X.sat i s hs
  rwa [Stmt.eq_of_same e] at this

theorem pressLanes_sound (Z : z.Ok w) {s items mask} (n64 : items.length ≤ 64) : ∀ {l j0}, pressLanes w s items mask j0 l = true →
    ∀ t, t < items.length → (mask.eval z.σ).toNat.testBit t = true → j0 ≤ popAux t (mask.eval z.σ).toNat →
      catNat z.σ (lane w.g.entry .nil s (popAux t (mask.eval z.σ).toNat)) = catNat z.σ (fit (items.getD t default).val (8 * w.g.entry))
  | [], j0, h, t, ht, _, hj => by
    have := pop_le t (mask.eval z.σ).toNat
    simp only [pressLanes, Nat.ble_eq] at h; omega
  | (p, x, cone) :: r, j0, h, t, ht, hm, hj => by
    simp only [pressLanes, Bool.and_eq_true] at h
    by_cases c : j0 = popAux t (mask.eval z.σ).toNat
    case neg => exact pressLanes_sound Z n64 h.2 t ht hm (by omega)
    have le := pop_le t (mask.eval z.σ).toNat
    have pw : ∀ a, a < 64 → (BitVec.ofNat 64 (2 ^ a)).toNat = 2 ^ a := fun a ha => by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) ha)]
    have e1 : z.σ p = BitVec.ofNat 64 (2 ^ t) := by
      rw [isOp_sat Z.text h.1.1.1]
      simp only [Op.eval, Atom.eval]
      rw [pw j0 (by omega), c]
      exact congrArg _ (pdep_pick 64 t _ (by omega) hm)
    have e2 : z.σ x = BitVec.ofNat 64 t := by
      rw [isOp_sat Z.text h.1.1.2]
      simp only [Op.eval, Atom.eval]
      rw [e1, pw t (by omega), tz_pow 64 t (by omega)]
    have one := allBelow_at h.1.2 t ht
    rw [Bool.or_eq_true, Nat.blt_eq] at one
    rcases one with one | one
    · omega
    · rw [← c]
      exact laneIs_sound (evalAll_ok Z.text cone ((ok_nil.set (by rw [catEval_whole, e1]; rfl)).set (by rw [catEval_whole, e2]; rfl))) one

/-! ### All candidates are accepted -/

theorem refuteEach_sound (Z : z.Ok w) {a} (ha : (a.1.eval z.σ != 0) = a.2) : ∀ {l : List Item} {t cs},
    (∀ i it, l[i]? = some it → ItemIs z w (t + i) it) → refuteEach w a l cs = true →
    ∀ i it, l[i]? = some it → (z.verdict (z.t0 + (t + i))).isSome = true
  | [], _, _, _, _, _, _, e => by cases e
  | _ :: _, _, [], _, h, _, _, _ => by cases h
  | b :: r, t, c :: cs, I, h, i, it, e => by
    simp only [refuteEach, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have i0 := I 0 b rfl
      cases v : (z.verdict (z.t0 + (t + 0))).isSome
      · exact absurd ha (refutes_sound (evalAll_ok Z.text c (setFlag_ok Z.text ok_nil i0.bit (v ▸ i0.flag))) h.1)
      · rfl
    | succ i =>
      have := refuteEach_sound Z ha (tail_at I) h.2 i it e
      rwa [show t + 1 + i = t + (i + 1) by omega] at this

def Above (z : Scene) (w : Way) (x : W) (l : List Nat) : Prop := x.toNat < 2 ^ w.g.bits ∧ ∀ u ∈ l, z.cnd w.g (z.t0 + u) ≤ x.toNat

theorem found_above (Z : z.Ok w) (k : KOk z w K) {l : List Slice} {r : List Nat} {o}
    (h : (r.find? fun u => isCand w K u l).map ([·]) = some o) : Above z w (catEval z.σ l) o := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  have := isCand_toNat Z k (List.find?_some (p := fun u => isCand w K u l) hu)
  exact ⟨this ▸ cnd_lt _, fun x hx => by rw [List.mem_singleton.1 hx, this]; exact Nat.le_refl _⟩

theorem maxOf_sound (Z : z.Ok w) (k : KOk z w K) {v} (ok : Vals.Ok z.σ v) {t n T a l}
    (hT : ∀ i l, T.get i = some l → Above z w (z.σ i) l) (h : maxOf w K v t n T a = some l) : Above z w (a.eval z.σ) l := by
  have T0 := tidy_parts Z.tidy
  unfold maxOf at h
  split at h
  · rename_i i len e
    split at h
    · rename_i l' e'
      split at h
      case isFalse => cases h
      rename_i c
      cases h
      have ab := hT i l e'
      have : a.eval z.σ = z.σ i := by
        rw [← look_sound ok, ← catEval_norm, e]
        refine catEval_ext fun j hj => ?_
        simp only [bit, Atom.eval, Nat.zero_add]
        split
        · rfl
        · rw [← BitVec.testBit_toNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ab.1 (Nat.pow_le_pow_right (by decide) (by omega)))]
      rwa [this]
    · rw [← look_sound ok]; exact found_above Z k h
  · rw [← look_sound ok, ← catEval_norm]; exact found_above Z k h

theorem mux_ofBool (c : Bool) (x y : W) : Op.mux.eval (W.ofBool c) x y = bif c then x else y := by cases c <;> rfl

theorem maxTree_sound (Z : z.Ok w) (k : KOk z w K) {v} (ok : Vals.Ok z.σ v) {t n} : ∀ (l : List Nat) {T},
    (∀ i l, T.get i = some l → Above z w (z.σ i) l) → ∀ i o, (maxTree w K v t n l T).get i = some o → Above z w (z.σ i) o
  | [], _, hT => hT
  | i :: r, T, hT => by
    unfold maxTree
    split
    case h_2 => exact maxTree_sound Z k ok r hT
    rename_i c x y e1
    split
    case h_2 => exact maxTree_sound Z k ok r hT
    rename_i a b d e2
    split
    case h_2 => exact maxTree_sound Z k ok r hT
    rename_i la lb ha hb
    split
    case isFalse => exact maxTree_sound Z k ok r hT
    rename_i s
    refine maxTree_sound Z k ok r fun j o hj => ?_
    rw [Trie.get_set] at hj
    split at hj
    case isFalse => exact hT j o hj
    rename_i ji
    cases hj; subst ji
    rw [Bool.and_eq_true] at s
    have sx : x.eval z.σ = b.eval z.σ := by
      rw [← look_sound ok, ← look_sound ok b, ← catEval_norm, eq_of_sameSlices s.1, catEval_norm]
    have sy : y.eval z.σ = a.eval z.σ := by
      rw [← look_sound ok, ← look_sound ok a, ← catEval_norm, eq_of_sameSlices s.2, catEval_norm]
    have A := maxOf_sound Z k ok hT ha
    have Bb := maxOf_sound Z k ok hT hb
    have s1 : z.σ j = _ := Z.text.sat j _ e1
    have s2 : z.σ c = _ := Z.text.sat c _ e2
    rw [show Atom.eval z.σ (.n c) = z.σ c from rfl, s2, sx, sy] at s1
    rw [s1, show Op.ltu.eval (a.eval z.σ) (b.eval z.σ) (d.eval z.σ) = W.ofBool ((a.eval z.σ).toNat < (b.eval z.σ).toNat) from rfl, mux_ofBool]
    by_cases lt : (a.eval z.σ).toNat < (b.eval z.σ).toNat
    · rw [decide_eq_true lt, Bool.cond_true]
      exact ⟨Bb.1, fun u hu => (List.mem_append.1 hu).elim (fun h => by have := A.2 u h; omega) (Bb.2 u)⟩
    · rw [decide_eq_false lt, Bool.cond_false]
      exact ⟨A.1, fun u hu => (List.mem_append.1 hu).elim (A.2 u) (fun h => by have := Bb.2 u h; omega)⟩

theorem S_le (Z : z.Ok w) (t : Nat) : ∀ n, z.S t ≤ z.S (t + n) ∧ z.S (t + n) ≤ z.S t + n
  | 0 => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | n + 1 => by
    have := S_le Z t n
    rw [← Nat.add_assoc, Z.step]
    cases (z.verdict (t + n)).isSome <;> simp <;> omega

theorem gather_sound (Z : z.Ok w) (k : KOk z w K) {s items v how p counts seen}
    (hb : w.g.stride * (z.t0 + K.ahead + items.length) ≤ 8 * z.total)
    (hv : how.counted = true → z.γ v = (z.S (z.t0 + K.ahead + items.length) : Int) - z.S (z.t0 + K.ahead))
    (h : gather w K s items v how = some (p, counts, seen)) :
    ev z.γ 0 p + z.S (z.t0 + K.ahead) = z.S (z.t0 + K.ahead + items.length) ∧
    (∀ j, z.S (z.t0 + K.ahead) + j < z.S (z.t0 + K.ahead + items.length) →
      catNat z.σ (lane w.g.entry .nil s j) = z.tgt (z.S (z.t0 + K.ahead) + j)) ∧
    (∀ c ∈ counts, z.σ c.1 = BitVec.ofInt 64 (ev z.γ 0 c.2)) ∧
    (∀ j ∈ seen, ∀ l, w.R.loads[j]? = some l → l.Fine z.wd w.x.g z.σ) ∧
    (how.counted = true → ∀ i it, items[i]? = some it → ItemIs z w (K.ahead + i) it) := by
  have T0 := tidy_parts Z.tidy
  cases how with
  | cases pre cone cs tables =>
    simp only [gather] at h
    split at h
    case isFalse => cases h
    rename_i c
    cases h
    rw [Bool.and_eq_true] at c
    have I := itemsOk_sound Z k hb c.1
    obtain ⟨v', ok, l⟩ := cases_sound Z I (evalAll_ok Z.text pre ok_nil) c.2
    simp only [List.reverse_nil, List.nil_append, Bool.and_eq_true, List.all_eq_true] at l
    have ok' := evalAll_ok Z.text cone ok
    have V := fun i it e => (I i it e).val
    have len := (chosen_spec Z V).1
    have hv := hv rfl
    exact ⟨by rw [ev_var]; omega, lanes_of Z ok' V l.1.1, fun c hc => countOk_sound Z k ok' (by omega) (l.1.2 c hc),
      fun j hj => tableOk_sound ok' (l.2 j hj), fun _ => I⟩
  | press mask cone lanes cs =>
    simp only [gather] at h
    split at h
    case isFalse => cases h
    rename_i c
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true] at c
    have I := itemsOk_sound Z k hb c.1.1.1
    obtain ⟨n64, mb⟩ := isMask_bit Z I c.1.1.2
    have hv := hv rfl
    have ps := pop_S Z mb
    refine ⟨by rw [ev_var]; omega, fun j hj => ?_, fun x hx => ?_, fun _ h => (nomatch h), fun _ => I⟩
    · obtain ⟨t, t1, t2, t3⟩ := pop_find items.length (mask.eval z.σ).toNat j (by have := ps _ (Nat.le_refl _); omega)
      have := pressLanes_sound Z n64 c.1.2 t t1 t2 (Nat.zero_le _)
      rw [t3] at this
      have it := I t _ (List.getElem?_eq_getElem t1)
      rw [mb] at t2
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 t2).2
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t1, Option.getD_some, it.val y (by rw [← Nat.add_assoc]; exact hy),
        ← t3, ps t (by omega), Z.tgt _ _ hy]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have c2 := c.2 i hi
      split at c2
      case h_2 => cases c2
      rename_i a _ _ e
      obtain ⟨_, ab⟩ := isMask_bit Z I c2
      have s1 : z.σ i = _ := Z.text.sat i _ e
      have hi : popAux 64 (a.eval z.σ).toNat = popAux items.length (a.eval z.σ).toNat := by
        have := pop_high (m := (a.eval z.σ).toNat) (n := items.length) (fun i hi => by rw [ab]; simp [show ¬ i < items.length by omega])
          (64 - items.length)
        rwa [show items.length + (64 - items.length) = 64 by omega] at this
      have := pop_S Z ab _ (Nat.le_refl _)
      simp only [s1, Op.eval, ev_var, hi]
      rw [show z.γ v = (popAux items.length (a.eval z.σ).toNat : Nat) by omega, BitVec.ofInt_natCast]
  | all j pre cones =>
    simp only [gather] at h
    split at h
    case h_2 => cases h
    rename_i a ha
    split at h
    case isFalse => cases h
    rename_i c
    cases h
    simp only [Bool.and_eq_true] at c
    have I := itemsOk_sound Z k hb c.1.1
    have V := fun i it e => (I i it e).val
    have al := chosen_all (refuteEach_sound Z (asm_sound Z k ha) I c.1.2)
    have len := (chosen_spec Z V).1
    rw [al, List.length_map] at len
    exact ⟨by rw [ev_cst Z.one]; omega, lanes_of Z (evalAll_ok Z.text pre ok_nil) V (al ▸ c.2), fun _ h => (nomatch h), fun _ h => (nomatch h), fun h => (nomatch h)⟩
  | most j tree pre tops =>
    simp only [gather] at h
    split at h
    case h_2 => cases h
    rename_i a q ha hq
    split at h
    case isFalse => cases h
    rename_i c
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true] at c
    obtain ⟨⟨c4, c5⟩, c6⟩ := c
    have ok := evalAll_ok Z.text pre ok_nil
    have bd : ∀ i it, items[i]? = some it → w.g.stride * (z.t0 + (K.ahead + i) + 1) ≤ 8 * z.total := fun i it e => by
      have := (List.getElem?_eq_some_iff.1 e).1
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hb
    have V : ∀ i it, items[i]? = some it → ValIs z w (K.ahead + i) it.val := fun i it e =>
      valueOk_sound Z k (bd i it e) (c5 (it, i) (List.mem_zipIdx_iff_getElem?.2 e))
    have al := chosen_all (z := z) (l := items) (t := K.ahead) fun i it e => by
      have i1 := (List.getElem?_eq_some_iff.1 e).1
      obtain ⟨⟨f, top, cone⟩, _, c⟩ := List.any_eq_true.1 (c4 (K.ahead + i) (List.mem_range'_1.2 ⟨by omega, by omega⟩))
      simp only [topOk, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at c
      obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := c
      obtain ⟨l, hl, c0⟩ := (Option.any_eq_true _ _).1 c0
      have A := maxOf_sound Z k ok (maxTree_sound Z k ok tree fun _ _ h => by simp at h) hl
      obtain ⟨st, hs, th⟩ := Option.bind_eq_some_iff.1 c2
      have fl := threshold_sound T0.2.2.1 (Z.text.sat _ _ hs) th A.1
      have lt : (top.eval z.σ).toNat < q := by
        apply Classical.byContradiction
        intro n
        rw [decide_eq_false n] at fl
        exact refutes_sound (evalAll_ok Z.text cone (setFlag_ok Z.text ok_nil c1 fl)) c3 (asm_sound Z k ha)
      have := A.2 (K.ahead + i) (List.contains_iff_mem.1 c0)
      rw [Z.cand _ (bd i it e), hq, take_below, decide_eq_true_eq]; omega
    have len := (chosen_spec Z V).1
    rw [al, List.length_map] at len
    exact ⟨by rw [ev_cst Z.one]; omega, lanes_of Z ok V (al ▸ c6), fun _ h => (nomatch h), fun _ h => (nomatch h), fun h => (nomatch h)⟩

end PQ.Sample
