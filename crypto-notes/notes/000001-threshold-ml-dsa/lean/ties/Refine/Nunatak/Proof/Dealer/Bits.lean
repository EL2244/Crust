import Refine.Nunatak.Proof.Dealer.BitsBase
/-! # Bits, bytes and the readers of the parts -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)

variable {x y : Bytes} {a n : ℕ} {p : Plan} {rq : Request}
theorem b32Bytes_length (b : B32) : (b32Bytes b).length = 32 := bitBytes_length (m := 32) b
theorem b64Bytes_length (b : B64) : (b64Bytes b).length = 64 := bitBytes_length (m := 64) b
theorem toB32_b32Bytes (b : B32) : toB32 (b32Bytes b) = b := bits_bitBytes (m := 32) b
theorem toB64_b64Bytes (b : B64) : toB64 (b64Bytes b) = b := bits_bitBytes (m := 64) b
theorem b32Bytes_toB32 (h : x.length = 32) : b32Bytes (toB32 x) = x := bitBytes_bits h
theorem b64Bytes_toB64 (h : x.length = 64) : b64Bytes (toB64 x) = x := bitBytes_bits h
theorem bitsFrom_drop (b : ℕ) : bitsFrom n (x.drop b) a = bitsFrom n x (b + a) :=
  funext fun i => by simp only [bitsFrom, bitIn_drop]; congr 1; omega
theorem bitsFrom_append_left (h : 8 * a + n ≤ 8 * x.length) : bitsFrom n (x ++ y) a = bitsFrom n x a :=
  funext fun i => bitIn_append_left (by omega)
theorem fieldAt_drop (b : ℕ) : fieldAt (x.drop b) a = fieldAt x (b + a) := by simp only [fieldAt, List.drop_drop]
theorem fieldAt_append_left (h : a + 32 ≤ x.length) : fieldAt (x ++ y) a = fieldAt x a := (Agree.left h).field
theorem fieldAt_fieldBytes (e : GF) : fieldAt (fieldBytes e ++ y) 0 = e := fieldAt_bytes [] y e 0 rfl
theorem fieldBytes_fieldAt (h : x.length = 32) : fieldBytes (fieldAt x 0) = x :=
  bitIn_ext (by simp [h]) fun n hn => by
    simpa using Agree.of_field (x := fieldBytes (fieldAt x 0)) (y := x) (a := 0) (b := 0)
      (by simpa using fieldAt_fieldBytes (y := []) (fieldAt x 0)) n (by simpa using hn)
theorem xorWith_length (h : x.length = y.length) : (xorWith x y).length = x.length := xorWith_length' h
theorem xorWith_xorWith (h : x.length = y.length) : xorWith (xorWith x y) y = x :=
  have l := xorWith_length' h
  bitIn_ext ((xorWith_length' (l.trans h)).trans l) fun n _ => by
    rw [bitIn_xor (l.trans h), bitIn_xor h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
theorem lane_count (m : ℕ) : ((List.range (16 * m)).filter (· % 16 = 0)).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add, List.filter_append, List.length_append, ih, List.filter_map, List.length_map]
    congr 1
    refine (congrArg List.length (List.filter_congr (q := (· = 0)) fun j hj => ?_)).trans (by decide)
    have := List.mem_range.1 hj
    simp only [Function.comp, decide_eq_decide]; omega
theorem sum_flatMap_const {α β : Type} (l : List α) (r : List β) (f : β → ℕ) :
    ((l.flatMap fun _ => r).map f).sum = l.length * (r.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.length_cons]; ring
theorem planShape_sum : (planShape rq).sum = dealerSlots rq.plan := by
  simp only [planShape, batchTables, tablesOf, lane, List.map_append, List.sum_append, sum_flatMap_const]
  rw [show rq.plan.fresh * Side.coords .nonce = 16 * (80 * rq.plan.fresh) by simp only [Side.coords]; ring,
    show rq.plan.attempts.length * Side.coords .commit = 16 * (96 * rq.plan.attempts.length) by simp only [Side.coords]; ring,
    lane_count, lane_count]
  have a : ((Adder.dealerRel₁ (Side.shape .nonce) ⟨fun _ => 0, fun _ => 0, 0⟩).map (·.1.length)).sum = 70 := rfl
  have b : ((Adder.dealerRel₁ (Side.shape .commit) ⟨fun _ => 0, fun _ => 0, 0⟩).map (·.1.length)).sum = 64 := rfl
  rw [a, b, dealerSlots]; ring
theorem tailOf_xor (h : x.length = y.length) : tailOf n (xorWith x y) a = tailOf n x a + tailOf n y a := by
  have w (a : ℕ) : wordsAt (xorWith x y) a = wordsAt x a + wordsAt y a := funext fun _ => funext fun _ => bitIn_xor h _
  refine Prod.ext (Prod.ext (fieldAt_xor h _) (fieldAt_xor h _)) (Prod.ext (funext fun _ => fieldAt_xor h _)
    (Prod.ext (funext fun _ => w _) (funext fun t => ?_)))
  show (tailOf n (xorWith x y) a).2.2.2 t = (tailOf n x a).2.2.2 t + (tailOf n y a).2.2.2 t
  dsimp only [tailOf]
  split
  · exact Prod.ext (w _) (Prod.ext (w _) (fieldAt_xor h _))
  · exact (add_zero _).symm
theorem sideOf_xor (h : x.length = y.length) (s : Side) :
    sideOf s n (xorWith x y) a = sideOf s n x a + sideOf s n y a := by
  funext k c slot
  show sideOf s n (xorWith x y) a k c slot = sideOf s n x a k c slot + sideOf s n y a k c slot
  unfold sideOf
  split
  · cases dealtPlane s slot with
    | none => exact (add_zero _).symm
    | some P => exact bitIn_xor h _
  · exact (add_zero _).symm
theorem levelOf_pos {j : Fin 128} (h : j.val < n) : levelOf n x a j = fieldAt x (a + 32 * j.val) := if_pos h
theorem levelOf_neg {j : Fin 128} (h : ¬ j.val < n) : levelOf n x a j = 0 := if_neg h
theorem levelOf_xor (h : x.length = y.length) : levelOf n (xorWith x y) a = levelOf n x a + levelOf n y a := by
  funext j
  show levelOf n (xorWith x y) a j = levelOf n x a j + levelOf n y a j
  by_cases e : j.val < n
  · rw [levelOf_pos e, levelOf_pos e, levelOf_pos e]; exact fieldAt_xor h _
  · rw [levelOf_neg e, levelOf_neg e, levelOf_neg e]; exact (add_zero _).symm
theorem sideLen_eq (s : Side) (n : ℕ) : 8 * sideLen s n = (s.n + s.b) * n * s.coords := by
  unfold sideLen
  exact Nat.mul_div_cancel' (Dvd.dvd.mul_left (by cases s <;> decide) _)
theorem dealtPlane_lt {s : Side} {slot P} (h : dealtPlane s slot = some P) : P < s.n + s.b := by
  cases s <;> cases slot <;> simp only [dealtPlane, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h <;>
    rename_i i <;> have := i.isLt <;> simp only [Side.n, Side.b] at * <;> omega
theorem dealtPlane_onto (s : Side) {P : ℕ} (h : P < s.n + s.b) : ∃ slot, dealtPlane s slot = some P := by
  have : 4 ≤ s.b ∧ s.b ≤ s.n := by cases s <;> decide
  by_cases a : P < s.n - 1
  · exact ⟨.carry ⟨P + 1, by omega⟩, by simp [dealtPlane]⟩
  by_cases b : P < s.n + 3
  · exact ⟨.first ⟨P - (s.n - 1), by omega⟩, by simp only [dealtPlane, Option.some.injEq]; omega⟩
  · refine ⟨.prod ⟨P - s.n, by omega⟩, ?_⟩
    simp only [dealtPlane]
    rw [if_pos (by omega)]; congr 1; omega
theorem dealtPlane_dealt (s : Side) (slot : Slot s.n) : (dealtPlane s slot).isSome ↔ Adder.Dealt s.shape slot := by
  cases slot <;> simp [dealtPlane, Adder.Dealt, Side.shape, Adder.firstCount]
variable {b : ℕ}
theorem Agree.side {s : Side} (h : Agree x y a b (sideLen s n)) : sideOf s n x a = sideOf s n y b := by
  funext k c slot
  unfold sideOf
  split
  · rename_i hk
    cases e : dealtPlane s slot with
    | none => rfl
    | some P =>
      have := dealtPlane_lt e
      simp only [Option.elim, add_assoc]
      refine h _ (sideLen_eq s n ▸ ?_)
      calc (P * n + k.val) * s.coords + c.val < (P * n + k.val + 1) * s.coords := by rw [Nat.succ_mul]; omega
        _ ≤ (s.n + s.b) * n * s.coords := Nat.mul_le_mul_right _ (by nlinarith)
  · rfl
theorem Agree.of_side {s : Side} (hn : n ≤ 64) (h : sideOf s n x a = sideOf s n y b) : Agree x y a b (sideLen s n) := by
  intro m hm
  rw [sideLen_eq] at hm
  have c0 : 0 < s.coords := by cases s <;> decide
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have q := (Nat.div_lt_iff_lt_mul c0).2 hm
  obtain ⟨slot, e⟩ := dealtPlane_onto s ((Nat.div_lt_iff_lt_mul n0).2 q)
  have k := Nat.mod_lt (m / s.coords) n0
  have := congrFun (congrFun (congrFun h ⟨m / s.coords % n, k.trans_le hn⟩) ⟨m % s.coords, Nat.mod_lt _ c0⟩) slot
  simp only [sideOf, if_pos k, e, Option.elim, add_assoc, Nat.div_add_mod'] at this
  exact this
theorem Agree.level (h : Agree x y a b (32 * n)) : levelOf n x a = levelOf n y b := by
  funext j
  by_cases e : j.val < n
  · rw [levelOf_pos e, levelOf_pos e]; exact (h.sub (32 * j.val) 32 (by omega)).field
  · rw [levelOf_neg e, levelOf_neg e]
theorem Agree.of_level (hn : n ≤ 128) (h : levelOf n x a = levelOf n y b) : Agree x y a b (32 * n) :=
  Agree.blocks fun j hj => .of_field ((levelOf_pos (j := ⟨j, by omega⟩) hj).symm.trans
    ((congrFun h _).trans (levelOf_pos (j := ⟨j, by omega⟩) hj)))
theorem Agree.dealt (h : Agree x y 0 0 (dealtLen p)) : dealtOf p x = dealtOf p y :=
  Prod.ext (h.sub 0 _ (by unfold dealtLen; omega)).side
    (h.sub0 (sideLen .nonce p.fresh) _ (by unfold dealtLen; omega)).side
theorem Agree.of_dealt (ok : p.Ok) (h : dealtOf p x = dealtOf p y) : Agree x y 0 0 (dealtLen p) :=
  (Agree.of_side ok.1 (congrArg Prod.fst h)).append0 (Agree.of_side ok.2.2.1 (congrArg Prod.snd h))
theorem Agree.one (h : Agree x y 0 0 (oneLen p)) : oneOf p x = oneOf p y :=
  Prod.ext (funext fun i => (h.sub0 (64 * i.val) 64 (by unfold oneLen; omega)).bits le_rfl)
    (h.sub 384 _ (by unfold oneLen; omega)).tail
theorem offset_succ_le (ns : ℕ) {i : ℕ} (hi : i < 5) :
    Check.offset ns i + Check.count ns i ≤ ∑ j ∈ Finset.range 5, Check.count ns j := by
  rw [offset_eq, ← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hi)
theorem Agree.two (h : Agree x y 0 0 (twoLen p)) : twoOf p x = twoOf p y := by
  refine Prod.ext (Agree.dealt (h.sub 0 _ (by unfold twoLen; omega))) (Prod.ext (funext fun i => ?_) ?_)
  · have := offset_succ_le (dealerSlots p) i.isLt
    exact (h.sub0 (dealtLen p + 32 * Check.offset (dealerSlots p) i) _ (by unfold twoLen levelsLen; omega)).level
  · exact (h.sub0 (dealtLen p + levelsLen p) _ (by unfold twoLen; omega)).tail
theorem dealerSlots_le (ok : p.Ok) : dealerSlots p ≤ 2 ^ 20 := by
  have := ok.1; have := ok.2.2.1; simp only [cap] at *; unfold dealerSlots; omega
theorem signerSlots_le (ok : p.Ok) : signerSlots p ≤ 2 ^ 20 := by
  have := ok.1; have := ok.2.2.1; simp only [cap] at *; unfold signerSlots; omega
theorem Agree.eq (hx : x.length = n) (hy : y.length = n) (h : Agree x y 0 0 n) : x = y :=
  bitIn_ext (hx.trans hy.symm) fun m hm => by simpa using h m (hx ▸ hm)
theorem oneOf_xor (hx : x.length = oneLen p) (hy : y.length = oneLen p) : oneOf p (xorWith x y) = oneOf p x + oneOf p y :=
  have h := hx.trans hy.symm
  Prod.ext (funext fun _ => funext fun _ => bitIn_xor h _) (tailOf_xor h)
theorem twoOf_xor (hx : x.length = twoLen p) (hy : y.length = twoLen p) : twoOf p (xorWith x y) = twoOf p x + twoOf p y :=
  have h := hx.trans hy.symm
  Prod.ext (Prod.ext (sideOf_xor h _) (sideOf_xor h _)) (Prod.ext (funext fun _ => levelOf_xor h) (tailOf_xor h))
theorem oneOf_append (h : x.length = oneLen p) : oneOf p (x ++ y) = oneOf p x := Agree.one (.left (by omega))
theorem twoOf_append (h : x.length = twoLen p) : twoOf p (x ++ y) = twoOf p x := Agree.two (.left (by omega))
theorem dealtOf_append {p : Plan} {x : Bytes} (h : x.length = dealtLen p) (y : Bytes) : dealtOf p (x ++ y) = dealtOf p x :=
  Agree.dealt (.left (by omega))
theorem fieldBytes_length (e : GF) : (fieldBytes e).length = 32 := length_fieldBytes e
theorem oneOf_restrict : (oneOf rq.plan x).restrict rq = oneOf rq.plan x := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun t => ?_))))
  show (if _ then (if _ then _ else _) else _) = if _ then _ else _
  split <;> rfl
theorem sideOf_restrict (s : Side) : (fun k c l => if k.val < n ∧ Adder.Dealt s.shape l then sideOf s n x a k c l else 0) =
    sideOf s n x a := by
  funext k c l
  split
  · rfl
  · rename_i e
    unfold sideOf
    split
    · rename_i hk
      rw [Option.not_isSome_iff_eq_none.1 fun h => e ⟨hk, (dealtPlane_dealt s l).1 h⟩]; rfl
    · rfl
theorem twoOf_restrict : (twoOf rq.plan x).restrict rq = twoOf rq.plan x := by
  refine Prod.ext (Prod.ext (sideOf_restrict _) (sideOf_restrict _)) (Prod.ext (funext fun i => funext fun v => ?_)
    (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun t => ?_)))))
  · show (if v.val < Check.count (planShape rq).sum i.val then _ else _) = _
    rw [planShape_sum]
    split
    · rfl
    · rename_i e; exact (levelOf_neg e).symm
  · show (if _ then (if _ then _ else _) else _) = if _ then _ else _
    split <;> rfl
theorem oneOf_inj (hx : x.length = oneLen p) (hy : y.length = oneLen p) (ok : p.Ok) (h : oneOf p x = oneOf p y) : x = y := by
  have e := (Agree.blocks (a := 0) (b := 0) (w := 64) (m := 6) fun j hj => by
    rw [zero_add]; exact Agree.of_bits (len := 64) (congrFun (congrArg Prod.fst h) ⟨j, hj⟩)).append
    (Agree.of_tail ok.2.2.1 (congrArg Prod.snd h))
  exact Agree.eq hx hy (by unfold oneLen; rwa [add_assoc])
theorem twoOf_inj (hx : x.length = twoLen p) (hy : y.length = twoLen p) (ok : p.Ok) (h : twoOf p x = twoOf p y) : x = y := by
  have l (k : ℕ) (hk : k ≤ 5) : Agree x y (dealtLen p) (dealtLen p) (32 * Check.offset (dealerSlots p) k) := by
    induction k with
    | zero => intro n hn; simp [Check.offset] at hn
    | succ k ih =>
      rw [Check.offset, mul_add]
      exact (ih (by omega)).append (Agree.of_level ((count_le (dealerSlots_le ok) hk).trans (by norm_num))
        (congrFun (congrArg (·.2.1) h) ⟨k, hk⟩))
  have l5 := l 5 le_rfl
  rw [offset_eq] at l5
  have e := ((Agree.of_dealt ok (congrArg Prod.fst h)).append0 l5).append0
    (l' := 7136 + 86 * p.attempts.length) (Agree.of_tail ok.2.2.1 (congrArg (·.2.2) h))
  exact Agree.eq hx hy (by unfold twoLen levelsLen; rwa [add_assoc _ 7136])
theorem tailOf_parts (u v : GF) (t : Fin 5 → GF) (h : x.length = a) : tailOf n (x ++ (fieldBytes u ++ fieldBytes v ++
    (List.ofFn t).flatMap fieldBytes) ++ y) a = ((u, v), t, tagsOf n y 0) := by
  rw [tailOf_eq]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext fun k => ?_) ?_)
  · simpa only [List.append_assoc] using fieldAt_bytes x _ u a h
  · simpa only [List.append_assoc] using fieldAt_bytes (x ++ fieldBytes u) _ v (a + 32) (by simp [h])
  · have e (l l' : List GF) (w : GF) (hl : l.length = k.val) (hw : List.ofFn t = l ++ w :: l') : fieldAt (x ++ (fieldBytes u ++
        fieldBytes v ++ (List.ofFn t).flatMap fieldBytes) ++ y) (a + 64 + 32 * k.val) = w := by
      rw [hw]
      simpa only [List.append_assoc, List.flatMap_append, List.flatMap_cons] using
        fieldAt_bytes (x ++ fieldBytes u ++ fieldBytes v ++ l.flatMap fieldBytes) (l'.flatMap fieldBytes ++ y) w
          (a + 64 + 32 * k.val) (by simp [h, List.length_flatMap, hl, Function.comp_def]; omega)
    refine e ((List.ofFn t).take k.val) ((List.ofFn t).drop (k.val + 1)) (t k) (by simp) ?_
    conv_lhs => rw [← List.take_append_drop k.val (List.ofFn t), List.drop_eq_getElem_cons (by simp), List.getElem_ofFn]
  · exact (Agree.right (by simp [h, List.length_flatMap, Function.comp_def]) _).tags
theorem twoLen_lt (ok : p.Ok) : oneLen p < twoLen p ∧ twoLen p < 2 ^ 21 := by
  have a := ok.1; have b := ok.2.2.1
  have c : 0 < p.attempts.length := List.length_pos_iff.2 ok.2.2.2.1
  have d : ∑ i ∈ Finset.range 5, Check.count (dealerSlots p) i ≤ 5 * 64 := by
    simpa using Finset.sum_le_card_nsmul _ _ 64 fun i hi => count_le (dealerSlots_le ok) (Finset.mem_range.1 hi)
  simp only [cap] at a b
  simp only [oneLen, twoLen, dealtLen, levelsLen, sideLen, Side.n, Side.b, Side.coords]
  omega

end Refine.Nunatak.Engine
