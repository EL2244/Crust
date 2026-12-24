import Refine.SeedEngine.Proof.Draw.Sink
/-! # Sums of strings and their reduction -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

/-- The word that holds the sum for string n. -/
def pairNat (p : draw.Pair) (n : ℕ) : ℕ := (roomAt (if n % 2 = 0 then p.low else p.high) (n / 2)).val
theorem pairAt_eq (p : draw.Pair) (n : ℕ) : pairAt p n = (pairNat p n : ZMod (2 ^ 64)) := rfl
theorem pairNat_lt (p : draw.Pair) (n : ℕ) : pairNat p n < 2 ^ 64 := by unfold pairNat; scalar_tac
/-- For each of the first cnt strings the residue r n and the sum in p add up to T n, and the other sums are zero. -/
def Acc (room cnt bound : ℕ) (p : draw.Pair) (r : ℕ → U32) (T : ℕ → Fq) : Prop := PairOk p room ∧ ∀ n < 2 * room,
  (n < cnt → pairNat p n ≤ bound ∧ (r n).val < q ∧ res (r n) + (pairNat p n : Fq) = T n) ∧ (cnt ≤ n → pairNat p n = 0)
variable {room cnt bound : ℕ} {p p' : draw.Pair} {r r' : ℕ → U32} {T T' : ℕ → Fq}

theorem Acc.congr (h : Acc room cnt bound p r T) {bound' : ℕ} (hb : bound ≤ bound') (hr : ∀ n < cnt, r' n = r n)
    (hT : ∀ n < cnt, T' n = T n) : Acc room cnt bound' p r' T' :=
  ⟨h.1, fun n hn => ⟨fun c => by
    obtain ⟨a, b, e⟩ := (h.2 n hn).1 c
    rw [hr n c, hT n c]; exact ⟨a.trans hb, b, e⟩, (h.2 n hn).2⟩⟩
theorem Acc.start (hp : PairOk p room) (h0 : ∀ n < 2 * room, pairNat p n = 0) (hr : ∀ n < cnt, r n = 0#u32) :
    Acc room cnt 0 p r fun _ => 0 :=
  ⟨hp, fun n hn => ⟨fun c => by rw [h0 n hn, hr n c]; exact ⟨le_rfl, by decide, by simp [res]⟩, fun _ => h0 n hn⟩⟩
theorem Acc.zero (h : Acc room cnt 0 p r T) : ∀ n < 2 * room, pairNat p n = 0 := fun n hn => by
  by_cases c : n < cnt
  · exact Nat.le_zero.1 ((h.2 n hn).1 c).1
  · exact (h.2 n hn).2 (by omega)
theorem Acc.isQ (h : Acc room cnt 0 p r T) {n : ℕ} (hn : n < 2 * room) (c : n < cnt) : IsQ (r n) (T n) := by
  obtain ⟨-, b, e⟩ := (h.2 n hn).1 c
  rw [h.zero n hn, Nat.cast_zero, add_zero] at e
  exact ⟨b, e⟩
/-- One more stream joins the sums, with no overflow. -/
theorem Acc.pour (h : Acc room cnt bound p r T) (hp : PairOk p' room) {x : ℕ → ℕ} {w : ℕ} (hx : ∀ n, x n < q) (hw : w < q)
    (hb : bound + q * q < 2 ^ 64)
    (e : ∀ n < 2 * room, pairAt p' n = pairAt p n + (if n < cnt then (x n : ZMod (2 ^ 64)) else 0) * (w : ZMod (2 ^ 64))) :
    Acc room cnt (bound + q * q) p' r fun n => T n + (w : Fq) * x n := by
  have key : ∀ a b : ℕ, a < 2 ^ 64 → b < 2 ^ 64 → (a : ZMod (2 ^ 64)) = b → a = b := fun a b ha hb e => by
    have := (ZMod.natCast_eq_natCast_iff' a b _).1 e
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  refine ⟨hp, fun n hn => ⟨fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨a, b, f⟩ := (h.2 n hn).1 c
    have m : x n * w ≤ q * q := Nat.mul_le_mul (hx n).le hw.le
    have : pairNat p' n = pairNat p n + x n * w := key _ _ (pairNat_lt _ _) (by omega) (by
      rw [← pairAt_eq, e n hn, if_pos c, pairAt_eq]; push_cast; rfl)
    refine ⟨by omega, b, ?_⟩
    show _ = T n + _
    rw [this, ← f]; push_cast; ring
  · refine key _ _ (pairNat_lt _ _) (by norm_num) ?_
    rw [← pairAt_eq, e n hn, if_neg (by omega), pairAt_eq, (h.2 n hn).2 c]; simp

theorem pair_new_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] (len : Usize) (h : len.val < 2 ^ 60) :
    draw.Pair.new len ⦃ p => PairOk p len.val ∧ ∀ n < 2 * len.val, pairNat p n = 0 ⦄ := by
  unfold draw.Pair.new
  step with room_new_spec W A len h as ⟨a, a1, a2⟩
  step with room_new_spec W A len h as ⟨b, b1, b2⟩
  refine ⟨⟨a1, b1⟩, fun n hn => ?_⟩
  unfold pairNat
  split
  · rw [a2 _ (by omega)]; rfl
  · rw [b2 _ (by omega)]; rfl
/-- All sums are zero. -/
def Clear {OWN : Bool} (s : draw.Sums OWN) (room : ℕ) : Prop := SumsOk s room ∧ (∀ n < 2 * room, pairNat s.weighed n = 0) ∧
  (OWN = true → ∀ n < 2 * room, pairNat s.plain n = 0)
theorem sums_new_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] (OWN : Bool) (len : Usize) (h : len.val < 2 ^ 60) :
    draw.Sums.new OWN len ⦃ s => Clear s len.val ⦄ := by
  unfold draw.Sums.new
  have := umax W
  step with pair_new_spec W A len h as ⟨a, a1, a2⟩
  step as ⟨i, hi⟩
  have : i.val * len.val = if OWN then len.val else 0 := by rw [hi]; cases OWN <;> simp
  step as ⟨j, hj⟩
  · rw [this]; split <;> omega
  rw [this] at hj
  step with pair_new_spec W A j (by rw [hj]; split <;> omega) as ⟨b, b1, b2⟩
  refine ⟨⟨a1, hj ▸ b1⟩, a2, fun o => ?_⟩
  rwa [hj, if_pos o] at b2

theorem fold_loop_spec (plane : Slice U32) (low high : Slice U64) (count : Usize) (hp : plane.val.length = 2 * count.val)
    (hl : low.val.length = count.val) (hh : high.val.length = count.val) (hq : ∀ n < 2 * count.val, (plane.val[n]!).val < q) :
    draw.fold_loop ⟨0#usize, count⟩ plane low high ⦃ plane' low' high' => plane'.val.length = 2 * count.val ∧
      low'.val.length = count.val ∧ high'.val.length = count.val ∧ ∀ w < count.val, low'.val[w]! = 0#u64 ∧ high'.val[w]! = 0#u64 ∧
        IsQ plane'.val[2 * w]! (res plane.val[2 * w]! + (low.val[w]!).val) ∧
        IsQ plane'.val[2 * w + 1]! (res plane.val[2 * w + 1]! + (high.val[w]!).val) ⦄ := by
  unfold draw.fold_loop
  refine index_loop _ (fun k (x : Slice U32 × Slice U64 × Slice U64) => x.1.val.length = 2 * count.val ∧
    x.2.1.val.length = count.val ∧ x.2.2.val.length = count.val ∧ (∀ w < k, x.2.1.val[w]! = 0#u64 ∧ x.2.2.val[w]! = 0#u64 ∧
      IsQ x.1.val[2 * w]! (res plane.val[2 * w]! + (low.val[w]!).val) ∧
      IsQ x.1.val[2 * w + 1]! (res plane.val[2 * w + 1]! + (high.val[w]!).val)) ∧ (∀ n, 2 * k ≤ n → x.1.val[n]! = plane.val[n]!) ∧
      ∀ w, k ≤ w → x.2.1.val[w]! = low.val[w]! ∧ x.2.2.val[w]! = high.val[w]!) _ _ _ _ (by simp)
    ⟨hp, hl, hh, by simp, by simp, by simp⟩ ?_ ?_
  · rintro w it it' ⟨a, b, c⟩ hw e ⟨l1, l2, l3, done, r1, r2⟩
    dsimp only at l1 l2 l3 done r1 r2
    have big := a.property
    simp only [draw.fold_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step with Residue.slice_at_spec a i (by omega) as ⟨i1, h1⟩
    step with Residue.slice_at_spec b w (by omega) as ⟨i2, h2⟩
    step with reduce_spec i2 as ⟨i3, h3⟩
    have q1 : IsQ i1 (res plane.val[2 * w.val]!) := by rw [h1, hi, r1 _ le_rfl]; exact ⟨hq _ (by omega), rfl⟩
    have q3 : IsQ i3 ((low.val[w.val]!).val : Fq) :=
      ⟨h3 ▸ Nat.mod_lt _ (by decide), by rw [res, h3, h2, (r2 _ le_rfl).1, ZMod.natCast_mod]⟩
    step with addQ_spec i1 i3 q1 q3 as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨a1, ha1⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    have la1 : a1.val.length = 2 * count.val := by rw [ha1]; simpa using l1
    step with Residue.slice_at_spec a1 i7 (by omega) as ⟨i8, h8⟩
    step with Residue.slice_at_spec c w (by omega) as ⟨i9, h9⟩
    step with reduce_spec i9 as ⟨i10, h10⟩
    have q8 : IsQ i8 (res plane.val[2 * w.val + 1]!) := by
      have : i8 = plane.val[2 * w.val + 1]! := by
        rw [h8, ha1, ← r1 _ (by omega), show i7.val = 2 * w.val + 1 by omega]; simp_lists
      rw [this]; exact ⟨hq _ (by omega), rfl⟩
    have q10 : IsQ i10 ((high.val[w.val]!).val : Fq) :=
      ⟨h10 ▸ Nat.mod_lt _ (by decide), by rw [res, h10, h9, (r2 _ le_rfl).2, ZMod.natCast_mod]⟩
    step with addQ_spec i8 i10 q8 q10 as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    step as ⟨a2, ha2⟩
    step as ⟨b1, hb1⟩
    step as ⟨c1, hc1⟩
    have ea : ∀ n, a2.val[n]! = if n = 2 * w.val + 1 then i11 else if n = 2 * w.val then i4 else a.val[n]! := fun n => by
      rw [ha2, ha1]
      split_ifs with u v
      · rw [u]; simp_lists
      · rw [v]; simp_lists
      · simp_lists
    have eb : ∀ n, b1.val[n]! = if n = w.val then 0#u64 else b.val[n]! := fun n => by
      rw [hb1]
      split_ifs with u
      · rw [u]; simp_lists
      · simp_lists
    have ec : ∀ n, c1.val[n]! = if n = w.val then 0#u64 else c.val[n]! := fun n => by
      rw [hc1]
      split_ifs with u
      · rw [u]; simp_lists
      · simp_lists
    refine ⟨(a2, b1, c1), rfl, by simp [ha2, la1], by simp [hb1, l2], by simp [hc1, l3], fun u hu => ?_, fun n hn => ?_, fun u hu => ?_⟩
    · dsimp only
      rw [ea, ea, eb, ec]
      by_cases c : u = w.val
      · subst c
        rw [if_pos rfl, if_pos rfl, if_neg (by omega), if_pos rfl, if_pos rfl]
        exact ⟨rfl, rfl, h4, h11⟩
      · rw [if_neg c, if_neg c, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact done u (by omega)
    · dsimp only
      rw [ea, if_neg (by omega), if_neg (by omega), r1 n (by omega)]
    · dsimp only
      rw [eb, ec, if_neg (by omega), if_neg (by omega)]
      exact r2 u (by omega)
  · rintro it it' ⟨a, b, c⟩ e ⟨l1, l2, l3, done, -⟩
    simp only [draw.fold_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, l2, l3, done⟩

/-- fold moves the sums into the plane. -/
theorem fold_spec (W : Words64) (plane : Slice U32) (p : draw.Pair) (count : Usize) (hc : count.val ≤ room)
    (hl : 2 * count.val ≤ plane.val.length) (h : Acc room (2 * count.val) bound p (fun n => plane.val[n]!) T) :
    draw.fold plane p count ⦃ plane' p' => plane'.val.length = plane.val.length ∧
      (∀ n, 2 * count.val ≤ n → plane'.val[n]! = plane.val[n]!) ∧ Acc room (2 * count.val) 0 p' (fun n => plane'.val[n]!) T ⦄ := by
  unfold draw.fold
  have big := plane.property
  step as ⟨i, hi⟩
  step as ⟨s, back, s1, s2, s3⟩
  step with room_part_spec W p.low h.1.1 0#usize count (by simpa using hc) as ⟨low, lb, l1, l2, l3⟩
  step with room_part_spec W p.high h.1.2 0#usize count (by simpa using hc) as ⟨high, hb, g1, g2, g3⟩
  have ls : s.val.length = 2 * count.val := by have : s.val.length = _ := s2; omega
  have es : ∀ n < 2 * count.val, s.val[n]! = plane.val[n]! := fun n hn => by
    rw [s1, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]
  step with fold_loop_spec s low high count ls l1 g1 (fun n hn => es n hn ▸ ((h.2 n (by omega)).1 hn).2.1) as ⟨s', low', high', k1, k2, k3, k4⟩
  obtain ⟨m1, m2⟩ := l3 low' k2
  obtain ⟨n1, n2⟩ := g3 high' k3
  simp only [Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero] at l2 g2 m2 n2
  refine ⟨by rw [s3, List.length_setSlice!], fun n hn => by rw [s3, List.getElem!_setSlice!_suffix _ _ _ _ (by omega)],
    ⟨m1, n1⟩, fun n hn => ⟨fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨z1, z2, z3, z4⟩ := k4 (n / 2) (by omega)
    obtain ⟨-, -, f⟩ := (h.2 n hn).1 c
    have e : (back s').val[n]! = s'.val[n]! := by
      rw [s3, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero]
    have z : pairNat ⟨lb low', hb high'⟩ n = 0 := by
      unfold pairNat
      split
      · rw [m2 _ (by omega), if_pos (by omega), z1]; rfl
      · rw [n2 _ (by omega), if_pos (by omega), z2]; rfl
    dsimp only at f ⊢
    rw [z, e, Nat.cast_zero, add_zero, ← f, pairNat]
    split
    · rw [show 2 * (n / 2) = n by omega, es n c, l2 _ (by omega)] at z3
      exact ⟨le_rfl, z3⟩
    · rw [show 2 * (n / 2) + 1 = n by omega, es n c, g2 _ (by omega)] at z4
      exact ⟨le_rfl, z4⟩
  · have := (h.2 n hn).2 c
    unfold pairNat at this ⊢
    split
    · rw [m2 _ (by omega), if_neg (by omega)]; rwa [if_pos ‹_›] at this
    · rw [n2 _ (by omega), if_neg (by omega)]; rwa [if_neg ‹_›] at this

end Refine.SeedEngine.Batch.Proof.Draw
