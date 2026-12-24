import Refine.Frazil.Proof.Draw.KernelsB
import Refine.SeedEngine.Proof.Wire.Take
/-! # Strings of four bytes, and their spares -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Rust.Scalar
open Refine.SeedEngine.Proof.Roots (sget vget vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop)

theorem flat_length (l : List (Array U32 2#usize)) : (flat l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : a.val.length = 2 := a.property
    simp only [flat, List.flatMap_cons, List.length_append, List.length_cons] at *
    omega
theorem flat_at (l : List (Array U32 2#usize)) (i : ℕ) (h : i < 2 * l.length) : (flat l)[i]! = (l[i / 2]!).val[i % 2]! := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    have ha : a.val.length = 2 := a.property
    rw [flat, List.flatMap_cons]
    by_cases c : i < 2
    · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show i < a.val.length by omega)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      have := ih j (by simp at h; omega)
      rw [show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = j % 2 by omega, List.getElem!_cons_succ, ← this, flat]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (show a.val.length ≤ j + 2 by omega), ha]
/-- Number i of the pairs. -/
def pick (l : List (Array U32 2#usize)) (i : ℕ) : ℕ := ((l[i / 2]!).val[i % 2]!).val
theorem nth_flat {l : List (Array U32 2#usize)} {i : ℕ} (h : i < 2 * l.length) : nth (flat l) i = pick l i := by
  rw [nth, nats_at, flat_at l i h, pick]
theorem flat_spec (s : Slice (Array U32 2#usize)) (h : s.val.length < 2 ^ 31) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = flat s.val ⦄ := by
  have l := flat_length s.val
  have := usize_big
  unfold core.slice.SliceArray.as_flattened
  rw [dif_pos (by unfold flat at l; omega)]
  simp [flat]
theorem read_cut (t : Tape) (i n a k : ℕ) (h : a + k ≤ n) : ((read t i n).drop a).take k = read t (i + a) k := by
  refine List.ext_getElem (by simp [Mldsa.read]; omega) fun j h1 h2 => ?_
  simp [Mldsa.read, Nat.add_assoc]
/-- The halves of a word of eight bytes are strings of four. -/
theorem half_word (t : Tape) (block i k : ℕ) (hk : k ≤ 32) :
    number (read t (16 * block + 8 * (i / 2)) 8) / 2 ^ (32 * (i % 2)) % 2 ^ k = number (read t (4 * (4 * block + i)) 4) % 2 ^ k := by
  rw [show 4 * (4 * block + i) = 16 * block + 8 * (i / 2) + 4 * (i % 2) by omega, ← read_cut t _ 8 (4 * (i % 2)) 4 (by omega),
    Refine.SeedEngine.Proof.Take.number_take, Refine.SeedEngine.Proof.Take.number_drop, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), show 8 * (4 * (i % 2)) = 32 * (i % 2) by omega]
theorem spare_lt (aes : Cipher) (form : seed_engine.keys.Long) (κ : Common.Bytes) (s : ℕ) : spare aes form κ false s < q := by
  unfold spare firstGood
  cases e : List.find? _ _ with
  | none => decide
  | some x => simpa using List.find?_some e
theorem residue_lt (σ : Source) (a s : ℕ) : σ.residue a s < q := by
  unfold Source.residue residueAt
  split
  · assumption
  · exact spare_lt ..
theorem eight_lt (σ : Source) (m a s : ℕ) : σ.eight m a s < 2 ^ 64 := by
  have b : room m ≤ 2 ^ 64 - 1 := Nat.div_mul_le_self ..
  simp only [Source.eight]
  split
  · omega
  · unfold spareUnder
    cases e : List.find? _ _ with
    | none => simp
    | some x =>
      have := List.find?_some e
      simp only [decide_eq_true_eq] at this
      simp only [Option.getD_some]; omega

theorem split_spec (words : Slice U64) (mask : U32) (out : Slice (Array U32 2#usize)) (k : ℕ) (hk : k ≤ 32) (hm : mask.val = 2 ^ k - 1)
    (h : words.val.length ≤ out.val.length) : draw.split words mask out ⦃ r => r.val.length = out.val.length ∧
      ∀ i < 2 * words.val.length, nth (flat r.val) i = nth words.val (i / 2) / 2 ^ (32 * (i % 2)) % 2 ^ k ⦄ := by
  unfold draw.split draw.split_loop
  step as ⟨u, back, hu, ul, hback⟩
  have ul : u.val.length = words.val.length := by simpa using ul
  refine spec_bind (each_loop _ (fun j (v : Array U32 2#usize) => ∀ c < 2, (v.val[c]!).val = nth words.val j / 2 ^ (32 * c) % 2 ^ k) _ u
    (by simp [ul]) ?_ ?_) fun r ⟨l, p, _⟩ => (spec_ok _).2 ⟨by rw [hback, List.length_setSlice!], fun i hi => ?_⟩
  · rintro i it it' y hi nx l -
    have hi : i.val < words.val.length := by simpa using hi
    simp only [draw.split_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget words i hi, lift]
    step as ⟨s, hs⟩
    step as ⟨t, ht⟩
    refine ⟨_, fun c hc => ?_, by rw [ht]⟩
    have two : (2 : ℕ) ^ k ∣ 2 ^ 32 := pow_dvd_pow 2 hk
    rw [nth, nats_at]
    interval_cases c
    · show (UScalar.cast .U32 words.val[i.val]! &&& mask).val = _
      rw [and_low hm, UScalar.cast_val_eq]
      simpa using Nat.mod_mod_of_dvd _ two
    · show (UScalar.cast .U32 s &&& mask).val = _
      rw [and_low hm, UScalar.cast_val_eq, hs, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_mod_of_dvd _ two
  · rintro it it' y nx
    simp only [draw.split_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rw [nth_flat (by rw [hback, List.length_setSlice!]; omega), pick, hback,
      List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, Nat.sub_zero]
    exact p _ (by simp; omega) _ (Nat.mod_lt _ (by omega))

theorem Q_val : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
theorem above_q_spec (x : Slice U32) (h : ∀ i < x.val.length, nth x.val i < 2 ^ 23) :
    draw.above_q x ⦃ r => r.val.testBit 31 = true ∨ ∀ i < x.val.length, nth x.val i < q ⦄ := by
  unfold draw.above_q draw.above_q_loop
  have hq := Q_val
  refine index_loop _ (fun k (r : U32) => r.val.testBit 31 = true ∨ ∀ i < k, nth x.val i < q) _ _ _ _ (by simp) (.inr (by simp)) ?_ ?_
  · rintro i it it' y hi nx p
    have hi : i.val < x.val.length := by simpa using hi
    have b := h _ hi
    simp only [draw.above_q_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget x i hi, lift]
    step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
    rcases p with p | p
    · exact .inl (.inl p)
    by_cases c : nth x.val i.val < q
    · exact .inr fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with d | rfl
        exacts [p j d, c]
    · refine .inl (.inr ?_)
      rw [nth, nats_at] at b c
      rw [core.num.U32.wrapping_sub_val_eq, size_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      show (a.val + (2 ^ 32 - _)) % 2 ^ 32 / 2 ^ 31 % 2 = 1
      simp only [q] at c
      omega
  · rintro it it' y nx p
    simp only [draw.above_q_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using p⟩

variable [X : Ext]
theorem spare_q_spec {aes} (R : Real X aes) (k : seed_engine.keys.Keys) (hk : Seeded k) (x : seed_engine.pieces.Pieces) (nm : Common.Bytes)
    (hx : Opens x k nm) (a first : Usize) (h : a.val < k.sets.val.length) (hf : first.val < 2 ^ 61)
    (v : Slice (Array U32 2#usize)) (hv : v.val.length = 32) : draw.spare_q x a first v ⦃ r => r.val.length = 32 ∧ ∀ i < 64,
      pick r.val i = if pick v.val i < q then pick v.val i else spare aes k.terms.long (pieceKey k nm a.val) false (first.val + i) ⦄ := by
  unfold draw.spare_q draw.spare_q_loop
  have top := Refine.SeedEngine.Proof.usize_max R.words
  have hq := Q_val
  have sp := (((Sources.hands R.words _ aes R.cipher k hk).2 x nm hx).2.2 a h).2.2
  step as ⟨n, hn⟩
  have hn : n.val = 64 := by simp [hv] at hn; omega
  refine index_loop _ (fun j (r : Slice (Array U32 2#usize)) => r.val.length = 32 ∧ ∀ i < 64, pick r.val i =
    if pick v.val i < q ∨ j ≤ i then pick v.val i else spare aes k.terms.long (pieceKey k nm a.val) false (first.val + i)) _ _ _ _ (by simp)
    ⟨hv, fun i _ => by simp⟩ ?_ ?_
  · rintro i it it' y hi nx ⟨l, p⟩
    have now := p i.val (by omega)
    rw [if_pos (.inr le_rfl)] at now
    simp only [draw.spare_q_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [sget y i1 (by omega)]
    simp only [bind_tc_ok]
    rw [aget _ i2 (by simp; omega)]
    simp only [bind_tc_ok, ct.open]
    have e : ((y.val[i1.val]!).val[i2.val]!).val = pick v.val i.val := by rw [← now, pick, e1, e2]
    split
    · rename_i c
      have c : ¬ pick v.val i.val < q := by
        simp only [ge_iff_le, UScalar.le_equiv, decide_eq_true_eq] at c
        rw [e, hq] at c; simp only [q]; omega
      step as ⟨i4, e4⟩
      refine spec_bind (sp i4).1 fun w hw => ?_
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step as ⟨a1, back, ha1, hb⟩
      step as ⟨a2, ha2⟩
      refine ⟨_, rfl, by simp [hb, l], fun j hj => ?_⟩
      have al : a1.val.length = 2 := a1.property
      rw [hb, pick, Slice.set_val_eq]
      by_cases d : i6.val = j / 2
      · rw [← d, set_same (by omega), ha2, Array.set_val_eq]
        by_cases d' : i7.val = j % 2
        · rw [← d', set_same (by omega), hw, e4, show j = i.val by omega, if_neg (by omega)]
        · rw [set_other _ d', ha1, ← getElem!_pos y.val i6.val (by omega), d, ← pick, p j hj]
          exact if_congr (by omega) rfl rfl
      · rw [set_other _ d, ← pick, p j hj]
        exact if_congr (by omega) rfl rfl
    · rename_i c
      have c : pick v.val i.val < q := by
        simp only [ge_iff_le, UScalar.le_equiv, decide_eq_true_eq] at c
        rw [e, hq] at c; simp only [q]; omega
      refine (spec_ok _).2 ⟨_, rfl, l, fun j hj => (p j hj).trans (if_congr ?_ rfl rfl)⟩
      by_cases d : j = i.val
      · subst d; simp [c]
      · omega
  · rintro it it' y nx ⟨l, p⟩
    simp only [draw.spare_q_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun j hj => (p j hj).trans (if_congr (by omega) rfl rfl)⟩

omit X in
theorem pick_slice (l : List (Array U32 2#usize)) (g i : ℕ) (h : 32 * (g + 1) ≤ l.length) (hi : i < 64) :
    pick (List.slice (32 * g) (32 * (g + 1)) l) i = pick l (64 * g + i) := by
  rw [pick, pick, List.getElem!_slice _ _ _ _ ⟨h, by omega⟩, show 32 * g + i / 2 = (64 * g + i) / 2 by omega,
    show (64 * g + i) % 2 = i % 2 by omega]

theorem mend_q_spec {aes} (R : Real X aes) (σ : Source) (ha : σ.aes = aes) (hk : Seeded σ.keys) (x : seed_engine.pieces.Pieces)
    (hx : Opens x σ.keys σ.title) (a first : Usize) (h : a.val < σ.keys.sets.val.length) (hf : first.val < 2 ^ 60)
    (v : Slice (Array U32 2#usize)) (hv : v.val.length = 640) (hs : ∀ i < 1280, nth (flat v.val) i = string (σ.tape a.val) (first.val + i)) :
    draw.mend_q x a first v ⦃ r => r.val.length = 640 ∧ ∀ i < 1280, nth (flat r.val) i = σ.residue a.val (first.val + i) ⦄ := by
  unfold draw.mend_q draw.mend_q_loop
  have top := Refine.SeedEngine.Proof.usize_max R.words
  have res : ∀ s, σ.residue a.val s = if string (σ.tape a.val) s < q then string (σ.tape a.val) s
      else spare aes σ.keys.terms.long (pieceKey σ.keys σ.title a.val) false s := fun s => by rw [← ha]; rfl
  step as ⟨n, hn⟩
  have hn : n.val = 20 := by simp [hv] at hn; omega
  refine index_loop _ (fun g (r : Slice (Array U32 2#usize)) => r.val.length = 640 ∧ ∀ i < 1280, pick r.val i =
    if i < 64 * g then σ.residue a.val (first.val + i) else string (σ.tape a.val) (first.val + i)) _ _ _ _ (by simp)
    ⟨hv, fun i hi => by rw [← nth_flat (by omega), hs i hi]; simp⟩ ?_ ?_
  · rintro g it it' y hg nx ⟨l, p⟩
    simp only [draw.mend_q_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, e⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨s, es, sl⟩
    have sl : s.val.length = 32 := by simp only [Slice.length] at sl; omega
    have now : ∀ j < 64, pick (List.slice (32 * g.val) (32 * (g.val + 1)) y.val) j = string (σ.tape a.val) (first.val + (64 * g.val + j)) :=
      fun j hj => by rw [pick_slice _ _ _ (by omega) hj, p _ (by omega), if_neg (by omega)]
    rw [e, e2, e1] at es
    refine spec_bind (flat_spec s (by omega)) fun f hf' => ?_
    have fl : f.val.length = 64 := by rw [hf', flat_length, sl]
    refine spec_bind (above_q_spec f fun j hj => ?_) fun o ho => ?_
    · rw [hf', nth_flat (by omega), es, now j (by omega)]
      exact Nat.mod_lt _ (by norm_num)
    step as ⟨i4, e4⟩
    simp only [ct.open, bind_tc_ok]
    split
    · step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      step as ⟨s2, back, es2, sl2, hb⟩
      have sl2 : s2.val.length = 32 := by simp only [Slice.length] at sl2; omega
      rw [e8, e10, e9] at es2
      refine spec_bind (spare_q_spec R σ.keys hk x σ.title hx a i7 h (by omega) s2 sl2) fun r ⟨rl, q'⟩ => (spec_ok _).2
        ⟨_, rfl, by rw [hb, Slice.setSlice!_val, List.length_setSlice!, l], fun j hj => ?_⟩
      rw [hb, pick, Slice.setSlice!_val, e8]
      by_cases c : j < 64 * g.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), ← pick, p j hj, if_pos c, if_pos (by omega)]
      by_cases d : j < 64 * (g.val + 1)
      · have := q' (j - 64 * g.val) (by omega)
        rw [es2, now _ (by omega), e7, e6, Nat.add_assoc, show 64 * g.val + (j - 64 * g.val) = j by omega, ← res, pick,
          show (j - 64 * g.val) / 2 = j / 2 - 32 * g.val by omega, show (j - 64 * g.val) % 2 = j % 2 by omega] at this
        rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, this, if_pos d]
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), ← pick, p j hj, if_neg c, if_neg d]
    · rename_i c
      have all : ∀ j < 64, nth f.val j < q := by
        rcases ho with t | t
        · refine absurd (UScalar.eq_of_val_eq ?_) c
          have : o.val < 2 ^ 32 := o.hBounds
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at t
          rw [e4, Nat.shiftRight_eq_div_pow]
          show _ = 1
          omega
        · rwa [fl] at t
      refine (spec_ok _).2 ⟨_, rfl, l, fun j hj => ?_⟩
      rw [p j hj]
      by_cases c : j < 64 * g.val
      · rw [if_pos c, if_pos (by omega)]
      by_cases d : j < 64 * (g.val + 1)
      · have := all (j - 64 * g.val) (by omega)
        rw [hf', nth_flat (by omega), es, now _ (by omega), show 64 * g.val + (j - 64 * g.val) = j by omega] at this
        rw [if_neg c, if_pos d, res, if_pos this]
      · rw [if_neg c, if_neg d]
  · rintro it it' y nx ⟨l, p⟩
    simp only [draw.mend_q_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun j hj => by rw [nth_flat (by omega), p j hj, if_pos (by omega)]⟩

end Refine.Frazil.Draw
