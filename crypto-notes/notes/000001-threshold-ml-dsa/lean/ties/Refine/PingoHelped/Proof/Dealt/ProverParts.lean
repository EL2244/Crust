import Refine.PingoHelped.Proof.Dealt.Draw
import Refine.PingoHelped.Proof.Dealt.Entries
import Refine.PingoHelped.Proof.Dealt.Claim
import Refine.PingoHelped.Proof.Dealt.Fold
/-! # Small parts of both provers -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Rust.Scalar Finset ControlFlow
open Refine.Pingo.En (c128 mul_abs)
open _root_.Pingo.Relation (spin whole)
namespace Pr
abbrev Kept := zeroize.Zeroizing (alloc.vec.Vec fp.Fp)

/-- A loop that appends one residue in each turn. -/
theorem push_loop (body : Span × Kept → Result (ControlFlow (Span × Kept) Kept)) (g : ℕ → Fp) (n : Usize) (x : Kept) (u : List Fp) (h : AreFp x.val.val u)
    (hs : ∀ (i : Usize) it it' (x : Kept) w, i.val < n.val → nextOf it = ok (some i, it') → AreFp x.val.val w → w.length = u.length + i.val →
      body (it, x) ⦃ r => ∃ y : Kept, r = cont (it', y) ∧ AreFp y.val.val (w ++ [g i.val]) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, n⟩, x) ⦃ r => AreFp r.val.val (u ++ (List.range n.val).map g) ⦄ := by
  refine index_loop _ (fun k (y : Kept) => AreFp y.val.val (u ++ (List.range k).map g)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' y hi e hy
    refine spec_mono (hs i it it' y _ hi e hy (by simp)) ?_
    rintro _ ⟨z, rfl, hz⟩
    exact ⟨_, rfl, by simpa [List.range_succ] using hz⟩
  · intro it it' y e hy
    rw [hd it it' y e]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩
theorem range_get {α β : Type} [Inhabited α] (l : List α) (g : α → β) : (List.range l.length).map (fun i => g l[i]!) = l.map g :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp at h1; simp [h1]
theorem low_bit {ty} (x : UScalar ty) (n k : ℕ) (h : x.val = n >>> k) (hx : x.val < 2 ^ 64) :
    (((UScalar.cast .U64 x &&& 1#u64).val : ℕ) : Fp) = if n.testBit k then 1 else 0 := by
  rw [and_low (k := 1) rfl, UScalar.cast_val_eq, show x.val % 2 ^ UScalarTy.U64.numBits = x.val from Nat.mod_eq_of_lt hx, h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with e | e <;> simp [e]

variable (hw : Words64)
include hw
theorem lift_spec (v : Slice I64) (hl : v.length < 2 ^ 30) : relation.lift v ⦃ r => AreFp r.val.val ((ints v.val).map Int.cast) ⦄ := by
  unfold relation.lift relation.lift_loop
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_mono (push_loop _ (fun i => ((v.val[i]!).val : Fp)) v.len _ [] .nil ?_ ?_) fun r h => ?_
  · intro i it it' x w hi e hx lw
    have hi : i.val < v.length := by simpa using hi
    simp only [relation.lift_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift]
    step as ⟨a, ha⟩
    have := a.hBounds
    step with Pt.fsigned hw (IScalar.cast .I128 a) a.val (c128 a) (by simp only [IScalarTy.numBits] at this; rw [abs_lt]; omega) as ⟨b, hb⟩
    step with Pt.vec_push hx hb (by simp at lw; omega) as ⟨o, ho⟩
    exact ⟨_, rfl, by rwa [getElem!_pos v.val _ hi, ← ha]⟩
  · intro it it' x e
    simp only [relation.lift_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  · rwa [List.nil_append, show v.len.val = v.val.length by simp, range_get v.val fun x => (x.val : Fp), show v.val.map _ = (ints v.val).map Int.cast by simp [ints]] at h
omit hw
theorem bits_spec' (v : Slice U8) (hl : v.length < 2 ^ 30) : link.lift v ⦃ r => AreFp r.val.val ((nats v.val).map Nat.cast) ⦄ := by
  unfold link.lift link.lift_loop
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_mono (push_loop _ (fun i => ((v.val[i]!).val : Fp)) v.len _ [] .nil ?_ ?_) fun r h => ?_
  · intro i it it' x w hi e hx lw
    have hi : i.val < v.length := by simpa using hi
    simp only [link.lift_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift]
    step as ⟨a, ha⟩
    step with small_spec (UScalar.cast .U64 a) as ⟨b, hb⟩
    rw [show (UScalar.cast .U64 a).val = a.val by simp] at hb
    step with Pt.vec_push hx hb (by simp at lw; omega) as ⟨o, ho⟩
    exact ⟨_, rfl, by rwa [getElem!_pos v.val _ hi, ← ha]⟩
  · intro it it' x e
    simp only [link.lift_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  · rwa [List.nil_append, show v.len.val = v.val.length by simp, range_get v.val fun x => (x.val : Fp), show v.val.map _ = (nats v.val).map Nat.cast by simp [nats]] at h
theorem signed_spec' (v : zeroize.Zeroizing (alloc.vec.Vec I128)) (hl : v.val.length = 309) (hb : ∀ x ∈ ints v.val.val, |x| < 2 ^ 48) (x : Kept) (hx : x.val.val = []) :
    relation.prove_loop0 ⟨0#usize, relation.at.ROWS⟩ v x ⦃ r => AreFp r.val.val ((ints v.val.val).map Int.cast) ⦄ := by
  unfold relation.prove_loop0
  have n : relation.at.ROWS.val = 309 := by simp [relation.at.ROWS]
  refine spec_mono (push_loop _ (fun i => ((v.val.val[i]!).val : Fp)) _ _ [] (hx ▸ .nil) ?_ ?_) fun r h => ?_
  · intro i it it' x w hi e hx lw
    have hi : i.val < v.val.length := by omega
    simp only [relation.prove_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨a, ha⟩
    step with signed_spec a ((hb a.val (by rw [ha]; exact List.mem_map_of_mem (List.getElem_mem _))).trans (by norm_num)) as ⟨b, hb⟩
    step with Pt.vec_push hx hb (by simp at lw; omega) as ⟨o, ho⟩
    exact ⟨_, rfl, by rwa [getElem!_pos v.val.val _ hi, ← ha]⟩
  · intro it it' x e
    simp only [relation.prove_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
  · rwa [List.nil_append, n, ← show v.val.val.length = 309 from hl, range_get v.val.val fun x => (x.val : Fp),
      show v.val.val.map _ = (ints v.val.val).map Int.cast by simp [ints]] at h
theorem spread_spec (b : U16) : relation.spread b ⦃ r => AreFp r.val.val (bitsOf b.val 13) ⦄ := by
  unfold relation.spread relation.spread_loop
  have n := SCORE_BITS_val
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_mono (push_loop _ (fun l => if b.val.testBit l then 1 else 0) _ _ [] .nil ?_ ?_) fun r h => by rwa [List.nil_append, n] at h
  · intro i it it' x w hi e hx lw
    simp only [relation.spread_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift]
    step as ⟨a, ha, _⟩
    step with small_spec (UScalar.cast .U64 a &&& 1#u64) as ⟨c, hc⟩
    rw [low_bit a _ _ ha (a.hBounds.trans (by decide))] at hc
    step with Pt.vec_push hx hc (by simp at lw; omega) as ⟨o, ho⟩
    exact ⟨_, rfl, ho⟩
  · intro it it' x e
    simp only [relation.spread_loop.body, e, bind_tc_ok, uncurry_apply_pair]
theorem halves_spec (n : Usize) (hn : n.val ≤ 20) (x : Kept) {u} (hx : AreFp x.val.val u) (lu : u.length < 2 ^ 30) (s : U32) :
    link.split_loop0_loop1 ⟨0#usize, n⟩ x s ⦃ r => AreFp r.val.val (u ++ bitsOf (s.val / 2) n.val) ⦄ := by
  unfold link.split_loop0_loop1
  have := @usize_big
  refine push_loop _ (fun l => if (s.val / 2).testBit l then 1 else 0) _ _ u hx ?_ ?_
  · intro i it it' x w hi e hx lw
    simp only [link.split_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift]
    step as ⟨k, hk⟩
    step as ⟨a, ha, _⟩
    step with small_spec (UScalar.cast .U64 a &&& 1#u64) as ⟨c, hc⟩
    rw [low_bit a _ _ ha (a.hBounds.trans (by decide)), hk, Nat.testBit_succ] at hc
    step with Pt.vec_push hx hc (by omega) as ⟨o, ho⟩
    exact ⟨_, rfl, ho⟩
  · intro it it' x e
    simp only [link.split_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair]

theorem centre_spec' (i : Usize) : relation.centre i ⦃ r => r.val = centre i.val ⦄ := by
  have aU : relation.at.U.val = 257 := by simp [relation.at.U]
  have aR : relation.at.RADIUS.val = 259 := by simp [relation.at.RADIUS]
  have aH : relation.at.HIGH.val = 262 := by simp [relation.at.HIGH]
  have aL : relation.at.LOW.val = 263 := by simp [relation.at.LOW]
  have s16 : (1#i64 <<< 16#i32) ⦃ r => r.val = 2 ^ 16 ⦄ := by
    step as ⟨r, hr, _⟩
    rw [hr]; simp only [I64.size, I64.numBits]; decide
  have s18 : (1#i64 <<< 18#i32) ⦃ r => r.val = 2 ^ 18 ⦄ := by
    step as ⟨r, hr, _⟩
    rw [hr]; simp only [I64.size, I64.numBits]; decide
  have := @usize_big
  unfold relation.centre centre
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  split
  · rw [if_pos (by scalar_tac)]; exact s16
  step as ⟨j, hj⟩
  split
  · rw [if_pos (by scalar_tac)]; exact s16
  split
  · rw [if_pos (by scalar_tac)]; exact s16
  split
  · rw [if_pos (by scalar_tac)]; exact s16
  split
  · rw [if_neg (by scalar_tac), if_pos (by scalar_tac)]; exact s18
  · rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
theorem centre_small (i : ℕ) : |centre i| ≤ 2 ^ 18 := by unfold centre; split_ifs <;> norm_num
theorem short_spec (v : zeroize.Zeroizing (alloc.vec.Vec I128)) (hl : v.val.length = 309) (hb : ∀ x ∈ ints v.val.val, |x| < 2 ^ 48)
    (x : zeroize.Zeroizing (alloc.vec.Vec I64)) (hx : x.val.val = []) : relation.prove_loop1 ⟨0#usize, relation.at.WRAP⟩ v x ⦃ r =>
      ints r.val.val = (List.range 291).map (fun i => (ints v.val.val)[i]! - centre i) ∧ ∀ y ∈ ints r.val.val, |y| < 2 ^ 50 ⦄ := by
  unfold relation.prove_loop1
  have n : relation.at.WRAP.val = 291 := by simp [relation.at.WRAP]
  have := @usize_big
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec I64)) => ints r.val.val = (List.range k).map (fun i => (ints v.val.val)[i]! - centre i) ∧
    ∀ y ∈ ints r.val.val, |y| < 2 ^ 50) _ _ _ _ (by simp) (by simp [hx, ints]) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have lr : r.val.length = i.val := by simpa [ints] using congrArg List.length h1
    have hi' : i.val < v.val.length := by omega
    simp only [relation.prove_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift]
    step as ⟨a, ha⟩
    step with centre_spec' i as ⟨b, hb'⟩
    have b1 := abs_lt.1 (hb a.val (by rw [ha]; exact List.mem_map_of_mem (List.getElem_mem _)))
    have b2 := abs_le.1 (centre_small i.val)
    have c : (IScalar.cast .I64 a).val = a.val := by rw [IScalar.cast_val_eq]; exact Sq.b64 (by omega) (by omega)
    have d := sub64 (IScalar.cast .I64 a) b (by rw [abs_lt]; omega)
    step as ⟨o, ho⟩
    have eo : ints o.val = ints r.val.val ++ [a.val - centre i.val] := by rw [ho, ← hb', ← c, ← d]; simp [ints]
    refine ⟨_, rfl, ?_, fun y hy => ?_⟩
    · rw [eo, h1, List.range_succ, List.map_append, List.map_singleton, getElem!_pos (ints v.val.val) _ (by simpa [ints] using hi'), ha]; simp [ints]
    · rcases List.mem_append.1 (eo ▸ hy) with hy | hy
      · exact h2 y hy
      · rw [List.mem_singleton.1 hy, abs_lt]; omega
  · intro it it' r e h
    simp only [relation.prove_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ h⟩

theorem masking_length {x z : List Fp} (h : x.length ≤ z.length) : (masking x z).length = 10 * x.length := by
  simp only [masking, List.length_flatMap, putFp_length, List.map_const', List.sum_replicate, List.length_zipWith, smul_eq_mul]; omega
include hw
theorem mask_spec (x zero : Slice fp.Fp) {u z} (hx : AreFp x.val u) (hz : AreFp zero.val z) (hl : u.length ≤ z.length) (out : alloc.vec.Vec U8)
    (lo : out.length + 10 * u.length < 2 ^ 60) : relation.mask x zero out ⦃ r => bytes r.val = bytes out.val ++ masking u z ⦄ := by
  unfold relation.mask relation.mask_loop
  have := hw.max
  have lx := hx.length; have lz := hz.length
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ masking (u.take k) z) _ _ _ _ (by simp) (by simp [masking]) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < x.length := by simpa using hi
    have lr := congrArg List.length h
    rw [List.length_append, masking_length (by simp; omega), bytes_length, bytes_length, List.length_take] at lr
    simp only [Slice.length] at hi
    simp only [relation.mask_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with hx.index i hi as ⟨a, ha⟩
    step with hz.index i (by simp only [Slice.length]; omega) as ⟨b, hb⟩
    step with sub_spec ha hb as ⟨c, hc⟩
    step with encode_spec hc r (by simp only [alloc.vec.Vec.length] at *; omega) as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    have t (k) : List.zipWith (· - ·) (u.take k) z = (List.zipWith (· - ·) u z).take k := by
      rw [List.take_zipWith]; exact List.ext_getElem (by simp; omega) fun j h1 h2 => by simp
    rw [ho, h, masking, masking, t, t, List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append, List.append_assoc,
      getElem!_pos u _ (by omega), getElem!_pos z _ (by omega)]
    simp
  · intro it it' r e h
    simp only [relation.mask_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at h⟩
theorem put_spec' (x : Slice fp.Ext) {u} (hx : AreK x.val u) (out : alloc.vec.Vec U8) (lo : out.length + 30 * u.length < 2 ^ 60) :
    fold.put x out ⦃ r => bytes r.val = bytes out.val ++ u.flatMap putK ⦄ := by
  unfold fold.put fold.put_loop
  have := hw.max
  have lx := hx.length_eq
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ (u.take k).flatMap putK) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < x.val.length := by simpa using hi
    have lr : r.val.length = out.val.length + 30 * i.val := by
      have := congrArg List.length h
      simpa [List.length_flatMap, putK_length, show i.val ≤ u.length by omega, mul_comm] using this
    simp only [fold.put_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with Pt.slice_get hx i _ rfl (by omega) as ⟨a, ha⟩
    step with kencode_spec ha r (by simp only [alloc.vec.Vec.length] at *; omega) as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, h, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.append_assoc, getElem!_pos u _ (by omega)]
    simp
  · intro it it' r e h
    simp only [fold.put_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at h⟩
omit hw
theorem folded_length {l μ} : ∀ {r n X Y h y}, folded l μ r n X Y h = some y → y.length = 2 * r + 1
  | 0, _, _, _, _, _, e => by cases e; rfl
  | r + 1, _, _, _, _, _, e => by
    rw [folded] at e
    obtain ⟨t, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e1, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    simp [folded_length e1]; omega

/-- Entries that pass their test are short. -/
theorem listed_small {n A w} (b0 : 0 ≤ n.b) (b1 : n.b < 2 ^ 20) (hr : ∀ i j, |A.rot i j| < 2 ^ 25) (hs : ∀ t, A.shifts t < 2 ^ 17) (hu : ∀ t, w.u t < 2 ^ 17)
    (hd : |w.radius| < 2 ^ 20) (h : Holds n A w) : ∀ v ∈ listed n A w, |v| < 2 ^ 48 := by
  obtain ⟨c1, c2, -, -, f⟩ := h
  have sq {ι : Type} [Fintype ι] (x : ι → ℤ) (B : ℤ) (hB : 0 ≤ B) (h : ∑ i, x i ^ 2 ≤ B ^ 2) (i) : |x i| ≤ B :=
    abs_le_of_sq_le_sq ((single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h) hB
  have ba : ∀ i, |w.a i| ≤ 8200 := sq _ _ (by norm_num) (by have := (f _ (.head _)).1; dsimp only at this; omega)
  have bk : ∀ i, |spin A.c (whole w.κ) i| ≤ n.b := sq _ _ b0 (by unfold room at c1; omega)
  have bp : 0 ≤ pad n A w ∧ pad n A w ≤ 2 ^ 20 := by
    have : room n A w ≤ 2 ^ 40 := by
      have : 0 ≤ ∑ i, spin A.c (whole w.κ) i ^ 2 := by positivity
      unfold room; nlinarith
    have : Nat.sqrt (room n A w).toNat < 2 ^ 20 + 1 := Nat.sqrt_lt'.2 (by omega)
    unfold pad; omega
  have sum {B : ℤ} (x : Fin 257 → ℤ) (h : ∀ i, |x i| ≤ B) : |∑ i, x i| ≤ 257 * B :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by simp))
  have bq : |prod n A w - 2 ^ 35| ≤ 257 * (2 ^ 20 * (257 * (2 ^ 25 * 8200))) := by
    rw [prod, add_sub_cancel_right]
    refine sum _ fun i => mul_abs ?_ (sum _ fun j => mul_abs (hr i j).le (ba j))
    split
    · exact (bk _).trans b1.le
    · rw [abs_le]; omega
  rw [abs_le] at bq
  rw [abs_lt] at hd
  intro v hv
  simp only [listed, List.mem_append, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map] at hv
  rcases hv with ((((⟨i, rfl⟩ | hv) | ⟨g, hg, t, rfl⟩) | ⟨_, ⟨t, rfl⟩, rfl⟩) | ⟨l, -, rfl⟩) | rfl
  · exact (ba i).trans_lt (by norm_num)
  · have := hu 0; have := hu 1
    unfold high at hv
    rw [abs_lt]; omega
  · have f1 := (f g hg).2.1
    have : g.2.1 ≤ 34 := by
      simp only [ranges, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have : (2 : ℤ) ^ (g.2.1 - 2) ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (Pv.scan_small _ _ _ (B := 2 ^ 18) (by norm_num) (by omega) t).trans_lt (by norm_num)
  · have := hu t; have := hs t
    rw [abs_lt]; omega
  · split <;> norm_num
  · rw [abs_lt]; omega

end Pr
end Refine.PingoHelped.Dealt
