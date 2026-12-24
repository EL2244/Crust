import Refine.MoulinUnaided.Proof.Engine.Codes
import Refine.MoulinUnaided.Proof.Engine.Reply
/-! # src/engine/project.rs: the matrices of toss 1 and the projections -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open engine.project
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
def strideOf : ℕ → ℕ | 2 => 16 | _ => 1
/-- The list and the place of coefficient n of a slot. -/
def column (D : Scene G) (n : ℕ) : Slot G → ℕ × ℕ
  | .ph k => (1, 16384 * k + n) | .sk => (2, n) | .uk => (2, 16384 + n) | .e0 _ => (2, 32768 + n) | .e1 _ => (2, 49152 + n)
  | .rk i e => (3, 12288 * rankIn D.t.old i + 1024 * e + n / 16) | .e2 i e => (3, 12288 * rankIn D.t.old i + 6144 + 1024 * e + n / 16)
  | .e3 g => (3, 12288 * D.T + 1024 * g + n / 16)
theorem rank_idx {D : Scene G} (few : D.T ≤ 128) {j} (hj : j ∈ D.t.old) : (rankIn D.t.old j).val = (signers D).idxOf j := by
  have mem : j ∈ signers D := (mem_sort _).2 hj
  have lt := List.idxOf_lt_length_of_mem mem
  have at' := List.getElem_idxOf lt
  have sorted : (signers D).SortedLT := sortedLT_sort _
  have : ({i ∈ D.t.old | i < j} : Finset _) = ((signers D).take ((signers D).idxOf j)).toFinset := by
    ext i
    simp only [mem_filter, List.mem_toFinset, List.mem_take_iff_getElem, lt_inf_iff]
    constructor
    · rintro ⟨hi, h⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).2 hi)
      exact ⟨k, ⟨sorted.getElem_lt_getElem_iff.1 (at'.symm ▸ h), hk⟩, rfl⟩
    · rintro ⟨k, ⟨h, hk⟩, rfl⟩
      exact ⟨(mem_sort _).1 (List.getElem_mem hk), (sorted.getElem_lt_getElem_iff.2 h).trans_eq at'⟩
  have len : (signers D).length = D.T := length_sort _
  rw [rankIn, Fin.val_ofNat, this, List.toFinset_card_of_nodup ((show (signers D).Nodup from sort_nodup _ _).sublist (List.take_sublist ..)),
    List.length_take, min_eq_left lt.le, Nat.mod_eq_of_lt (by omega)]
theorem entry_coin1 (D : Scene G) (f : ℕ → ℕ → Stream) (V) (r : Fin 256) (s : Slot G) {n : ℕ} (hn : n < 16384) :
    Scene.entry { D with V := V, c1 := coin1 D f } r s n = entryAt (f (column D n s).1 r) (column D n s).2 := by
  have e : place D.T n (Moulin.Engine.column D.t.old s) = column D n s := by cases s <;> rfl
  simp only [Scene.entry, nth, dif_pos hn, coin1, entryAt, e]
  have a := bit_lt (f (column D n s).1 r) (2 * (column D n s).2); have b := bit_lt (f (column D n s).1 r) (2 * (column D n s).2 + 1)
  generalize bit (f (column D n s).1 r) (2 * (column D n s).2) = x at a ⊢
  generalize bit (f (column D n s).1 r) (2 * (column D n s).2 + 1) = y at b ⊢
  interval_cases x <;> interval_cases y <;> rfl
/-- The entry that a code holds for row k of its group. -/
def ent (code k : ℕ) : ℤ := ![0, 1, -1] (Fin.ofNat 3 (code / 3 ^ k))
theorem ent_le (code k : ℕ) : |ent code k| ≤ 1 := by
  unfold ent; generalize Fin.ofNat 3 (code / 3 ^ k) = x; fin_cases x <;> simp
/-- The sums S by code hold at most n values, and give the sums y for the four rows. -/
def Summed (S : ℕ → ℤ) (n : ℕ) (y : ℕ → ℤ) : Prop :=
  ∑ c ∈ range 81, |S c| ≤ n * 2 ^ 63 ∧ ∀ k < 4, ∑ c ∈ range 81, S c * ent c k = y k
theorem Summed.congr {S S' n n' y y'} (h : Summed S n y) (e : ∀ c < 81, S' c = S c) (hn : n ≤ n') (e' : ∀ k < 4, y k = y' k) :
    Summed S' n' y' := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [sum_congr rfl fun c hc => by rw [e c (mem_range.1 hc)]]
    exact h.1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by norm_num))
  · rw [sum_congr rfl fun c hc => by rw [e c (mem_range.1 hc)], h.2 k hk, e' k hk]
theorem Summed.one {S n y} (h : Summed S n y) {c : ℕ} (hc : c < 81) : |S c| ≤ n * 2 ^ 63 :=
  (single_le_sum (f := fun c => |S c|) (fun _ _ => abs_nonneg _) (mem_range.2 hc)).trans h.1
theorem Summed.add {S S' n y} (h : Summed S n y) {a : ℕ} (ha : a < 81) {x : ℤ} (hx : |x| ≤ 2 ^ 63)
    (e : ∀ c < 81, S' c = S c + if c = a then x else 0) : Summed S' (n + 1) fun k => y k + ent a k * x := by
  refine ⟨?_, fun k hk => ?_⟩
  · refine (sum_le_sum (g := fun c => |S c| + if c = a then |x| else 0) fun c hc => ?_).trans ?_
    · rw [e c (mem_range.1 hc)]; refine (abs_add_le _ _).trans ?_; split <;> simp
    · rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 ha)]; have := h.1; push_cast; linarith
  · rw [sum_congr rfl fun c hc => by rw [e c (mem_range.1 hc), add_mul, ite_mul, zero_mul], sum_add_distrib, sum_ite_eq',
      if_pos (mem_range.2 ha), h.2 k hk, mul_comm]
/-- The projector has read pos columns and holds the sums y for the rows. -/
def ProjectorAt (p : Projector) (f : ℕ → Stream) (i pos : ℕ) (y : ℕ → ℤ) : Prop :=
  MatrixAt p.matrix f i pos ∧ p.sums.val.length = 64 * 256 ∧
    ∀ g < 64, Summed (fun c => (p.sums.val[256 * g + c]!).val) pos fun k => y (4 * g + k)
/-- Three lists of 256 values in a row. -/
def rows (pr : Fin 3 → Fin 256 → ℤ) (n : ℕ) : ℤ := nth (nth pr (n / 256)) (n % 256)
variable [X : Ext] {H : Calls} {f : ℕ → Stream} {i pos : ℕ}
theorem entry_spec (code row : Usize) (h : code.val < 81 ∧ row.val < 4) :
    entry code row ⦃ e => e.val = ![0, 1, -1] (Fin.ofNat 3 (code.val / 3 ^ row.val)) ⦄ := by
  unfold entry
  rw [array_at _ (show row.val < 4 from h.2), bind_tc_ok]
  have w : (Array.make 4#usize [1#usize, 3#usize, 9#usize, 27#usize]).val[row.val]!.val = 3 ^ row.val := by
    obtain e | e | e | e : row.val = 0 ∨ row.val = 1 ∨ row.val = 2 ∨ row.val = 3 := by omega
    all_goals rw [e]; rfl
  have : 0 < 3 ^ row.val := by positivity
  step as ⟨q, hq⟩
  step as ⟨d, hd⟩
  rw [hq, w] at hd
  have lt : d.val < 3 := by omega
  rw [show Fin.ofNat 3 (code.val / 3 ^ row.val) = ⟨d.val, lt⟩ from Fin.ext hd.symm]
  split
  · rename_i e; subst e; exact spec.ret rfl
  · rename_i e
    have ne : d.val ≠ 2 := fun z => e (UScalar.eq_of_val_eq z)
    refine spec.ret (((spec_ok _).1 (UScalar.hcast_inBounds_spec .I64 d (by scalar_tac))).trans ?_)
    obtain z | z : d.val = 0 ∨ d.val = 1 := by omega
    all_goals simp only [z]; rfl
theorem projector_new (hH : Serves H) (t) (k : Usize) (hk : k.val < 3) :
    Projector.new t k ⦃ p => ProjectorAt p ((coinOf t).stream H (k + 1)) k 0 0 ⦄ := by
  unfold Projector.new
  refine spec_bind (matrix_new hH t k hk) fun m hm => spec_bind groups_eq fun n hn => ?_
  step as ⟨j, hj⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ j rfl) fun v hv => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec.ret ⟨hm, by rw [hv.1, List.length_replicate, hj, hn], fun g hg => ?_⟩
  refine Summed.congr (S := 0) (n := 0) (y := 0) ⟨by simp, by simp⟩ (fun c hc => ?_) le_rfl fun _ _ => rfl
  rw [hv.1, getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl
theorem spans_then {m : engine.project.Matrix} (h : MatrixAt m f i pos) {len : Usize} (hn : spanOf i ∣ len.val) {β : Type} {Q : β → Prop}
    {F : Usize → Result β} (hF : ∀ x : Usize, x.val * spanOf i = len.val → F x ⦃ y => Q y ⦄) :
    (do let a ← BLOCK * alloc.vec.Vec.len m.codes; let b ← len / a; F b) ⦃ y => Q y ⦄ := by
  have sp := span_cases i
  have l : (alloc.vec.Vec.len m.codes).val = spanOf i / 16 := by simpa using h.2.2.1
  refine spec_bind (Usize.mul_spec (by rw [block16, l]; scalar_tac)) fun a ha => ?_
  have ha : a.val = spanOf i := by rw [ha, block16, l]; omega
  refine spec_bind (Usize.div_spec len (y := a) (by omega)) fun b hb => ?_
  exact hF b (by rw [hb, ha, Nat.div_mul_cancel hn])
theorem projector_skip {p y} (h : ProjectorAt p f i pos y) (n : Usize) (hn : spanOf i ∣ n.val) :
    Projector.skip p n ⦃ p => ProjectorAt p f i (pos + n) y ⦄ := by
  unfold Projector.skip Projector.skip_loop
  refine spans_then h.1 hn fun x hx => ?_
  refine spec_bind (index_loop _ (fun t m => MatrixAt m f i (pos + t * spanOf i)) (fun m => MatrixAt m f i (pos + n)) _ _ _ (by simp)
    (by simpa using h.1) ?_ ?_) fun m hm => spec.ret ⟨hm, h.2.1, fun g hg => (h.2.2 g hg).congr (fun _ _ => rfl) (by omega) fun _ _ => rfl⟩
  · intro t it it' m _ e b
    simp only [Projector.skip_loop.body, e, bind_tc_ok]
    exact spec_bind (matrix_next b) fun m' b' => spec.ret ⟨m', rfl, by rwa [Nat.succ_mul, ← Nat.add_assoc]⟩
  · intro it it' m e b
    simp only [Projector.skip_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨m, rfl, hx ▸ b⟩
theorem wide_eq {x : ℤ} (h : |x| < 2 ^ 127) : Int.bmod x (2 ^ 128) = x := by
  rw [abs_lt] at h
  simp only [Int.bmod_def]; push_cast; split <;> omega
theorem block_add {s : Slice I128} (len : s.val.length = 256) {n y} (h : Summed (fun c => (s.val[c]!).val) n y) (hn : n + 16 ≤ 2 ^ 22)
    {w : Array U8 16#usize} (hw : ∀ c < 16, w.val[c]!.val < 81) {x : Slice I64} {v : ℕ → ℤ} (hx : Ints x.val 16 v) :
    Projector.add_loop0_loop0_loop0_loop0 ⟨0#usize, BLOCK⟩ s w x ⦃ r => r.val.length = 256 ∧
      Summed (fun c => (r.val[c]!).val) (n + 16) fun k => y k + ∑ c ∈ range 16, ent w.val[c]!.val k * v c ⦄ := by
  unfold Projector.add_loop0_loop0_loop0_loop0
  refine index_loop _ (fun t (r : Slice I128) => r.val.length = 256 ∧
    Summed (fun c => (r.val[c]!).val) (n + t) fun k => y k + ∑ c ∈ range t, ent w.val[c]!.val k * v c) _ _ _ _ (by simp)
    ⟨len, by simpa using h⟩ ?_ ?_
  · rintro c it it' r hc e ⟨l, b⟩
    rw [block16] at hc
    have lt := hw c hc
    have cv : (UScalar.cast .Usize w.val[c.val]!).val = w.val[c.val]!.val := by scalar_tac
    simp only [Projector.add_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [array_at w (i := c) hc, bind_tc_ok, Std.lift]
    refine spec_bind (Slice.index_usize_spec r _ (show _ < r.val.length by omega)) fun a ha => ?_
    refine spec_bind (Slice.index_usize_spec x c (show _ < x.val.length by rw [hx.1]; exact hc)) fun u hu => ?_
    rw [← getElem!_pos r.val _ (by omega), cv] at ha
    rw [← getElem!_pos x.val _ (by rw [hx.1]; exact hc)] at hu
    have uv : u.val = v c := hu ▸ hx.2 c hc
    have ub : |u.val| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> scalar_tac
    have ab := b.one lt
    have big : ((n + c.val : ℕ) : ℤ) * 2 ^ 63 ≤ 2 ^ 22 * 2 ^ 63 := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (by norm_num)
    refine spec_bind (Slice.update_spec _ _ _ (show _ < r.val.length by omega)) fun r' hr => spec.ret ⟨r', rfl, by simp [hr, l], ?_⟩
    refine (b.add lt ub fun j _ => ?_).congr (fun _ _ => rfl) le_rfl fun k _ => by rw [sum_range_succ, uv, add_assoc]
    rw [hr, Slice.set_val_eq, set_get, cv]
    by_cases q : w.val[c.val]!.val = j
    · rw [if_pos ⟨q, by omega⟩, if_pos q.symm, core.num.I128.wrapping_add_val_eq, show (IScalar.cast .I128 u).val = u.val by scalar_tac,
        ha, ← q]
      exact wide_eq ((abs_add_le _ _).trans_lt (by linarith))
    · rw [if_neg fun z => q z.1, if_neg (Ne.symm q), add_zero]
  · rintro it it' r e b
    simp only [Projector.add_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    rw [block16] at b
    exact spec.ret ⟨r, rfl, b⟩
theorem group_add {m : engine.project.Matrix} (hm : MatrixAt m f i (pos + spanOf i)) {s : Slice I128} (len : s.val.length = 256) {y}
    (h : Summed (fun c => (s.val[c]!).val) pos y) (most : pos + spanOf i ≤ 2 ^ 22) {l : Slice I64} {n x} (hl : Ints l.val n x)
    {blocks sp g : Usize} (hb : blocks.val = spanOf i / 16) (hs : (sp.val + 1) * spanOf i ≤ n) (hg : g.val < 64) :
    Projector.add_loop0_loop0_loop0 ⟨0#usize, blocks⟩ m l blocks sp g s ⦃ r => r.1 = m ∧ r.2.val.length = 256 ∧
      Summed (fun c => (r.2.val[c]!).val) (pos + spanOf i) fun k =>
        y k + ∑ c ∈ range (spanOf i), entryAt (f (4 * g.val + k)) (pos + c) * x (sp.val * spanOf i + c) ⦄ := by
  have cases := span_cases i
  have codes := hm.codes
  have ln := hl.1
  have prod : 16 * (blocks.val * sp.val) = sp.val * spanOf i := by rw [← Nat.mul_assoc, Nat.mul_comm, hb]; congr 1; omega
  rw [Nat.succ_mul] at hs
  unfold Projector.add_loop0_loop0_loop0
  refine index_loop _ (fun t (r : Slice I128) => r.val.length = 256 ∧ Summed (fun c => (r.val[c]!).val) (pos + 16 * t) fun k =>
    y k + ∑ c ∈ range (16 * t), entryAt (f (4 * g.val + k)) (pos + c) * x (sp.val * spanOf i + c)) _ _ _ _ (by simp)
    ⟨len, by simpa using h⟩ ?_ ?_
  · rintro b it it' r lt e ⟨l1, h1⟩
    have := block16
    simp only [Projector.add_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ b (show _ < m.codes.val.length by omega)) fun a ha => ?_
    rw [← getElem!_pos m.codes.val _ (by omega)] at ha
    rw [array_at a hg, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by scalar_tac)) fun j hj => ?_
    step as ⟨j1, hj1⟩
    refine spec_bind (Usize.mul_spec (by rw [block16]; scalar_tac)) fun at' h2 => ?_
    rw [block16] at h2
    step as ⟨j2, hj2⟩
    step as ⟨u, hu, hu'⟩
    have ints : Ints u.val 16 fun c => x (sp.val * spanOf i + (16 * b.val + c)) := ⟨by simpa [hj2, block16] using hu', fun c hc => by
      rw [hu, List.slice]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos (show c < j2.val - at'.val by omega)]
      rw [← List.getElem!_eq_getElem?_getD, hl.2 _ (by omega)]; congr 1; omega⟩
    refine spec_bind (block_add l1 h1 (by omega) (fun c hc => ha ▸ (codes.2 b (by omega) g hg c hc).1) ints) fun r' h3 =>
      spec.ret ⟨r', rfl, h3.1, h3.2.congr (fun _ _ => rfl) (by omega) fun k hk => ?_⟩
    rw [Nat.mul_succ, sum_range_add, add_assoc]
    congr 2
    exact sum_congr rfl fun c hc => by
      rw [ent, ha, (codes.2 b (by omega) g hg c (mem_range.1 hc)).2 k hk, Nat.add_assoc]
  · rintro it it' r e b
    simp only [Projector.add_loop0_loop0_loop0.body, e, bind_tc_ok]
    rw [show 16 * blocks.val = spanOf i by omega] at b
    exact spec.ret ⟨_, rfl, rfl, b⟩
theorem span_add {m : engine.project.Matrix} (hm : MatrixAt m f i (pos + spanOf i)) {s : alloc.vec.Vec I128}
    (len : s.val.length = 64 * 256) {y : ℕ → ℤ} (h : ∀ g < 64, Summed (fun c => (s.val[256 * g + c]!).val) pos fun k => y (4 * g + k))
    (most : pos + spanOf i ≤ 2 ^ 22) {l : Slice I64} {n x} (hl : Ints l.val n x) {blocks sp G : Usize} (hb : blocks.val = spanOf i / 16)
    (hs : (sp.val + 1) * spanOf i ≤ n) (hG : G.val = 64) :
    Projector.add_loop0_loop0 ⟨0#usize, G⟩ m s l blocks sp ⦃ r => r.1 = m ∧ r.2.val.length = 64 * 256 ∧ ∀ g < 64,
      Summed (fun c => (r.2.val[256 * g + c]!).val) (pos + spanOf i) fun k =>
        y (4 * g + k) + ∑ c ∈ range (spanOf i), entryAt (f (4 * g + k)) (pos + c) * x (sp.val * spanOf i + c) ⦄ := by
  unfold Projector.add_loop0_loop0
  refine index_loop _ (fun t (z : engine.project.Matrix × alloc.vec.Vec I128) => z.1 = m ∧ z.2.val.length = 64 * 256 ∧ ∀ g < 64,
    (g < t → Summed (fun c => (z.2.val[256 * g + c]!).val) (pos + spanOf i) fun k =>
      y (4 * g + k) + ∑ c ∈ range (spanOf i), entryAt (f (4 * g + k)) (pos + c) * x (sp.val * spanOf i + c)) ∧
    (t ≤ g → Summed (fun c => (z.2.val[256 * g + c]!).val) pos fun k => y (4 * g + k))) _ _ _ _ (by simp)
    ⟨rfl, len, fun g hg => ⟨nofun, fun _ => h g hg⟩⟩ ?_ ?_
  · rintro g it it' ⟨m', v⟩ hg e ⟨em, l1, h1⟩
    obtain rfl : m = m' := em.symm
    rw [hG] at hg
    dsimp only at l1 h1
    simp only [Projector.add_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair,
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨a, ha⟩
    step as ⟨g1, hg1⟩
    step as ⟨b, hb'⟩
    obtain ⟨⟨u, back⟩, e', h2, -, h3⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v.slice
      (by scalar_tac) (show b.val ≤ v.val.length by omega))
    have e2 : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice I128) v ⟨a, b⟩ = ok (u, fun t => ⟨back t⟩) := by
      simp only [alloc.vec.Vec.index_mut, e', bind_tc_ok]; rfl
    rw [e2]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    have h2 : u.val = v.val.slice a.val b.val := h2
    have lu : u.val.length = 256 := by rw [h2, List.slice_length]; omega
    refine spec_bind (group_add hm lu (((h1 g hg).2 le_rfl).congr (fun c hc => ?_) le_rfl fun _ _ => rfl) most hl hb hs hg) ?_
    · rw [h2, List.slice]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos (show c < b.val - a.val by omega)]
      rw [ha]
    rintro ⟨m1, u1⟩ ⟨e1, l2, h4⟩
    have now : (back u1).val = v.val.setSlice! a.val u1.val := by rw [show back u1 = _ from h3 u1, Slice.setSlice!_val]; rfl
    refine spec.ret ⟨(m1, ⟨back u1⟩), rfl, e1, by simpa [now] using l1, fun g' hg' => ?_⟩
    have l2 : u1.val.length = 256 := l2
    have out (c) (hc : c < 81) (q : g' ≠ g.val) : (back u1).val[256 * g' + c]! = v.val[256 * g' + c]! := by
      rw [now]
      rcases Nat.lt_or_gt_of_ne q with q | q
      · exact List.getElem!_setSlice!_prefix _ _ _ _ (by omega)
      · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)
    refine ⟨fun lt => ?_, fun ge => ((h1 g' hg').2 (by omega)).congr (fun c hc => congrArg _ (out c hc (by omega))) le_rfl fun _ _ => rfl⟩
    by_cases q : g' = g.val
    · subst q
      refine h4.congr (fun c hc => congrArg IScalar.val ?_) le_rfl fun _ _ => rfl
      show (back u1).val[_]! = u1.val[c]!
      rw [now, List.getElem!_setSlice!_middle _ _ _ _ (by omega), ha, Nat.add_sub_cancel_left]
    · exact ((h1 g' hg').1 (by omega)).congr (fun c hc => congrArg _ (out c hc q)) le_rfl fun _ _ => rfl
  · rintro it it' ⟨m', v⟩ e ⟨em, l1, h1⟩
    simp only [Projector.add_loop0_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, em, l1, fun g hg => (h1 g hg).1 (hG ▸ hg)⟩
theorem projector_add {p y n x} (h : ProjectorAt p f i pos y) (l : Slice I64) (hl : Ints l.val n x) (hn : spanOf i ∣ n)
    (most : pos + n ≤ 2 ^ 22) : Projector.add p l ⦃ p =>
      ProjectorAt p f i (pos + n) fun r => y r + ∑ c ∈ range n, entryAt (f r) (pos + c) * x c ⦄ := by
  have blocks : (alloc.vec.Vec.len p.matrix.codes).val = spanOf i / 16 := by simpa using h.1.2.2.1
  unfold Projector.add Projector.add_loop0
  refine spans_then h.1 (len := l.len) (by simpa [hl.1] using hn) fun q hq => ?_
  have hq : q.val * spanOf i = n := by simpa [hl.1] using hq
  refine spec_bind (index_loop _ (fun t (z : engine.project.Matrix × alloc.vec.Vec I128) =>
      ProjectorAt ⟨z.1, z.2⟩ f i (pos + t * spanOf i) fun r => y r + ∑ c ∈ range (t * spanOf i), entryAt (f r) (pos + c) * x c)
    (fun z => ProjectorAt ⟨z.1, z.2⟩ f i (pos + n) fun r => y r + ∑ c ∈ range n, entryAt (f r) (pos + c) * x c) _ _ _ (by simp)
    (by simpa using h) ?_ ?_) fun ⟨m, s⟩ b => spec.ret b
  · rintro t it it' ⟨m, s⟩ lt e ⟨b1, b2, b3⟩
    have up : (t.val + 1) * spanOf i ≤ n := hq ▸ Nat.mul_le_mul_right _ lt
    simp only [Projector.add_loop0.body, e, bind_tc_ok]
    refine spec_bind (matrix_next b1) fun m1 h1 => spec_bind groups_eq fun g hg => ?_
    refine spec_bind (span_add h1 b2 (y := fun r => y r + ∑ c ∈ range (t.val * spanOf i), entryAt (f r) (pos + c) * x c) b3 (by rw [Nat.succ_mul] at up; omega) hl blocks up hg) ?_
    rintro ⟨m2, s1⟩ ⟨em, c2, c3⟩
    obtain rfl : m1 = m2 := em.symm
    refine spec.ret ⟨(m1, s1), rfl, ?_⟩
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ⟨h1, c2, fun g hg => (c3 g hg).congr (fun _ _ => rfl) le_rfl fun k _ => by
      simp only [sum_range_add, add_assoc]⟩
  · rintro it it' ⟨m, s⟩ e b
    simp only [Projector.add_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hq ▸ b⟩
theorem rows256 : engine.params.ROWS.val = 256 := by unfold engine.params.ROWS; rfl
theorem projector_finish {p y x} (h : ProjectorAt p f i pos y) (most : pos ≤ 2 ^ 22) (l : Slice I128) (hl : Ints l.val 256 x)
    (small : ∀ r < 256, |x r| < 2 ^ 70) : Projector.finish p l ⦃ l => Ints l.val 256 (x + y) ∧ ∀ r < 256, |y r| ≤ 2 ^ 85 ⦄ := by
  have cap : (pos : ℤ) * 2 ^ 63 ≤ 2 ^ 85 := by
    have : (pos : ℤ) ≤ 2 ^ 22 := by exact_mod_cast most
    linarith
  let S (r c : ℕ) : ℤ := (p.sums.val[256 * (r / 4) + c]!).val * ent c (r % 4)
  have part (r) (hr : r < 256) (t) (ht : t ≤ 81) : |∑ c ∈ range t, S r c| ≤ 2 ^ 85 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => ?_).trans ((sum_le_sum_of_subset_of_nonneg (range_mono ht)
      fun _ _ _ => abs_nonneg _).trans ((h.2.2 (r / 4) (by omega)).1.trans cap)))
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ent_le _ _)
  have all (r) (hr : r < 256) : ∑ c ∈ range 81, S r c = y r := by
    rw [(h.2.2 (r / 4) (by omega)).2 (r % 4) (by omega)]; simp only [Nat.div_add_mod]
  have codes : CODES.val = 81 := by unfold CODES; rfl
  unfold Projector.finish Projector.finish_loop0
  refine index_loop _ (fun t (z : Projector × Slice I128) => z.1 = p ∧ Ints z.2.val 256 fun r => x r + if r < t then y r else 0)
    _ _ _ _ (by simp) ⟨rfl, by simpa using hl⟩ ?_ ?_
  · rintro r it it' ⟨p', s⟩ hr e ⟨ep, b⟩
    obtain rfl : p = p' := ep.symm
    rw [rows256] at hr
    simp only [Projector.finish_loop0.body, e, bind_tc_ok]
    unfold Projector.finish_loop0_loop0
    refine spec_bind (index_loop _ (fun t (s : Slice I128) => Ints s.val 256 fun j =>
        x j + if j < r.val then y j else if j = r.val then ∑ c ∈ range t, S j c else 0)
      (fun z => z.1 = p ∧ Ints z.2.val 256 fun j => x j + if j < r.val + 1 then y j else 0) _ _ _ (by simp) (by simpa using b) ?_ ?_)
      fun ⟨p1, s1⟩ b1 => spec.ret ⟨_, rfl, b1⟩
    · intro c jt jt' s1 hc e' b1
      rw [codes] at hc
      have l1 := b1.1; have l2 := h.2.1
      simp only [Projector.finish_loop0_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair, secret_deref,
        alloc.vec.Vec.index_slice_index]
      step as ⟨j, hj⟩
      step as ⟨j1, h1⟩
      step as ⟨j2, h2⟩
      refine spec_bind (alloc.vec.Vec.index_usize_spec _ j2 (show _ < p.sums.val.length by omega)) fun a ha => ?_
      rw [← getElem!_pos p.sums.val _ (by omega), h2, h1, hj] at ha
      step as ⟨k, hk⟩
      refine spec_bind (entry_spec c k ⟨hc, by omega⟩) fun d hd => ?_
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (Slice.index_usize_spec s1 r (show _ < s1.val.length by omega)) fun u hu => ?_
      rw [← getElem!_pos s1.val _ (by omega)] at hu
      have uv := b1.2 r hr
      simp only [lt_irrefl, if_false, if_true] at uv
      have term : a.val * (IScalar.cast .I128 d).val = S r c := by
        rw [show (IScalar.cast .I128 d).val = d.val by scalar_tac, hd, ha, hk]; rfl
      have p1 := part r hr c hc.le; have p2 := part r hr (c + 1) hc; have := small r hr
      rw [sum_range_succ] at p2
      rw [abs_le] at p1 p2; rw [abs_lt] at this
      refine spec_bind (Slice.update_spec _ _ _ (show _ < s1.val.length by omega)) fun s2 h3 =>
        spec.ret ⟨s2, rfl, by simp [h3, l1], fun j hj => ?_⟩
      rw [h3, Slice.set_val_eq, set_get]
      by_cases q : r.val = j
      · subst q
        rw [if_pos ⟨rfl, by omega⟩, core.num.I128.wrapping_add_val_eq, core.num.I128.wrapping_mul_val_eq, term,
          wide_eq (x := S r c) (abs_lt.2 ⟨by linarith, by linarith⟩), hu, uv, wide_eq (abs_lt.2 ⟨by linarith, by linarith⟩)]
        simp only [lt_irrefl, if_false, if_true, sum_range_succ, add_assoc]
      · rw [if_neg fun z => q z.1, b1.2 j hj]; simp only [if_neg (Ne.symm q)]
    · intro jt jt' s1 e' b1
      simp only [Projector.finish_loop0_loop0.body, e', bind_tc_ok]
      refine spec.ret ⟨_, rfl, rfl, b1.1, fun j hj => ?_⟩
      rw [b1.2 j hj, codes]
      dsimp only
      split_ifs with q1 q2 q3 <;> first | rfl | omega | rw [all j hj]
  · rintro it it' ⟨p', s⟩ e ⟨-, b⟩
    simp only [Projector.finish_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, ⟨b.1, fun j hj => by rw [b.2 j hj]; simp only [rows256, if_pos hj, Pi.add_apply]⟩,
      fun r hr => all r hr ▸ part r hr 81 le_rfl⟩
theorem bits_at {k : Usize} (hk : k.val < 3) :
    engine.params.PROJECTION_BITS.index_usize k ⦃ b => b.val = prBits k ∧ 22 ≤ b.val ∧ b.val ≤ 67 ⦄ := by
  rw [array_at _ (show k.val < 3 from hk)]
  unfold engine.params.PROJECTION_BITS
  obtain e | e | e : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
  all_goals rw [e]; exact spec.ret ⟨rfl, by decide, by decide⟩
theorem form_spec (k : Usize) (hk : k.val < 3) : form k ⦃ v => formOf v = ⟨256, prBits k, 0⟩ ⦄ := by
  unfold form moulin_core.pack.Vector.integers
  exact spec_bind (bits_at hk) fun b hb => spec.ret (by simp only [formOf, rows256, hb.1]; rfl)
theorem row_then {pr} {l : Slice I128} (hl : Ints l.val 768 (rows pr)) {k r : Usize} (hk : k.val < 3) (hr : r.val < 256) {β : Type}
    {Q : β → Prop} {F : I128 → Result β} (hF : ∀ x : I128, x.val = pr ⟨k, hk⟩ ⟨r, hr⟩ → F x ⦃ y => Q y ⦄) :
    (do let a ← engine.params.ROWS * k; let b ← a + r; let x ← Slice.index_usize l b; F x) ⦃ y => Q y ⦄ := by
  have := rows256; have len := hl.1
  step as ⟨a, ha⟩
  rw [rows256] at ha
  step as ⟨b, hb⟩
  refine spec_bind (Slice.index_usize_spec l b (show _ < l.val.length by omega)) fun x hx => hF x ?_
  rw [hx, ← getElem!_pos l.val _ (by omega), hl.2 _ (by omega), rows, show b.val / 256 = k.val by omega,
    show b.val % 256 = r.val by omega]
  simp only [nth, dif_pos hk, dif_pos hr]
theorem short_spec {pr} (l : Slice I128) (hl : Ints l.val 768 (rows pr)) (small : ∀ i r, |pr i r| < 2 ^ 90) (n : Usize)
    (hn : n.val ≤ 128) : short l n ⦃ b => b = true ↔ E2 n pr ⦄ := by
  let B : Fin 3 → ℤ := ![17 * 2 ^ 127, 5 * 2 ^ 39, 3 * 2 ^ 42]
  have sq (k r) : pr k r ^ 2 ≤ 2 ^ 180 := by have := small k r; rw [← sq_abs]; nlinarith [abs_nonneg (pr k r)]
  unfold short short_loop0
  refine spec_bind (index_loop _ (fun t (w : U64) => Mask w (∃ k : Fin 3, k.val < t ∧ ¬ ∑ r, pr k r ^ 2 ≤ n.val ^ 2 * B k))
    (fun w => Mask w (¬ E2 n pr)) _ _ _ (by decide) (Mask.zero.congr (by simp)) ?_ ?_) fun w hw => ?_
  · intro k it it' w hk e b
    have hk : k.val < 3 := hk
    simp only [short_loop0.body, e, bind_tc_ok]
    unfold short_loop0_loop0
    refine spec_bind (index_loop _ (fun t (s : ring.int192.I192) => big s = ∑ r ∈ range t, nth (pr ⟨k, hk⟩) r ^ 2 ∧ big s ≤ t * 2 ^ 180)
      (fun s => big s = ∑ r, pr ⟨k, hk⟩ r ^ 2 ∧ big s ≤ 256 * 2 ^ 180) _ _ _ (by simp) (by simp [big_zero]) ?_ ?_) fun s hs => ?_
    · rintro r jt jt' s hr e' ⟨b1, b2⟩
      rw [rows256] at hr
      have pos : 0 ≤ big s := b1 ▸ sum_nonneg fun _ _ => sq_nonneg _
      have rb : (r.val : ℤ) < 256 := by exact_mod_cast hr
      simp only [short_loop0_loop0.body, e', bind_tc_ok]
      refine row_then hl hk hr fun x hx => spec_bind (from_i128_spec x) fun a ha => spec_bind (mul_i128_spec a x) fun c hc => ?_
      have q := sq ⟨k, hk⟩ ⟨r, hr⟩; have q0 := sq_nonneg (pr ⟨k, hk⟩ ⟨r, hr⟩)
      rw [ha, hx, ← pow_two, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at hc
      refine spec_bind (big_add s c) fun s' h' => spec.ret ⟨s', rfl, ?_⟩
      rw [hc, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at h'
      exact ⟨by rw [h', sum_range_succ, b1]; simp only [nth, dif_pos hr], by rw [h']; push_cast; linarith⟩
    · rintro jt jt' s e' ⟨b1, b2⟩
      simp only [short_loop0_loop0.body, e', bind_tc_ok]
      rw [rows256] at b1 b2
      exact spec.ret ⟨s, rfl, by rw [b1, Finset.sum_range]; simp only [nth, Fin.is_lt, dif_pos], by simpa using b2⟩
    refine spec_bind bounds.2.2.2.2.2.2 fun a ha => ?_
    rw [array_at a (show k.val < 3 from hk), bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by have := Nat.mul_le_mul hn hn; scalar_tac)) fun m hm => ?_
    have m2 : m.val ≤ 128 * 128 := hm ▸ Nat.mul_le_mul hn hn
    have mz : ((UScalar.cast .U64 m).val : ℤ) = n.val ^ 2 := by rw [show (UScalar.cast .U64 m).val = m.val by scalar_tac, hm]; push_cast; ring
    have n2 : (n.val : ℤ) ^ 2 ≤ 128 * 128 := by rw [← mz, show (UScalar.cast .U64 m).val = m.val by scalar_tac]; exact_mod_cast m2
    have bk : 0 ≤ B ⟨k, hk⟩ ∧ B ⟨k, hk⟩ ≤ 2 ^ 132 := by generalize (⟨k, hk⟩ : Fin 3) = j; fin_cases j <;> simp [B]
    have p0 : 0 ≤ B ⟨k, hk⟩ * n.val ^ 2 := mul_nonneg bk.1 (sq_nonneg _)
    have p1 : B ⟨k, hk⟩ * n.val ^ 2 ≤ 2 ^ 132 * (128 * 128) := mul_le_mul bk.2 n2 (sq_nonneg _) (by norm_num)
    have s0 : 0 ≤ big s := hs.1 ▸ sum_nonneg fun _ _ => sq_nonneg _
    have s1 := hs.2
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (mul_u64_spec _ _) fun u hu => spec_bind (big_sub u s) fun v hv => spec_bind (sign_spec v) fun z hz => ?_
    rw [show big a.val[k.val]! = B ⟨k, hk⟩ from ha ⟨k, hk⟩, mz, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at hu
    rw [hu, wrap_eq (abs_lt.2 ⟨by linarith, by linarith⟩)] at hv
    refine spec.ret ⟨_, rfl, (b.or hz).congr ⟨?_, ?_⟩⟩
    · rintro (⟨j, h1, h2⟩ | h)
      · exact ⟨j, by omega, h2⟩
      · exact ⟨⟨k, hk⟩, by simp, by rw [← hs.1, mul_comm]; linarith⟩
    · rintro ⟨j, h1, h2⟩
      by_cases q : j = ⟨k, hk⟩
      · subst q; right; rw [← hs.1, mul_comm] at h2; linarith
      · exact .inl ⟨j, by have : j.val ≠ k.val := fun z => q (Fin.ext z); omega, h2⟩
  · intro it it' w e b
    simp only [short_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨w, rfl, b.congr ⟨fun ⟨k, _, h⟩ z => h (z k), fun h => (not_forall.1 h).imp fun k z => ⟨k.2, z⟩⟩⟩
  · simp only [ct.open, bind_tc_ok]
    exact spec.ret (by rw [decide_eq_true_iff, hw.eq_zero, not_not])
theorem shift_spec {a : I128} (ha : 0 ≤ a.val ∧ a.val ≤ 128) {b : U32} (hb : b.val ≤ 66) :
    (a <<< b : Result I128) ⦃ r => r.val = a.val * 2 ^ b.val ∧ r.val ≤ 2 ^ 73 ⦄ := by
  have p : (2 : ℤ) ^ b.val ≤ 2 ^ 66 := pow_le_pow_right₀ (by norm_num) hb
  have p0 : (0 : ℤ) < 2 ^ b.val := by positivity
  have up : a.val * 2 ^ b.val ≤ 128 * 2 ^ 66 := mul_le_mul ha.2 p p0.le (by norm_num)
  have lo : 0 ≤ a.val * 2 ^ b.val := mul_nonneg ha.1 p0.le
  step as ⟨r, hr⟩
  have : r.val = a.val * 2 ^ b.val := by
    rw [hr, Int.shiftLeft_eq]
    simp only [I128.size_eq, Int.bmod_def]; push_cast; split <;> omega
  exact ⟨this, by linarith⟩
theorem write_spec {pr} (l : Slice I128) (hl : Ints l.val 768 (rows pr)) (small : ∀ i r, |pr i r| < 2 ^ 90) :
    write l ⦃ r => Ends (fun b _ => owned b.val = List.ofFn fun i : Fin 3 => shifted (prBits i) 256 (nth (pr i))) r
      (check .OwnProjection (E2 1 pr)) ⦄ := by
  unfold write
  refine spec_bind (short_spec l hl small 1#usize (by decide)) fun b hb => ?_
  simp only [error.check, ct.open, bind_tc_ok]
  cases b
  · have no : ¬ E2 1 pr := fun z => by simpa using hb.2 z
    simp [check, no, Ends, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  have yes : E2 1 pr := hb.1 rfl
  have near (k : Fin 3) (r) : |pr k r| < 2 ^ (prBits k - 1) := by
    have := (single_le_sum (f := fun r => pr k r ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r)).trans (yes k)
    refine abs_lt_of_sq_lt_sq (this.trans_lt ?_) (by positivity)
    fin_cases k <;> simp [prBits]
  simp only [if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, check, if_pos yes]
  unfold write_loop0
  refine spec_bind (push_loop (fun (v : alloc.vec.Vec U8) y => bytes v.val = y) (fun v : alloc.vec.Vec _ => v.val)
    (fun k : Fin 3 => shifted (prBits k) 256 (nth (pr k))) _ rfl rfl (fun k it it' v hk e hv => ?_) fun it it' v e => ?_)
    fun v hv => spec.ret ?_
  · simp only [write_loop0.body, e, bind_tc_ok]
    unfold write_loop0_loop0
    refine spec_bind (push_loop (fun (x : U128) (y : ℤ) => (x.val : ℤ) = y) (fun v : alloc.vec.Vec _ => v.val)
      (fun r : Fin 256 => pr ⟨k, hk⟩ r + 2 ^ (prBits k - 1)) _ rows256 rfl (fun r jt jt' u hr e' hu => ?_) fun jt jt' u e' => ?_)
      fun u hu => ?_
    · simp only [write_loop0_loop0.body, e', bind_tc_ok]
      refine row_then hl hk hr fun x hx => ?_
      simp only [ct.open, bind_tc_ok]
      refine spec_bind (bits_at hk) fun b hb => ?_
      step as ⟨b1, h1⟩
      refine spec_bind (shift_spec (by decide) (by omega)) fun z hz => ?_
      have zv : z.val = 2 ^ (prBits k - 1) := by rw [hz.1, h1, hb.1]; simp
      have := abs_lt.1 (near ⟨k, hk⟩ ⟨r, hr⟩); have := hz.2
      have sum : (core.num.I128.wrapping_add x z).val = pr ⟨k, hk⟩ ⟨r, hr⟩ + 2 ^ (prBits k - 1) := by
        rw [core.num.I128.wrapping_add_val_eq, wide_eq (abs_lt.2 ⟨by linarith, by linarith⟩), hx, zv]
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun u' h' => spec.ret ⟨u', _, rfl, h', ?_⟩
      exact ((spec_ok _).1 (IScalar.hcast_inBounds_spec .U128 (core.num.I128.wrapping_add x z)
        ⟨by rw [sum]; linarith, by scalar_tac⟩)).trans sum
    · simp only [write_loop0_loop0.body, e', bind_tc_ok]; rfl
    have bk : 0 < prBits k ∧ prBits k ≤ 120 := by unfold prBits; split <;> omega
    refine spec_bind (form_spec k hk) fun w hw => ?_
    refine spec_bind (write_long_spec w hw ⟨bk.1, bk.2, by norm_num⟩ _ rfl u.deref (y := fun r => nth (pr ⟨k, hk⟩) r + 2 ^ (prBits k - 1))
      (by simpa using hu.1) fun r hr => ?_) fun y hy =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' h' => spec.ret ⟨v', y, rfl, h', hy⟩
    have := abs_lt.1 (near ⟨k, hk⟩ ⟨r, hr⟩)
    simp only [nth, dif_pos hr, deref_val]
    refine ⟨hu.2 ⟨r, hr⟩ hr, ?_⟩
    rw [show prBits k = prBits k - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]; linarith
  · simp only [write_loop0.body, e, bind_tc_ok]; rfl
  · refine List.ext_getElem (by simp [owned, hv.1]) fun k h1 h2 => ?_
    have h3 : k < 3 := by simpa using h2
    rw [List.getElem_ofFn]
    simpa only [owned, List.getElem_map] using hv.at h3
theorem read_spec (k : Usize) (hk : k.val < 3) (n : Usize) (hn : n.val ≤ 128) (v : moulin_core.pack.Vector)
    (hv : formOf v = ⟨256, prBits k + Nat.clog 2 n, 0⟩) (y : Slice U8) (fit : Fits [formOf v] (bytes y.val))
    (out : alloc.vec.Vec I128) (ho : out.val.length = 256 * k) : engine.project.read k v y n out ⦃ r =>
      ∃ l, r.val = out.val ++ l ∧ (∀ x ∈ l, |x.val| < 2 ^ 75) ∧
        Ints l 256 fun r => sumsIn n (prBits k) 256 (bytes y.val) r - n.val * 2 ^ (prBits k - 1) ⦄ := by
  have lg : Nat.clog 2 n.val ≤ 7 := (Nat.clog_le_iff_le_pow (by decide)).2 hn
  have bk : 22 ≤ prBits k ∧ prBits k ≤ 67 := by unfold prBits; split <;> omega
  unfold engine.project.read read_loop
  refine spec_bind (read_long_spec v hv ⟨by omega, by omega, by norm_num⟩ y (hv ▸ fit)) fun s hs => ?_
  have len : s.val.length = 256 := by simpa only [nats, Wire.unpack, List.length_map, List.length_ofFn] using congrArg List.length hs
  refine index_loop _ (fun t (r : alloc.vec.Vec I128) => ∃ l, r.val = out.val ++ l ∧ (∀ x ∈ l, |x.val| < 2 ^ 75) ∧
    Ints l t fun r => sumsIn n (prBits k) 256 (bytes y.val) r - n.val * 2 ^ (prBits k - 1)) _ _ _ _ (by simp)
    ⟨[], by simp, nofun, rfl, nofun⟩ ?_ ?_
  · rintro r it it' u hr e ⟨l, h1, h2, h3⟩
    rw [rows256] at hr
    have ul : u.val.length = 256 * k.val + r.val := by rw [h1, List.length_append, ho, h3.1]
    simp only [read_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec s r (show _ < s.val.length by omega)) fun a ha => ?_
    have av : a.val = (Wire.unpack (prBits k + Nat.clog 2 n) 256 (bytes y.val)).getD r 0 := by
      rw [← hs, ha, List.getD_eq_getElem _ _ (by simp [nats]; omega)]; simp [nats]
    have ab : a.val < 2 ^ 74 := by
      rw [av, List.getD_eq_getElem _ _ (by simpa only [Wire.unpack, List.length_ofFn] using hr)]
      simp only [Wire.unpack, List.getElem_ofFn]
      exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have a1 := (spec_ok _).1 (UScalar.hcast_inBounds_spec .I128 a (by scalar_tac))
    have n1 := (spec_ok _).1 (UScalar.hcast_inBounds_spec .I128 n (by scalar_tac))
    simp only [Std.lift, bind_tc_ok]
    generalize UScalar.hcast .I128 a = a' at a1 ⊢
    generalize UScalar.hcast .I128 n = n' at n1 ⊢
    refine spec_bind (bits_at hk) fun b hb => ?_
    step as ⟨b1, hb1⟩
    refine spec_bind (shift_spec (by omega) (by omega)) fun z hz => ?_
    have z0 : 0 ≤ z.val := by rw [hz.1, n1]; positivity
    have z1 := hz.2
    step as ⟨d, hd⟩
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := usize_big; omega)) fun u' h' => spec.ret ⟨u', rfl, l ++ [d], by rw [h', h1, List.append_assoc],
      fun x hx => ?_, by simp [h3.1], fun j hj => ?_⟩
    · rcases List.mem_append.1 hx with q | q
      · exact h2 x q
      · rw [List.mem_singleton.1 q, hd, abs_lt]; omega
    · by_cases q : j = r.val
      · rw [q, getElem!_pos _ _ (by simp [h3.1]), List.getElem_append_right h3.1.le, List.getElem_singleton, hd, a1, av, hz.1, n1, hb1,
          hb.1]
        rfl
      · rw [getElem!_pos _ _ (by simp [h3.1]; omega), List.getElem_append_left (by rw [h3.1]; omega), ← getElem!_pos l j]
        exact h3.2 j (by omega)
  · rintro it it' u e b
    simp only [read_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨u, rfl, rows256 ▸ b⟩
end Refine.MoulinUnaided.Engine
