import Refine.GlazeSamples.Proof.Weigh.Base
import Refine.GlazeSamples.Proof.Weigh.Sparse
import Refine.GlazeJoined.Proof.Prove.Short
import Refine.GlazeJoined.Proof.Prove.Loops
/-! # The images under the linear maps -/
noncomputable section
namespace Refine.GlazeSamples.Score.Weighing
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_from_i64 fp_reduce fp_value fp_zero fp_one)
open _root_.Refine.GlazeSamples.Tags (All all_replicate sec_new sec_deref sec_mut room)
set_option maxRecDepth 4000
set_option exponentiation.threshold 400
open GlazeJoined (adjoined)
open Glaze (ip)
open GlazeJoined.Prover (ints_get cast64 cast64' add64 mul64 add32 mul32 cast32 bnd16 shl64)

theorem dim : relation.values.DIM = 257#usize := by unfold relation.values.DIM; rfl
theorem coords_sum {ι} (S : Finset ι) (f : ι → Kq) (c) : (∑ i ∈ S, f i).coords c = ∑ i ∈ S, (f i).coords c := by
  simp only [Kq.coords, map_sum, Polynomial.finsetSum_coeff]
theorem coords_int (a : Kq) (n : ℤ) (c) : ((n : Kq) * a).coords c = n * a.coords c := by
  rw [← map_intCast (algebraMap F Kq), ← Algebra.smul_def, Kq.coords_smul]; rfl
theorem coords_turned (K : ℕ → Kq) (M t c) : (turned K M t).coords c = turned (fun j => (K j).coords c) M t := by simp only [turned, coords_sum, coords_int]
theorem coords_kc (s) (K : ℕ → Kq) (t c) : (kc s K t).coords c = kc s (fun j => (K j).coords c) t := by
  simp only [kc, coords_sum, mul_comm (adjoint _ _), coords_int]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  unfold adjoint; split_ifs
  exacts [rfl, congrFun Kq.coords_zero c, congrFun (Kq.coords_neg _) c]

/-- The list has n entries, and entry i has the coefficients T i. -/
def Cols (l : List field.K) (n : ℕ) (T : ℕ → Fin 5 → F) : Prop := All l n fun i a => IsK a (T i)
theorem isK_set {a : field.K} {v} (h : IsK a v) (c : Usize) (hc : c.val < 5) {f x} (hf : Word f x) : IsK (Std.Array.set a c f) (Function.update v ⟨c.val, hc⟩ x) := fun i => by
  have l : a.val.length = 5 := a.property
  rw [Array.set_val_eq]
  by_cases e : i = ⟨c.val, hc⟩
  · subst e; rw [Function.update_self, getElem!_pos _ _ (by simp; omega)]; simpa using hf
  · rw [Function.update_of_ne e, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun x => e (Fin.ext x.symm)), ← List.getElem!_eq_getElem?_getD]; exact h i
theorem col_loop (body : Span × alloc.vec.Vec field.K → Result (ControlFlow (Span × alloc.vec.Vec field.K) (alloc.vec.Vec field.K))) (lo n : ℕ) (c : Usize) (hc : c.val < 5)
    {T} (new : ℕ → F) (N : Usize) (s) (h0 : Cols s.val n T)
    (hs : ∀ (j : Usize) it it' s, j.val < N.val → nextOf it = ok (some j, it') → s.val.length = n → body (it, s) ⦃ r => ∃ f s', Word f (new j.val) ∧ r = cont (it', s') ∧
      ∃ h : lo + j.val < s.val.length, s'.val = s.val.set (lo + j.val) (Std.Array.set s.val[lo + j.val] c f) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) ⦃ r => r = done s ⦄) :
    loop body (⟨0#usize, N⟩, s) ⦃ r => Cols r.val n fun i d => if d.val = c.val ∧ lo ≤ i ∧ i < lo + N.val then new (i - lo) else T i d ⦄ := by
  refine index_loop body (fun j s => Cols s.val n fun i d => if d.val = c.val ∧ lo ≤ i ∧ i < lo + j then new (i - lo) else T i d) _ _ _ s (by simp)
    (All.mono h0 fun i _ y hy => by simpa [show ∀ d : Fin 5, ¬ (d.val = c.val ∧ lo ≤ i ∧ i < lo) by omega] using hy) ?_ fun it it' s e h => spec_mono (hd it it' s e) fun r hr => ⟨_, hr, h⟩
  intro j it it' s hj e h
  refine spec_mono (hs j it it' s hj e h.1) ?_
  rintro _ ⟨f, s', hf, rfl, hl, es⟩
  refine ⟨_, rfl, ?_⟩
  unfold Cols; rw [es]
  refine All.set h ?_ fun i _ ne y hy => ?_
  · convert isK_set (h.2 _ hl) c hc hf using 1; funext d
    by_cases q : d = ⟨c.val, hc⟩
    · subst q; simp
    · have : d.val ≠ c.val := fun x => q (Fin.ext x)
      simp [Function.update_of_ne q, this]
  · have (d : Fin 5) : (d.val = c.val ∧ lo ≤ i ∧ i < lo + (j.val + 1)) ↔ (d.val = c.val ∧ lo ≤ i ∧ i < lo + j.val) := by omega
    simpa only [this] using hy

theorem mul16 (b d : I16) : (core.num.I32.wrapping_mul (IScalar.cast .I32 b) (IScalar.cast .I32 d)).val = b.val * d.val := by
  have := bnd16 b; have := bnd16 d
  rw [mul32 _ _ (by rw [cast32, cast32, abs_lt]; constructor <;> nlinarith), cast32, cast32]

variable [V : Values]
theorem apply_spec (m limbs : Slice I16) (t : Usize) (ht : t.val < 257) (hm : m.length = 257 * 257) (hr : ∑ i ∈ range 257, |(ints m.val)[257 * t.val + i]!| < 2 ^ 16)
    (v : ℕ → ℕ) (hv : ∀ i < 257, v i < 2 ^ 44) (hl : All limbs.val 771 fun x a => a.val = (v (x % 257) / 2 ^ (15 * (x / 257)) % 2 ^ 15 : ℕ)) :
    relation.weigh.apply m limbs t ⦃ r => Word r (turned (fun i => (v i : F)) (ints m.val) t.val) ⦄ := by
  have := room; have ll := hl.1
  let M (i : ℕ) : ℤ := (ints m.val)[257 * t.val + i]!
  let S (l j : ℕ) : ℤ := ∑ i ∈ range j, M i * (v i / 2 ^ (15 * l) % 2 ^ 15 : ℕ)
  have lim (l i : ℕ) : v i / 2 ^ (15 * l) % 2 ^ 15 < 2 ^ 15 := Nat.mod_lt _ (by decide)
  have bS (l j : ℕ) (hj : j ≤ 257) : |S l j| ≤ (∑ i ∈ range j, |M i|) * 2 ^ 15 ∧ ∑ i ∈ range j, |M i| < 2 ^ 16 := by
    refine ⟨(abs_sum_le_sum_abs _ _).trans ?_, (sum_le_sum_of_subset_of_nonneg (range_mono hj) fun _ _ _ => abs_nonneg _).trans_lt hr⟩
    rw [sum_mul]; refine sum_le_sum fun i _ => ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by have := lim l i; rw [abs_of_nonneg (by positivity)]; exact_mod_cast this.le) (abs_nonneg _)
  unfold relation.weigh.apply
  simp only [dim]
  step as ⟨i0, e0⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨row, er, lr⟩
  have rowv (i : ℕ) (h : i < row.val.length) : row.val[i].val = M i := by
    have : i < 257 := by scalar_tac
    simp only [M]; rw [ints_get _ _ (by scalar_tac)]; simp only [er, List.slice, List.getElem_take, List.getElem_drop]; congr 2; scalar_tac
  unfold relation.weigh.apply_loop0
  refine spec_bind (index_loop _ (fun l (s : Std.Array I32 3#usize) => All s.val 3 fun x a => a.val = if x < l then S x 257 else 0)
    (fun s => All s.val 3 fun x a => a.val = S x 257) _ _ _ (by simp) ⟨by simp, fun i h => by simp [-List.reduceReplicate]⟩ ?_ ?_) fun s hs => ?_
  · intro l it it' s hl3 en h
    have hl3 : l.val < 3 := hl3
    simp only [relation.weigh.apply_loop0.body, en, bind_tc_ok, dim]
    step as ⟨j0, f0⟩; step as ⟨j1, f1⟩; step as ⟨j2, f2⟩; step as ⟨part, ep, lp⟩
    have partv (i : ℕ) (h : i < part.val.length) : part.val[i].val = (v i / 2 ^ (15 * l.val) % 2 ^ 15 : ℕ) := by
      have : i < 257 := by scalar_tac
      have q := hl.2 (j0.val + i) (by scalar_tac)
      beta_reduce at q
      rw [show (j0.val + i) % 257 = i by scalar_tac, show (j0.val + i) / 257 = l.val by scalar_tac] at q
      simpa only [ep, List.slice, List.getElem_take, List.getElem_drop] using q
    refine spec_bind (?_ : _ ⦃ (s : Std.Array I32 3#usize) => All s.val 3 fun x a => a.val = if x < l.val + 1 then S x 257 else 0 ⦄) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    unfold relation.weigh.apply_loop0_loop0
    refine index_loop _ (fun j (s : Std.Array I32 3#usize) => All s.val 3 fun x a => a.val = if x < l.val then S x 257 else if x = l.val then S x j else 0) _ _ _ _ (by simp)
      (h.mono fun x _ y hy => by rw [hy]; simp [S]) ?_ ?_
    · intro i it it' s hi en h
      have hi : i.val < 257 := hi
      have ls := h.1
      simp only [relation.weigh.apply_loop0_loop0.body, en, bind_tc_ok, Std.lift]
      have lr' : row.val.length = 257 := by scalar_tac
      have lp' : part.val.length = 257 := by scalar_tac
      step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨d, ed⟩
      have va : a.val = S l.val i.val := by rw [ea, h.2 _ (by omega)]; simp
      have vb : b.val = M i.val := eb ▸ rowv _ _
      have vd := ed ▸ partv _ _
      have b0 := bS l.val i.val (by omega); have b1 := bS l.val (i.val + 1) (by omega)
      have nx : S l.val (i.val + 1) = S l.val i.val + M i.val * (v i.val / 2 ^ (15 * l.val) % 2 ^ 15 : ℕ) := sum_range_succ _ _
      have pr : (core.num.I32.wrapping_mul (IScalar.cast .I32 b) (IScalar.cast .I32 d)).val = M i.val * (v i.val / 2 ^ (15 * l.val) % 2 ^ 15 : ℕ) := by rw [mul16, vb, vd]
      step as ⟨o, eo⟩
      refine ⟨_, rfl, ?_⟩
      rw [eo, Array.set_val_eq]
      refine h.set ?_ fun x _ ne y hy => by rw [hy]; simp [ne]
      rw [add32 _ _ (by rw [va, pr, ← nx]; omega), va, pr, ← nx]; simp
    · intro it it' s en h
      simp only [relation.weigh.apply_loop0_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.mono fun x _ y hy => by rw [hy]; split_ifs <;> first | rfl | omega⟩
  · intro it it' s en h
    simp only [relation.weigh.apply_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.mono fun x hx y hy => by rw [hy, if_pos (by simpa using hx)]⟩
  have ls := hs.1
  have c0 := abs_lt.1 (show |S 0 257| < 2 ^ 31 by have := bS 0 257 le_rfl; omega); have c1 := abs_lt.1 (show |S 1 257| < 2 ^ 31 by have := bS 1 257 le_rfl; omega)
  have c2 : |S 2 257| ≤ (∑ i ∈ range 257, |M i|) * 2 ^ 14 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]; refine sum_le_sum fun i hi => ?_
    have := hv i (mem_range.1 hi)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by positivity)]; omega) (abs_nonneg _)
  have c2 := abs_lt.1 (show |S 2 257| < 2 ^ 30 by have := bS 2 257 le_rfl; omega)
  simp only [Std.lift, bind_tc_ok]
  step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨b', eb'⟩; step as ⟨d, ed⟩; step as ⟨d', ed'⟩
  have va : a.val = S 0 257 := ea ▸ hs.2 0 _
  have vb : b'.val = S 1 257 * 2 ^ 15 := by rw [eb', cast64, eb, hs.2 1]; exact shl64 _ 15 (by rw [abs_lt]; omega)
  have vd : d'.val = S 2 257 * 2 ^ 30 := by rw [ed', cast64, ed, hs.2 2]; exact shl64 _ 30 (by rw [abs_lt]; omega)
  have w1 : (core.num.I64.wrapping_add (IScalar.cast .I64 a) b').val = S 0 257 + S 1 257 * 2 ^ 15 := by
    rw [add64 _ _ (by rw [cast64, va, vb, abs_lt]; omega), cast64, va, vb]
  have w2 : (core.num.I64.wrapping_add (core.num.I64.wrapping_add (IScalar.cast .I64 a) b') d').val = S 0 257 + S 1 257 * 2 ^ 15 + S 2 257 * 2 ^ 30 := by
    rw [add64 _ _ (by rw [w1, vd, abs_lt]; omega), w1, vd]
  refine spec_mono (V.residue _ (by rw [w2, abs_lt]; omega)) fun r hr => ?_
  have all : S 0 257 + S 1 257 * 2 ^ 15 + S 2 257 * 2 ^ 30 = ∑ i ∈ range 257, M i * v i := by
    simp only [S, sum_mul, ← sum_add_distrib]; refine sum_congr rfl fun i hi => ?_
    have := hv i (mem_range.1 hi)
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add]; congr 1; omega
  rw [w2, all] at hr; simpa only [turned, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hr

omit V
/-- The images over F of the coefficients c. -/
def imaged (s : Input) (O : List ℤ × List ℤ) (k : ℕ → F) (i : ℕ) : F := if i < 256 then kc s k i else if i < 513 then turned k O.1 (i - 256) else turned k O.2 (i - 513)
theorem coords_images (s O K i c) : (images s O K i).coords c = imaged s O (fun j => (K j).coords c) i := by
  unfold images imaged; split_ifs; exacts [coords_kc .., coords_turned .., coords_turned ..]
theorem product_cast (s : Input) (x : List ℤ) (k : ℕ → F) (hx : ∀ t < 128, ((x[t]! : ℤ) : F) = k (257 + t)) (t : ℕ) (ht : t < 256) :
    (((Mldsa.intProduct (adjoined x) s.c)[t] : ℤ) : F) = kc s k t := by
  have adj (i : ℕ) (hi : i < 256) : (((adjoined x)[i]! : ℤ) : F) = adjoint k i := by
    rw [getElem!_pos _ i hi, adjoined, Vector.getElem_ofFn, adjoint]; dsimp only; split_ifs
    · exact hx _ ‹_›
    · simp
    · rw [Int.cast_neg, hx _ (by omega)]
  rw [Glaze.intProduct_get _ _ t ht, kc, Int.cast_sum]
  refine sum_nbij' (fun e => if e ≤ t then t - e else t + 256 - e) (fun e => if e ≤ t then t - e else t + 256 - e) ?_ ?_ ?_ ?_ ?_ <;> intro e he <;> rw [mem_range] at he
  iterate 2 rw [mem_range]; split <;> omega
  iterate 2 split_ifs <;> omega
  unfold Mldsa.shifted
  by_cases q : e ≤ t
  · simp only [q, if_true, if_pos (show t - e ≤ t by omega), show t - (t - e) = e by omega, Int.cast_mul, adj _ (show t - e < 256 by omega), mul_comm]
  · simp only [q, if_false, if_neg (show ¬ t + 256 - e ≤ t by omega), show 256 + t - (t + 256 - e) = e by omega, Int.cast_mul, Int.cast_neg,
      adj _ (show t + 256 - e < 256 by omega), mul_comm, mul_neg]
theorem full {T N} (a : Std.Array T N) : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
include V
theorem one_column (st : relation.Statement) {p O} (k : Slice field.K) {n K} (hf : (input st).Formed) (hp : PartsAre p O) (hn : 385 ≤ n) (hk : AreE k.val n K)
    (c : Usize) (hc : c.val < 5) (out : alloc.vec.Vec field.K) {T} (ho : Cols out.val 770 T) (limbs : zeroize.Zeroizing (alloc.vec.Vec I16)) (hl : limbs.val.val.length = 771)
    kappa it it' (en : nextOf it = ok (some c, it')) : relation.weigh.Maps.new_loop0.body st p k it out limbs kappa ⦃ r => ∃ o l a, r = cont (it', o, l, a) ∧
      l.val.val.length = 771 ∧ Cols o.val 770 fun i d => if d.val = c.val then (images (input st) O K i).coords d else T i d ⦄ := by
  have := room
  let w (j : ℕ) : F := (K j).coords ⟨c.val, hc⟩
  have wl (j : ℕ) : (w j).val < 2 ^ 44 := (ZMod.val_lt _).trans (by decide)
  simp only [relation.weigh.Maps.new_loop0.body, en, bind_tc_ok, zd, zn, dim]
  refine spec_bind (?_ : _ ⦃ (a : zeroize.Zeroizing (Std.Array I64 128#usize)) => All a.val.val 128 fun t x => x.val = (w (257 + t)).val ⦄) fun kp hkp => ?_
  · unfold relation.weigh.Maps.new_loop0_loop0
    refine index_loop _ (fun j (a : zeroize.Zeroizing (Std.Array I64 128#usize)) => All a.val.val 128 fun t x => t < j → x.val = (w (257 + t)).val) _ _ _ _ (by simp)
      ⟨by simp, fun _ _ h => by simp at h⟩ ?_ ?_
    · intro t it it' a ht en h
      have ht : t.val < 128 := ht
      simp only [relation.weigh.Maps.new_loop0_loop0.body, en, bind_tc_ok, zm, fp_value, Std.lift, relation.values.at.KAPPA, uncurry_apply_pair]
      step as ⟨i, ei⟩
      refine spec_bind (idx hk i (257 + t.val) ei (by omega)) fun x hx => spec_bind (cell hx c hc) fun f hf => ?_
      step as ⟨o, eo⟩
      refine ⟨_, rfl, ?_⟩
      rw [eo, Array.set_val_eq]
      refine h.set (fun _ => ?_) fun i _ ne y hy lt => hy (by omega)
      have := word_lt hf
      rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le (by simp) (by simp; omega), show f.val = _ from hf]
    · intro it it' a en h
      simp only [relation.weigh.Maps.new_loop0_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.mono fun t ht y hy => hy ht⟩
  rw [full, bind_tc_ok]
  have sv : kp.val.to_slice.val = kp.val.val := by simp
  generalize kp.val.to_slice = s at sv
  have small (x) (hx : x ∈ s.val) : |x.val| < 2 ^ 44 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (sv ▸ hx); have := wl (257 + i); rw [hkp.2 i hi, abs_of_nonneg (by positivity)]; exact_mod_cast this
  have ls : s.val.length = 128 := sv ▸ hkp.1
  refine spec_bind (V.whole s ls fun x hx => (small x hx).trans (by norm_num)) fun z hz => ?_
  have sm : Glaze.Small 44 (ip z.val) := by
    rw [hz]; refine Glaze.small_iff.2 fun j hj => ?_
    have g (i : ℕ) (hi : i < 128) : |(ints s.val)[i]!| < 2 ^ 44 := by rw [ints_get _ _ (by omega)]; exact small _ (List.getElem_mem _)
    rw [adjoined, Vector.getElem_ofFn]; dsimp only; split_ifs
    exacts [g _ ‹_›, by norm_num, by rw [abs_neg]; exact g _ (by omega)]
  refine spec_bind (Sparse.sparse_spec st.c z.val 44 le_rfl (fun v hv => (hf.2.2.2.2.1 v hv).trans_lt (by norm_num)) sm) fun a ⟨ea, ba⟩ => ?_
  refine spec_bind (col_loop _ 0 770 c hc (kc (input st) w) 256#usize out ho ?_ ?_) fun o1 h1 => ?_
  · intro j it it' s hj en ls
    have hj : j.val < 256 := hj
    simp only [relation.weigh.Maps.new_loop0_loop1.body, en, bind_tc_ok, zd, sec_mut, uncurry_apply_pair]
    step as ⟨x, ex⟩
    have vx : x.val = (ip a)[j.val] := by rw [Glaze.ip_get, ex, getElem!_pos]
    refine spec_bind (V.residue x (by rw [vx]; exact (Glaze.small_iff.1 ba _ hj).trans (by norm_num))) fun f hf => ?_
    step as ⟨y, back, ey, eb⟩; step as ⟨y1, e1⟩
    refine ⟨f, _, ?_, rfl, by omega, by simp [eb, e1, ey]⟩
    rw [vx, ea, hz] at hf
    refine product_cast (input st) _ w (fun t ht => ?_) _ hj ▸ hf
    rw [ints_get _ _ (by omega)]; simp only [sv]; rw [hkp.2 t]; simp
  · intro it it' s en; simp only [relation.weigh.Maps.new_loop0_loop1.body, en, bind_tc_ok]; exact (spec_ok _).2 rfl
  step as ⟨i3, e3⟩
  refine spec_bind (?_ : _ ⦃ (l : zeroize.Zeroizing (alloc.vec.Vec I16)) => All l.val.val 771 fun x a => a.val = ((w (x % 257)).val / 2 ^ (15 * (x / 257)) % 2 ^ 15 : ℕ) ⦄) fun l1 hl1 => ?_
  · unfold relation.weigh.Maps.new_loop0_loop2
    refine index_loop _ (fun j (l : zeroize.Zeroizing (alloc.vec.Vec I16)) => All l.val.val 771 fun x a => x < j → a.val = ((w (x % 257)).val / 2 ^ (15 * (x / 257)) % 2 ^ 15 : ℕ))
      _ _ _ _ (by simp) ⟨hl, fun _ _ h => by simp at h⟩ ?_ ?_
    · intro x it it' l hx en h
      have hx : x.val < 771 := by scalar_tac
      have ll := h.1
      simp only [relation.weigh.Maps.new_loop0_loop2.body, en, bind_tc_ok, zm, fp_value, Std.lift, relation.values.at.A, dim, uncurry_apply_pair]
      step as ⟨i, ei⟩; step as ⟨i1, e1⟩
      refine spec_bind (idx hk i1 (x.val % 257) (by scalar_tac) (by omega)) fun y hy => spec_bind (cell hy c hc) fun f hf => ?_
      step as ⟨q, eq⟩; step as ⟨q1, eq1⟩; step as ⟨u, eu⟩; step as ⟨y, back, ey, eb⟩
      refine ⟨_, rfl, ?_⟩
      simp only [eb, alloc.vec.Vec.set_val_eq]
      refine h.set (fun _ => ?_) fun i _ ne y hy lt => hy (by omega)
      have m : (u &&& 32767#u64).val = (w (x.val % 257)).val / 2 ^ (15 * (x.val / 257)) % 2 ^ 15 := by
        rw [UScalar.val_and, show (32767#u64).val = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, eu, Nat.shiftRight_eq_div_pow, eq1, eq, show f.val = _ from hf]
      have : (u &&& 32767#u64).val < 2 ^ 15 := m ▸ Nat.mod_lt _ (by decide)
      rw [UScalar.hcast_val_eq, Int.bmod_eq_of_le (by simp) (by simp at this ⊢; omega), m]
    · intro it it' a en h
      simp only [relation.weigh.Maps.new_loop0_loop2.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.mono fun t ht y hy => hy (by scalar_tac)⟩
  step as ⟨i2, e2⟩
  have e2 : i2.val = 514 := by scalar_tac
  refine spec_bind (col_loop _ 256 770 c hc (fun x => imaged (input st) O w (256 + x)) i2 o1 h1 ?_ ?_) fun o2 h2 => (spec_ok _).2 ⟨_, _, _, rfl, hl1.1, ?_⟩
  · intro x it it' s hx en ls
    simp only [relation.weigh.Maps.new_loop0_loop3.body, en, bind_tc_ok, zd, sec_mut, dim, uncurry_apply_pair]
    step as ⟨i, ei⟩; step as ⟨v, ev⟩; step as ⟨t, et⟩
    have hv : ints v.val = [O.1, O.2][i.val]! := by rw [← hp.1, ev, getElem!_pos _ _ (by scalar_tac), List.getElem_map]
    have hM := hp.2 (ints v.val) (by rw [hv, getElem!_pos _ _ (by scalar_tac)]; exact List.getElem_mem _)
    refine spec_bind (apply_spec v.deref l1.val.deref t (by scalar_tac) (by simpa [ints] using hM.1) (by simpa using hM.2 t.val (by scalar_tac)) (fun i => (w i).val)
      (fun i _ => wl i) (by simpa using hl1)) fun f hf => ?_
    step as ⟨j, ej⟩; step as ⟨y, back, ey, eb⟩; step as ⟨y1, e1⟩
    refine ⟨f, _, ?_, rfl, by omega, by simp [eb, e1, ey, ej]⟩
    simp only [ZMod.natCast_zmod_val, dv, hv] at hf
    unfold imaged; rw [if_neg (by omega)]; split
    · rw [show i.val = 0 by scalar_tac, show t.val = 256 + x.val - 256 by scalar_tac] at hf; exact hf
    · rw [show i.val = 1 by scalar_tac, show t.val = 256 + x.val - 513 by scalar_tac] at hf; exact hf
  · intro it it' s en; simp only [relation.weigh.Maps.new_loop0_loop3.body, en, bind_tc_ok]; exact (spec_ok _).2 rfl
  · refine All.mono h2 fun i hi y hy => ?_
    refine isK_congr hy fun d => ?_
    beta_reduce
    by_cases q : d.val = c.val
    · obtain rfl : d = ⟨c.val, hc⟩ := Fin.ext q
      rw [if_pos rfl, coords_images]; split
      · rw [show 256 + (i - 256) = i by omega]
      · rw [if_pos ⟨rfl, by omega, by simp; omega⟩, imaged, if_pos (by omega)]; rfl
    · simp [q]
theorem maps_cols [Quintic.Laws] (st : relation.Statement) {p O} (k : Slice field.K) {n K} (hf : (input st).Formed) (hp : PartsAre p O) (hn : 385 ≤ n) (hk : AreE k.val n K)
    (C : Usize) (hC : C.val ≤ 5) : relation.weigh.Maps.new st p k C ⦃ r => Cols r.val 770 fun i d => if d.val < C.val then (images (input st) O K i).coords d else 0 ⦄ := by
  unfold relation.weigh.Maps.new
  simp only [dim, sec_new, zn, bind_tc_ok]
  step as ⟨i, ei⟩; step as ⟨i1, e1⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => ?_
  step as ⟨i2, e2⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v1 ⟨hv1, _⟩ => ?_
  have h0 : Cols v.val 770 fun i d => if d.val < 0 then (images (input st) O K i).coords d else 0 := by
    rw [hv, show i1.val = 770 by scalar_tac]; exact all_replicate fun _ _ => isK_congr Quintic.Laws.zero fun d => by simp
  unfold relation.weigh.Maps.new_loop0
  refine spec_bind (index_loop _ (fun j (x : alloc.vec.Vec field.K × zeroize.Zeroizing (alloc.vec.Vec I16) × zeroize.Zeroizing (Std.Array I64 128#usize)) =>
    x.2.1.val.val.length = 771 ∧ Cols x.1.val 770 fun i d => if d.val < j then (images (input st) O K i).coords d else 0) _ _ _ _ (by simp) ⟨by simp [hv1]; scalar_tac, h0⟩ ?_ ?_)
    fun r h => (spec_ok _).2 h
  · rintro c it it' ⟨o, l, a⟩ hc en ⟨h1, h2⟩
    refine spec_mono (one_column st k hf hp hn hk c (by omega) o h2 l h1 a it it' en) ?_
    rintro _ ⟨o, l, a, rfl, g1, g2⟩
    refine ⟨_, rfl, g1, All.mono g2 fun i _ y hy => ?_⟩
    refine isK_congr hy fun d => ?_
    beta_reduce; split_ifs <;> first | rfl | omega
  · rintro it it' ⟨o, l, a⟩ en ⟨_, h⟩
    simp only [relation.weigh.Maps.new_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem maps_five [Quintic.Laws] (st : relation.Statement) {p O} (k : Slice field.K) {n K} (hf : (input st).Formed) (hp : PartsAre p O) (hn : 385 ≤ n) (hk : AreE k.val n K) :
    relation.weigh.Maps.new st p k 5#usize ⦃ r => AreE r.val 770 (images (input st) O K) ⦄ :=
  spec_mono (maps_cols st k hf hp hn hk _ le_rfl) fun r h => ⟨h.1, fun i hi => by have := h.2 i hi; simp at this; exact this⟩
omit V in
theorem images_lift (s O) (v : ℕ → F) (i) (d : Fin 5) (hd : d.val ≠ 0) : (images s O (inK <| v ·) i).coords d = 0 := by
  have : d ≠ 0 := fun e => hd (e ▸ rfl)
  rw [coords_images]; simp only [inK, Kq.coords_lift, Pi.single_eq_of_ne this, imaged]
  split_ifs <;> simp [kc, turned, adjoint]
theorem maps_one [Quintic.Laws] (st : relation.Statement) {p O} (k : Slice field.K) {n} {v : ℕ → F} (hf : (input st).Formed) (hp : PartsAre p O) (hn : 385 ≤ n)
    (hk : AreE k.val n (inK <| v ·)) : relation.weigh.Maps.new st p k 1#usize ⦃ r => AreE r.val 770 (images (input st) O (inK <| v ·)) ⦄ :=
  spec_mono (maps_cols st k hf hp hn hk _ (by simp)) fun r h => ⟨h.1, fun i hi => by
    refine isK_congr (h.2 i hi) fun d => ?_
    beta_reduce; split
    exacts [rfl, images_lift _ _ _ _ _ (by scalar_tac)]⟩

end Refine.GlazeSamples.Score.Weighing
