import Refine.Nunatak.Proof.FqOps
import Refine.Nunatak.Proof.BodiesLoops
/-! # Tests, draws and bytes of Fq11, and the laws of its trait -/
noncomputable section
namespace Refine.Nunatak.Keygen.Eleven
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Finset
open nunatak nunatak.field.Fq11.Insts.NunatakFieldFieldU32
open Refine.Nunatak.Gf (bang set_bang)

theorem cast_zero {n : ℕ} (h : n < q) : (n : Fq) = 0 ↔ n = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨fun d => Nat.eq_zero_of_dvd_of_lt d h, fun e => e ▸ dvd_zero _⟩
theorem zero_iff {x : U32} : x = 0#u32 ↔ x.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
theorem forall_succ {P : ℕ → Prop} {a k : ℕ} (h : a ≤ k) :
    (∀ j, a ≤ j → j < k + 1 → P j) ↔ (∀ j, a ≤ j → j < k → P j) ∧ P k :=
  ⟨fun x => ⟨fun j u v => x j u (by omega), x k h (by omega)⟩, fun x j u v =>
    (Nat.lt_succ_iff_lt_or_eq.1 v).elim (x.1 j u) fun e => e ▸ x.2⟩
@[step] theorem fq_is_zero_spec (a : field.Fq11) (ha : Canonical a) : is_zero a ⦃ r => r = true ↔ fq a = 0 ⦄ := by
  have loop : is_zero_loop ⟨0#usize, field.DEGREE⟩ a 0#u32 ⦃ r => r.val = 0 ↔ ∀ j, 0 ≤ j → j < 11 → (a.val[j]!).val = 0 ⦄ := by
    unfold is_zero_loop
    rw [degree_eq]
    refine index_loop (σ := field.Fq11 × U32) _
      (fun k s => s.1 = a ∧ (s.2.val = 0 ↔ ∀ j, 0 ≤ j → j < k → (a.val[j]!).val = 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨_, s⟩ hi e ⟨rfl, h⟩
      simp only [is_zero_loop.body, e, bind_tc_ok, lift]
      step with read11 as ⟨x, ex⟩
      refine ⟨_, rfl, rfl, ?_⟩
      rw [forall_succ (Nat.zero_le _), ← h, UScalar.val_or, Nat.or_eq_zero_iff, ex]
    · rintro it it' ⟨_, s⟩ e ⟨rfl, h⟩
      simp only [is_zero_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h⟩
  unfold is_zero
  step with loop as ⟨r, hr⟩
  rw [decide_eq_true_iff, zero_iff, hr, ← ev_zero, fq_ev]
  exact ⟨fun h => ev_congr fun j hj => (cast_zero (ha j hj)).2 (h j (Nat.zero_le _) hj),
    fun h j _ hj => (cast_zero (ha j hj)).1 (ev_inj h j hj)⟩
/-- The top bit of q - 1 - x says whether x is q or more. -/
theorem top_bit (m x y : U32) (hm : m.val = 8380416) (hx : x.val < 2 ^ 24)
    (hy : y.val = (core.num.U32.wrapping_sub m x).val >>> 31) : y.val = 0 ↔ x.val < q := by
  rw [hy, core.num.U32.wrapping_sub_val_eq, Mldsa.size32, hm, Nat.shiftRight_eq_div_pow, Mldsa.q_val]
  omega
theorem node_iff (a : field.Fq11) (ha : Canonical a) :
    Nunatak.Engine.Check.IsNode (fun k => ι (k : Fq)) (fq a) ↔
      (∀ j, 1 ≤ j → j < 11 → (a.val[j]!).val = 0) ∧ (a.val[0]!).val < 2 ^ 16 := by
  constructor
  · rintro ⟨k, hk, e⟩
    replace e : ev (fun i => if i = 0 then (k : Fq) else 0) = ev (co a) := (ev_const _).trans e
    refine ⟨fun j u v => (cast_zero (ha j v)).1 ?_, ?_⟩
    · have := ev_inj e j v; rw [if_neg (by omega)] at this; exact this.symm
    · have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (ev_inj e 0 (by norm_num))
      rw [Nat.mod_eq_of_lt (hk.trans (by norm_num [q])), Nat.mod_eq_of_lt (ha 0 (by norm_num))] at this
      exact this ▸ hk
  · rintro ⟨h, l⟩
    refine ⟨_, l, (ev_const _).symm.trans (ev_congr (b := co a) fun j hj => ?_)⟩
    split_ifs with e
    · rw [e]; rfl
    · exact ((cast_zero (ha j hj)).2 (h j (by omega) hj)).symm
theorem out_bit (m x y : U32) (hm : m.val = 8380416)
    (hy : y.val = (core.num.U32.wrapping_sub m x ||| x).val >>> 31) : y.val = 0 ↔ x.val < q := by
  have hx : x.val < 2 ^ 32 := x.hBounds
  rw [hy, UScalar.val_or, Nat.shiftRight_or_distrib, Nat.or_eq_zero_iff, core.num.U32.wrapping_sub_val_eq, Mldsa.size32, hm,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Mldsa.q_val]
  omega
theorem in_range (a : field.Fq11) :
    is_node_loop0 ⟨0#usize, field.DEGREE⟩ a 0#u32 ⦃ s r => s = a ∧ (r.val = 0 ↔ Canonical a) ⦄ := by
  unfold is_node_loop0
  rw [degree_eq]
  refine index_loop (σ := field.Fq11 × U32) _ (fun k s => s.1 = a ∧ (s.2.val = 0 ↔ ∀ j < k, (a.val[j]!).val < q)) _ _ _ _
    (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, s⟩ hi e ⟨rfl, h⟩
    simp only [is_node_loop0.body, e, bind_tc_ok, lift]
    have := Mldsa.Q_val
    step as ⟨m, em⟩
    step with read11 as ⟨x, ex⟩
    step with read11 as ⟨x', ex'⟩
    obtain rfl : x' = x := ex'.trans ex.symm
    step as ⟨y, ey⟩
    refine ⟨_, rfl, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h, out_bit m x' y (by omega) ey, Nat.forall_lt_succ_right, ex]
  · rintro it it' ⟨_, _⟩ e ⟨rfl, h⟩
    simp only [is_node_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, h⟩
theorem high_part (a : field.Fq11) : is_node_loop1 ⟨1#usize, field.DEGREE⟩ a 0#u32 ⦃ s r =>
    s = a ∧ (r.val = 0 ↔ ∀ j, 1 ≤ j → j < 11 → (a.val[j]!).val = 0) ⦄ := by
  unfold is_node_loop1
  rw [degree_eq]
  refine index_loop (σ := field.Fq11 × U32) _
    (fun k s => 1 ≤ k ∧ s.1 = a ∧ (s.2.val = 0 ↔ ∀ j, 1 ≤ j → j < k → (a.val[j]!).val = 0)) _ _ _ _ (by simp)
    ⟨le_rfl, rfl, by simp; omega⟩ ?_ ?_
  · rintro i it it' ⟨_, s⟩ hi e ⟨l, rfl, h⟩
    simp only [is_node_loop1.body, e, bind_tc_ok, lift]
    step with read11 as ⟨x, ex⟩
    refine ⟨_, rfl, by omega, rfl, ?_⟩
    rw [forall_succ l, ← h, UScalar.val_or, Nat.or_eq_zero_iff, ex]
  · rintro it it' ⟨_, s⟩ e ⟨-, rfl, h⟩
    simp only [is_node_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, h⟩
@[step] theorem fq_is_node_spec (a : field.Fq11) (ha : Canonical a) :
    is_node a ⦃ r => r = true ↔ Nunatak.Engine.Check.IsNode (fun k => ι (k : Fq)) (fq a) ⦄ := by
  unfold is_node
  step with in_range a as ⟨s, o, es, eo⟩
  obtain rfl : o = 0#u32 := zero_iff.2 (eo.2 ha)
  subst es
  step with high_part as ⟨s', h, es, eh⟩
  subst es
  rw [node_iff _ ha, ← eh]
  step with read11 as ⟨x, ex⟩
  step as ⟨m, em⟩
  have e : m.val = 65536 := by simp only [U32.size, UScalar.size, Nat.one_shiftLeft] at em; scalar_tac
  simp only [bne_self_eq_false, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, e, ex, zero_iff]
  first | exact Iff.rfl | exact and_comm | simp
theorem fq_ill (a : field.Fq11) (ha : ¬ Canonical a) : is_node a = ok true := by
  have : is_node a ⦃ r => r = true ⦄ := by
    unfold is_node
    step with in_range a as ⟨s, o, es, eo⟩
    subst es
    step with high_part as ⟨s', h, es, eh⟩
    subst es
    step with read11 as ⟨x, ex⟩
    step as ⟨m, em⟩
    have : o ≠ 0#u32 := fun e => ha (eo.1 (by rw [e]; rfl))
    simp [this]
  obtain ⟨r, e, rfl⟩ := spec_imp_exists this
  exact e

theorem fq_draw_spec [Ext] (H : SamplesModQ) (s : mldsa.keccak.Stream) (f i) (hs : Mldsa.Gives s f i)
    (hf : Rule.modq.Serves f i 11) : draw s ⦃ x s' => Canonical x ∧
      fq x = fqOf (fun c => (Rule.modq.kept f i c.val : Fq)) ∧ Mldsa.Gives s' f (Rule.modq.place f i 11) ⦄ := by
  have loop (c : Words) : draw_loop ⟨0#usize, field.DEGREE⟩ s c ⦃ s' x => Mldsa.Gives s' f (Rule.modq.place f i 11) ∧
      ∀ j < 11, IsFq (Rule.modq.kept f i j) x.val[j]! ⦄ := by
    unfold draw_loop
    refine fill11 (σ := mldsa.keccak.Stream × Words) _ (·.2) (fun k t => Mldsa.Gives t.1 f (Rule.modq.place f i k))
      (fun j => IsFq (Rule.modq.kept f i j)) _ _ hs ?_ ?_
    · rintro k it it' ⟨t, c⟩ hk e g
      simp only [draw_loop.body, e, bind_tc_ok]
      step with H t f _ g (hf _ hk) as ⟨v, t', v1, v2⟩
      step as ⟨w, ew⟩
      rw [Rule.kept_add, add_zero] at v1
      exact ⟨_, v, rfl, (Rule.place_succ ..) ▸ v2, ⟨v1 ▸ hf.lt hk, by rw [v1]⟩, ew⟩
    · rintro it it' ⟨t, c⟩ e g h
      simp only [draw_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, g, h⟩
  unfold draw
  step with loop as ⟨s', x, g, h⟩
  exact ⟨(of_is h).1, (of_is h).2, g⟩

/-! ## Bytes -/

theorem flat_length {n : ℕ} (g : Fin n → ℕ) : (List.ofFn fun i => le 3 (g i)).flatten.length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih]; simp [le]; omega
theorem flat_at {n : ℕ} (g : Fin n → ℕ) (i : Fin n) :
    ((List.ofFn fun i => le 3 (g i)).flatten.drop (3 * i.val)).take 3 = le 3 (g i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    have l : (le 3 (g 0)).length = 3 := by simp [le]
    cases i using Fin.cases with
    | zero => simpa using List.take_left' l
    | succ i => rw [Fin.val_succ, Nat.mul_succ, add_comm, ← List.drop_drop, List.drop_left' l]; exact ih (fun j => g j.succ) i
theorem number_le3 {c : ℕ} (h : c < q) : number (le 3 c) = c := by
  rw [Mldsa.q_val] at h
  simp [number, le, List.range_succ, Nat.ofDigits]
  omega
theorem fqBytes_length (e : FqE) : (fqBytes e).length = 33 := flat_length _
theorem fqRead_fqBytes (e : FqE) : fqRead (fqBytes e) = some e := by
  have k (i : Fin 11) : number (((fqBytes e).drop (3 * i.val)).take 3) = (fqCoeffs e i).val := by
    rw [fqBytes, flat_at, number_le3 (ZMod.val_lt _)]
  rw [fqRead, if_pos ⟨fqBytes_length e, fun i hi => (k ⟨i, hi⟩).trans_lt (ZMod.val_lt _)⟩]
  simp only [k, ZMod.natCast_zmod_val, fqOf_fqCoeffs]
theorem coeffs_fq {a : field.Fq11} (ha : Canonical a) (i : Fin 11) : (fqCoeffs (fq a) i).val = (a.val[i.val]!).val := by
  rw [fq, fqCoeffs_fqOf, ZMod.val_natCast, Nat.mod_eq_of_lt (ha i i.isLt)]
theorem fqBytes_get (e : FqE) (j : ℕ) (hj : j < 33) :
    ((fqBytes e)[j]!).val = (fqCoeffs e ⟨j / 3, by omega⟩).val / 256 ^ (j % 3) % 256 := by
  have := congrArg (·[j % 3]!) (flat_at (fun i => (fqCoeffs e i).val) ⟨j / 3, by omega⟩)
  have l := fqBytes_length e
  have m : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, m, if_true, List.getElem?_drop, Nat.div_add_mod] at this
  rw [List.getElem!_eq_getElem?_getD, fqBytes, this]
  simp [le, m]
theorem byte_at (x : List U8) (j : ℕ) (h : j < x.length) : ((bytes x)[j]!).val = (x[j]!).val := by
  simp [bytes, byte, h]
@[step] theorem fq_to_bytes_spec (a : field.Fq11) (out : Slice U8) (ha : Canonical a) (h : out.val.length = 33) :
    to_bytes a out ⦃ o => bytes o.val = fqBytes (fq a) ⦄ := by
  unfold to_bytes to_bytes_loop
  rw [degree_eq]
  refine index_loop (σ := field.Fq11 × Slice U8) _ (fun k s => s.1 = a ∧ s.2.val.length = 33 ∧
    ∀ j < 3 * k, (s.2.val[j]!).val = (a.val[j / 3]!).val / 256 ^ (j % 3) % 256) _ _ _ _ (by simp) (by simp [h]) ?_ ?_
  · rintro i it it' ⟨_, o⟩ hi e ⟨rfl, hl, hI⟩
    have hi : i.val < 11 := hi
    dsimp only at hl hI
    simp only [to_bytes_loop.body, e, bind_tc_ok, lift]
    step with read11 as ⟨c, ec⟩
    step*
    refine ⟨_, rfl, rfl, by simp [*], fun j hj => ?_⟩
    simp only [s_post, out2_post, out1_post, Slice.set_val_eq]
    rw [set_at _ _ _ _ (by simp; omega), set_at _ _ _ _ (by simp; omega), set_at _ _ _ _ (by omega)]
    split_ifs with x y z
    · rw [show j / 3 = i.val by omega, show j % 3 = 2 by omega, ← ec, UScalar.cast_val_eq, i7_post, Nat.shiftRight_eq_div_pow]; rfl
    · rw [show j / 3 = i.val by omega, show j % 3 = 1 by omega, ← ec, UScalar.cast_val_eq, i3_post, Nat.shiftRight_eq_div_pow]; rfl
    · rw [show j / 3 = i.val by omega, show j % 3 = 0 by omega, ← ec, UScalar.cast_val_eq, pow_zero, Nat.div_one]; rfl
    · exact hI j (by omega)
  · rintro it it' ⟨_, o⟩ e ⟨rfl, hl, hI⟩
    simp only [to_bytes_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [bytes, fqBytes_length]; exact hl) fun j x y => Fin.ext ?_⟩
    have hj : j < 33 := fqBytes_length _ ▸ y
    rw [bang (fqBytes _), fqBytes_get _ _ hj, coeffs_fq ha, ← hI j hj]
    rw [← byte_at _ _ (by omega), bang]
/-- The number of the three bytes at place 3 i. -/
theorem three (x : List U8) (i : ℕ) (h : 3 * i + 2 < x.length) : number (((bytes x).drop (3 * i)).take 3) =
    (x[3 * i]!).val + 256 * (x[3 * i + 1]!).val + 65536 * (x[3 * i + 2]!).val := by
  have l : (bytes x).length = x.length := by simp [bytes]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp only [List.take_succ_cons, List.take_zero, number, List.map_cons, List.map_nil, Nat.ofDigits, bang, Nat.cast_id]
  rw [byte_at _ _ (by omega), byte_at _ _ (by omega), byte_at _ _ (by omega)]
  simp only [Nat.cast_ofNat, add_assoc, Nat.reduceAdd]
  omega
@[step] theorem fq_from_bytes_spec (x : Slice U8) (h : x.val.length = 33) :
    from_bytes x ⦃ r => r.map fq = fqRead (bytes x.val) ∧ ∀ a ∈ r, Canonical a ⦄ := by
  have loop (c : Words) : from_bytes_loop ⟨0#usize, field.DEGREE⟩ x c 0#u32 ⦃ c bad =>
      (∀ j < 11, (c.val[j]!).val = number (((bytes x.val).drop (3 * j)).take 3)) ∧
      (bad.val = 0 ↔ ∀ j, 0 ≤ j → j < 11 → number (((bytes x.val).drop (3 * j)).take 3) < q) ⦄ := by
    unfold from_bytes_loop
    refine fill11 (σ := Words × U32) _ (·.1)
      (fun k s => s.2.val = 0 ↔ ∀ j, 0 ≤ j → j < k → number (((bytes x.val).drop (3 * j)).take 3) < q)
      (fun j v => v.val = number (((bytes x.val).drop (3 * j)).take 3)) _ _ (by simp) ?_ ?_
    · rintro i it it' ⟨c, bad⟩ hi e g
      dsimp only at g
      simp only [from_bytes_loop.body, e, bind_tc_ok, lift]
      have := Mldsa.Q_val
      step*
      have b0 := i2.hBounds; have b1 := i6.hBounds; have b2 := i12.hBounds
      simp only [UScalarTy.U8_numBits_eq] at b0 b1 b2
      have v : (UScalar.cast .U32 i2 ||| i8 ||| i14).val = i2.val + 256 * i6.val + 65536 * i12.val := by
        rw [UScalar.val_or, UScalar.val_or, i8_post, i14_post, U8.cast_U32_val_eq, U8.cast_U32_val_eq, U8.cast_U32_val_eq,
          show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits], Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
          Nat.or_comm i2.val, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.or_comm,
          ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
        omega
      have n : (UScalar.cast .U32 i2 ||| i8 ||| i14).val = number (((bytes x.val).drop (3 * i.val)).take 3) := by
        rw [v, three _ _ (by omega), i2_post, i6_post, i12_post]
        simp only [bang, i1_post, i5_post, i4_post, i11_post, i10_post]
      have w : i17 = UScalar.cast .U32 i2 ||| i8 ||| i14 := by
        rw [i17_post, bang, c1_post, set_bang _ _ _ _ hi, if_pos rfl]
      refine ⟨_, _, rfl, ?_, n, c1_post⟩
      rw [forall_succ (Nat.zero_le _), ← g, UScalar.val_or, Nat.or_eq_zero_iff,
        top_bit i16 i17 i19 (by omega) (by rw [w, v]; omega) i19_post, w, n]
    · rintro it it' ⟨c, bad⟩ e g p
      simp only [from_bytes_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, p, g⟩
  unfold from_bytes
  have := degree
  step as ⟨n, en⟩
  rw [if_neg (by simp; scalar_tac)]
  step with loop as ⟨c, bad, p, g⟩
  have l : (bytes x.val).length = 33 := by simpa [bytes] using h
  simp only [ct.open, bind_tc_ok, decide_eq_true_eq, zero_iff, g, fqRead, l, true_and]
  split
  · rename_i k
    simp only [spec_ok, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
    rw [if_pos fun i hi => k i (Nat.zero_le _) hi]
    exact ⟨congrArg some (congrArg fqOf (funext fun i => by rw [p i i.isLt])), fun i hi => p i hi ▸ k i (Nat.zero_le _) hi⟩
  · rename_i k
    simp only [spec_ok, Option.map_none, Option.not_mem_none, false_imp_iff, implies_true, and_true]
    rw [if_neg fun y => k fun i _ hi => y i hi]
theorem fq_from_short (x : Slice U8) (h : x.val.length ≠ 33) : from_bytes x = ok none := by
  unfold from_bytes
  have := degree
  obtain ⟨n, e, en⟩ := spec_imp_exists (show 3#usize * field.DEGREE ⦃ n => n.val = 33 ⦄ by step as ⟨n, en⟩; omega)
  simp only [e, bind_tc_ok]
  rw [if_pos (by simp; scalar_tac)]

theorem nd_eq {k : ℕ} (h : k < 2 ^ 16) : fqReading.nd k = ι (k : Fq) := by first | rfl | exact dif_pos h
theorem isNode_iff (e : FqE) : Nunatak.Engine.Check.IsNode (fun k => ι (k : Fq)) e ↔
    Nunatak.Engine.Check.IsNode fqReading.nd e :=
  exists_congr fun _ => and_congr_right fun h => by rw [nd_eq h]; rfl
/-- **The field of key generation.** -/
theorem fqLaws [Ext] : FqLaws := fun H =>
  { size := ⟨by
      have := degree
      exact spec_imp_exists (show BYTES ⦃ n => n.val = 33 ⦄ by unfold BYTES; step as ⟨n, en⟩; omega),
      show 0 < 33 by norm_num, show 33 ≤ 64 by norm_num⟩
    inj := fun _ _ => fq_inj
    zero := fq_zero_spec
    one := fq_one_spec
    add := fq_add_spec
    sub := fq_sub_spec
    neg := fq_neg_spec
    mul := fq_mul_spec
    inv := fq_inv_spec
    is_zero := fq_is_zero_spec
    node := fun i h => spec_mono (fq_node_spec i) fun _ x => ⟨x.1, x.2.trans (nd_eq h).symm⟩
    nodes := fun a ha b hb e => congrArg Fin.val (nodes_inj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩)
      ((nd_eq ha).symm.trans (e.trans (nd_eq hb))))
    is_node := fun a h => spec_mono (fq_is_node_spec a h) fun _ x => x.trans (isNode_iff _)
    ill := fq_ill
    embed := fq_embed_spec
    scale := fq_scale_spec
    draw := fq_draw_spec H
    to_bytes := fq_to_bytes_spec
    from_bytes := fq_from_bytes_spec
    from_short := fq_from_short
    code := fun e => ⟨fqBytes_length e, fqRead_fqBytes e⟩
    copy := ⟨fun _ => rfl, fun _ => rfl⟩
    wipe := ⟨by
      show field.Fq11.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄
      simp [field.Fq11.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default], fun b =>
      show ok 0#u32 ⦃ _ => True ⦄ by simp⟩
    szero := show ok 0#u32 ⦃ x => x.val < q ∧ (x.val : Fq) = 0 ⦄ by simp [q]
    sone := show ok 1#u32 ⦃ x => x.val < q ∧ (x.val : Fq) = 1 ⦄ by simp [q]
    sadd := Mldsa.add_spec
    ssub := Mldsa.sub_spec
    smul := Mldsa.mul_spec
    sis_zero := fun a ha => show ok (decide (a = 0#u32)) ⦃ r => r = true ↔ (a.val : Fq) = 0 ⦄ by
      simp only [spec_ok, decide_eq_true_eq, zero_iff, cast_zero ha]
    φ_inj := of_injective }
/-- The derived equality compares the values. -/
@[step] theorem fq_eq_spec (a b : field.Fq11) (ha : Canonical a) (hb : Canonical b) :
    field.Fq11.Insts.CoreCmpPartialEqFq11.eq a b ⦃ r => r = true ↔ fq a = fq b ⦄ := by
  unfold field.Fq11.Insts.CoreCmpPartialEqFq11.eq
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32
    (Std.Array.to_slice a) (Std.Array.to_slice b) fun x y => by simp)
  have : Std.Array.to_slice a = Std.Array.to_slice b ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [e', spec_ok, h, this]
  exact ⟨congrArg fq, fq_inj ha hb⟩

end Refine.Nunatak.Keygen.Eleven
