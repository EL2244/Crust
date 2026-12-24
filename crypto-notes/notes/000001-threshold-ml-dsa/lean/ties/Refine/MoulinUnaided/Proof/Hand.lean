import Refine.MoulinUnaided.Statement.Game
import Refine.MoulinUnaided.Proof.Read
import Refine.MoulinUnaided.Proof.Slots
import Common.Tools.Rounding
import Common.Tools.Encoding
/-! # Each value of the model that the code can hold has a Rust value that holds it -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

theorem small_le {n : ℕ} (h : n ≤ 2 ^ 31) : n ≤ Usize.max := by scalar_tac
section Lists
variable {α β : Type} {R : α → β → Prop} {n : ℕ} {x : Fin n → β}
theorem exists_list (h : ∀ i, ∃ a, R a (x i)) : ∃ l, List.Forall₂ R l (List.ofFn x) := by
  choose f hf using h
  exact ⟨List.ofFn f, List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by simpa using hf _⟩⟩
theorem to_vec {p : List α → Prop} (h : ∃ l, p l) (len : ∀ l, p l → l.length ≤ Usize.max) : ∃ v : alloc.vec.Vec α, p v.val :=
  let ⟨l, hl⟩ := h; ⟨.from l (len l hl), by simpa using hl⟩
theorem to_slice {p : List α → Prop} (h : ∃ l, p l) (len : ∀ l, p l → l.length ≤ Usize.max) : ∃ v : Slice α, p v.val :=
  let ⟨v, hv⟩ := to_vec h len; ⟨v.deref, by simpa using hv⟩
theorem to_array {p : List α → Prop} {N : Usize} (h : ∃ l, p l) (len : ∀ l, p l → l.length = N.val) : ∃ v : Array α N, p v.val :=
  let ⟨l, hl⟩ := h; ⟨.from l (len l hl), by simpa using hl⟩
end Lists

section Words
variable {ty : UScalarTy} {m n : ℕ}
theorem exists_word [NeZero m] (hm : m ≤ 2 ^ ty.numBits) (x : ZMod m) : ∃ w : UScalar ty, Word w x :=
  ⟨⟨BitVec.ofNat _ x.val⟩, by
    show (BitVec.ofNat _ x.val).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (x.val_lt.trans_le hm)]⟩
theorem exists_below [NeZero m] (hm : m ≤ 2 ^ ty.numBits) (x : Fin n → ZMod m) : ∃ l : List (UScalar ty), Below m l x :=
  let ⟨l, hl⟩ := exists_list (R := Word) fun i => exists_word hm (x i); ⟨l, (forall₂_iff.1 hl).below⟩
theorem p_fits : Moulin.P ≤ 2 ^ UScalarTy.U64.numBits := by decide
theorem q_fits : q ≤ 2 ^ UScalarTy.U32.numBits := by decide
theorem exists_vecP (x : Fin n → Fp) (h : n ≤ 2 ^ 31) : ∃ v : alloc.vec.Vec U64, Below P v.val x :=
  to_vec (exists_below p_fits x) fun _ hl => hl.upto.1 ▸ small_le h
theorem exists_vecQ (x : Fin n → Fq) (h : n ≤ 2 ^ 31) : ∃ v : alloc.vec.Vec U32, Below q v.val x :=
  to_vec (exists_below q_fits x) fun _ hl => hl.upto.1 ▸ small_le h
theorem exists_sliceP (x : Fin n → Fp) (h : n ≤ 2 ^ 31) : ∃ v : Slice U64, Below P v.val x :=
  to_slice (exists_below p_fits x) fun _ hl => hl.upto.1 ▸ small_le h
theorem exists_sliceQ (x : Fin n → Fq) (h : n ≤ 2 ^ 31) : ∃ v : Slice U32, Below q v.val x :=
  to_slice (exists_below q_fits x) fun _ hl => hl.upto.1 ▸ small_le h
theorem exists_elt (y : F) : ∃ a, Elt a y := to_array (exists_below p_fits (coords y)) fun _ hl => hl.upto.1
theorem exists_elts (x : Fin n → F) (h : n ≤ 2 ^ 31) : ∃ v : alloc.vec.Vec moulin_core.field.F3, Elts v.val x :=
  to_vec (exists_list fun i => exists_elt (x i)) fun _ hl => Elts.length hl ▸ small_le h
theorem exists_int {ty : IScalarTy} {a : ℤ} (h : a.natAbs < 2 ^ (ty.numBits - 1)) : ∃ w : IScalar ty, w.val = a :=
  ⟨IScalar.ofIntCore a (by zify at h; obtain ⟨h1, h2⟩ := abs_lt.1 h; exact ⟨by omega, by omega⟩), by simp⟩
theorem exists_ints {ty : IScalarTy} (x : Fin n → ℤ) (h : size x < 2 ^ (ty.numBits - 1)) : ∃ l : List (IScalar ty), IntsAre l x :=
  let ⟨l, hl⟩ := exists_list (R := fun (w : IScalar ty) (a : ℤ) => w.val = a) fun i =>
    exists_int ((Finset.le_sup (f := fun i => (x i).natAbs) (mem_univ i)).trans_lt h)
  ⟨l, intsAre_iff.2 (forall₂_iff.1 hl)⟩
theorem exists_intSlice {ty : IScalarTy} (x : Fin n → ℤ) (h : size x < 2 ^ (ty.numBits - 1)) (hn : n ≤ 2 ^ 31) :
    ∃ s : Slice (IScalar ty), IntsAre s.val x := to_slice (exists_ints x h) fun _ hl => hl.upto.1 ▸ small_le hn
theorem readAs_eq [NeZero m] {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Below m l x) : readAs m l = x :=
  funext fun i => (h.at i).cast
end Words

theorem exists_stores {n w : ℕ} (first : Bool) (S : RowsOf n w) (hn : n ≤ 2 ^ 15) (hw : w ≤ 2 ^ 15) : ∃ R, Stores R first S := by
  have h : n * w ≤ 2 ^ 31 := (Nat.mul_le_mul hn hw).trans (by norm_num)
  obtain ⟨t, ht⟩ := exists_vecP (flat S.tie) h
  obtain ⟨k, hk⟩ := exists_elts S.key (hn.trans (by norm_num))
  obtain ⟨a, ha⟩ := exists_vecP (flat S.mask) h
  obtain ⟨c, hc⟩ := exists_elts (flat S.mac) h
  have hw' : w ≤ Usize.max := small_le (hw.trans (by norm_num))
  refine ⟨⟨Usize.ofNatCore w (by scalar_tac), if first then 1#u64 else 0#u64, t, k, a, c⟩, by simp, ?_, ht, hk, ha, hc⟩
  cases first <;> rfl
/-- Rows with no tie hold any shares of keys, of values in F_P and of products. -/
theorem exists_carries {ι κ : Type} {n w : ℕ} (first : Bool) (e : ι ≃ Fin n) (m : κ ≃ Fin w) (h : ι → Held κ)
    (prime : ∀ i, InPrime (h i)) (hn : n ≤ 2 ^ 15) (hw : w ≤ 2 ^ 15) : ∃ R, Carries R first e m h := by
  choose v hv using prime
  let S : RowsOf n w := ⟨fun r => (h (e.symm r)).1, fun r k => v (e.symm r) (m.symm k), 0, fun r k => (h (e.symm r)).2.2 (m.symm k)⟩
  obtain ⟨R, hR⟩ := exists_stores first S hn hw
  refine ⟨R, S, hR, fun i => Prod.ext (by simp [S, RowsOf.held]) (Prod.ext (funext fun k => ?_) (funext fun k => ?_))⟩
  · simp [S, RowsOf.held, hv]
  · simp [S, RowsOf.held]

/-! ## The key, the parameters and the weights -/
theorem exists_bytes {N : Usize} (b : Bytes) (h : b.length = N.val) : ∃ a : Array U8 N, bytes a.val = b :=
  to_array (p := fun l => bytes l = b) ⟨unbytes b, bytes_unbytes b⟩ fun l hl => by rw [← bytes_length, hl, h]
theorem exists_matrix (rho : Rho) (A : Mat) : ∃ m, MatrixIs m rho A :=
  let ⟨e, he⟩ := exists_vecQ (flat (flat fun r c (i : Fin 256) => ∑ u, A r c u * root i ^ u.val)) (by norm_num)
  ⟨⟨arr 32#usize rho, e⟩, fixed_arr 32#usize rho, he⟩
theorem exists_key (pk : PK) : ∃ k, KeyIs k pk := by
  obtain ⟨m, hm⟩ := exists_matrix pk.rho pk.A
  obtain ⟨t, ht⟩ := exists_vecQ (scaleUp pk.t1) (by norm_num)
  obtain ⟨b, hb⟩ := exists_bytes (N := 1952#usize) pk.encode (by rw [PK.length_encode]; rfl)
  exact ⟨⟨m, t, b⟩, hm, hb, _, ht, high_scaleUp _⟩
theorem exists_params (k : Size) : ∃ p, ParamsAre p k := by
  cases k
  · have : moulin_core.params.FIPS_SMALL ⦃ _ => True ⦄ := by
      unfold moulin_core.params.FIPS_SMALL moulin_core.gauss.Gaussian.plus; step*
    exact (spec_imp_exists this).imp fun _ h => h.1
  · have : moulin_core.params.FIPS_LARGE ⦃ _ => True ⦄ := by
      unfold moulin_core.params.FIPS_LARGE moulin_core.gauss.Gaussian.plus; step*
    exact (spec_imp_exists this).imp fun _ h => h.1
theorem exists_weights (g : Weights) : ∃ w, WeightsAre w g := by
  have row (l : Fin 21) : ∃ r : Array I16 1280#usize, IntsAre r.val (cw g l) :=
    have small : size (cw g l) < 2 ^ (IScalarTy.I16.numBits - 1) :=
      (Finset.sup_lt_iff (by decide)).2 fun i _ => by
        have := (g l i).isLt
        show (((g l i).val : ℤ) - 128).natAbs < 32768
        omega
    to_array (p := fun w => IntsAre w (cw g l)) (exists_ints _ small) fun _ hl => hl.upto.1
  have e : List.finRange 21 = List.ofFn id := by decide
  unfold WeightsAre
  rw [e]
  exact to_vec (exists_list (R := fun (r : Array I16 1280#usize) l => IntsAre r.val (cw g l)) (x := id) row) fun l hl => by
    rw [hl.length_eq, List.length_ofFn]; exact small_le (by norm_num)
theorem exists_listed (c : Threshold.Committee τ) (hc : #c.parties ≤ 128) (l : Fin 128 → Fin 21 → Fq) :
    ∃ s : Slice U32, nats s.val = listedValues c l := by
  have each (L : List ℕ) : ∃ w : List U32, nats w = L.flatMap fun i => List.ofFn fun j => (l (.ofNat _ (rank c.parties i - 1)) j).val := by
    induction L with
    | nil => exact ⟨[], rfl⟩
    | cons i L ih =>
      obtain ⟨w, hw⟩ := ih; obtain ⟨v, hv⟩ := exists_below q_fits (l (.ofNat _ (rank c.parties i - 1)))
      exact ⟨v ++ w, by rw [List.flatMap_cons, ← hw, ← show nats v = _ from hv]; simp [nats]⟩
  refine to_slice (each _) fun w hw => small_le ?_
  have := congrArg List.length hw
  simp only [nats, List.length_map, List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate,
    Finset.length_sort, smul_eq_mul] at this
  omega
theorem exists_usize {t : ℕ} (h : t ≤ 128) : ∃ u : Usize, u.val = t := ⟨Usize.ofNatCore t (by scalar_tac), by simp⟩
theorem exists_message {msg : Bytes} (h : msg.length ≤ Usize.max) : ∃ s : Slice U8, bytes s.val = msg :=
  to_slice (p := fun l => bytes l = msg) ⟨unbytes msg, bytes_unbytes msg⟩ fun l hl => by rw [← bytes_length, hl]; exact h

/-! ## The key rows -/
theorem basis_coords (y : F) : ∑ a : Fin 3, basis a * el (coords y a) = y := by
  conv_rhs => rw [← basis.sum_equivFun y]
  exact sum_congr rfl fun a _ => by rw [Algebra.smul_def, mul_comm]; rfl
theorem exists_kept (first : Bool) (M : Auth) (rows : Fin 982 → Held (Fin 3)) : ∃ k, KeptIs k first M rows := by
  let part : Fin 9 → Fin 3 := ![1, 1, 1, 2, 2, 2, 0, 0, 0]
  let at' : Fin 9 → Fin 3 := ![0, 1, 2, 0, 1, 2, 0, 1, 2]
  let S : RowsOf 982 9 := ⟨fun j => (rows j).1, fun j k => coords ((rows j).2.1 (part k)) (at' k), 0,
    fun j k => if at' k = 0 then (rows j).2.2 (part k) else 0⟩
  obtain ⟨R, hR⟩ := exists_stores first S (by norm_num) (by norm_num)
  obtain ⟨v, hv⟩ := exists_vecP (authValues M) (by norm_num)
  have one : basis 0 = 1 := by simp [basis]; exact pow_zero _
  refine ⟨⟨R, v⟩, hv, S, hR, fun j => Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))⟩
  · rw [← basis_coords ((rows j).2.1 i)]
    fin_cases i <;> simp [joined, RowsOf.held, S, Fin.sum_univ_three] <;> rfl
  · fin_cases i <;> simp [joined, RowsOf.held, S, Fin.sum_univ_three, one, part, at']

/-! ## The rows of an attempt -/
theorem el_slot (a : Fin 256 → Fp) (k : Fin 256) : slot (fun i => el (a i)) k = el (slot a k) := by
  simp only [slot, map_sum, smul_eq_mul, map_mul, Algebra.smul_def]
theorem el_inSlots (v : TestMask → Fp) (n : Fin 3201) : inSlots (fun k => el (v k)) n = el (inSlots v n) := by
  unfold inSlots slots
  split_ifs
  exacts [el_slot _ _, el_slot _ _, el_slot _ _, rfl, rfl]
theorem exists_rows (c : Setting) (pub : Vec 5 Fp × Vec 6 Fp) : ∃ r, RowsAre c pub r := by
  let D : RowsOf 256 3 := ⟨fun g => (c.a.rows.1 (.digit g)).1, fun g k => c.a.mw ⟨3 * g + k, by omega⟩, 0,
    fun g => (c.a.rows.1 (.digit g)).2⟩
  let tie (n : Fin 3201) : Fp := if h : n.val < 2816 then Fin.append (slots pub.1) (slots pub.2) ⟨n, h⟩ else 0
  let T : RowsOf 1 3201 := ⟨fun _ => (c.a.rows.1 .test).1, fun _ n => inSlots c.a.test n - if c.first then tie n else 0,
    fun _ => tie, fun _ n => inSlots (c.a.rows.1 .test).2 n - el (tie n) * (c.a.rows.1 .test).1⟩
  let C : RowsOf 1 120 := ⟨fun _ => (c.a.rows.1 .cell).1, 0, 0, fun _ => (c.a.rows.1 .cell).2⟩
  let V : RowsOf 429 1 := ⟨fun j => (c.a.rows.2.2 j).1, fun j _ => if h : j.val < 3 then coords c.a.rows.2.1 ⟨j, h⟩ else 0, 0,
    fun j _ => (c.a.rows.2.2 j).2⟩
  obtain ⟨d, hd⟩ := exists_stores c.first D (by norm_num) (by norm_num)
  obtain ⟨t, ht⟩ := exists_stores c.first T (by norm_num) (by norm_num)
  obtain ⟨x, hx⟩ := exists_stores c.first C (by norm_num) (by norm_num)
  obtain ⟨v, hv⟩ := exists_stores c.first V (by norm_num) (by norm_num)
  refine ⟨⟨d, t, x, v⟩, ⟨D, hd, fun g => ⟨?_, fun k => ?_⟩, rfl⟩, ⟨T, ht, ?_⟩, ?_, ⟨C, hx, ?_⟩, V, hv, fun j => ?_, fun l => ?_⟩
  · exact Prod.ext rfl (funext fun k => by simp [RowsOf.share, RowsOf.held, D])
  · simp [RowsOf.held, D]
  · exact Prod.ext rfl (Prod.ext (funext fun n => by simp [RowsOf.held, T, el_inSlots]) (funext fun n => by simp [RowsOf.held, T]))
  · have h := ht.ties.upto
    refine Upto.below ⟨by simp [h.1], fun j _ => ?_⟩
    have lt : j.val < 1 * 3201 := by have := j.isLt; omega
    have e : (t.ties.val.take 2816)[j.val]! = t.ties.val[j.val]! := by
      rw [getElem!_pos _ _ (by simp [h.1]), getElem!_pos _ _ (by rw [h.1]; omega), List.getElem_take]
    rw [e]
    refine (h.2 ⟨j, lt⟩ lt).congr ?_
    have m : (Fin.modNat (⟨j, lt⟩ : Fin (1 * 3201))).val = j.val := Nat.mod_eq_of_lt (by omega)
    simp only [flat, T, tie, m, dif_pos j.isLt]
  · exact Prod.ext rfl (funext fun k => by simp [RowsOf.share, RowsOf.held, C])
  · simp [RowsOf.share, RowsOf.held, V]
  · simp [V]
end Refine.MoulinUnaided
