import Refine.MoulinUnaided.Proof.CoreStream
import Refine.MoulinUnaided.Proof.Bytes
import Fips204.Proof.Transform
import Fips204.Statement.Model
/-! # Matrix::expand computes ExpandA of FIPS 204 -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_core Finset

/-- The values that RejNTTPoly keeps among the first n triples of bytes. -/
def keptQ (f : Xof) (n : ℕ) : List Fq :=
  (List.range n).filterMap fun t => Fips204.coeffFromThreeBytes (f (3 * t)) (f (3 * t + 1)) (f (3 * t + 2))
theorem coeff_eq (f : Xof) (t : ℕ) : Fips204.coeffFromThreeBytes (f (3 * t)) (f (3 * t + 1)) (f (3 * t + 2)) =
    if Wire.word (Wire.bitsOf q) f t < q then some ((Wire.word (Wire.bitsOf q) f t : ℕ) : Fq) else none := by
  have e : Wire.word (Wire.bitsOf q) f t = 2 ^ 16 * (if (f (3 * t + 2)).val > 127 then (f (3 * t + 2)).val - 128
      else (f (3 * t + 2)).val) + 2 ^ 8 * (f (3 * t + 1)).val + (f (3 * t)).val := by
    have := (f (3 * t)).2; have := (f (3 * t + 1)).2; have := (f (3 * t + 2)).2
    rw [Wire.bitsOf_q]
    show Nat.ofDigits 256 [(f (3 * t + 0)).val, (f (3 * t + 1)).val, (f (3 * t + 2)).val] % 2 ^ 23 = _
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.add_zero]
    split_ifs <;> omega
  rw [e]; exact Fips204.coeffFromThreeBytes_form ..
theorem keptQ_succ (f : Xof) (n : ℕ) : keptQ f (n + 1) =
    keptQ f n ++ if Wire.word (Wire.bitsOf q) f n < q then [((Wire.word (Wire.bitsOf q) f n : ℕ) : Fq)] else [] := by
  rw [keptQ, List.range_succ, List.filterMap_append, List.filterMap_cons, coeff_eq]
  split_ifs <;> rfl
theorem keptQ_prefix (f : Xof) {n m : ℕ} (h : n ≤ m) : keptQ f n <+: keptQ f m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [keptQ_succ]; exact ih.trans (List.prefix_append ..)
theorem keptQ_skip (f : Xof) (n : ℕ) : ∀ d, (∀ k < d, ¬ Wire.word (Wire.bitsOf q) f (n + k) < q) → keptQ f (n + d) = keptQ f n
  | 0, _ => rfl
  | d + 1, h => by
    rw [← Nat.add_assoc, keptQ_succ, if_neg (h d d.lt_succ_self), List.append_nil,
      keptQ_skip f n d fun k hk => h k (hk.trans d.lt_succ_self)]
theorem word_past (f : Xof) (n i : ℕ) :
    Wire.word (Wire.bitsOf q) (f.past (3 * n)) i = Wire.word (Wire.bitsOf q) f (n + i) := by
  rw [Wire.bitsOf_q]
  exact congrArg (fun l => Nat.ofDigits 256 l % 2 ^ 23) (congrArg List.ofFn (funext fun b =>
    congrArg (fun j => (f j).val) (show 3 * n + (3 * i + b.val) = 3 * (n + i) + b.val by omega)))
/-- One draw gives the next kept value, if the first b triples hold one more. -/
theorem next_kept {f : Xof} {n b : ℕ} (hb : b ≤ 2 ^ 20) (more : (keptQ f n).length < (keptQ f b).length) :
    n + wordsRead q (f.past (3 * n)) ≤ b ∧
      keptQ f (n + wordsRead q (f.past (3 * n))) = keptQ f n ++ [drawn q (f.past (3 * n))] := by
  have nb : n ≤ b := not_lt.1 fun c => (keptQ_prefix f c.le).length_le.not_gt more
  have ex : ∃ i, n + i < b ∧ Wire.word (Wire.bitsOf q) f (n + i) < q := by
    by_contra c
    have := keptQ_skip f n (b - n) fun k hk lt => c ⟨k, by omega, lt⟩
    rw [Nat.add_sub_cancel' nb] at this
    rw [this] at more; omega
  classical
  obtain ⟨lo, lt⟩ := Nat.find_spec ex
  have ge (k) (hk : k < Nat.find ex) : ¬ Wire.word (Wire.bitsOf q) f (n + k) < q := fun c =>
    Nat.find_min ex hk ⟨by omega, c⟩
  have big : 2 ^ 20 < Usize.max := by scalar_tac
  obtain ⟨e1, e2⟩ := drawn_of_first (f := f.past (3 * n)) (i := Nat.find ex) (by omega) (word_past .. ▸ lt)
    fun k hk => word_past .. ▸ ge k hk
  rw [e1, e2, word_past, ← Nat.add_assoc, keptQ_succ, if_pos lt, keptQ_skip f n _ ge]
  exact ⟨by omega, rfl⟩

variable [X : moulin_unaided.Ext]
theorem element_kept (rho : Array U8 32#usize) (e : Usize) (he : e.val < 30) {b : ℕ} (hb : b ≤ 2 ^ 20)
    {x : Fin (6 * 5 * 256) → Fq} {f : Xof}
    (hf : f = X.shake128 (bytes rho.val ++ Fips204.integerToBytes (e.val % 5) 1 ++ Fips204.integerToBytes (e.val / 5) 1))
    (full : 256 ≤ (keptQ f b).length)
    (hx : ∀ k (h : k < 256), x ⟨256 * e.val + k, by omega⟩ = (keptQ f b).getD k default)
    {v : alloc.vec.Vec U32} (hv : Upto Word (256 * e.val) v.val x) :
    fips.Matrix.element rho e v ⦃ r => Upto Word (256 * (e.val + 1)) r.val x ⦄ := by
  have l5 : fips.L.val = 5 := by unfold fips.L; rfl
  have big : 2 ^ 20 < Usize.max := by scalar_tac
  unfold fips.Matrix.element fips.Matrix.element_loop
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  rw [l5] at ei ej
  have cast (i : Usize) : byte (UScalar.cast .U8 i) = .ofNat 256 i.val := Fin.ext (UScalar.cast_val_eq ..)
  refine spec_bind (Pₘ := fun s => Yields s f) ((spec_ok _).2 ?_) fun s hs => ?_
  · convert yields_opened 168#usize (by decide) f using 2
    rw [hf]; simp [parts, cast, ei, ej, Fips204.integerToBytes, bytes]
  refine range_loop _ 256 (fun k (st : alloc.vec.Vec U32 × hash.Stream) => Upto Word (256 * e.val + k) st.1.val x ∧
    ∃ n, (keptQ f n).length = k ∧ Yields st.2 (f.past (3 * n))) _ _ _ (by unfold fips.N; rfl) (by simp)
    ⟨hv, 0, rfl, by convert hs using 1; exact funext fun n => congrArg f (Nat.zero_add n)⟩ ?_ ?_
  · rintro k it it' ⟨v, s⟩ hk en ⟨h1, n, len, h2⟩
    simp only [fips.Matrix.element_loop.body, en, bind_tc_ok]
    obtain ⟨le, next⟩ := next_kept (f := f) (n := n) hb (by omega)
    refine spec_bind (value_q h2) ?_
    rintro ⟨y, s1⟩ ⟨e1, e3⟩
    refine spec_bind (alloc.vec.Vec.push_spec v y (by have := h1.1; dsimp only at this; omega)) fun v1 e4 => ?_
    refine (spec_ok _).2 ⟨_, rfl, e4 ▸ h1.push (by omega) (e1.congr ?_), _, by rw [next, List.length_append, len]; rfl, ?_⟩
    · obtain ⟨rest, er⟩ := keptQ_prefix f le
      rw [hx k hk, ← er, next, List.append_assoc, List.getD_append_right _ _ _ _ len.le, len, Nat.sub_self]; rfl
    · convert e3 using 1
      exact funext fun m => congrArg f (show 3 * (n + _) + m = 3 * n + (3 * _ + m) by omega)
  · rintro it ⟨v, s⟩ en ⟨h1, -⟩
    simp only [fips.Matrix.element_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, h1⟩

theorem expand_gives {rho A} (h : Expands rho A) : fips.Matrix.expand (arr 32#usize rho) ⦃ m => MatrixIs m rho A ⦄ := by
  obtain ⟨b, hb, M, hM, rfl⟩ := h
  have hr : bytes (arr 32#usize rho).val = List.ofFn rho := by
    simp [arr, bytes, unbytes, Function.comp_def, -List.ofFn_succ]; rfl
  have k6 : fips.K.val = 6 := by unfold fips.K; rfl
  have l5 : fips.L.val = 5 := by unfold fips.L; rfl
  have n256 : fips.N.val = 256 := by unfold fips.N; rfl
  unfold fips.Matrix.expand fips.Matrix.expand_loop
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (range_loop _ 30 (fun e (v : alloc.vec.Vec U32) => Upto Word (256 * e) v.val
    (flat (flat fun r c (i : Fin 256) => ∑ u, Fips204.toMat M r c u * root i ^ u.val))) (fun v => Below q v.val
    (flat (flat fun r c (i : Fin 256) => ∑ u, Fips204.toMat M r c u * root i ^ u.val))) _ _
    (by rw [e2, k6, l5]) (by simp) Upto.nil ?_ ?_) fun v hv => (spec_ok _).2 ⟨?_, hv⟩
  · rintro e it it' v he en hv
    simp only [fips.Matrix.expand_loop.body, en, bind_tc_ok]
    let r : Fin 6 := ⟨e.val / 5, by omega⟩
    let s : Fin 5 := ⟨e.val % 5, by omega⟩
    have one := (Fips204.every_eq_some _ _).1 ((Fips204.every_eq_some _ _).1 hM r) s
    rw [Fips204.rejNTTPoly, Fips204.first256, ← hr] at one
    split_ifs at one with full
    refine spec_bind (element_kept _ e he hb rfl full (fun k hk => ?_) hv) fun v1 h1 => (spec_ok _).2 ⟨v1, rfl, h1⟩
    have d : (⟨256 * e.val + k, by omega⟩ : Fin (6 * 5 * 256)).divNat = ⟨e.val, he⟩ := Fin.ext (by simp; omega)
    have m : (⟨256 * e.val + k, by omega⟩ : Fin (6 * 5 * 256)).modNat = ⟨k, hk⟩ := Fin.ext (by simp; omega)
    rw [flat, d, m, flat]
    refine ((Fips204.ntt_eval (Fips204.intt M[r][s]) ⟨k, hk⟩).symm.trans ?_)
    rw [Fips204.ntt_intt, ← Option.some.inj one]
    simp [keptQ]; rfl
  · rintro it v en hv
    simp only [fips.Matrix.expand_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv.below⟩
  · exact funext fun i => by rw [Rust.fixed, hr, fix, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
end Refine.MoulinUnaided
