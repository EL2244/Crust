import Refine.GyreHelped.Proof.KeyShares
import Refine.GyreHelped.Proof.Pin
/-! # The key as signing sees it -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Refine.Mldsa (Poly SignedPoly Red AllRed AllUnder Under rq ri si r2 vq vi v2 centre1 norm1 IsMatrix)
open Fips204.Ntt (ntt intt elt)

theorem ite_spec {α : Type} {c : Prop} [Decidable c] {x y : Result α} {P : α → Prop} (h1 : c → x ⦃ P ⦄) (h2 : ¬ c → y ⦃ P ⦄) :
    (if c then x else y) ⦃ P ⦄ := by split; exacts [h1 ‹_›, h2 ‹_›]
theorem Row.at {a f} (h : Row a f) (j : Fin 256) : (rq a)[j.val]'j.isLt = f j := congrFun h.get j

/-! ## The public key -/
theorem toVec_rows {n : ℕ} {α : Type} (v : Vec n α) : Fips204.toVec (rows v) = v := funext fun i => by
  simp only [Fips204.toVec, rows, Fin.getElem_fin, Vector.getElem_ofFn]
  exact congrArg v (Fips204.Ntt.pair_div_mod i)
theorem rows_get {n : ℕ} {α : Type} (v : Vec n α) (i : Fin n) (j : Fin 256) : (rows v)[i][j] = elt v i j := by
  simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn]
/-- The high part of `t` as rows of integers. -/
def highRows (t : Vec 6 Fq) : Vector Fips204.R 6 := rows fun i => ((high t i).val : ℤ)
theorem encode_of (a : Rho × Mat) (t : Vec 6 Fq) : (PK.of a t).encode = Fips204.pkEncode Fips204.ml65 (ofFn a.1) (highRows t) := by
  have b : Fips204.bitlen (2 ^ (Fips204.bitlen (q - 1) - Fips204.d) - 1) = 10 := by decide +kernel
  rw [PK.encode_form, Fips204.pkEncode, ← Fips204.flatMap_bitPack 10 _ fun i => ((PK.of a t).t1 i).isLt, highRows, rows,
    Vector.toList_ofFn, List.ofFn_eq_map (f := fun i : Fin 6 => _), List.flatMap_map]
  refine congrArg _ (List.flatMap_congr fun i _ => ?_)
  rw [Fips204.simpleBitPack_eq _ _ fun j => by rw [b]; simp [elt], b]
  exact congrArg _ (funext fun j => by simp [elt, PK.of])
theorem decode_of (a : Rho × Mat) (t : Vec 6 Fq) : (PK.of a t).encode.length = 1952 ∧
    Fips204.pkDecode Fips204.ml65 (PK.of a t).encode = (ofFn a.1, highRows t) := by
  rw [encode_of]
  refine Fips204.pk_trip (p := Fips204.ml65) _ _ List.length_ofFn fun i j => ?_
  have := (high t (finProdFinEquiv (i, j))).isLt
  rw [highRows, rows_get, elt]
  omega
theorem toPK_of (a : Rho × Mat) (t : Vec 6 Fq) {A} (h : Fips204.toMat A = a.2) : Fips204.toPK (PK.of a t).encode A = PK.of a t := by
  have : (fun i : Fin 32 => (PK.of a t).encode.getD i 0) = a.1 := funext fun i => by
    rw [PK.encode_form, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
    rfl
  simp only [Fips204.toPK, this, (decode_of a t).2, h, highRows, toVec_rows, Int.toNat_natCast]
  exact congrArg _ (funext fun i => Fin.ext (Nat.mod_eq_of_lt (high _ i).isLt))
theorem high_val (r : Fq) : ((Fin.ofNat 1024 (((r.val : ℤ) - modpm r.val 8192) / 8192).toNat).val : ℤ) = (Fips204.power2Round r).1 := by
  have := Fips204.power2Round_spec r
  have e : (Fips204.power2Round r).1 = ((r.val : ℤ) - modpm r.val 8192) / 8192 := by rewrite [Fips204.power2Round_fun]; rfl
  simp only [Fin.val_ofNat, ← e]
  omega

theorem below_q_spec (v : Slice U32) : key.below_q v ⦃ b => b = true ↔ ∀ a ∈ v.val, a.val < q ⦄ := by
  unfold key.below_q key.below_q_loop
  refine spec_mono (all_loop _ (fun j => v.val[j]!.val < q) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < v.val.length := by simpa using hi
    simp only [key.below_q_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have := Mldsa.Q_val
    rw [getElem!_pos v.val _ hi, ← ha, q]
    exact ⟨_, rfl, by simp [nums, this]⟩
  · intro it it' x e
    simp [key.below_q_loop.body, e]
  · intro r h
    rw [h, and_iff_right rfl]
    refine ⟨fun h a ha => ?_, fun h j _ hj => h _ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      rw [← getElem!_pos]; exact h j (by simp) (by simpa using hj)
    · rw [getElem!_pos _ _ (by simpa using hj)]; exact List.getElem_mem _
theorem holds_exists {l : List U32} {n : ℕ} : (∃ x : Fin n → Fq, Holds l (ofFn x)) ↔ l.length = n ∧ ∀ a ∈ l, a.val < q := by
  refine ⟨fun ⟨x, h⟩ => ⟨h.len, fun a ha => ?_⟩, fun ⟨h1, h2⟩ => ⟨fun i => l[i.val]!.val, holds_ofFn h1 fun i => is_of_lt (h2 _ ?_)⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [← getElem!_pos]; exact (h.ofFn_get ⟨j, h.len ▸ hj⟩).lt
  · rw [getElem!_pos _ _ (h1 ▸ i.isLt)]; exact List.getElem_mem _

theorem new_rows {x : Vec 6 Fq} (t : Slice U32) (ht : Holds t.val (ofFn x)) (a b c) :
    key.Public.new_loop ⟨0#usize, 6#usize⟩ t a b c ⦃ r => ∀ i : Fin 6,
      (∀ j : Fin 256, (r.1.val[i.val]!).val[j.val]!.val = (elt (high x) i j).val) ∧ Row r.2.1.val[i.val]! (ntt (elt x i)) ∧
      Row r.2.2.val[i.val]! (ntt (elt (modq (low x)) i)) ⦄ := by
  unfold key.Public.new_loop
  refine index_loop _ (fun n (r : Array Poly 6#usize × Array Poly 6#usize × Array Poly 6#usize) => ∀ i : Fin 6, i.val < n →
    (∀ j : Fin 256, (r.1.val[i.val]!).val[j.val]!.val = (elt (high x) i j).val) ∧ Row r.2.1.val[i.val]! (ntt (elt x i)) ∧
      Row r.2.2.val[i.val]! (ntt (elt (modq (low x)) i))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, b, c⟩ hi e h
    have hi : i.val < 6 := hi
    simp only [key.Public.new_loop.body, e, bind_tc_ok]
    step with poly_of_spec t i ⟨i.val, hi⟩ ht rfl as ⟨w, hw⟩
    step with Mldsa.power2rounds_spec w hw.red as ⟨u, v, g1, g2, g3, g4⟩
    step as ⟨a1, e1⟩
    step with Mldsa.lifted_spec v (by have := Mldsa.q_val; omega) as ⟨z, g5, g6⟩
    have hz : Row z (elt (modq (low x)) ⟨i.val, hi⟩) := by
      refine row_of fun k => is_cast (g5 k k.isLt) ?_
      have := Mldsa.rq_getElem z k k.isLt
      rw [g6, g4, Fips204.toRq, Vector.getElem_map, Vector.getElem_map, hw.at] at this
      rewrite [Fips204.power2Round_fun] at this
      rewrite [low_fun]
      exact this.symm
    step as ⟨c1, e2⟩
    step as ⟨a2, back, e3, e4⟩
    have : a2 = z := by rw [e3]; simp [e2]
    step with ntt_row (this ▸ hz) as ⟨a3, g7⟩
    step as ⟨b1, e5⟩
    step as ⟨a4, back1, e6, e7⟩
    have : a4 = w := by rw [e6]; simp [e5]
    step with ntt_row (this ▸ hw) as ⟨a5, g8⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    simp only [e1, e4, e2, e7, e5, fun (w : Array Poly 6#usize) v j => Mldsa.set_get w i v j hi]
    by_cases c : k.val = i.val
    · obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext c
      simp only [if_true]
      refine ⟨fun j => ?_, g8, g7⟩
      have := Mldsa.ri_getElem u j j.isLt
      rw [g2, Vector.getElem_map, hw.at, ← high_val] at this
      symm
      rewrite [high_fun]
      exact_mod_cast this
    · simp only [if_neg c]
      exact h k (by omega)
  · rintro it it' ⟨a, b, c⟩ e h
    simp only [key.Public.new_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun i => h i i.isLt⟩

theorem nats_rows {n : ℕ} {l : List Poly} {v : Vec n ℕ} (hl : l.length = n)
    (h : ∀ (i : Fin n) (j : Fin 256), (l[i.val]!).val[j.val]!.val = elt v i j) : nats (l.flatMap (·.val)) = ofFn v := by
  induction l generalizing n with
  | nil => subst hl; simp [nats]
  | cons a l ih =>
    subst hl
    rw [List.flatMap_cons, nats_append, ih (v := fun i => v ⟨256 + i, by simp; omega⟩) rfl fun i j => by
      have := h i.succ j
      rw [Fin.val_succ, List.getElem!_cons_succ] at this
      rw [this]
      exact congrArg v (Fin.ext (by simp [pair_val]; ring))]
    refine List.ext_getElem (by simp only [List.length_append, nats_length, List.length_ofFn, List.length_cons]; simp; ring)
      fun i h1 h2 => ?_
    rw [List.getElem_ofFn]
    by_cases c : i < 256
    · rw [List.getElem_append_left (by simpa using c)]
      have := h 0 ⟨i, c⟩
      simp only [Fin.val_zero, List.getElem!_cons_zero] at this
      rw [← elt_eq v 0 ⟨i, c⟩ _ (by simp), ← this, getElem!_pos _ _ (by simpa using c)]
      simp [nats]
    · rw [List.getElem_append_right (by simpa using c), List.getElem_ofFn]
      exact congrArg v (Fin.ext (by simp; omega))

theorem makesPublic [Wide] : MakesPublic := by
  intro rho t kid shape
  have := Wide.max
  obtain ⟨n0, n1, n2, n3, n4, n5, hs⟩ : ∃ a b c d e f, shape.val = [a, b, c, d, e, f] := by
    have : shape.val.length = 6 := by simp
    match shape.val, this with
    | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  have bad : ¬ (t.val.length = 1536 ∧ (∀ a ∈ t.val, a.val < q) ∧ (1 ≤ n1.val ∧ n1.val ≤ n0.val ∧ n0.val ≤ 1024) ∧ 1 ≤ n4.val ∧
      n4.val ≤ n3.val + 1 ∧ 2 * (n3.val + n4.val - 1) < n2.val ∧ n2.val ≤ 128 ∧ n4.val ≤ n5.val ∧ n5.val ≤ 1024 ∧
      2 * n3.val + n4.val + n5.val - 2 < n2.val) →
      ¬ ∃ P : Setting, bytes rho.val = ofFn P.a.1 ∧ Holds t.val (ofFn P.t) ∧ nats shape.val = [P.N, P.T, P.m, P.h, P.k, P.level] ∧
        (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (ofFn P.a.1)).isSome := by
    rintro h ⟨P, _, h2, h3, _⟩
    simp only [hs, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h3
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h3
    rw [a0, a1, a2, a3, a4, a5] at h
    exact h ⟨h2.len, (holds_exists.1 ⟨_, h2⟩).2, P.signers, P.helpers⟩
  have m : key.MOST.val = 1024 := by simp [key.MOST]
  have m' : key.MOST_HELPERS.val = 128 := by simp [key.MOST_HELPERS]
  have m2 : key.N2.val = 1536 := by simp [key.N2]
  unfold key.Public.new
  step with Mldsa.read_spec shape 0#usize (by simp) as ⟨x0, e0⟩
  step with Mldsa.read_spec shape 1#usize (by simp) as ⟨x1, e1⟩
  step with Mldsa.read_spec shape 2#usize (by simp) as ⟨x2, e2⟩
  step with Mldsa.read_spec shape 3#usize (by simp) as ⟨x3, e3⟩
  step with Mldsa.read_spec shape 4#usize (by simp) as ⟨x4, e4⟩
  step with Mldsa.read_spec shape 5#usize (by simp) as ⟨x5, e5⟩
  rw [hs] at e0 e1 e2 e3 e4 e5
  obtain rfl : x0 = n0 := e0
  obtain rfl : x1 = n1 := e1
  obtain rfl : x2 = n2 := e2
  obtain rfl : x3 = n3 := e3
  obtain rfl : x4 = n4 := e4
  obtain rfl : x5 = n5 := e5
  refine ite_spec (fun _ => (spec_ok _).2 (bad fun ⟨_, _, _⟩ => by scalar_tac)) fun c0 => ?_
  have lt : t.val.length = 1536 := by scalar_tac
  step with below_q_spec t as ⟨b, hb⟩
  refine ite_spec (fun cb => ?_) fun c => (spec_ok _).2 (bad fun h => c (hb.2 h.2.1))
  iterate 8 refine ite_spec (fun _ => (spec_ok _).2 (bad fun ⟨_, _, _⟩ => by scalar_tac)) fun _ => ?_
  step as ⟨i1, h1⟩
  refine ite_spec (fun _ => (spec_ok _).2 (bad fun ⟨_, _, _⟩ => by scalar_tac)) fun _ => ?_
  refine ite_spec (fun _ => (spec_ok _).2 (bad fun ⟨_, _, _⟩ => by scalar_tac)) fun _ => ?_
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  refine ite_spec (fun _ => (spec_ok _).2 (bad fun ⟨_, _, _⟩ => by scalar_tac)) fun _ => ?_
  have good : (1 ≤ x1.val ∧ x1.val ≤ x0.val ∧ x0.val ≤ 1024) ∧ 1 ≤ x4.val ∧ x4.val ≤ x3.val + 1 ∧ 2 * (x3.val + x4.val - 1) < x2.val ∧
      x2.val ≤ 128 ∧ x4.val ≤ x5.val ∧ x5.val ≤ 1024 ∧ 2 * x3.val + x4.val + x5.val - 2 < x2.val := by scalar_tac
  obtain ⟨x, hx⟩ := (holds_exists (n := 6 * 256)).2 ⟨by omega, hb.1 cb⟩
  step with new_rows t hx as ⟨t1, th, t0h, g⟩
  have ks : key.SET = .MlDsa65 := by simp [key.SET]
  rw [ks]
  step as ⟨len, hl⟩
  have hl : len.val = 1952 := hl
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 len rfl as ⟨pk, _, lp⟩
  step as ⟨s, es⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have under : AllUnder 1024 s.val 6 := ⟨by simp [es], fun i hi j hj => by
    rw [es, to_slice_val, (g ⟨i, hi⟩).1 ⟨j, hj⟩]; exact Fin.isLt _⟩
  have er : ofFn (fixed 32 rho.val) = bytes rho.val := ofFn_fixed 32 _ (by simp)
  have ev : vi s.val 6 = highRows x := Vector.ext fun i hi => Vector.ext fun j hj => by
    rw [vi, Vector.getElem_ofFn, Mldsa.ri_getElem, es, to_slice_val, (g ⟨i, hi⟩).1 ⟨j, hj⟩]
    exact (rows_get (fun i => ((high x i).val : ℤ)) ⟨i, hi⟩ ⟨j, hj⟩).symm
  have lp : pk.slice.val.length = 1952 := lp.trans hl
  step with Mldsa.pk_encode_spec .MlDsa65 rho s pk.slice under lp.ge as ⟨s2, hw⟩
  have enc (A) : bytes s2.val = (PK.of (fixed 32 rho.val, A) x).encode := by
    have l := (decode_of (fixed 32 rho.val, A) x).1
    have e : Fips204.pkEncode (Mldsa.par .MlDsa65) (bytes rho.val) (vi s.val _) = (PK.of (fixed 32 rho.val, A) x).encode := by
      rw [encode_of, er, ← ev]; rfl
    rw [hw.1, e, l, List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by rw [bytes_length, lp]), List.append_nil]
  step with Mldsa.public_expand_spec .MlDsa65 _ as ⟨o, ho, hk⟩
  simp only [deref_val, vec_mk_val] at ho hk
  have dec : (Fips204.pkDecode (Mldsa.par .MlDsa65) (bytes s2.val)).1 = bytes rho.val := by
    rw [enc 0, ← er]; exact congrArg Prod.fst (decode_of _ x).2
  have l2 : s2.val.length = (Mldsa.par .MlDsa65).pkLen := by rw [← bytes_length, enc 0]; exact (decode_of _ x).1
  rw [dec, and_iff_right l2] at ho
  cases o with
  | none =>
    refine try_none rfl ((spec_ok _).2 fun ⟨P, g1, _, _, g4⟩ => ?_)
    rw [← g1] at g4
    exact absurd (ho.2 g4) (by simp)
  | some key =>
    refine try_some ?_
    obtain ⟨k1, k2⟩ := hk key rfl
    have ⟨A, a1, a2⟩ : ∃ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (bytes rho.val), IsMatrix key.a A := by
      have := k2.2.1
      rw [k1] at this
      rwa [dec] at this
    have tv : alloc.slice.Slice.to_vec core.clone.CloneU32 t ⦃ v => v.val = t.val ⦄ := by
      obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 t fun _ _ => rfl)
      simp [e]
    step with tv as ⟨v, hv⟩
    refine ⟨⟨(fixed 32 rho.val, Fips204.toMat A), x, bytes kid.val, _, _, _, _, _, _, by simp, good.1, good.2⟩,
      ⟨er.symm, hv ▸ hx, nats_rows (v := fun i => (high x i).val) (by simp) fun i j => (g i).1 j, enc _, k1, ?_,
        ⟨A, er ▸ a1, a2, rfl⟩, rfl, rfl, forall₂_finRange.2 ⟨by simp, fun i => (g i).2.1⟩,
        forall₂_finRange.2 ⟨by simp, fun i => (g i).2.2⟩⟩, hv, hs⟩
    exact enc (Fips204.toMat A) ▸ k2

/-! ## Lasting keys -/
theorem holdsF_exists {l : List (Array U32 11#usize)} {n : ℕ} :
    (∃ y : Fin n → F11, HoldsF l (ofFn y)) ↔ l.length = n ∧ ∀ j < l.length, ∀ a ∈ (l[j]!).val, a.val < q := by
  refine ⟨fun ⟨y, h⟩ => ⟨h.len, fun j hj => (holds_exists.1 ⟨_, h.ofFn_get ⟨j, h.len ▸ hj⟩⟩).2⟩, fun ⟨h1, h2⟩ => ?_⟩
  choose c hc using fun j : Fin n => (holds_exists (n := 11)).2 ⟨by simp, h2 j (h1 ▸ j.isLt)⟩
  exact ⟨fun j => elem (c j), holdsF_ofFn h1 fun j => isF_elem (hc j)⟩
theorem elements_fit_spec (v : Slice (extension.Ext 11#usize)) (n : Usize) :
    key.elements_fit v n ⦃ b => b = true ↔ ∃ y : Fin n.val → F11, HoldsF v.val (ofFn y) ⦄ := by
  unfold key.elements_fit key.elements_fit_loop
  refine spec_mono (all_loop _ (fun j => ∀ a ∈ (v.val[j]!).val, a.val < q) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < v.val.length := by simpa using hi
    simp only [key.elements_fit_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    step with below_q_spec s as ⟨b, hb⟩
    rw [getElem!_pos v.val _ hi, ← ha]
    rw [hs, to_slice_val] at hb
    rw [← hb]
    simp
  · intro it it' x e
    simp [key.elements_fit_loop.body, e]
  · intro r h
    rw [h, holdsF_exists]
    simp [nums]
theorem rows_exist {l : List (alloc.vec.Vec (extension.Ext 11#usize))} {N n : ℕ} :
    (∃ y : Fin N → Fin n → F11, List.Forall₂ (fun v i => HoldsF v.val (ofFn (y i))) l (List.finRange N)) ↔
      l.length = N ∧ ∀ j < l.length, ∃ y : Fin n → F11, HoldsF (l[j]!).val (ofFn y) := by
  simp only [forall₂_finRange]
  refine ⟨fun ⟨y, h1, h2⟩ => ⟨h1, fun j hj => ⟨_, h2 ⟨j, h1 ▸ hj⟩⟩⟩, fun ⟨h1, h2⟩ => ?_⟩
  choose y hy using fun j : Fin N => h2 j (h1 ▸ j.isLt)
  exact ⟨y, h1, hy⟩
theorem strings_exist {m : Usize} {l : List (Array U8 m)} {n : ℕ} : (∃ y : Fin n → Bytes, Strings l (ofFn y)) ↔ l.length = n := by
  refine ⟨fun ⟨y, h⟩ => by simpa only [List.length_map, List.length_ofFn] using congrArg List.length h, ?_⟩
  rintro rfl
  exact ⟨fun i => bytes l[i].val, by rw [Strings, ← List.ofFn_getElem_eq_map]; rfl⟩
theorem fit_loop (body) (l : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) (n : Usize) (s : Bool)
    (hb : ∀ it x, body (it, x) = (do
      let (o, iter1) ← nextOf it
      match o with
      | none => ok (done x)
      | some i =>
        let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) l i
        let b ← key.elements_fit v.deref n
        ok (cont (iter1, x && b)))) :
    loop body (⟨0#usize, l.len⟩, s) ⦃ r => r = true ↔ s = true ∧ ∀ j < l.val.length, ∃ y : Fin n.val → F11,
      HoldsF (l.val[j]!).val (ofFn y) ⦄ := by
  refine spec_mono (all_loop _ (fun j => ∃ y : Fin n.val → F11, HoldsF (l.val[j]!).val (ofFn y)) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [hb, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with elements_fit_spec a.deref n as ⟨b, hb⟩
    rw [getElem!_pos l.val _ hi, ← ha, ← deref_val, ← hb]
    cases b <;> simp
  · intro it it' x e
    simp [hb, e]
  · intro r h
    rw [h]
    simp

theorem makesKeys : MakesKeys := by
  intro P p hp
  obtain ⟨z1, _, z3, _⟩ := hp.sizes
  have n1 : key.N1.val = 1280 := by simp [key.N1]
  have vl : key.V_LEN.val = 284 := by simp [key.V_LEN]
  refine ⟨fun me s1 sigma k holders helpers => ?_, fun me k holders peers => ?_⟩
  · unfold key.HolderKey.new
    refine spec_bind (Pₘ := fun b => b = true ↔ me.val < P.N ∧ s1.val.length = 1280 ∧ sigma.val.length = P.N) ?_ fun b1 h1 => ?_
    · simp only [nums, z1, n1]
      split_ifs <;> simp_all [nums]
    refine spec_bind (Pₘ := fun b => b = true ↔ b1 = true ∧ holders.val.length = P.N ∧ helpers.val.length = P.m) ?_ fun b2 h2 => ?_
    · simp only [nums, z1, z3]
      split_ifs <;> simp_all [nums]
    step with below_q_spec as ⟨c1, hc1⟩
    step with elements_fit_spec as ⟨c2, hc2⟩
    rw [deref_val] at hc1 hc2
    rw [vl] at hc2
    refine spec_bind (fit_loop _ sigma 256#usize (c1 && c2) fun _ _ => rfl) fun b4 h4 => ?_
    have : (b2 = true ∧ b4 = true) ↔ ∃ y : HolderKey P, IsHolderKey ⟨me, p.kid, s1, sigma, k, holders, helpers, pinOf p⟩ y := by
      rw [h4, h2, h1, Bool.and_eq_true, hc1, hc2]
      refine ⟨fun ⟨⟨⟨a, l, d⟩, e, f⟩, ⟨t, y2, c⟩, g⟩ => ?_, fun ⟨y, a, b, c, d, e, f, _, _⟩ => ?_⟩
      · obtain ⟨y3, g⟩ := rows_exist.2 ⟨d, g⟩
        obtain ⟨y4, e⟩ := strings_exist.2 e
        obtain ⟨y5, f⟩ := strings_exist.2 f
        obtain ⟨y1, b⟩ := (holds_exists (n := 5 * 256)).2 ⟨l, t⟩
        exact ⟨⟨⟨_, a⟩, y1, y3, y2, y4, y5⟩, rfl, b, g, c, e, f, hp.kid, hp.pin⟩
      · have := rows_exist.1 ⟨_, c⟩
        have s := holds_exists.1 ⟨_, b⟩
        exact ⟨⟨⟨a ▸ y.me.isLt, s.1, this.1⟩, strings_exist.1 ⟨_, e⟩, strings_exist.1 ⟨_, f⟩⟩, ⟨s.2, _, d⟩, this.2⟩
    rw [← this, pin_of]
    cases b2 <;> cases b4 <;> simp [ct.open]
  · unfold key.HelperKey.new
    refine spec_bind (Pₘ := fun b => b = true ↔ me.val < P.m ∧ k.val.length = P.N ∧ holders.val.length = P.N) ?_ fun b1 h1 => ?_
    · simp only [nums, z1, z3]
      split_ifs <;> simp_all [nums]
    refine spec_bind (Pₘ := fun b => b = true ↔ b1 = true ∧ peers.val.length = P.m) ?_ fun b2 h2 => ?_
    · cases b1 <;> simp [nums, z3]
    refine spec_bind (fit_loop _ k key.V_LEN true fun _ _ => rfl) fun b4 h4 => ?_
    have : (b2 = true ∧ b4 = true) ↔ ∃ y : HelperKey P, IsHelperKey ⟨me, p.kid, k, holders, peers, pinOf p⟩ y := by
      rw [h4, h2, h1, vl, and_iff_right rfl]
      refine ⟨fun ⟨⟨⟨a, d, e⟩, f⟩, g⟩ => ?_, fun ⟨y, a, c, e, f, _, _⟩ => ?_⟩
      · obtain ⟨y3, g⟩ := rows_exist.2 ⟨d, g⟩
        obtain ⟨y4, e⟩ := strings_exist.2 e
        obtain ⟨y5, f⟩ := strings_exist.2 f
        exact ⟨⟨⟨_, a⟩, y3, y4, y5⟩, rfl, g, e, f, hp.kid, hp.pin⟩
      · have := rows_exist.1 ⟨_, c⟩
        exact ⟨⟨⟨a ▸ y.me.isLt, this.1, strings_exist.1 ⟨_, e⟩⟩, strings_exist.1 ⟨_, f⟩⟩, this.2⟩
    rw [← this, pin_of]
    cases b2 <;> cases b4 <;> simp [ct.open]
theorem copy_eq (x : key.HelperKey) : x.copy = ok x := by
  have : key.HelperKey.copy_loop ⟨0#usize, x.k.len⟩ x.k (alloc.vec.Vec.with_capacity _ x.k.len) ⦃ r => r = x.k ⦄ := by
    unfold key.HelperKey.copy_loop
    refine spec_mono (push_loop _ (fun j v => v = x.k.val[j]!) _ _ rfl ?_ ?_) ?_
    · intro i it it' z hi e hz
      have hi : i.val < x.k.val.length := by simpa using hi
      have := x.k.slice.property
      simp only [key.HelperKey.copy_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      rw [clone_vec _ fun _ => rfl, bind_tc_ok]
      step as ⟨b, hb⟩
      exact ⟨a, b, by rw [ha, getElem!_pos x.k.val _ hi], hb, rfl⟩
    · intro it it' z e
      simp [key.HelperKey.copy_loop.body, e]
    · rintro r ⟨h1, h2⟩
      have h1 : r.val.length = x.k.val.length := by simpa using h1
      refine alloc.vec.Vec.ext _ _ (List.ext_getElem h1 fun i g1 g2 => ?_)
      rw [← getElem!_pos, ← getElem!_pos]
      exact h2 i (by simpa using g2)
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this
  simp only [key.HelperKey.copy, e, clone_vec (core.clone.CloneArray 32#usize core.clone.CloneU8) array_clone, pin_copy, bind_tc_ok]
theorem getters : Getters := by
  refine ⟨fun P p ctx m hp => spec_mono (Mldsa.mu_spec _ ctx m) fun r ⟨h1, h2⟩ => ?_,
    fun p => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun x => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun x => ⟨copy_eq x, rfl, rfl, rfl, rfl⟩⟩
  cases r with
  | none => rw [if_neg fun h => by simpa using h1.2 h]; rfl
  | some mu =>
    rw [if_pos (h1.1 rfl), Option.map_some, h2 mu rfl, hp.stock.2.2.2.2, Setting.mu, H, Fips204.take_out _ (by decide),
      Fips204.take_out _ (by decide)]
    rfl
end Refine.GyreHelped
