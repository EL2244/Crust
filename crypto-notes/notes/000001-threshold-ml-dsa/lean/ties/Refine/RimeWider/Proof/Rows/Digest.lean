import Refine.RimeWider.Proof.Rows.Calls
/-! # The digest of a row -/
noncomputable section
namespace Refine.RimeWider.Rows
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (read_spec Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

/-- The bytes of a list of numbers, eight for each, mod 2^64. -/
def eights (l : List ℤ) : Bytes := l.flatMap fun x => le 8 (x % 2 ^ 64).toNat
theorem eights_append (a b : List ℤ) : eights (a ++ b) = eights a ++ eights b := List.flatMap_append
theorem eights_length (l : List ℤ) : (eights l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [eights, List.flatMap_cons, List.length_append, le_length, ← eights, ih, List.length_cons]; omega
/-- The vector holds the bytes a and then the numbers l. -/
def Has (v : alloc.vec.Vec U8) (a : Bytes) (l : List ℤ) : Prop := bytes v.val = a ++ eights l
theorem put64_spec {out : alloc.vec.Vec U8} {a : Bytes} {l : List ℤ} (h : Has out a l) (ha : a.length + 8 * l.length < 2 ^ 20) (v : U64)
    (z : ℤ) (hz : v.val = (z % 2 ^ 64).toNat) : params.put out v ⦃ r => Has r a (l ++ [z]) ⦄ := by
  have len : out.val.length = a.length + 8 * l.length := by rw [← bytes_length, h, List.length_append, eights_length]
  unfold params.put
  simp only [lift, bind_tc_ok]
  refine spec_mono (extend_spec _ _ (by simp; scalar_tac)) fun r hr => ?_
  rw [Has, hr, bytes_append, h, eights_append, List.append_assoc, Array.val_to_slice, u64_to_le, hz]
  simp [eights]
theorem word_mod (v : U64) : v.val = (((v.val : ℕ) : ℤ) % 2 ^ 64).toNat := by
  have : v.val < 2 ^ 64 := v.hBounds
  omega
theorem put_word {out : alloc.vec.Vec U8} {a : Bytes} {l : List ℤ} (h : Has out a l) (ha : a.length + 8 * l.length < 2 ^ 20) (v : U64)
    {n : ℕ} (hn : v.val = n) : params.put out v ⦃ r => Has r a (l ++ [(n : ℤ)]) ⦄ := put64_spec h ha v n (hn ▸ word_mod v)
theorem put_signed {out : alloc.vec.Vec U8} {a : Bytes} {l : List ℤ} (h : Has out a l) (ha : a.length + 8 * l.length < 2 ^ 20) (v : I64)
    {z : ℤ} (hz : v.val = z) : params.put out (IScalar.hcast .U64 v) ⦃ r => Has r a (l ++ [z]) ⦄ :=
  put64_spec h ha _ z (hz ▸ IScalar.hcast_val_eq _ v)
theorem wide_size (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (x.hBounds.trans_le (Nat.pow_le_pow_right (by omega) ?_))
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
/-- The four numbers of two variances. -/
def four (v : (ℕ × ℕ) × (ℕ × ℕ)) : List ℤ := [v.1.1, v.1.2, v.2.1, v.2.2]
theorem put_variances_spec {out : alloc.vec.Vec U8} {a : Bytes} {l : List ℤ} (h : Has out a l) (ha : a.length + 8 * l.length < 2 ^ 19)
    (v : Array (U64 × U64) 2#usize) : params.put_variances out v ⦃ r => Has r a (l ++ four (variances v)) ⦄ := by
  unfold params.put_variances
  refine spec_bind (read_spec v _ (by simp)) ?_
  rintro ⟨x, _⟩ e0
  refine spec_bind (put_word h (by omega) x (n := (variances v).1.1) (congrArg (·.1.val) e0)) fun o1 h1 => ?_
  refine spec_bind (read_spec v _ (by simp)) ?_
  rintro ⟨_, y⟩ e1
  refine spec_bind (put_word h1 (by simp; omega) y (n := (variances v).1.2) (congrArg (·.2.val) e1)) fun o2 h2 => ?_
  refine spec_bind (read_spec v _ (by simp)) ?_
  rintro ⟨z, _⟩ e2
  refine spec_bind (put_word h2 (by simp; omega) z (n := (variances v).2.1) (congrArg (·.1.val) e2)) fun o3 h3 => ?_
  refine spec_bind (read_spec v _ (by simp)) ?_
  rintro ⟨_, w⟩ e3
  refine spec_mono (put_word h3 (by simp; omega) w (n := (variances v).2.2) (congrArg (·.2.val) e3)) fun o4 h4 => ?_
  simpa [four] using h4
theorem put_table_spec {out : alloc.vec.Vec U8} {a : Bytes} {l : List ℤ} (h : Has out a l) (table : Slice U64)
    (ha : a.length + 8 * (l.length + table.val.length) < 2 ^ 20) :
    params.put_table out table ⦃ r => Has r a (l ++ (nats table.val).map Int.ofNat) ⦄ := by
  unfold params.put_table params.put_table_loop
  refine index_loop _ (fun k r => Has r a (l ++ ((nats table.val).take k).map Int.ofNat)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < table.val.length := by simpa using hi
    unfold params.put_table_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨v, hv⟩
    refine spec_bind (put_word hr (by simp; omega) v rfl) fun r' hr' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, ← List.append_assoc]
    simpa [nats, hv] using hr'
  · intro it it' r e hr
    unfold params.put_table_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hr⟩
theorem put_sizes_spec {out : alloc.vec.Vec U8} {a : Bytes} {l : List ℤ} (h : Has out a l) (ha : a.length + 8 * l.length < 2 ^ 18)
    (v : alloc.vec.Vec params.Size) {y : params.Size} (ev : v.val = [y]) : params.put_sizes out v.deref
      ⦃ r => Has r a (l ++ ([(y.size.val : ℤ), y.count.val] ++ four (variances y.noise))) ⦄ := by
  have len : v.deref.val.length = 1 := by simp [alloc.vec.Vec.deref, ev]
  unfold params.put_sizes params.put_sizes_loop
  refine index_loop _ (fun k r => Has r a (l ++ if k = 0 then [] else [(y.size.val : ℤ), y.count.val] ++ four (variances y.noise)))
    _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < v.deref.val.length := by simpa using hi
    rw [if_pos (by omega), List.append_nil] at hr
    unfold params.put_sizes_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (one_index v ev i hi) fun s hs => ?_
    refine spec_bind (put_word hr (by omega) _ (n := y.size.val) (by simp [hs])) fun o1 h1 => ?_
    refine spec_bind (one_index v ev i hi) fun s1 hs1 => ?_
    refine spec_bind (put_word h1 (by simp; omega) _ (n := y.count.val) (by rw [wide_size, hs1])) fun o2 h2 => ?_
    refine spec_bind (one_index v ev i hi) fun s2 hs2 => ?_
    refine spec_bind (put_variances_spec h2 (by simp; omega) _) fun o3 h3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [hs2] using h3
  · intro it it' r e hr
    unfold params.put_sizes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg (by simp [ev])] at hr⟩
theorem table_short {ρ : Row} (h : ρ ∈ rows) {b d m tab} (e : ρ.test = .matched b d m tab) : tab.length ≤ 402 := by
  have key : ∀ ρ ∈ rows, (match ρ.test with | .matched _ _ _ tab => tab.length | .own .. => 0) ≤ 402 := by decide +kernel
  simpa [e] using key ρ h

variable {x : params.Row} {ρ : Row} (h : IsRow x ρ)
include h
theorem put_estimates_spec {out : alloc.vec.Vec U8} {a : Bytes} {l : List ℤ} (ho : Has out a l) (ha : a.length + 8 * l.length < 2 ^ 17) :
    params.put_estimates out x.estimates ⦃ r => Has r a (l ++ match ρ.estimates with
      | .weighed β₀ β₁ β₂ => [(1 : ℤ), ρ.s, β₀, β₁, β₂]
      | .family count => [(2 : ℤ), 24, ρ.s, count] ++ four ρ.noise) ⦄ := by
  have he := h.estimates
  unfold params.put_estimates
  generalize x.estimates = u at he
  generalize ρ.estimates = v at he
  cases u <;> cases v <;> try exact he.elim
  next s β β₀ β₁ β₂ =>
    obtain ⟨es, eb⟩ := he
    have get (j : ℕ) (hj : j < 3) : (β.val[j]!).val = [(β₀ : ℤ), β₁, β₂][j]! := by
      have := β.property
      rw [← eb, ints, getElem!_pos β.val j (by simp; omega), getElem!_pos _ j (by simp; omega), List.getElem_map]
    simp only [lift, bind_tc_ok]
    refine spec_bind (put_word ho (by omega) _ (n := 1) rfl) fun o1 h1 => ?_
    refine spec_bind (put_word h1 (by simp; omega) _ (n := ρ.s) (by simp [es])) fun o2 h2 => ?_
    refine spec_bind (read_spec β _ (by simp)) fun y0 e0 => ?_
    refine spec_bind (put_signed h2 (by simp; omega) y0 (z := β₀) (e0 ▸ get 0 (by omega))) fun o3 h3 => ?_
    refine spec_bind (read_spec β _ (by simp)) fun y1 e1 => ?_
    refine spec_bind (put_signed h3 (by simp; omega) y1 (z := β₁) (e1 ▸ get 1 (by omega))) fun o4 h4 => ?_
    refine spec_bind (read_spec β _ (by simp)) fun y2 e2 => ?_
    refine spec_mono (put_signed h4 (by simp; omega) y2 (z := β₂) (e2 ▸ get 2 (by omega))) fun o5 h5 => ?_
    simpa using h5
  next v f count =>
    obtain ⟨ef, y, ev, e1, e2, e3⟩ := he
    simp only [lift, bind_tc_ok]
    refine spec_bind (put_word ho (by omega) _ (n := 2) rfl) fun o1 h1 => ?_
    refine spec_bind (put_word h1 (by simp; omega) _ (n := 24) (by simp [ef])) fun o2 h2 => ?_
    refine spec_mono (put_sizes_spec h2 (by simp; omega) v ev) fun o3 h3 => ?_
    simpa [e1, e2, e3] using h3
theorem put_test_spec {out : alloc.vec.Vec U8} {a : Bytes} {l : List ℤ} (ho : Has out a l) (ha : a.length + 8 * l.length < 2 ^ 17) :
    params.put_test out x.test ⦃ r => Has r a (l ++ match ρ.test with
      | .matched b d m tab => [(1 : ℤ), b, d, m] ++ tab.map Int.ofNat
      | .own lnMZ nom tilt off nb => [(2 : ℤ), lnMZ, nom, tilt, off, nb]) ⦄ := by
  have he := h.test
  have short := @table_short ρ h.listed
  unfold params.put_test
  generalize x.test = u at he
  generalize ρ.test = v at he short
  cases u <;> cases v <;> try exact he.elim
  next b d m tab b' d' m' tab' =>
    obtain ⟨e1, e2, e3, e4⟩ := he
    have len : tab.deref.val.length ≤ 402 := by
      have := short rfl
      rw [← e4, nats_length] at this
      simpa [alloc.vec.Vec.deref] using this
    simp only
    refine spec_bind (put_word ho (by omega) _ (n := 1) rfl) fun o1 h1 => ?_
    refine spec_bind (put_word h1 (by simp; omega) _ e1) fun o2 h2 => ?_
    refine spec_bind (put_word h2 (by simp; omega) _ e2) fun o3 h3 => ?_
    refine spec_bind (put_word h3 (by simp; omega) _ e3) fun o4 h4 => ?_
    refine spec_mono (put_table_spec h4 _ (by simp only [List.length_append, List.length_singleton]; omega)) fun o5 h5 => ?_
    simpa [alloc.vec.Vec.deref, e4] using h5
  next z nom tilt off nb z' nom' tilt' off' nb' =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := he
    simp only [lift, bind_tc_ok]
    refine spec_bind (put_word ho (by omega) _ (n := 2) rfl) fun o1 h1 => ?_
    refine spec_bind (put_word h1 (by simp; omega) _ e1) fun o2 h2 => ?_
    refine spec_bind (put_word h2 (by simp; omega) _ e2) fun o3 h3 => ?_
    refine spec_bind (put_signed h3 (by simp; omega) _ e3) fun o4 h4 => ?_
    refine spec_bind (put_signed h4 (by simp; omega) _ e4) fun o5 h5 => ?_
    refine spec_mono (put_word h5 (by simp; omega) _ (n := nb') (by simp [e5])) fun o6 h6 => ?_
    simpa using h6
theorem _root_.Refine.RimeWider.digest_spec [rime_wider.Ext] {φ : Fns} (hX : Computes φ) : params.Row.digest x ⦃ a => bytes a.val = ρ.digest φ ⦄ := by
  obtain ⟨-, -, -, ef, ey, eg⟩ := h.sizes
  obtain ⟨ev, eb, eh, ek, -⟩ := h.session
  have t := (tame h.listed).title.1
  unfold params.Row.digest
  refine spec_bind (name_spec h) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 _ fun _ _ => rfl) fun o0 e0 => ?_
  have h0 : Has o0 ρ.title [] := by
    rw [Has, ← ha, ← Array.val_to_slice, e0]; simp [eights]; rfl
  refine spec_bind (put_word h0 (by simp [t]) _ (n := ρ.f) (by simp [ef])) fun o1 h1 => ?_
  refine spec_bind (put_word h1 (by simp [t]) _ (n := ρ.family) (by rw [wide_size, ey])) fun o2 h2 => ?_
  refine spec_bind (put_word h2 (by simp [t]) _ (n := ρ.grid) (by simp [eg])) fun o3 h3 => ?_
  refine spec_bind (put_word h3 (by simp [t]) _ ev) fun o4 h4 => ?_
  refine spec_bind (put_word h4 (by simp [t]) _ (n := ρ.bits) (by simp [eb])) fun o5 h5 => ?_
  refine spec_bind (put_word h5 (by simp [t]) _ eh) fun o6 h6 => ?_
  refine spec_bind (put_word h6 (by simp [t]) _ (n := ρ.K) (by rw [wide_size, ek])) fun o7 h7 => ?_
  refine spec_bind (put_variances_spec h7 (by simp [t]) _) fun o8 h8 => ?_
  refine spec_bind (put_variances_spec h8 (by simp [t, four]) _) fun o9 h9 => ?_
  refine spec_bind (put_estimates_spec h h9 (by simp [t, four])) fun o10 h10 => ?_
  refine spec_bind (put_test_spec h h10 (by cases ρ.estimates <;> simp [t, four])) fun o11 h11 => ?_
  refine spec_mono (hX.row _) fun d hd => ?_
  have e : bytes o11.deref.val = ρ.title ++ eights ρ.numbers := by
    rw [h.widths.1, h.widths.2] at h11
    unfold Row.numbers
    generalize ρ.estimates = u at h11 ⊢
    generalize ρ.test = v at h11 ⊢
    cases u <;> cases v <;> simpa [alloc.vec.Vec.deref, Has, four] using h11
  rw [hd, e]
  simp [Row.digest, Fns.H, Fns.flow, eights]
end Refine.RimeWider.Rows
