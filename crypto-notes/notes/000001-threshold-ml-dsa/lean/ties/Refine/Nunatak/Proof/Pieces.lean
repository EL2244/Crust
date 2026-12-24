import Refine.Nunatak.Statement.Parts
import Refine.Nunatak.Proof.Fill
import Refine.Nunatak.Proof.Wipe
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Scalar
import Fips204.Proof.Model
/-! # The index of a piece, and the values that a holder forms from its pieces -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak _root_.Nunatak.Protocol nunatak

theorem Q_val : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
theorem q_val : q = 8380417 := rfl
theorem G_val : params.G.val = 523776 := by unfold params.G; rfl
theorem nonce_len_val : params.NONCE_LEN.val = 1280 := by unfold params.NONCE_LEN; rfl
theorem commit_len_val : params.COMMIT_LEN.val = 1536 := by unfold params.COMMIT_LEN; rfl
theorem L_val : params.L.val = 5 := by unfold params.L; rfl
theorem K_val : params.K.val = 6 := by unfold params.K; rfl

theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem size32 : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
theorem barrett (x : ℕ) (h : x < 2 ^ 43) : x < x * 2201172575745 / 2 ^ 64 * 8380417 + 2 * 8380417 := by omega
@[step] theorem quotient_spec (x : U64) (h : x.val < 2 ^ 43) : adder.quotient x ⦃ r => r.val = x.val / q ⦄ := by
  unfold adder.quotient
  have hq := Q_val
  step as ⟨i, hi⟩
  have hi' : i.val = x.val := by rw [hi]; simp
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e2 : i2.val = x.val * 2201172575745 / 2 ^ 64 := by rw [h2, h1, hi', Nat.shiftRight_eq_div_pow]
  step as ⟨e, he⟩
  have he' : e.val = x.val * 2201172575745 / 2 ^ 64 := by
    rw [he, UScalar.cast_val_eq, e2]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  step as ⟨i3, h3⟩
  have e3 : i3.val = 8380417 := by rw [h3]; simp [hq]
  have hb := barrett _ h
  rw [← he'] at hb
  have hlo : e.val * 8380417 ≤ x.val := by rw [he']; omega
  step as ⟨i4, h4⟩
  have h4 : i4.val = e.val * 8380417 := by
    rw [h4, core.num.U64.wrapping_mul_val_eq, size_eq, e3]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  step as ⟨rest, hr⟩
  have hr : rest.val = x.val - i4.val := by
    rw [hr, core.num.U64.wrapping_sub_val_eq, size_eq]; show (x.val + (2 ^ 64 - i4.val)) % 2 ^ 64 = _; omega
  step as ⟨i5, h5⟩
  have e5 : i5.val = 8380417 := by rw [h5]; simp [hq]
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  have e7 : i7.val = (i6.val + (2 ^ 64 - rest.val)) % 2 ^ 64 := by
    rw [h7, core.num.U64.wrapping_sub_val_eq, size_eq]; rfl
  have e8 : i8.val = i7.val / 2 ^ 63 := by rw [h8, Nat.shiftRight_eq_div_pow]
  rw [core.num.U64.wrapping_add_val_eq, size_eq, q_val]
  show (e.val + i8.val) % 2 ^ 64 = _
  have e6 : i6.val = 8380416 := by omega
  have hrest : rest.val < 2 * 8380417 := by omega
  have e8' : i8.val = if rest.val < 8380417 then 0 else 1 := by rw [e8, e7, e6]; split <;> omega
  clear e7 e8 he' e2 h7 h8 he h2 h1
  split at e8' <;> omega

theorem precision_spec (side : adder.Side) : adder.Side.precision side ⦃ r => r.val = precision side ⦄ := by
  cases side <;> simp [adder.Side.precision, precision]

@[step] theorem index_spec (side : adder.Side) (x : U64) (h : x.val < arcs side * q) :
    adder.index side x ⦃ r => r.val = index (arcs side) (precision side) (x.val : ZMod (arcs side * q)) ⦄ := by
  have : NeZero (arcs side * q) := ⟨by omega⟩
  unfold adder.index index
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]
  have hb : 2 ^ precision side * x.val < 2 ^ 20 * q ∧ precision side ≤ 17 := by
    cases side <;> simp only [arcs, precision, q_val] at h ⊢ <;> omega
  step with precision_spec as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have e1 : i1.val = 2 ^ precision side * x.val := by
    rw [h1, hi, Nat.shiftLeft_eq, mul_comm, size64]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; rw [q_val] at hb; omega)
  step as ⟨i2, h2⟩
  rw [UScalar.cast_val_eq, h2, e1]
  refine Nat.mod_eq_of_lt ?_
  show _ < 2 ^ 32
  rw [q_val] at hb ⊢; omega

theorem clone32 (x : U32) : core.clone.CloneU32.clone x = ok x := rfl
theorem clone64 (x : U64) : core.clone.CloneU64.clone x = ok x := rfl

theorem x_spec {p : pieces.NoncePiece} {x : NoncePiece} (h : IsNonce p x) (i : Usize) (hi : i.val < 5 * 256) :
    pieces.NoncePiece.x p i ⦃ r => r.val = (x ⟨i.val, hi⟩).val ⦄ := by
  obtain ⟨l1, h1⟩ := nats_iff.1 h.1
  obtain ⟨l2, h2⟩ := below_iff.1 h.2
  have a1 := h1 ⟨i.val, hi⟩
  have a2 := h2 ⟨i.val, hi⟩
  have hx : (x ⟨i.val, hi⟩).val < 8 * 8380417 := ZMod.val_lt _
  simp only [dither, ZMod.val_natCast] at a1 a2
  unfold pieces.NoncePiece.x
  step with vec_read as ⟨y, ey⟩
  step as ⟨y', ey'⟩
  have e1 : y'.val = (x ⟨i.val, hi⟩).val / 8 := by rw [ey', ← a1, ← ey]; simp
  step as ⟨z, ez⟩
  step with vec_read as ⟨d, ed⟩
  step as ⟨d', ed'⟩
  have e2 : d'.val = (x ⟨i.val, hi⟩).val % 8 := by rw [ed', ← a2, ← ed]; simp
  step as ⟨r, er⟩
  omega

@[step] theorem xi_spec (p : pieces.NoncePiece) (x : NoncePiece) (h : IsNonce p x) :
    pieces.NoncePiece.xi p ⦃ v => Below q v.val (xi x) ⦄ := by
  have hn := nonce_len_val
  unfold pieces.NoncePiece.xi pieces.NoncePiece.xi_loop
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_mono (vec_fill _ id id (fun j (v : U32) => ∀ hj : j < 5 * 256, v.val = (xi x ⟨j, hj⟩).val) _ _ o
    (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro i it it' y _ hi e ly _
    simp only [pieces.NoncePiece.xi_loop.body, e, bind_tc_ok, id]
    have hi' : i.val < 5 * 256 := by omega
    step with x_spec h i hi' as ⟨a, ea⟩
    have hx : (x ⟨i.val, hi'⟩).val < 8 * 8380417 := ZMod.val_lt _
    step as ⟨b, eb⟩
    step with vec_write y i (by rw [ly, eo]; simp; omega) as ⟨c, back, _, hb⟩
    exact ⟨b, _, fun _ => by rw [eb, ea, xi, ZMod.val_natCast], hb b, rfl⟩
  · intro it it' y e
    simp [pieces.NoncePiece.xi_loop.body, e]
  · rintro _ ⟨y, rfl, ly, hy, _⟩
    exact below_iff.2 ⟨by rw [ly, eo, List.length_replicate, hn], fun i => hy i (by simp) (by have := i.2; omega) i.2⟩

@[step] theorem indices_spec (p : pieces.NoncePiece) (x : NoncePiece) (h : IsNonce p x) :
    pieces.NoncePiece.indices p ⦃ v => nats v.val = List.ofFn fun i => index 8 16 (x i) ⦄ := by
  have hn := nonce_len_val
  unfold pieces.NoncePiece.indices pieces.NoncePiece.indices_loop
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_mono (vec_fill _ id id (fun j (v : U32) => ∀ hj : j < 5 * 256, v.val = index 8 16 (x ⟨j, hj⟩)) _ _ o
    (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro i it it' y _ hi e ly _
    simp only [pieces.NoncePiece.indices_loop.body, e, bind_tc_ok, id]
    have hi' : i.val < 5 * 256 := by omega
    step with x_spec h i hi' as ⟨a, ea⟩
    step with index_spec .Nonce a (ea ▸ ZMod.val_lt _) as ⟨b, eb⟩
    step with vec_write y i (by rw [ly, eo]; simp; omega) as ⟨c, back, _, hb⟩
    refine ⟨b, _, fun _ => ?_, hb b, rfl⟩
    rw [eb, ea]
    exact congrArg (index 8 16) (ZMod.natCast_zmod_val _)
  · intro it it' y e
    simp [pieces.NoncePiece.indices_loop.body, e]
  · rintro _ ⟨y, rfl, ly, hy, _⟩
    exact nats_iff.2 ⟨by rw [ly, eo, List.length_replicate, hn], fun i => hy i (by simp) (by have := i.2; omega) i.2⟩

@[step] theorem commit_xi_spec (x : Slice U64) (X' : Vec 6 (ZMod (16 * q))) (h : Below (16 * q) x.val X') :
    pieces.commit_xi x ⦃ v => Below q v.val fun k => ((X' k).val : Fq) ⦄ := by
  obtain ⟨l1, h1⟩ := below_iff.1 h
  unfold pieces.commit_xi pieces.commit_xi_loop
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_mono (vec_fill _ id id (fun j (v : U32) => ∀ hj : j < 6 * 256, v.val = (((X' ⟨j, hj⟩).val : Fq)).val) _ _ o
    (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro i it it' y _ hi e ly _
    simp only [pieces.commit_xi_loop.body, e, bind_tc_ok, id]
    have hi' : i.val < 6 * 256 := by simpa [l1] using hi
    step with slice_read as ⟨a, ea⟩
    have e1 : a.val = (X' ⟨i.val, hi'⟩).val := ea ▸ h1 ⟨i.val, hi'⟩
    have hx : (X' ⟨i.val, hi'⟩).val < 16 * 8380417 := ZMod.val_lt _
    step as ⟨b, eb⟩
    step with vec_write y i (by rw [ly, eo]; simp; omega) as ⟨c, back, _, hb⟩
    exact ⟨b, _, fun _ => by rw [eb, e1, ZMod.val_natCast], hb b, rfl⟩
  · intro it it' y e
    simp [pieces.commit_xi_loop.body, e]
  · rintro _ ⟨y, rfl, ly, hy, _⟩
    exact below_iff.2 ⟨by rw [ly, eo, List.length_replicate, Slice.len_val, Slice.length, l1],
      fun i => hy i (by simp) (by rw [Slice.len_val, Slice.length, l1]; exact i.2) i.2⟩

theorem x'_val (K : Piece) (W : Vec 6 Fq) (U : Vec 6 (Fin 16)) (k : Fin (6 * 256)) :
    (x'Of K W U k).val = (16 * (W k).val + (U k).val + if K = 2 then 8 * 523776 else 0) % (16 * q) := by
  rw [← ZMod.val_natCast]; unfold x'Of; congr 1; split_ifs <;> push_cast <;> rfl

@[step] theorem commit_x_spec (w : Slice U32) (u : Slice U8) (common : Bool) (K : Piece) (W : Vec 6 Fq) (U : Vec 6 (Fin 16))
    (hw : Below q w.val W) (hu : Fins u.val U) (hc : common = true ↔ K = 2) :
    pieces.commit_x w u common ⦃ v => Below (16 * q) v.val (x'Of K W U) ⦄ := by
  obtain ⟨l1, h1⟩ := below_iff.1 hw
  obtain ⟨l2, h2⟩ := nats_iff.1 hu
  have hn := commit_len_val; have hq := Q_val; have hg := G_val
  unfold pieces.commit_x pieces.commit_x_loop
  step as ⟨i, ei⟩
  have ei' : i.val = 8380417 := by rw [ei]; simp [hq]
  step as ⟨m, em⟩
  have hs : (if common = true then do let i1 ← lift (UScalar.cast .U64 params.G); 8#u64 * i1 else ok 0#u64 : Result U64)
      ⦃ s => s.val = if K = 2 then 8 * 523776 else 0 ⦄ := by
    split_ifs with c c' c'
    · step as ⟨a, ea⟩
      have : a.val = 523776 := by rw [ea]; simp [hg]
      step as ⟨b, eb⟩; omega
    · exact absurd (hc.1 c) c'
    · exact absurd (hc.2 c') c
    · simp
  refine spec_bind hs fun s es => ?_
  step with zeros _ clone64 as ⟨o, eo⟩
  refine spec_mono (vec_fill _ id id (fun j (v : U64) => ∀ hj : j < 6 * 256, v.val = (x'Of K W U ⟨j, hj⟩).val) _ _ o
    (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro j it it' y _ hj e ly _
    simp only [pieces.commit_x_loop.body, e, bind_tc_ok, id]
    have hj' : j.val < 6 * 256 := by omega
    have b1 : (W ⟨j.val, hj'⟩).val < 8380417 := ZMod.val_lt _
    have b2 : (U ⟨j.val, hj'⟩).val < 16 := (U _).2
    have b3 : s.val ≤ 8 * 523776 := by rw [es]; split <;> omega
    step with slice_read as ⟨a, ea⟩
    step as ⟨a', ea'⟩
    have e1 : a'.val = (W ⟨j.val, hj'⟩).val := by rw [ea', ← h1 ⟨j.val, hj'⟩, ea]; simp
    step as ⟨a2, ea2⟩
    step with slice_read as ⟨d, ed⟩
    step as ⟨d', ed'⟩
    have e2 : d'.val = (U ⟨j.val, hj'⟩).val := by rw [ed', ← h2 ⟨j.val, hj'⟩, ed]; simp
    step as ⟨t, et⟩
    step as ⟨x, ex⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨ov, eov⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    have f8 : i8.val = (i7.val + (2 ^ 64 - x.val)) % 2 ^ 64 := by
      rw [e8, core.num.U64.wrapping_sub_val_eq, size_eq]; rfl
    have f9 : i9.val = if x.val < 16 * 8380417 then 0 else 1 := by
      rw [e9, Nat.shiftRight_eq_div_pow, f8]; split <;> omega
    have fo : ov.val = i9.val := by
      rw [eov, UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, f9]; split <;> rfl
    have f10 : i10.val = if x.val < 16 * 8380417 then 0 else 16 * 8380417 := by
      rw [e10, core.num.U64.wrapping_mul_val_eq, size_eq, fo, f9, em, ei']; split <;> rfl
    have f11 : i11.val = x.val % (16 * 8380417) := by
      rw [e11, core.num.U64.wrapping_sub_val_eq, size_eq, f10]
      show (_ + (2 ^ 64 - _)) % 2 ^ 64 = _
      split <;> omega
    step with vec_write y j (by rw [ly, eo]; simp; omega) as ⟨c, back, _, hb⟩
    exact ⟨i11, _, fun _ => by rw [f11, x'_val, ex, et, ea2, e1, e2, es], hb _, rfl⟩
  · intro it it' y e
    simp [pieces.commit_x_loop.body, e]
  · rintro _ ⟨y, rfl, ly, hy, _⟩
    exact below_iff.2 ⟨by rw [ly, eo, List.length_replicate, hn], fun i => hy i (by simp) (by have := i.2; omega) i.2⟩

theorem index_lt (k b : ℕ) [NeZero (k * q)] (x : ZMod (k * q)) : index k b x < 2 ^ b * k := by
  unfold index
  have h := ZMod.val_lt x
  refine Nat.div_lt_of_lt_mul ?_
  calc 2 ^ b * x.val < 2 ^ b * (k * q) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = q * (2 ^ b * k) := by ring

@[step] theorem commit_indices_spec (x : Slice U64) (X' : Vec 6 (ZMod (16 * q))) (eta : Option (Slice U8)) (η : Eta)
    (h : Below (16 * q) x.val X') (he : match eta with | some s => Below 16 s.val η | none => η = 0) :
    pieces.commit_indices x eta ⦃ v =>
      nats v.val = List.ofFn fun k => (index 16 14 (X' k) + 2 ^ 14 * (η k).val) % 2 ^ 18 ⦄ := by
  obtain ⟨l1, h1⟩ := below_iff.1 h
  unfold pieces.commit_indices pieces.commit_indices_loop
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_mono (vec_fill _ (fun y => (eta, y)) id (fun j (v : U32) => ∀ hj : j < 6 * 256,
    v.val = (index 16 14 (X' ⟨j, hj⟩) + 2 ^ 14 * (η ⟨j, hj⟩).val) % 2 ^ 18) _ _ o (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro i it it' y _ hi e ly _
    simp only [pieces.commit_indices_loop.body, e, bind_tc_ok]
    have hi' : i.val < 6 * 256 := by simpa [l1] using hi
    have hy : i.val < y.val.length := by rw [ly, eo]; simp; omega
    step with slice_read as ⟨a, ea⟩
    have e1 : a.val = (X' ⟨i.val, hi'⟩).val := ea ▸ h1 ⟨i.val, hi'⟩
    step with index_spec .Commit a (e1 ▸ ZMod.val_lt _) as ⟨b, eb⟩
    have e2 : b.val = index 16 14 (X' ⟨i.val, hi'⟩) := by
      rw [eb, e1]; exact congrArg (index 16 14) (ZMod.natCast_zmod_val _)
    have b2 : index 16 14 (X' ⟨i.val, hi'⟩) < 2 ^ 14 * 16 := index_lt 16 14 _
    step with vec_write y i hy as ⟨c, back, _, hb⟩
    cases eta with
    | none =>
      refine (spec_ok _).2 ⟨b, _, fun _ => ?_, hb b, rfl⟩
      rw [e2, show η = 0 from he, Pi.zero_apply, ZMod.val_zero]; omega
    | some s =>
      obtain ⟨l2, h2⟩ := below_iff.1 he
      have b3 : (η ⟨i.val, hi'⟩).val < 16 := ZMod.val_lt _
      have hy' : i.val < (back b).val.length := by rw [hb]; simpa using hy
      dsimp only
      step with vec_read _ i hy' as ⟨d, ed⟩
      have e3 : d.val = b.val := by rw [ed, hb, set_at _ _ _ _ hy, if_pos rfl]
      step with slice_read as ⟨f, ef⟩
      step as ⟨f', ef'⟩
      have e4 : f'.val = (η ⟨i.val, hi'⟩).val := by rw [ef', ← h2 ⟨i.val, hi'⟩, ef]; simp
      step as ⟨g, eg⟩
      have e5 : g.val = 2 ^ 14 * (η ⟨i.val, hi'⟩).val := by rw [eg, Nat.shiftLeft_eq, size32, e4]; omega
      step as ⟨t, et⟩
      have et : t.val = d.val + g.val := by
        rw [et, core.num.U32.wrapping_add_val_eq, size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
      step as ⟨m, em⟩
      have e6 : m.val = 2 ^ 18 := by rw [em, size32]; rfl
      step as ⟨m', em'⟩
      step with vec_write _ i hy' as ⟨c', back', _, hb'⟩
      step as ⟨z, ez⟩
      refine ⟨z, _, fun _ => ?_, by rw [hb', hb, List.set_set], rfl⟩
      rw [ez, and_low (k := 18) (by omega), et, e3, e2, e5]
  · intro it it' y e
    simp [pieces.commit_indices_loop.body, e]
  · rintro _ ⟨y, rfl, ly, hy, _⟩
    exact nats_iff.2 ⟨by rw [ly, eo, List.length_replicate, Slice.len_val, Slice.length, l1],
      fun i => hy i (by simp) (by rw [Slice.len_val, Slice.length, l1]; exact i.2) i.2⟩

theorem polys_spec (v : Slice U32) (n : Usize) (hn : n.val ≤ 6) (hv : 256 * n.val ≤ v.val.length) :
    pieces.polys v n ⦃ a => ∀ p < n.val, ∀ j < 256, (a.val[p]!).val[j]! = v.val[256 * p + j]! ⦄ := by
  unfold pieces.polys pieces.polys_loop0
  refine index_loop _ (fun k (a : Array Mldsa.Poly 6#usize) => ∀ p < k, ∀ j < 256, (a.val[p]!).val[j]! = v.val[256 * p + j]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' x hp e hx
    simp only [pieces.polys_loop0.body, e, bind_tc_ok]
    unfold pieces.polys_loop0_loop0
    refine spec_bind (index_loop _ (fun k (y : Array Mldsa.Poly 6#usize) => ∀ p' j, j < 256 → (p' < p.val ∨ p' = p.val ∧ j < k) →
        (y.val[p']!).val[j]! = v.val[256 * p' + j]!)
      (fun y => ∀ p' < p.val + 1, ∀ j < 256, (y.val[p']!).val[j]! = v.val[256 * p' + j]!) _ _ _ (by simp)
      (fun p' j hj h => hx p' (by simpa using h) j hj) ?_ ?_) fun y hy => (spec_ok _).2 ⟨y, rfl, hy⟩
    · intro j it it' y hj e hy
      have hj' : j.val < 256 := hj
      simp only [pieces.polys_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨i, ei⟩
      step as ⟨i1, e1⟩
      step with slice_read as ⟨u, eu⟩
      step as ⟨r, back, er, eb⟩
      step as ⟨r1, er1⟩
      refine ⟨_, rfl, fun p' k hk h => ?_⟩
      rw [eb, Mldsa.set_get _ _ _ _ (by simp; omega)]
      split_ifs with c
      · rw [er1, Mldsa.set_get _ _ _ _ hj', er, ← getElem!_pos y.val p.val]
        split_ifs with c'
        exacts [by rw [eu, e1, ei, c, c'], c ▸ hy p' k hk (by omega)]
      · exact hy p' k hk (by omega)
    · intro it it' y e hy
      simp only [pieces.polys_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun p' hp' j hj => hy p' j hj (by simp; omega)⟩
  · intro it it' x e h
    simp only [pieces.polys_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem app_flat (A : Vector (Vector Fips204.Rq 5) 6) (v : Vector Fips204.Rq 5) :
    Fips204.flat ((Fips204.matrixVectorNTT A (v.map Fips204.ntt)).map Fips204.intt) = (Fips204.toMat A).app (Fips204.flat v) := by
  rw [Fips204.applied]
  funext x
  refine Finset.sum_congr rfl fun j _ => congrArg (fun a => ringMul a _ j x.modNat) ?_
  exact (Fips204.intt_get _).symm
theorem flat_vq (l : List Mldsa.Poly) (n : ℕ) (c : Fin (n * 256)) :
    Fips204.flat (Mldsa.vq l n) c = (((l[c.val / 256]!).val[c.val % 256]!).val : Fq) := by
  simp only [Fips204.flat, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
theorem app_sub (A : Mat) (u v : Vec 5 Fq) : A.app (u - v) = A.app u - A.app v := by
  funext c
  simp only [Mat.app, ringMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
/-- The input of the matrix in W. -/
def wInput (K : Piece) (g : Vec 5 (ZMod 8)) (x : NoncePiece) (a : AttemptPiece) : Vec 5 Fq :=
  modq (fun i => top x i - if K = 2 then 2 * G * ((g i).val : ℤ) + G else 0) - modq (maskOf a)
theorem wOf_eq (A : Mat) (K : Piece) (g : Vec 5 (ZMod 8)) (x : NoncePiece) (a : AttemptPiece) :
    wOf A K g x (maskImage A a) = A.app (wInput K g x a) + modq (mask'Of a) := by
  rw [wOf, maskImage, image, wInput, app_sub]
  funext k
  simp only [modq, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Int.cast_neg]
  ring
theorem signed_cast {r : U32} {z : ℤ} (h : (r.val : ℤ) = z % q) : r.val < q ∧ (r.val : Fq) = (z : Fq) := by
  refine ⟨by rw [q_val] at h ⊢; omega, ?_⟩
  rw [← Int.cast_natCast, h]
  exact ZMod.intCast_mod z q

@[step] theorem commitment_spec (m : mldsa.ring.Matrix) (A : Mat) (p : pieces.NoncePiece) (x : NoncePiece)
    (d : pieces.AttemptPiece) (a : AttemptPiece) (K : Piece) (g : Vec 5 (ZMod 8)) (rounding : Option (Slice U8))
    (hm : IsMat m A) (hp : IsNonce p x) (hd : IsAttempt d a)
    (hr : match rounding with | some s => K = 2 ∧ Below 8 s.val g | none => K ≠ 2) :
    pieces.commitment m p d rounding ⦃ w => Below q w.val (wOf A K g x (maskImage A a)) ⦄ := by
  obtain ⟨T, hT, rfl⟩ := hm
  obtain ⟨l1, h1⟩ := nats_iff.1 hp.1
  obtain ⟨l2, h2⟩ := ints_iff.1 hd.1
  obtain ⟨l3, h3⟩ := ints_iff.1 hd.2.1
  have hn := nonce_len_val; have hc := commit_len_val; have hg := G_val; have hL := L_val; have hK := K_val
  rw [wOf_eq]
  unfold pieces.commitment pieces.commitment_loop0
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_bind (vec_fill _ (fun y => (rounding, y)) (fun y => (d, y)) (fun j (v : U32) => ∀ hj : j < 5 * 256,
    v.val < q ∧ (v.val : Fq) = wInput K g x a ⟨j, hj⟩) _ _ o (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro i it it' y _ hi e ly _
    simp only [pieces.commitment_loop0.body, e, bind_tc_ok]
    have hi' : i.val < 5 * 256 := by omega
    have hy : i.val < y.val.length := by rw [ly, eo]; simp; omega
    have bx : (x ⟨i.val, hi'⟩).val < 8 * 8380417 := ZMod.val_lt _
    have bm : (a.1 ⟨i.val, hi'⟩).val < 342 := (a.1 _).2
    step with vec_read as ⟨u, eu⟩
    have e1 : u.val = (x ⟨i.val, hi'⟩).val / 8 := eu ▸ h1 ⟨i.val, hi'⟩
    step with vec_read as ⟨s, es⟩
    have e2 : s.val = maskOf a ⟨i.val, hi'⟩ := es ▸ h2 ⟨i.val, hi'⟩
    step with Mldsa.from_signed_spec s (by rw [e2, maskOf, q_val]; omega) as ⟨s', es'⟩
    obtain ⟨b3, e3⟩ := signed_cast es'
    step with Mldsa.sub_spec u s' (by rw [e1]; show _ < 8380417; omega) b3 as ⟨t, bt, et⟩
    step with vec_write y i hy as ⟨c, back, _, hb⟩
    cases rounding with
    | none =>
      refine (spec_ok _).2 ⟨t, _, fun _ => ⟨bt, ?_⟩, hb t, rfl⟩
      rw [et, e3, e1, e2, wInput]
      simp only [Pi.sub_apply, modq, top, if_neg (show K ≠ 2 from hr), sub_zero, Int.cast_natCast]
    | some r =>
      obtain ⟨hK2, hg'⟩ : K = 2 ∧ Below 8 r.val g := hr
      obtain ⟨l4, h4⟩ := below_iff.1 hg'
      have b4 : (g ⟨i.val, hi'⟩).val < 8 := ZMod.val_lt _
      have hy' : i.val < (back t).val.length := by rw [hb]; simpa using hy
      dsimp only
      step with vec_read _ i hy' as ⟨t', et'⟩
      have e5 : t' = t := by rw [et', hb, set_at _ _ _ _ hy, if_pos rfl]
      step as ⟨g2, eg2⟩
      step with slice_read as ⟨f, ef⟩
      step as ⟨f', ef'⟩
      have e4 : f'.val = (g ⟨i.val, hi'⟩).val := by rw [ef', ← h4 ⟨i.val, hi'⟩, ef]; simp
      step with Mldsa.mul_spec g2 f' (by rw [q_val]; omega) (by rw [q_val]; omega) as ⟨z1, b5, e6⟩
      step with Mldsa.add_spec z1 params.G b5 (by rw [q_val]; omega) as ⟨z2, b6, e7⟩
      step with Mldsa.sub_spec t' z2 (e5 ▸ bt) b6 as ⟨z3, b7, e8⟩
      step with vec_write _ i hy' as ⟨c', back', _, hb'⟩
      refine ⟨z3, _, fun _ => ⟨b7, ?_⟩, by rw [hb', hb, List.set_set], rfl⟩
      rw [e8, e5, et, e3, e1, e2, e7, e6, eg2, e4, hg, wInput]
      simp only [Pi.sub_apply, modq, top, if_pos hK2, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, G,
        Nat.cast_mul, Nat.cast_ofNat]
      ring
  · intro it it' y e
    simp [pieces.commitment_loop0.body, e]
  rintro _ ⟨v, rfl, lv, hv, -⟩
  have lv' : v.val.length = 1280 := by rw [lv, eo, List.length_replicate, hn]
  refine spec_bind (polys_spec _ _ (by omega) (by simp [lv', hL])) fun inp hin => ?_
  have dv : v.deref.val = v.val := by simp
  rw [dv] at hin
  refine spec_bind (wipe_vec _ (fun _ => (spec_ok _).2 trivial) v) fun _ _ => ?_
  step as ⟨s1, es1⟩
  have es1' : s1.val = inp.val := by rw [es1]; simp
  step as ⟨s2, back, es2, eb⟩
  have cell (c : ℕ) (hc : c < 5 * 256) : (inp.val[c / 256]!).val[c % 256]! = v.val[c]! := by
    rw [hin _ (by omega) _ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]
  have red : Mldsa.AllRed s1.val 5 := ⟨by rw [es1']; simp, fun i hi j hj => by
    rw [es1', hin i (by omega) j hj]; exact (hv (256 * i + j) (by simp) (by omega) (by omega)).1⟩
  have l5 : s2.val.length = 6 := by rw [es2]; simp
  step with Mldsa.times_spec m T s1 s2 hT red (by omega) as ⟨s3, r1, r2, r3⟩
  have eo' : (back s3).val = s3.val := by rw [eb]; exact Array.from_slice_val _ _ (by rw [r3.1, l5]; rfl)
  have ein : Fips204.flat (Mldsa.vq s1.val 5) = wInput K g x a := funext fun c => by
    rw [flat_vq, es1', cell _ c.2]; exact (hv _ (by simp) (by have := c.2; omega) c.2).2
  have ew (c : Fin (6 * 256)) : ((((back s3).val[c.val / 256]!).val[c.val % 256]!).val : Fq) =
      (Fips204.toMat T).app (wInput K g x a) c := by
    rw [eo', ← flat_vq, r2, app_flat, ein]
  refine spec_bind (array_zeroize_spec _ inp) fun _ _ => ?_
  step with zeros _ clone32 as ⟨o2, eo2⟩
  refine spec_bind (Pₘ := fun w : alloc.vec.Vec U32 => Below q w.val ((Fips204.toMat T).app (wInput K g x a) + modq (mask'Of a))) ?_
    fun w hw => spec_bind (array_zeroize_spec _ _) fun _ _ => (spec_ok _).2 hw
  unfold pieces.commitment_loop1
  let P (j : ℕ) (w : U32) : Prop := ∀ hj : j < 6 * 256,
    w.val < q ∧ (w.val : Fq) = ((Fips204.toMat T).app (wInput K g x a) + modq (mask'Of a)) ⟨j, hj⟩
  refine index_loop _ (fun k (z : pieces.AttemptPiece × alloc.vec.Vec U32) => z.1 = d ∧ z.2.val.length = 1536 ∧
    ∀ j < 256 * k, P j z.2.val[j]!) _ _ _ _ (by simp) ⟨rfl, by rw [eo2, List.length_replicate, hc], by simp⟩ ?_ ?_
  · rintro r it it' ⟨d', y⟩ hr' e ⟨ed, ly, hy⟩
    dsimp only at ed ly hy
    rw [ed]
    simp only [pieces.commitment_loop1.body, e, bind_tc_ok]
    unfold pieces.commitment_loop1_loop0
    refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U32) => z.val.length = 1536 ∧ ∀ j < 256 * r.val + k, P j z.val[j]!)
      (fun z => z.1 = d ∧ z.2.val.length = 1536 ∧ ∀ j < 256 * (r.val + 1), P j z.2.val[j]!) _ _ _ (by simp)
      ⟨ly, by simpa using hy⟩ ?_ ?_) fun z hz => (spec_ok _).2 ⟨z, rfl, hz⟩
    · intro j it it' z hj e ⟨lz, hz⟩
      have hj' : j.val < 256 := hj
      have hc' : 256 * r.val + j.val < 6 * 256 := by omega
      simp only [pieces.commitment_loop1_loop0.body, e, bind_tc_ok]
      step with Mldsa.read_spec as ⟨row, er⟩
      step with Mldsa.read_spec as ⟨u, eu⟩
      have bu : u.val < q := by rw [eu, er, eo']; exact r1.2 _ (by omega) _ hj'
      have eu' : (u.val : Fq) = (Fips204.toMat T).app (wInput K g x a) ⟨_, hc'⟩ := by
        rw [← ew, eu, er]
        simp only [show (256 * r.val + j.val) / 256 = r.val by omega, show (256 * r.val + j.val) % 256 = j.val by omega]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with vec_read as ⟨s, es⟩
      have e3 : s.val = mask'Of a ⟨_, hc'⟩ := by rw [es, e2, e1]; exact h3 ⟨_, hc'⟩
      have bm : (a.2.1 ⟨_, hc'⟩).val < 18 := (a.2.1 _).2
      step with Mldsa.from_signed_spec s (by rw [e3, mask'Of, q_val]; omega) as ⟨s', es'⟩
      obtain ⟨b4, e4⟩ := signed_cast es'
      step with Mldsa.add_spec u s' bu b4 as ⟨t, bt, et⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step with vec_write z i7 (by omega) as ⟨c, back', _, hb⟩
      refine ⟨_, rfl, by rw [hb]; simpa using lz, fun k hk => ?_⟩
      rw [hb, set_at _ _ _ _ (by omega)]
      split_ifs with c'
      · obtain rfl : k = 256 * r.val + j.val := by omega
        exact fun _ => ⟨bt, by rw [et, eu', e4, e3]; rfl⟩
      · exact hz k (by omega)
    · intro it it' z e ⟨lz, hz⟩
      simp only [pieces.commitment_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, lz, fun j hj => hz j (by simp; omega)⟩
  · rintro it it' ⟨_, y⟩ e ⟨rfl, ly, hy⟩
    simp only [pieces.commitment_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, below_iff.2 ⟨ly, fun c => ?_⟩⟩
    obtain ⟨b, e⟩ := hy c (by have := c.2; omega) c.2
    exact val_of_cast b e

theorem pieces : Pieces :=
  ⟨index_spec, xi_spec, indices_spec, commitment_spec, commit_x_spec, commit_xi_spec, commit_indices_spec⟩

end Refine.Nunatak
