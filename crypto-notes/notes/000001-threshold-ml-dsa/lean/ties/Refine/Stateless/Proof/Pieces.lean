import Refine.Stateless.Statement.Parts
import Refine.Nunatak.Proof.Pieces
import Refine.Nunatak.Proof.Wipe
import Common.Tools.Ring
/-! # The pieces of a nonce and of an attempt, the shift and the index -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Stateless nunatak_stateless
open _root_.Nunatak (G NoncePiece index top dither)
open Refine.Nunatak (IsMat IsNonce Clears vec_read slice_read vec_write set_at zeros vec_fill nats_iff ints_iff below_iff
  val_of_cast clone32 clone64 Q_val q_val size64 barrett app_flat flat_vq signed_cast array_zeroize_spec vec_zeroize_spec)

theorem G_val : params.G.val = 523776 := by unfold params.G; rfl
theorem nonce_len : params.NONCE_LEN.val = 1280 := by unfold params.NONCE_LEN; rfl
theorem commit_len : params.COMMIT_LEN.val = 1536 := by unfold params.COMMIT_LEN; rfl
theorem L_val : params.L.val = 5 := by unfold params.L; rfl
theorem K_val : params.K.val = 6 := by unfold params.K; rfl

instance : Clears (nunatak_stateless.zeroize.Zeroize.Blanket nunatak_stateless.U8.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance : Clears (nunatak_stateless.zeroize.Zeroize.Blanket nunatak_stateless.U32.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance : Clears (nunatak_stateless.zeroize.Zeroize.Blanket nunatak_stateless.I32.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
instance {Z : Type} (N : Usize) (inst : zeroize.Zeroize Z) [Clears inst] :
    Clears (nunatak_stateless.Array.Insts.ZeroizeZeroize N inst) := ⟨fun a => array_zeroize_spec inst a⟩

/-! ## The index -/

theorem barrett (x : ℕ) (h : x < 2 ^ 43) : x < x * 2201172575745 / 2 ^ 64 * 8380417 + 2 * 8380417 := by omega
@[step] theorem quotient_spec (x : U64) (h : x.val < 2 ^ 43) : pieces.quotient x ⦃ r => r.val = x.val / q ⦄ := by
  unfold pieces.quotient
  have hq := Nunatak.Q_val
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
  step as ⟨i4, h4⟩
  step as ⟨rest, hr⟩
  step as ⟨i5, h5⟩
  have e5 : i5.val = 8380417 := by rw [h5]; simp [hq]
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  have e7 : i7.val = (i6.val + (2 ^ 64 - rest.val)) % 2 ^ 64 := by
    rw [h7, core.num.U64.wrapping_sub_val_eq, size_eq]; rfl
  have e8 : i8.val = i7.val / 2 ^ 63 := by rw [h8, Nat.shiftRight_eq_div_pow]
  step as ⟨r, hr'⟩
  rw [q_val]
  rw [e3] at h4
  have hb := barrett _ h
  rw [← he'] at hb
  have e6 : i6.val = 8380416 := by omega
  have hrest : rest.val < 2 * 8380417 := by omega
  have e8' : i8.val = if rest.val < 8380417 then 0 else 1 := by rw [e8, e7, e6]; split <;> omega
  clear e7 e8 he' e2 h7 h8 he h2 h1
  split at e8' <;> omega

@[step] theorem index_spec (x : U64) (b : Usize) (k : ℕ) (hk : k = 8 ∧ b.val = 17 ∨ k = 16 ∧ b.val = 15) (h : x.val < k * q) :
    pieces.index x b ⦃ r => r.val = index k b.val (x.val : ZMod (k * q)) ⦄ := by
  have : NeZero (k * q) := ⟨by omega⟩
  unfold pieces.index index
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]
  have hb : 2 ^ b.val * x.val < 2 ^ 20 * q ∧ b.val ≤ 17 := by
    rcases hk with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> simp only [e, q_val] at h ⊢ <;> omega
  step as ⟨i1, h1⟩
  have e1 : i1.val = 2 ^ b.val * x.val := by
    rw [h1, Nat.shiftLeft_eq, mul_comm, size64]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; rw [q_val] at hb; omega)
  step with quotient_spec i1 (by rw [e1]; rw [q_val] at hb; omega) as ⟨i2, h2⟩
  rw [UScalar.cast_val_eq, h2, e1]
  refine Nat.mod_eq_of_lt ?_
  show _ < 2 ^ 32
  rw [q_val] at hb ⊢; omega

/-! ## The pieces -/

theorem nonce_expand_spec [nunatak_stateless.Ext] {k d m ν} {X : NoncePiece}
    (h : oracle.nonce_piece k d m ν ⦃ r => IsNonce ⟨r.1, r.2⟩ X ⦄) :
    pieces.Nonce.expand k d m ν ⦃ p => IsNonce ⟨p.y, p.dither⟩ X ⦄ := by
  unfold pieces.Nonce.expand
  exact spec_bind h fun ⟨_, _⟩ hr => (spec_ok _).2 hr
theorem masks_expand_spec [nunatak_stateless.Ext] {k d m ν a} {P : AttemptPiece}
    (h : oracle.attempt_piece k d m ν a ⦃ r => IsMasks r.1.val r.2.1.val r.2.2.val P ⦄) :
    pieces.Masks.expand k d m ν a ⦃ p => IsMasks p.mask.val p.mask2.val p.dither2.val P ⦄ := by
  unfold pieces.Masks.expand
  exact spec_bind h fun ⟨_, _, _⟩ hr => (spec_ok _).2 hr

theorem x_spec {p : pieces.Nonce} {x : NoncePiece} (h : IsNonce ⟨p.y, p.dither⟩ x) (i : Usize) (hi : i.val < 5 * 256) :
    pieces.Nonce.x p i ⦃ r => r.val = (x ⟨i.val, hi⟩).val ⦄ := Nunatak.x_spec h i hi

@[step] theorem xi_spec (p : pieces.Nonce) (x : NoncePiece) (h : IsNonce ⟨p.y, p.dither⟩ x) :
    pieces.Nonce.xi p ⦃ v => Below q v.val fun i => ((x i).val : Fq) ⦄ := by
  have hn := nonce_len
  unfold pieces.Nonce.xi pieces.Nonce.xi_loop
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_mono (vec_fill _ id id (fun j (v : U32) => ∀ hj : j < 5 * 256, v.val = (((x ⟨j, hj⟩).val : Fq)).val) _ _ o
    (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro i it it' y _ hi e ly _
    simp only [pieces.Nonce.xi_loop.body, e, bind_tc_ok, id]
    have hi' : i.val < 5 * 256 := by omega
    step with x_spec h i hi' as ⟨a, ea⟩
    have hx : (x ⟨i.val, hi'⟩).val < 8 * 8380417 := ZMod.val_lt _
    step as ⟨b, eb⟩
    step with vec_write y i (by rw [ly, eo]; simp; omega) as ⟨c, back, _, hb⟩
    exact ⟨b, _, fun _ => by rw [eb, ea, ZMod.val_natCast], hb b, rfl⟩
  · intro it it' y e
    simp [pieces.Nonce.xi_loop.body, e]
  · rintro _ ⟨y, rfl, ly, hy, _⟩
    exact below_iff.2 ⟨by rw [ly, eo, List.length_replicate, hn], fun i => hy i (by simp) (by have := i.2; omega) i.2⟩

@[step] theorem commit_xi_spec (x : Slice U64) (h : ∀ y ∈ x.val, y.val < 16 * q) :
    pieces.commit_xi x ⦃ v => nats v.val = (nats x.val).map (· % q) ⦄ := by
  unfold pieces.commit_xi pieces.commit_xi_loop
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_mono (vec_fill _ id id (fun j (v : U32) => v.val = (x.val[j]!).val % q) _ _ o (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro i it it' y _ hi e ly _
    simp only [pieces.commit_xi_loop.body, e, bind_tc_ok, id]
    have hi' : i.val < x.val.length := by simpa using hi
    step with slice_read as ⟨a, ea⟩
    have hx : a.val < 16 * 8380417 := h a (by rw [ea, getElem!_pos x.val _ hi']; exact List.getElem_mem _)
    step as ⟨b, eb⟩
    step with vec_write y i (by rw [ly, eo]; simpa using hi') as ⟨c, back, _, hb⟩
    exact ⟨b, _, by rw [eb, ea], hb b, rfl⟩
  · intro it it' y e
    simp [pieces.commit_xi_loop.body, e]
  · rintro r ⟨y, er, ly, hy, _⟩
    obtain rfl : y = r := er.symm
    have l : y.val.length = x.val.length := by rw [ly, eo]; simp
    refine List.ext_getElem (by simp [l]) fun j h1 h2 => ?_
    have hj : j < x.val.length := by simpa using h2
    have := hy j (by simp) (by simpa using hj)
    rw [getElem!_pos y.val _ (l ▸ hj), getElem!_pos x.val _ hj] at this
    simpa [nats] using this
/-- The same for a vector that holds values modulo 16 q. -/
theorem commit_xi_below (x : Slice U64) {X' : Vec 6 (ZMod (16 * q))} (h : Below (16 * q) x.val X') :
    pieces.commit_xi x ⦃ v => Below q v.val fun k => ((X' k).val : Fq) ⦄ := Nunatak.commit_xi_spec x X' h

/-! ## The product with A -/

theorem nonce_polys_spec (v : Slice U32) (hv : 1280 ≤ v.val.length) :
    pieces.nonce_polys v ⦃ a => ∀ p < 5, ∀ j < 256, (a.val[p]!).val[j]! = v.val[256 * p + j]! ⦄ := by
  have hL := L_val
  unfold pieces.nonce_polys pieces.nonce_polys_loop0
  refine index_loop _ (fun k (a : Array Mldsa.Poly 7#usize) => ∀ p < k, ∀ j < 256, (a.val[p]!).val[j]! = v.val[256 * p + j]!)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' x hp e hx
    simp only [pieces.nonce_polys_loop0.body, e, bind_tc_ok]
    unfold pieces.nonce_polys_loop0_loop0
    refine spec_bind (index_loop _ (fun k (y : Array Mldsa.Poly 7#usize) => ∀ p' j, j < 256 → (p' < p.val ∨ p' = p.val ∧ j < k) →
        (y.val[p']!).val[j]! = v.val[256 * p' + j]!)
      (fun y => ∀ p' < p.val + 1, ∀ j < 256, (y.val[p']!).val[j]! = v.val[256 * p' + j]!) _ _ _ (by simp)
      (fun p' j hj h => hx p' (by simpa using h) j hj) ?_ ?_) fun y hy => (spec_ok _).2 ⟨y, rfl, hy⟩
    · intro j it it' y hj e hy
      have hj' : j.val < 256 := hj
      simp only [pieces.nonce_polys_loop0_loop0.body, e, bind_tc_ok]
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
      simp only [pieces.nonce_polys_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun p' hp' j hj => hy p' j hj (by simp; omega)⟩
  · intro it it' x e h
    simp only [pieces.nonce_polys_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun p hp => h p (by omega)⟩

theorem flatten_spec (w : Array Mldsa.Poly 8#usize) (o : alloc.vec.Vec U32) (lo : o.val.length = 1536) :
    pieces.times_a_loop0 ⟨0#usize, params.K⟩ w o ⦃ y => y.val.length = 1536 ∧
      ∀ j < 1536, y.val[j]! = (w.val[j / 256]!).val[j % 256]! ⦄ := by
  have hK := K_val
  unfold pieces.times_a_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec U32) => y.val.length = 1536 ∧
    ∀ j < 256 * k, y.val[j]! = (w.val[j / 256]!).val[j % 256]!) _ _ _ _ (by simp) ⟨lo, by simp⟩ ?_ ?_
  · rintro r it it' y hr e ⟨ly, hy⟩
    simp only [pieces.times_a_loop0.body, e, bind_tc_ok]
    unfold pieces.times_a_loop0_loop0
    refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U32) => z.val.length = 1536 ∧
        ∀ j < 256 * r.val + k, z.val[j]! = (w.val[j / 256]!).val[j % 256]!)
      (fun z => z.val.length = 1536 ∧ ∀ j < 256 * (r.val + 1), z.val[j]! = (w.val[j / 256]!).val[j % 256]!) _ _ _ (by simp)
      ⟨ly, by simpa using hy⟩ ?_ ?_) fun z hz => (spec_ok _).2 ⟨z, rfl, hz⟩
    · intro j it it' z hj e ⟨lz, hz⟩
      have hj' : j.val < 256 := hj
      simp only [pieces.times_a_loop0_loop0.body, e, bind_tc_ok]
      step with Mldsa.read_spec as ⟨row, er⟩
      step with Mldsa.read_spec as ⟨u, eu⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with vec_write z i2 (by omega) as ⟨c, back', _, hb⟩
      refine ⟨_, rfl, by rw [hb]; simpa using lz, fun k hk => ?_⟩
      rw [hb, set_at _ _ _ _ (by omega)]
      split_ifs with c'
      · obtain rfl : k = 256 * r.val + j.val := by omega
        rw [eu, er, show (256 * r.val + j.val) / 256 = r.val by omega, show (256 * r.val + j.val) % 256 = j.val by omega]
      · exact hz k (by omega)
    · intro it it' z e ⟨lz, hz⟩
      simp only [pieces.times_a_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, lz, fun j hj => hz j (by simp; omega)⟩
  · rintro it it' y e ⟨ly, hy⟩
    simp only [pieces.times_a_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ly, fun j hj => hy j (by omega)⟩

@[step] theorem times_a_spec (m : mldsa.ring.Matrix) (v : Slice U32) {A : Mat} {x : Vec 5 Fq} (hm : IsMat m A)
    (hv : Below q v.val x) : pieces.times_a m v ⦃ w => Below q w.val (A.app x) ⦄ := by
  obtain ⟨T, hT, rfl⟩ := hm
  obtain ⟨lv, hx⟩ := below_iff.1 hv
  have hc := commit_len
  unfold pieces.times_a
  refine spec_bind (nonce_polys_spec v (by omega)) fun inp hin => ?_
  step as ⟨s1, es1⟩
  have es1' : s1.val = inp.val := by rw [es1]; simp
  step as ⟨s2, back, es2, eb⟩
  have cell (c : ℕ) (hc : c < 5 * 256) : (inp.val[c / 256]!).val[c % 256]! = v.val[c]! := by
    rw [hin _ (by omega) _ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]
  have red : Mldsa.AllRed s1.val 5 := ⟨by rw [es1']; simp, fun i hi j hj => by
    rw [es1', hin i (by omega) j hj, hx ⟨256 * i + j, by omega⟩]; exact ZMod.val_lt _⟩
  have l5 : s2.val.length = 8 := by rw [es2]; simp
  step with Mldsa.times_spec m T s1 s2 hT red (by omega) as ⟨s3, r1, r2, r3⟩
  have eo' : (back s3).val = s3.val := by rw [eb]; exact Array.from_slice_val _ _ (by rw [r3.1, l5]; rfl)
  have ein : Fips204.flat (Mldsa.vq s1.val 5) = x := funext fun c => by
    rw [flat_vq, es1', cell _ c.2, hx c, ZMod.natCast_zmod_val]
  refine spec_bind (array_zeroize_spec _ inp) fun _ _ => ?_
  step with zeros _ clone32 as ⟨o2, eo2⟩
  refine spec_bind (flatten_spec _ o2 (by rw [eo2, List.length_replicate, hc])) fun y ⟨ly, hy⟩ => ?_
  refine spec_bind (array_zeroize_spec _ _) fun _ _ => (spec_ok _).2 (below_iff.2 ⟨ly, fun c => ?_⟩)
  rw [hy c c.2]
  refine val_of_cast ?_ ?_
  · rw [eo']; exact r1.2 _ (by have := c.2; omega) _ (Nat.mod_lt _ (by norm_num))
  · rw [eo', ← flat_vq, r2, app_flat, ein]

/-! ## X' and the shift -/

@[step] theorem widen_spec (w d : U32) (s : U64) (hw : w.val < q) (hd : d.val < 16) (hs : s.val ≤ 8 * 523776) :
    pieces.widen w d s ⦃ r => r.val = (16 * w.val + d.val + s.val) % (16 * q) ⦄ := by
  have hq := Q_val
  rw [q_val] at hw ⊢
  unfold pieces.widen
  step as ⟨i, ei⟩
  have ei' : i.val = 8380417 := by rw [ei]; simp [hq]
  step as ⟨m, em⟩
  step as ⟨a', ea'⟩
  have e1 : a'.val = w.val := by rw [ea']; simp
  step as ⟨a2, ea2⟩
  step as ⟨d', ed'⟩
  have e2 : d'.val = d.val := by rw [ed']; simp
  step as ⟨t, et⟩
  step as ⟨x, ex⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨ov, eov⟩
  have f8 : i8.val = (i7.val + (2 ^ 64 - x.val)) % 2 ^ 64 := by
    rw [e8, core.num.U64.wrapping_sub_val_eq, size_eq]; rfl
  have f9 : i9.val = if x.val < 16 * 8380417 then 0 else 1 := by
    rw [e9, Nat.shiftRight_eq_div_pow, f8]; split <;> omega
  have fo : ov.val = i9.val := by
    rw [eov, UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, f9]; split <;> rfl
  have b : ov.val * m.val = if x.val < 16 * 8380417 then 0 else 16 * 8380417 := by
    rw [fo, f9, em, ei']; split <;> rfl
  clear f8 e8 e9 eov
  step as ⟨i10, e10⟩
  · rw [b]; split <;> scalar_tac
  step as ⟨r, er⟩
  · rw [e10, b]; split <;> omega
  rw [er, e10, b]; split <;> omega

theorem x'_val (A : Mat) (x : NoncePiece) (b : Vec 6 Fq) (u : Vec 6 (Fin 16)) (k : Fin (6 * 256)) :
    (x'Of A x b u k).val = (16 * ((A.app (modq (top x)) - b) k).val + (u k).val + 0) % (16 * q) := by
  rw [← ZMod.val_natCast]; refine congrArg ZMod.val ?_; unfold x'Of; simp only [add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
theorem shift_val (A : Mat) (g : Vec 5 (ZMod 8)) (k : Fin (6 * 256)) : (shiftOf A g k).val =
    (16 * ((-A.app (modq fun i => 2 * G * ((g i).val : ℤ) + G)) k).val + 0 + 8 * 523776) % (16 * q) := by
  rw [← ZMod.val_natCast]; refine congrArg ZMod.val ?_; unfold shiftOf; simp only [add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, G]
theorem w_eq (A : Mat) (x : NoncePiece) (P : AttemptPiece) : A.app (modq (top x)) - maskImage A P =
    A.app (modq (top x) - modq (maskOf P)) + modq (mask'Of P) := by
  rw [maskImage, image, Nunatak.app_sub]
  funext k
  simp only [modq, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Int.cast_neg]
  ring

@[step] theorem commit_piece_spec (m : mldsa.ring.Matrix) (x : pieces.Nonce) (y : pieces.Masks) {A : Mat} {X : NoncePiece}
    {P : AttemptPiece} (hm : IsMat m A) (hx : IsNonce ⟨x.y, x.dither⟩ X) (hy : IsMasks y.mask.val y.mask2.val y.dither2.val P) :
    pieces.commit_piece m x y ⦃ v => Below (16 * q) v.val (x'Of A X (maskImage A P) P.2.2) ⦄ := by
  obtain ⟨l1, h1⟩ := nats_iff.1 hx.1
  obtain ⟨l2, h2⟩ := ints_iff.1 hy.1
  obtain ⟨l3, h3⟩ := ints_iff.1 hy.2.1
  obtain ⟨l4, h4⟩ := nats_iff.1 hy.2.2
  dsimp only at l1 h1
  have hn := nonce_len; have hc := commit_len
  unfold pieces.commit_piece pieces.commit_piece_loop0
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_bind (vec_fill _ id (fun v => (y, v)) (fun j (v : U32) => ∀ hj : j < 5 * 256,
    v.val = ((modq (top X) - modq (maskOf P)) ⟨j, hj⟩).val) _ _ o (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro i it it' z _ hi e lz _
    simp only [pieces.commit_piece_loop0.body, e, bind_tc_ok, id]
    have hi' : i.val < 5 * 256 := by omega
    have bx : (X ⟨i.val, hi'⟩).val < 8 * 8380417 := ZMod.val_lt _
    have bm : (P.1 ⟨i.val, hi'⟩).val < 252 := (P.1 _).2
    step with vec_read as ⟨u, eu⟩
    have e1 : u.val = (X ⟨i.val, hi'⟩).val / 8 := eu ▸ h1 ⟨i.val, hi'⟩
    step with vec_read as ⟨s, es⟩
    have e2 : s.val = maskOf P ⟨i.val, hi'⟩ := es ▸ h2 ⟨i.val, hi'⟩
    step with Mldsa.from_signed_spec s (by rw [e2, maskOf, q_val]; omega) as ⟨s', es'⟩
    obtain ⟨b3, e3⟩ := signed_cast es'
    step with Mldsa.sub_spec u s' (by rw [e1]; show _ < 8380417; omega) b3 as ⟨t, bt, et⟩
    step with vec_write z i (by rw [lz, eo]; simp; omega) as ⟨c, back, _, hb⟩
    refine ⟨t, _, fun _ => val_of_cast bt ?_, hb t, rfl⟩
    rw [et, e3, e1, e2]
    simp only [Pi.sub_apply, modq, top, Int.cast_natCast]
  · intro it it' z e
    simp [pieces.commit_piece_loop0.body, e]
  rintro _ ⟨v, rfl, lv, hv, -⟩
  have dv : v.deref.val = v.val := by simp
  have bv : Below q v.deref.val (modq (top X) - modq (maskOf P)) := below_iff.2
    ⟨by rw [dv, lv, eo, List.length_replicate, hn], fun i => by rw [dv]; exact hv i (by simp) (by have := i.2; omega) i.2⟩
  step with times_a_spec m _ hm bv as ⟨w, hw⟩
  obtain ⟨lw, hw⟩ := below_iff.1 hw
  refine spec_bind (vec_zeroize_spec _ v) fun _ _ => ?_
  step with zeros _ clone64 as ⟨o2, eo2⟩
  unfold pieces.commit_piece_loop1
  refine spec_bind (vec_fill _ id id (fun j (v : U64) => ∀ hj : j < 6 * 256,
    v.val = (x'Of A X (maskImage A P) P.2.2 ⟨j, hj⟩).val) _ _ o2 (by simp) (by simp [eo2]) ?_ ?_) ?_
  · intro i it it' z _ hi e lz _
    simp only [pieces.commit_piece_loop1.body, e, bind_tc_ok, id]
    have hi' : i.val < 6 * 256 := by omega
    have bm : (P.2.1 ⟨i.val, hi'⟩).val < 18 := (P.2.1 _).2
    have bu : (P.2.2 ⟨i.val, hi'⟩).val < 16 := (P.2.2 _).2
    step with vec_read as ⟨u, eu⟩
    have e1 : u.val = (A.app (modq (top X) - modq (maskOf P)) ⟨i.val, hi'⟩).val := eu ▸ hw ⟨i.val, hi'⟩
    step with vec_read as ⟨s, es⟩
    have e2 : s.val = mask'Of P ⟨i.val, hi'⟩ := es ▸ h3 ⟨i.val, hi'⟩
    step with Mldsa.from_signed_spec s (by rw [e2, mask'Of, q_val]; omega) as ⟨s', es'⟩
    obtain ⟨b3, e3⟩ := signed_cast es'
    step with Mldsa.add_spec u s' (e1 ▸ ZMod.val_lt _) b3 as ⟨t, bt, et⟩
    step with vec_read as ⟨d, ed⟩
    step as ⟨d', ed'⟩
    have e4 : d'.val = (P.2.2 ⟨i.val, hi'⟩).val := by rw [ed', ← h4 ⟨i.val, hi'⟩, ed]; simp
    step with widen_spec t d' 0#u64 bt (by omega) (by simp) as ⟨r, er⟩
    step with vec_write z i (by rw [lz, eo2]; simp; omega) as ⟨c, back, _, hb⟩
    refine ⟨r, _, fun _ => ?_, hb r, rfl⟩
    have e5 : t.val = ((A.app (modq (top X)) - maskImage A P) ⟨i.val, hi'⟩).val := val_of_cast bt (by
      rw [et, e3, e1, e2, w_eq, ZMod.natCast_zmod_val]; rfl)
    rw [er, x'_val, e5, e4]
  · intro it it' z e
    simp [pieces.commit_piece_loop1.body, e]
  rintro _ ⟨r, rfl, lr, hr, -⟩
  refine spec_bind (vec_zeroize_spec _ w) fun _ _ => (spec_ok _).2 (below_iff.2 ⟨by rw [lr, eo2, List.length_replicate, hc], fun i => ?_⟩)
  exact hr i (by simp) (by have := i.2; omega) i.2

@[step] theorem shift_spec (m : mldsa.ring.Matrix) (g : Slice U8) {A : Mat} {γ : Vec 5 (ZMod 8)} (hm : IsMat m A)
    (hg : Below 8 g.val γ) : pieces.shift m g ⦃ v => Below (16 * q) v.val (shiftOf A γ) ⦄ := by
  obtain ⟨l1, h1⟩ := below_iff.1 hg
  have hn := nonce_len; have hc := commit_len; have hG := G_val
  unfold pieces.shift pieces.shift_loop0
  step with zeros _ clone32 as ⟨o, eo⟩
  refine spec_bind (vec_fill _ id id (fun j (v : U32) => ∀ hj : j < 5 * 256,
    v.val = ((-modq fun i => 2 * G * ((γ i).val : ℤ) + G : Vec 5 Fq) ⟨j, hj⟩).val) _ _ o (by simp) (by simp [eo]) ?_ ?_) ?_
  · intro i it it' z _ hi e lz _
    simp only [pieces.shift_loop0.body, e, bind_tc_ok, id]
    have hi' : i.val < 5 * 256 := by omega
    have b4 : (γ ⟨i.val, hi'⟩).val < 8 := ZMod.val_lt _
    step as ⟨g2, eg2⟩
    step with slice_read as ⟨f, ef⟩
    step as ⟨f', ef'⟩
    have e4 : f'.val = (γ ⟨i.val, hi'⟩).val := by rw [ef', ← h1 ⟨i.val, hi'⟩, ef]; simp
    step with Mldsa.mul_spec g2 f' (by rw [q_val]; omega) (by rw [q_val]; omega) as ⟨z1, b5, e6⟩
    step with Mldsa.add_spec z1 params.G b5 (by rw [q_val]; omega) as ⟨z2, b6, e7⟩
    step with Mldsa.sub_spec 0#u32 z2 (by decide) b6 as ⟨z3, b7, e8⟩
    step with vec_write z i (by rw [lz, eo]; simp; omega) as ⟨c, back, _, hb⟩
    refine ⟨z3, _, fun _ => val_of_cast b7 ?_, hb z3, rfl⟩
    rw [e8, e7, e6, eg2, e4, hG]
    simp only [Pi.neg_apply, modq, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, G, Nat.cast_mul, Nat.cast_ofNat,
      show (0#u32).val = 0 from rfl, Nat.cast_zero, zero_sub]
  · intro it it' z e
    simp [pieces.shift_loop0.body, e]
  rintro v' ⟨v, ev, lv, hv, -⟩
  obtain rfl : v = v' := ev.symm
  have dv : v.deref.val = v.val := by simp
  have bv : Below q v.deref.val (-modq fun i => 2 * G * ((γ i).val : ℤ) + G : Vec 5 Fq) := below_iff.2
    ⟨by rw [dv, lv, eo, List.length_replicate, hn], fun i => by rw [dv]; exact hv i (by simp) (by have := i.2; omega) i.2⟩
  step with times_a_spec m _ hm bv as ⟨w, hw⟩
  rw [app_neg] at hw
  obtain ⟨lw, hw⟩ := below_iff.1 hw
  step with zeros _ clone64 as ⟨o2, eo2⟩
  unfold pieces.shift_loop1
  refine spec_mono (vec_fill _ id id (fun j (v : U64) => ∀ hj : j < 6 * 256, v.val = (shiftOf A γ ⟨j, hj⟩).val) _ _ o2
    (by simp) (by simp [eo2]) ?_ ?_) ?_
  · intro i it it' z _ hi e lz _
    simp only [pieces.shift_loop1.body, e, bind_tc_ok, id]
    have hi' : i.val < 6 * 256 := by omega
    step with vec_read as ⟨u, eu⟩
    have e1 := eu ▸ hw ⟨i.val, hi'⟩
    step as ⟨a, ea⟩
    have e2 : a.val = 523776 := by rw [ea]; simp [hG]
    step as ⟨b, eb⟩
    step with widen_spec u 0#u32 b (e1 ▸ ZMod.val_lt _) (by simp) (by omega) as ⟨r, er⟩
    step with vec_write z i (by rw [lz, eo2]; simp; omega) as ⟨c, back, _, hb⟩
    exact ⟨r, _, fun _ => by rw [er, shift_val, e1, eb, e2], hb r, rfl⟩
  · intro it it' z e
    simp [pieces.shift_loop1.body, e]
  rintro _ ⟨r, rfl, lr, hr, -⟩
  exact below_iff.2 ⟨by rw [lr, eo2, List.length_replicate, hc], fun i => hr i (by simp) (by have := i.2; omega) i.2⟩

theorem pieces : Pieces :=
  ⟨fun m _ x _ y _ => commit_piece_spec m x y, fun m _ g _ => shift_spec m g, commit_xi_spec, index_spec⟩

end Refine.Stateless
