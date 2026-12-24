import Refine.Nunatak.Proof.Keygen.Draws
import Refine.Nunatak.Statement.Import
import Refine.Nunatak.Proof.FqOps
import Refine.Mldsa.Proof.Encode
import Refine.Mldsa.Proof.Hash
import Common.Tools.Norm
/-! # The split of a stock key -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

theorem flag_loop (x : Slice U32) (P : ℕ → Prop) (body : Span × U32 → Result (ControlFlow (Span × U32) U32))
    (hs : ∀ (i : Usize) it it' (a : U32), i.val < x.val.length → nextOf it = ok (some i, it') →
      body (it, a) ⦃ r => ∃ t : U32, r = cont (it', a ||| t) ∧ (t.val = 0 ↔ P i.val) ⦄)
    (hd : ∀ it it' a, nextOf it = ok (none, it') → body (it, a) = ok (done a)) :
    loop body (⟨0#usize, x.len⟩, 0#u32) ⦃ r => r.val = 0 ↔ ∀ i < x.val.length, P i ⦄ := by
  refine index_loop _ (fun k (a : U32) => a.val = 0 ↔ ∀ i < k, P i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' a hi e h
    refine spec_mono (hs i it it' a (by simpa using hi) e) ?_
    rintro _ ⟨t, rfl, ht⟩
    exact ⟨_, rfl, by rw [UScalar.val_or, Nat.or_eq_zero_iff, h, ht, Nat.forall_lt_succ_right]⟩
  · intro it it' a e h
    rw [hd it it' a e, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
theorem short_spec (s : Slice U32) {n : ℕ} {f : ℕ → Fq} (h : Has s.val n f) :
    nunatak.keygen.short s ⦃ r => (r = true ↔ ∀ i < n, (f i + 4).val ≤ 8) ⦄ := by
  unfold nunatak.keygen.short nunatak.keygen.short_loop
  have hq := Mldsa.q_val
  refine spec_bind (flag_loop s (fun i => (f i + 4).val ≤ 8) _ ?_ ?_) fun a ha => ?_
  · intro i it it' a hi e
    simp only [nunatak.keygen.short_loop.body, e, bind_tc_ok, Std.lift]
    step with at_slice as ⟨x, hx⟩
    have o := h.2 i (h.1 ▸ hi)
    rw [← hx] at o
    refine spec_bind (Mldsa.add_spec _ _ o.1 (by decide)) ?_
    rintro y ⟨ly, ey⟩
    step as ⟨t, ht⟩
    refine ⟨t, rfl, ?_⟩
    rw [← val_of_cast ly (ey.trans (by rw [o.2]; rfl)), ht]
    simp only [core.num.U32.wrapping_add, UScalar.wrapping_add_val_eq, Mldsa.size32, Nat.shiftRight_eq_div_pow,
      show (2147483639#u32 : U32).val = 2147483639 from rfl]
    omega
  · intro it it' a e; simp only [nunatak.keygen.short_loop.body, e, bind_tc_ok]; rfl
  · step as ⟨z, hz⟩
    rw [decide_eq_true_iff, UScalar.eq_equiv, hz, ← h.1]; exact ha
theorem low_part_spec (s : Slice U32) {n : ℕ} {f : ℕ → Fq} (h : Has s.val n f) :
    nunatak.keygen.low_part s ⦃ r => (∀ i < n, -4095 ≤ modpm (f i).val q ∧ modpm (f i).val q ≤ 4096) → r = true ⦄ := by
  unfold nunatak.keygen.low_part nunatak.keygen.low_part_loop
  refine spec_bind (index_loop _ (fun k (a : U32) => (∀ i < k, -4095 ≤ modpm (f i).val q ∧ modpm (f i).val q ≤ 4096) → a.val = 0)
    (fun a => (∀ i < n, -4095 ≤ modpm (f i).val q ∧ modpm (f i).val q ≤ 4096) → a.val = 0) _ _ _ (by simp) (by simp) ?_ ?_)
    fun a ha => ?_
  · intro i it it' a hi e ha
    have hi : i.val < s.val.length := by simpa using hi
    simp only [nunatak.keygen.low_part_loop.body, e, bind_tc_ok, Std.lift]
    step with at_slice as ⟨x, hx⟩
    have o := h.2 i (h.1 ▸ hi)
    rw [← hx] at o
    refine spec_bind (Mldsa.centre_spec x o.1) fun c hc => ?_
    step as ⟨t, ht⟩
    refine ⟨_, rfl, fun w => ?_⟩
    have r := w i (by omega)
    rw [← val_of_cast o.1 o.2, ← hc] at r
    rw [UScalar.val_or, ha fun j hj => w j (by omega), ht, UScalar.val_or, Nat.shiftRight_or_distrib]
    simp only [core.num.I32.wrapping_add, core.num.I32.wrapping_sub, IScalar.hcast_val_eq, IScalar.wrapping_add_val_eq,
      IScalar.wrapping_sub_val_eq, Nat.shiftRight_eq_div_pow, Int.bmod_def, UScalarTy.numBits, IScalarTy.numBits,
      show (4095#i32 : I32).val = 4095 from rfl, show (4096#i32 : I32).val = 4096 from rfl]
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; rfl
  · intro it it' a e ha
    simp only [nunatak.keygen.low_part_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [h.1] using ha⟩
  · step as ⟨z, hz⟩
    intro w
    rw [decide_eq_true_iff, UScalar.eq_equiv, hz]; exact ha w
@[step] theorem DEALT_BODY_spec : nunatak.keygen.DEALT_BODY ⦃ n => n.val = 22560 ⦄ := by
  have : nunatak.params.PK_LEN.val = 1952 := by simp [global_simps]
  unfold nunatak.keygen.DEALT_BODY; step*
@[step] theorem DEALT_LEN_spec : nunatak.keygen.DEALT_LEN ⦃ n => n.val = 22624 ⦄ := by
  unfold nunatak.keygen.DEALT_LEN nunatak.keygen.DIGEST; step*
/-- The two other parties, in increasing order. -/
theorem others_eq (p : Party) : (List.finRange 3).filter (· ≠ p) = [if p = 0 then 1 else 0, if p = 2 then 1 else 2] := by
  revert p; decide
theorem bytesFor_length (K : Dealing) (p : Party) : (K.bytesFor p).length = 22560 := by
  rw [Dealing.bytesFor, others_eq, List.flatMap_cons, List.flatMap_singleton]
  simp [PK.length_encode]
theorem dealt_bytes_spec (pk : Slice U8) (t0 : Slice U32) (pieces : Std.Array (alloc.vec.Vec U32) 3#usize) (i : Usize) (K : Dealing)
    {p : Party} (hi : i.val = p) (hpk : bytes pk.val = (PK.of K.key.1 K.t).encode) (ht : Below q t0.val (modq (low K.t)))
    (hp : ∀ j : Party, IsPiece (pieces.val[j.val]!).val (K.piece j)) :
    nunatak.keygen.dealt_bytes pk t0 pieces i ⦃ r => bytes r.val = K.bytesFor p ⦄ := by
  unfold nunatak.keygen.dealt_bytes nunatak.keygen.dealt_bytes_loop
  have big := usize_big
  have l : pk.val.length = 1952 := by rw [← bytes_length, hpk, PK.length_encode]
  step as ⟨n, _⟩
  refine spec_bind (extend_spec _ pk (by simp)) fun o1 h1 => ?_
  have l1 : o1.val.length = 1952 := by simp [h1, l]
  refine spec_bind (pack_spec t0 o1 ht (by decide) (by omega)) fun o2 h2 => ?_
  let f (j : Party) := packQ (pairVals (K.piece j))
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length ≤ 6368 + 8096 * k ∧
    bytes o.val = bytes o2.val ++ (((List.finRange 3).take k).filter (· ≠ p)).flatMap f) _ _ _ _ (by simp)
    ⟨by simpa [l1] using (congrArg List.length h2).le, by simp⟩ ?_ ?_
  · rintro j it it' o hj e ⟨h3, h4⟩
    have hj : j.val < 3 := hj
    have t : (List.finRange 3).take (j.val + 1) = (List.finRange 3).take j.val ++ [⟨j.val, hj⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hj)]; simp
    simp only [nunatak.keygen.dealt_bytes_loop.body, e, bind_tc_ok]
    show (if j != i then _ else _) ⦃ _ ⦄
    split
    · rename_i c
      have c : (⟨j.val, hj⟩ : Party) ≠ p := fun w => by have := congrArg Fin.val w; scalar_tac
      refine spec_bind (at_array _ j hj) fun v hv => ?_
      refine spec_bind (pack_spec _ o (v := pairVals (K.piece ⟨j.val, hj⟩)) (by rw [deref_val, hv]; exact hp ⟨j.val, hj⟩)
        (by decide) (by omega)) fun o' ho => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · have := congrArg List.length ho
        simp only [bytes_length, List.length_append, packQ_length] at this; omega
      · rw [ho, h4, t, List.filter_append, List.flatMap_append]; simp [c, f]
    · rename_i c
      have c : (⟨j.val, hj⟩ : Party) = p := Fin.ext (by scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [h4, t, List.filter_append]; simp [c]⟩
  · rintro it it' o e ⟨-, h4⟩
    simp only [nunatak.keygen.dealt_bytes_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h4, h2, h1, Dealing.bytesFor, ← hpk, List.take_of_length_le (by simp)]; simp [f]
theorem rows_at (rows : List Mldsa.Poly) (n : ℕ) : ((List.range n).flatMap fun p => (rows[p]!).val).length = 256 * n ∧
    ∀ i < 256 * n, ((List.range n).flatMap fun p => (rows[p]!).val)[i]! = (rows[i / 256]!).val[i % 256]! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, ih.1]; simp; ring, fun i hi => ?_⟩
    by_cases c : i < 256 * n
    · rw [← ih.2 i c, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (ih.1 ▸ c), ← List.getElem!_eq_getElem?_getD]
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD, ih.1,
        show i / 256 = n by omega, show i - 256 * n = i % 256 by omega]
theorem below_rows {l : List U32} {rows : List Mldsa.Poly} {n : ℕ} (h : Mldsa.AllRed rows n) (hl : l.length = 256 * n)
    (e : ∀ i < 256 * n, l[i]! = (rows[i / 256]!).val[i % 256]!) : Below q l (Fips204.flat (Mldsa.vq rows n)) :=
  below_iff.2 ⟨by omega, fun c => by
    have := c.2
    rw [e c (by omega)]
    exact val_of_cast (h.2 _ (by omega) _ (Nat.mod_lt _ (by decide))) (flat_vq rows n c).symm⟩
theorem below_inj {n : ℕ} {a b : List U32} {x y : Fin n → Fq} (ha : Below q a x) (hb : Below q b y) : a = b ↔ x = y := by
  refine ⟨fun e => funext fun i => ZMod.val_injective q ?_, fun e => ?_⟩
  · rw [← (below_iff.1 ha).2 i, ← (below_iff.1 hb).2 i, e]
  · subst e
    exact (eq_of_at (ha.length.trans hb.length.symm)).1 fun j hj => UScalar.eq_of_val_eq <|
      ((below_iff.1 ha).2 ⟨j, ha.length ▸ hj⟩).trans ((below_iff.1 hb).2 ⟨j, ha.length ▸ hj⟩).symm
theorem cast_inj {a b : ℤ} (ha : -4096 ≤ a ∧ a ≤ 4096) (hb : -4096 ≤ b ∧ b ≤ 4096) (h : (a : Fq) = b) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 h
  rw [show (q : ℤ) = 8380417 from rfl] at this
  omega
theorem short_iff {z : ℤ} (h : -11 ≤ z ∧ z ≤ 4) : ((z : Fq) + 4).val ≤ 8 ↔ z.natAbs ≤ 4 := by
  obtain ⟨a, b⟩ := h
  interval_cases z <;> decide
theorem low_range (t : Vec 6 Fq) (i) : -4096 < low t i ∧ low t i ≤ 4096 := by
  simp only [low_form, modpm]; split <;> omega
section Rows
variable (parts : mldsa.encode.SecretParts) (s : zeroize.Zeroizing (alloc.vec.Vec U32))
theorem split_first (h : s.val.val = []) : nunatak.keygen.split_on_loop0 ⟨0#usize, nunatak.params.L⟩ parts s ⦃ y z =>
    y = parts ∧ z.val.val = (List.range 5).flatMap fun p => (parts.s1.val[p]!).val ⦄ := by
  unfold nunatak.keygen.split_on_loop0
  have big := usize_big
  refine index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec U32)) =>
    z.val.val = (List.range k).flatMap fun p => (parts.s1.val[p]!).val) _ _ _ _ (by simp) h ?_ ?_
  · intro p it it' z hp e hz
    rw [L_val] at hp
    have l := (rows_at parts.s1.val p.val).1
    simp only [nunatak.keygen.split_on_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift]
    refine spec_bind (at_array _ p (show p.val < 7 by omega)) fun a ha => ?_
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [hz, l]; simp; omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hv, hz, List.range_succ, ha]; simp
  · intro it it' z e hz
    simp only [nunatak.keygen.split_on_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, L_val ▸ hz⟩
theorem split_second (h : s.val.val.length = 1280) : nunatak.keygen.split_on_loop1 ⟨0#usize, nunatak.params.K⟩ parts s ⦃ y z =>
    y = parts ∧ z.val.val = s.val.val ++ (List.range 6).flatMap fun p => (parts.s2.val[p]!).val ⦄ := by
  unfold nunatak.keygen.split_on_loop1
  have big := usize_big
  refine index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec U32)) =>
    z.val.val = s.val.val ++ (List.range k).flatMap fun p => (parts.s2.val[p]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' z hp e hz
    rw [K_val] at hp
    have l := (rows_at parts.s2.val p.val).1
    simp only [nunatak.keygen.split_on_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift]
    refine spec_bind (at_array _ p (show p.val < 8 by omega)) fun a ha => ?_
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [hz, List.length_append, l, h]; simp; omega))
      fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hv, hz, List.range_succ, ha]; simp
  · intro it it' z e hz
    simp only [nunatak.keygen.split_on_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, K_val ▸ hz⟩
end Rows
theorem wipe_pieces (a : Std.Array (alloc.vec.Vec U32) 3#usize) : nunatak.keygen.split_on_loop2 ⟨0#usize, 3#usize⟩ a ⦃ _ => True ⦄ := by
  unfold nunatak.keygen.split_on_loop2
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' a hi e _
    have hi : i.val < 3 := hi
    simp only [nunatak.keygen.split_on_loop2.body, e, bind_tc_ok]
    step*
  · intro it it' a e _
    simp [nunatak.keygen.split_on_loop2.body, e]
theorem sk65 (sk : Slice U8) (h : sk.val.length = 4032) : mldsa.encode.sk_decode .MlDsa65 sk ⦃ x =>
    let y := Fips204.skDecode Fips204.ml65 (bytes sk.val)
    bytes x.rho.val = rhoBytes (fix 32 (bytes sk.val)) ∧ bytes x.tr.val = y.tr ∧
    Mldsa.AllRed x.s1.val 5 ∧ Fips204.flat (Mldsa.vq x.s1.val 5) = modq (Fips204.toVec (n := 5) y.s1) ∧
    Mldsa.AllRed x.s2.val 6 ∧ Fips204.flat (Mldsa.vq x.s2.val 6) = modq (Fips204.toVec (n := 6) y.s2) ∧
    Mldsa.AllRed x.t0.val 6 ∧ Fips204.flat (Mldsa.vq x.t0.val 6) = modq (Fips204.toVec (n := 6) y.t0) ⦄ :=
  spec_mono (Mldsa.sk_decode_spec .MlDsa65 sk (by rw [h]; decide)) fun _ ⟨a, _, c, d, e, f, g, i, j⟩ =>
    ⟨(a.trans (by rw [Fips204.skDecode_form]; rfl)).trans (rhoBytes_fix (x := bytes sk.val) (by rw [bytes_length]; omega)).symm, c, d, (congrArg Fips204.flat e).trans (Fips204.flat_modq _),
      f, (congrArg Fips204.flat g).trans (Fips204.flat_modq _), i, (congrArg Fips204.flat j).trans (Fips204.flat_modq _)⟩
theorem sk_ranges (sk : Bytes) : let y := Fips204.skDecode Fips204.ml65 sk
    (∀ i, -11 ≤ Fips204.toVec (n := 5) y.s1 i ∧ Fips204.toVec (n := 5) y.s1 i ≤ 4) ∧
    (∀ i, -11 ≤ Fips204.toVec (n := 6) y.s2 i ∧ Fips204.toVec (n := 6) y.s2 i ≤ 4) ∧
    ∀ i, -4096 ≤ Fips204.toVec (n := 6) y.t0 i ∧ Fips204.toVec (n := 6) y.t0 i ≤ 4096 := by
  have a (v : Bytes) (j : Fin 256) : -11 ≤ (Fips204.bitUnpack v 4 4)[j] ∧ (Fips204.bitUnpack v 4 4)[j] ≤ 4 := by
    rw [Fips204.bitUnpack_get, show Fips204.bitlen (4 + 4) = 4 by decide]; omega
  have b (v : Bytes) (j : Fin 256) : -4096 ≤ (Fips204.bitUnpack v 4095 4096)[j] ∧ (Fips204.bitUnpack v 4095 4096)[j] ≤ 4096 := by
    rw [Fips204.bitUnpack_get, show Fips204.bitlen (4095 + 4096) = 13 by decide]; omega
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp only [Fips204.toVec, Fips204.skDecode, Fin.getElem_fin, Vector.getElem_ofFn]
  exacts [a _ i.modNat, a _ i.modNat, b _ i.modNat]
theorem all_coeff {s : ModPair} {P : Fq → Prop} : (∀ i < 2816, P (coeff s i)) ↔ (∀ i, P (s.1 i)) ∧ ∀ i, P (s.2 i) := by
  refine ⟨fun h => ⟨fun i => ?_, fun i => ?_⟩, fun h i hi => ?_⟩
  · have := h i (by omega); rwa [coeff, dif_pos i.2] at this
  · have := h (1280 + i) (by omega)
    rw [coeff, dif_neg (by omega), dif_pos (by omega)] at this
    simpa only [show 1280 + i.val - 5 * 256 = i.val by omega] using this
  · unfold coeff
    split
    · exact h.1 _
    · rw [dif_pos (by omega)]; exact h.2 _

variable [nunatak.Ext] {H : Hashes} (R : Runs H)
include R
theorem handing_digest_spec (i : Usize) (body : Slice U8) {p : Party} (hi : i.val = p) (l : body.val.length = 22560) :
    nunatak.keygen.handing_digest i body ⦃ r => bytes r.val = H.sha (label "handing" ++ [.ofNat 256 p] ++ bytes body.val) ⦄ := by
  unfold nunatak.keygen.handing_digest
  have big := usize_big
  simp only [vec_wiped, Std.lift, bind_tc_ok]
  step as ⟨n, _⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun v₁ h₁ => ?_
  have l₁ : v₁.val.length = 22 := by simp [h₁]
  step as ⟨v₂, h₂⟩
  refine spec_bind (extend_spec _ _ (by rw [h₂]; simp; omega)) fun v₃ h₃ => ?_
  refine spec_bind (R.sha _) fun d hd => (spec_ok _).2 ?_
  have c : byte (UScalar.cast .U8 i) = .ofNat 256 p := Fin.ext (by have := p.2; simp [byte, UScalar.cast_val_eq, hi])
  rw [hd, deref_val, h₃, h₂, bytes_append, bytes_append, show bytes v₁.val = label "handing" by rw [h₁, with_capacity_val]; decide +kernel, ← c]
  rfl
theorem closed_bytes_spec (pk : Slice U8) (t0 : Slice U32) (pieces : Std.Array (alloc.vec.Vec U32) 3#usize) (i : Usize) (K : Dealing)
    {p : Party} (hi : i.val = p) (hpk : bytes pk.val = (PK.of K.key.1 K.t).encode) (ht : Below q t0.val (modq (low K.t)))
    (hp : ∀ j : Party, IsPiece (pieces.val[j.val]!).val (K.piece j)) :
    nunatak.keygen.closed_bytes pk t0 pieces i ⦃ r => bytes r.val = K.handed H p ⦄ := by
  unfold nunatak.keygen.closed_bytes
  have big := usize_big
  refine spec_bind (dealt_bytes_spec pk t0 pieces i K hi hpk ht hp) fun v hv => ?_
  have l : v.val.length = 22560 := by rw [← bytes_length, hv, bytesFor_length]
  refine spec_bind (handing_digest_spec R i _ hi (by rwa [deref_val])) fun d hd => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (extend_spec _ _ (by simp; omega)) fun w hw => ?_
  rw [hw, bytes_append, to_slice_val, hd, deref_val, hv, Dealing.handed, closedBy]
theorem dealer_piece_spec (seed : Std.Array U8 32#usize) (i : U32) : nunatak.keygen.dealer_piece seed i ⦃ r =>
    Has r.val 2816 fun c => (Rule.modq.kept (ownFlow H (bytes seed.val) "split" i.val) 0 c : Fq) ⦄ := by
  unfold nunatak.keygen.dealer_piece nunatak.keygen.dealer_piece_loop
  step as ⟨l, el⟩
  refine spec_bind (own_spec R seed l i (purpose := "split") (by rw [el]; decide)) fun s hs => ?_
  step as ⟨a, _⟩
  step as ⟨n, hn⟩
  exact hn ▸ uniform_loop R _ n s _ hs ((R.plenty _ _ _ _).2 _ (by simp)) rfl _ fun _ _ _ => rfl
theorem share_out_spec (s : Slice U32) (seed : Std.Array U8 32#usize) {S : ModPair} (h : IsPiece s.val S) :
    nunatak.keygen.share_out s seed ⦃ r =>
      let drawn (i : ℕ) := ofCoeffs fun c => (Rule.modq.kept (ownFlow H (bytes seed.val) "split" i) 0 c : Fq)
      ∀ j : Party, IsPiece (r.val[j.val]!).val (![drawn 0, drawn 1, S - drawn 0 - drawn 1] j) ⦄ := by
  unfold nunatak.keygen.share_out nunatak.keygen.share_out_loop
  refine spec_bind (dealer_piece_spec R seed _) fun a ha => spec_bind (dealer_piece_spec R seed _) fun b hb => ?_
  step as ⟨m, _⟩
  step as ⟨n, hn⟩
  have h := h.has; have l := h.1; have la := ha.1; have lb := hb.1
  have big := usize_big
  generalize hf : (fun c => (Rule.modq.kept (ownFlow H (bytes seed.val) "split" (0#u32 : U32).val) 0 c : Fq)) = f at ha
  generalize hg : (fun c => (Rule.modq.kept (ownFlow H (bytes seed.val) "split" (1#u32 : U32).val) 0 c : Fq)) = g at hb
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U32) => Has v.val k fun c => coeff S c - f c - g c)
    (fun v => Has v.val 2816 fun c => coeff S c - f c - g c) _ _ _ (by simp) (.nil _) ?_ ?_) fun t ht => (spec_ok _).2 ?_
  · intro c it it' v hc e hv
    have hc : c.val < 2816 := hn ▸ hc
    simp only [nunatak.keygen.share_out_loop.body, e, bind_tc_ok]
    step with at_slice as ⟨x, hx⟩
    refine spec_bind (at_vec a c (by omega)) fun y hy => ?_
    have ox := h.2 c hc; have oy := ha.2 c hc; have oz := hb.2 c hc
    rw [← hx] at ox; rw [← hy] at oy
    refine spec_bind (Mldsa.sub_spec _ _ ox.1 oy.1) ?_
    rintro w ⟨lw, ew⟩
    refine spec_bind (at_vec b c (by omega)) fun z hz => ?_
    rw [← hz] at oz
    refine spec_bind (Mldsa.sub_spec _ _ lw oz.1) ?_
    rintro u ⟨lu, eu⟩
    have := hv.1
    step as ⟨v', ev⟩
    exact ⟨_, rfl, hv.push ev lu (by rw [eu, ew, ox.2, oy.2, oz.2])⟩
  · intro it it' v e hv
    simp only [nunatak.keygen.share_out_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hn ▸ hv⟩
  · have e : ofCoeffs (fun c => coeff S c - f c - g c) = S - ofCoeffs f - ofCoeffs g := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp only [ofCoeffs, Prod.fst_sub, Pi.sub_apply, coeff, dif_pos i.2]
      · have := i.2
        simp only [ofCoeffs, Prod.snd_sub, Pi.sub_apply, coeff, dif_neg (show ¬ 5 * 256 + i.val < 5 * 256 by omega),
          Nat.add_sub_cancel_left, dif_pos i.2]
    subst hf hg
    intro j
    fin_cases j
    exacts [ha.piece, hb.piece, e ▸ ht.piece]
theorem split_on_spec (sk : Slice U8) (seed : Std.Array U8 32#usize) : nunatak.keygen.split_on sk seed ⦃ r =>
    Gives r (splitOf H (bytes sk.val) (bytes seed.val))
      fun y K => y.val.map (fun v => bytes v.val.val) = (List.finRange 3).map (K.handed H) ⦄ := by
  unfold nunatak.keygen.split_on splitOf
  step as ⟨n, hn⟩
  have n' : n.val = 4032 := hn.trans (by decide)
  split
  · rename_i c
    rw [spec_ok, if_neg fun w => by have := w.1; rw [bytes_length] at this; scalar_tac]; rfl
  rename_i c
  have l : sk.val.length = 4032 := by scalar_tac
  obtain ⟨g1, g2, g3⟩ := sk_ranges (bytes sk.val)
  refine spec_bind (sk65 sk l) fun x hx => ?_
  obtain ⟨hρ, htr, r1, e1, r2, e2, r0, e0⟩ := hx
  generalize Fips204.toVec (n := 5) (Fips204.skDecode Fips204.ml65 (bytes sk.val)).s1 = s₁ at g1 e1 ⊢
  generalize Fips204.toVec (n := 6) (Fips204.skDecode Fips204.ml65 (bytes sk.val)).s2 = s₂ at g2 e2 ⊢
  generalize Fips204.toVec (n := 6) (Fips204.skDecode Fips204.ml65 (bytes sk.val)).t0 = t₀ at g3 e0 ⊢
  generalize fix 32 (bytes sk.val) = ρ at hρ ⊢
  rw [← htr]
  step as ⟨m, _⟩
  step as ⟨s, hs⟩
  refine spec_bind (split_first x s (by rw [hs]; rfl)) ?_
  rintro ⟨y, s1⟩ ⟨ey, h1⟩
  obtain rfl : x = y := ey.symm
  have a1 := rows_at x.s1.val 5; have a2 := rows_at x.s2.val 6
  refine spec_bind (split_second x s1 (h1 ▸ a1.1)) ?_
  rintro ⟨y, s2⟩ ⟨ey, h2⟩
  obtain rfl : x = y := ey.symm
  have P : IsPiece s2.val.val (modq s₁, modq s₂) := by
    rw [h2, h1, isPiece_iff a1.1]
    exact ⟨e1 ▸ below_rows r1 a1.1 a1.2, e2 ▸ below_rows r2 a2.1 a2.2⟩
  step
  step
  step
  refine spec_bind (expand_a_spec _ hρ) fun A hA => ?_
  step as ⟨v1, hv1⟩
  refine spec_bind (public_piece_spec A _ hA (s := (modq s₁, modq s₂)) (by rwa [deref_val, hv1])) fun t ht => ?_
  refine spec_bind (split_public_spec _ _ (expandA ρ) hρ (T := image (expandA ρ) (s₁, s₂)) (by rwa [deref_val])) ?_
  generalize image (expandA ρ) (s₁, s₂) = T
  rintro ⟨pk, t0⟩ ⟨hpk, ht0⟩
  step
  step as ⟨s6, h6⟩
  have e6 : s6.val = x.t0.val := by rw [h6]; simp
  refine spec_bind (values_spec s6 _ (by rw [K_val]; omega) (by rw [K_val, e6]; simp)) ?_
  rintro v2 ⟨l2, hv2⟩
  rw [K_val, e6] at *
  have b2 := e0 ▸ below_rows r0 l2 hv2
  refine spec_bind (same_values_spec _ _ (by rw [deref_val, deref_val, l2, ht0.length])) fun same hsame => ?_
  have c0 : same = true ↔ t₀ = low T := by
    rw [hsame, deref_val, deref_val, below_inj ht0 b2]
    refine ⟨fun w => funext fun i => cast_inj (g3 i) ?_ (congrFun w i).symm, fun w => w ▸ rfl⟩
    have := low_range T i; omega
  step
  step as ⟨v3, hv3⟩
  refine spec_bind (short_spec _ (n := 2816) (by rw [deref_val, hv3]; exact P.has)) fun b hb => ?_
  have c1 : b = true ↔ size s₁ ≤ 4 ∧ size s₂ ≤ 4 := by
    rw [hb, all_coeff (P := fun y => (y + 4).val ≤ 8), size_le_iff, size_le_iff]
    exact and_congr (forall_congr' fun i => short_iff (g1 i)) (forall_congr' fun i => short_iff (g2 i))
  split
  swap
  · rename_i c
    step
    step
    rw [if_neg fun w => c (c1.2 ⟨w.2.1, w.2.2.1⟩)]; rfl
  rename_i cb
  refine spec_bind (Mldsa.tr_spec _) fun a ha => ?_
  step as ⟨s10, h10⟩
  step as ⟨s11, h11⟩
  step as ⟨b1, hb1⟩
  have c2 : b1 = true ↔ bytes x.tr.val = Fips204.real.h (PK.of (ρ, expandA ρ) T).encode 64 := by
    rw [hb1, h10, h11, to_slice_val, to_slice_val, ha, deref_val, hpk, eq_comm]
  have both : (if b1 then ok same else ok false) ⦃ z => (z = true ↔ b1 = true ∧ same = true) ⦄ := by cases b1 <;> simp
  refine spec_bind both fun z hz => ?_
  step as ⟨z', hz'⟩
  subst hz'
  split
  swap
  · rename_i c
    step
    step
    rw [if_neg fun w => c (hz.2 ⟨c2.2 w.2.2.2.1, c0.2 w.2.2.2.2⟩)]; rfl
  rename_i cz
  rw [if_pos ⟨by rw [bytes_length, l], (c1.1 cb).1, (c1.1 cb).2, c2.1 (hz.1 cz).1, c0.1 (hz.1 cz).2⟩]
  step as ⟨v4, hv4⟩
  refine spec_bind (share_out_spec R _ seed (S := (modq s₁, modq s₂)) (by rwa [deref_val, hv4])) fun pieces hp => ?_
  dsimp only at hp
  generalize (![_, _, _] : Party → ModPair) = piece at hp ⊢
  have D (i : Usize) (p : Party) (hi : i.val = p) := closed_bytes_spec R pk.deref t0.deref pieces i ⟨ρ, T, piece⟩ hi
    (by rwa [deref_val]) (by rwa [deref_val]) hp
  refine spec_bind (D _ 0 rfl) fun d0 k0 => ?_
  step as ⟨z0, j0⟩
  refine spec_bind (D _ 1 rfl) fun d1 k1 => ?_
  step as ⟨z1, j1⟩
  refine spec_bind (D _ 2 rfl) fun d2 k2 => ?_
  step as ⟨z2, j2⟩
  refine spec_bind (wipe_pieces pieces) fun _ _ => (spec_ok _).2 ?_
  show [bytes z0.val.val, bytes z1.val.val, bytes z2.val.val] = _
  rw [j0, j1, j2, k0, k1, k2]; rfl

end Refine.Nunatak.Keygen
