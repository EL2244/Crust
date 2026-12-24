import Refine.Frazil.Statement.Second
import Refine.Frazil.Proof.Keys
/-! # Names and stored moves -/
noncomputable section
namespace Refine.Frazil.Second.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.fixed (Moved Layout Masks Mover Host)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp RedP)
open Refine.Frazil.Proof Refine.Frazil.Proof.Keys Refine.SeedEngine.Proof.Residue
variable [X : Ext]

theorem le4 (x : U32) : bytes (core.num.U32.to_le_bytes x).val = le 4 x.val := u32_to_le x
omit X in
theorem names_length (n : fixed.Names) : (namesBytes n).length = 132 := by simp [namesBytes, le]
theorem names_spec (n : fixed.Names) : fixed.Names.encode n ⦃ r => bytes r.val = namesBytes n ⦄ := by
  have := usize_big
  unfold fixed.Names.encode
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step with extend_spec a n.setup.to_slice (by simp [ha]; omega) as ⟨b, hb⟩
  refine spec_mono (extend_spec b n.last.to_slice (by simp [hb, ha]; omega)) fun c hc => ?_
  rw [hc, hb, ha, namesBytes, ← le4]
  simp
theorem kept_spec {p : Profile} (h : Tabled p) (S : U32) (j : Usize) (hj : j.val < 32) :
    fixed.kept p S j ⦃ a b => a.val = keptLanes p S.val j.val ∧ b.val = keptGamma p S.val j.val ⦄ := by
  have := usize_big
  have := h.lanes_le
  unfold fixed.kept
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have bit : (UScalar.cast .Usize (i &&& 1#u32)).val = (S.val.testBit j.val).toNat := by
    rw [← bit_val (U := S) (a := i) (b := i &&& 1#u32) hi rfl]; simp
  generalize UScalar.cast .Usize (i &&& 1#u32) = s at bit
  have s1 : s.val ≤ 1 := by rw [bit]; exact Bool.toNat_le _
  step with lanes_on h as ⟨l, hl⟩
  have : s.val * l.val ≤ 11 := by nlinarith
  step as ⟨a, ha⟩
  have g := gamma_val
  have : s.val * profile.GAMMA.val ≤ 128 := by nlinarith
  step as ⟨c, hc⟩
  rw [form_eq, bind_tc_ok]
  have t : (UScalar.cast_fromBool .Usize (decide (p.form = .Three))).val = if Three p then 1 else 0 := by
    unfold Three; by_cases e : p.form = .Three <;> simp [e]
  generalize UScalar.cast_fromBool .Usize (decide (p.form = .Three)) = u at t
  have : c.val * u.val ≤ 128 := by rw [t]; split <;> omega
  step as ⟨d, hd⟩
  unfold keptLanes keptGamma
  rw [ha, hd, hc, t, g, hl, bit]
  cases S.val.testBit j.val <;> simp
omit X in
theorem kept_le {p : Profile} (h : Tabled p) (S j : ℕ) : keptLanes p S j ≤ 11 ∧ (keptGamma p S j = 0 ∨ keptGamma p S j = 128) := by
  have := h.lanes_le
  unfold keptLanes keptGamma
  constructor <;> split <;> omega
/-- What the writers need of a move. -/
structure Short (m : Moved) : Prop where
  lanes : m.lanes.val.length ≤ 11 ∧ ∀ v ∈ m.lanes.val, v.val.length = 1280 ∧ Red v.val
  gamma : (m.gamma.val.length = 0 ∨ m.gamma.val.length = 128) ∧ RedP m.gamma.val
omit X in
theorem short {sh m} (h : ShareOn Tabled sh) (f : FitMove sh m) : Short m :=
  have := kept_le h.group.row m.names.signers.val sh.me.val
  ⟨⟨f.lanes.1 ▸ this.1, f.lanes.2⟩, f.gamma.1 ▸ this.2, f.gamma.2⟩
omit X in
theorem vectors_length {m} (h : Short m) : (vectors m).length = 3680 * m.lanes.val.length + (49 * m.gamma.val.length) / 8 := by
  have L : ∀ x ∈ m.lanes.val, (pack 23 (nats x.val)).length = 3680 := fun x hx => by rw [pack_length, nats_length, (h.lanes.2 x hx).1]
  rw [vectors, List.length_append, flat_length L, pack_length, nats_length]
  rcases h.gamma.1 with e | e <;> rw [e] <;> omega
theorem put_spec (W : Words64) (m : Moved) (out : alloc.vec.Vec U8) (h : Short m) (ho : out.val.length < 2 ^ 40) :
    Moved.put_vectors m out ⦃ r => bytes r.val = bytes out.val ++ vectors m ⦄ := by
  unfold Moved.put_vectors Moved.put_vectors_loop
  have a := h.lanes.1
  have g := h.gamma.1
  have get {T : Type} [Inhabited T] {l : List T} {i : ℕ} (hi : i < l.length) : l[i]! ∈ l := by
    rw [getElem!_pos l i hi]; exact List.getElem_mem hi
  have L : ∀ x ∈ m.lanes.val, (pack 23 (nats x.val)).length = 3680 := fun x hx => by rw [pack_length, nats_length, (h.lanes.2 x hx).1]
  apply WP.spec_bind (append_loop m.lanes (fun v => pack 23 (nats v.val)) 3680 out _ (fun x hx => (L x hx).le) (by omega) ?_ ?_)
  · intro x1 h1
    have l1 := grown h1
    rw [flat_length L] at l1
    refine spec_mono (put_wide_spec W x1 m.gamma.deref 49#usize (by omega) (by simp; omega) (by simp)) fun r hr => ?_
    rw [hr, h1, deref_val, show (49#usize : Usize).val = 49 from rfl, map_mod (nats_lt fun x hx => (h.gamma.2 x hx).trans P_lt), vectors]
    simp only [List.append_assoc]
  · intro i it it' x hi e hx
    simp only [Moved.put_vectors_loop.body, e, bind_tc_ok]
    step with vec_at as ⟨v, hv⟩
    have fit := h.lanes.2 _ (get hi)
    step with put_values_spec W x v.deref 23#usize hx (by rw [deref_val, hv, fit.1]; omega) (by simp)
      (fun y hy => (fit.2 y (by simpa [hv] using hy)).trans (by decide)) as ⟨y, hy⟩
    exact ⟨y, rfl, by rw [hy, deref_val, hv]⟩
  · intro it it' x e
    simp only [Moved.put_vectors_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem room_spec (W : Words64) (m : Moved) (h : Short m) : Moved.room m ⦃ _ => True ⦄ := by
  have := umax W
  have := h.lanes.1
  have := gamma_val
  unfold Moved.room
  step*
theorem bound_spec (W : Words64) {on} (sh : Share) (k : Keys) (h : ShareOn Tabled sh) (hk : FitBy on k) :
    fixed.bound sh k ⦃ r => bytes r.val.val = boundOf sh k ⦄ := by
  have := h.group.row.sizes
  have := h.me
  unfold fixed.bound
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, lift, bind_tc_ok]
  step with Store.encode_spec' W k hk as ⟨z, hz⟩
  step with digest_spec "frazil/second" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  step as ⟨v, hv⟩
  rw [hv, to_slice_val, ha, boundOf, ← hz, ← cast8]
  simp [joined, parts, Array.make, bytes]
theorem sealed_spec (W : Words64) (m : Moved) (b : Slice U8) (h : Short m) : Moved.sealed m b ⦃ r => bytes r.val = sealed (bytes b.val) m ⦄ := by
  unfold Moved.sealed
  step with room_spec W m h as ⟨n⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair]
  step with put_spec W m (alloc.vec.Vec.with_capacity U8 n) h (by simp) as ⟨x, hx⟩
  step with names_spec m.names as ⟨v, hv⟩
  refine spec_mono (digest_spec "frazil/moved" _ ⟨by decide +kernel, by decide +kernel⟩) fun a ha => ?_
  simp only [with_capacity_val, bytes_nil, List.nil_append] at hx
  rw [ha, sealed, ← hv, ← hx]
  simp [joined, parts, Array.make]
theorem fits_spec' (W : Words64) {on} (sh : Share) (k : Keys) (m : Moved) (h : ShareOn Tabled sh) (hk : FitBy on k) (f : FitMove sh m) :
    Moved.fits m sh k ⦃ r => (r = true ↔ Whole sh k m) ⦄ := by
  unfold Moved.fits Whole
  rw [fixed_eq, bind_tc_ok]
  by_cases c : Fixed sh.group.profile
  swap
  · simp [c]
  simp only [c, decide_true, if_true, full_slice, bind_tc_ok, true_and, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
  step with bound_spec W sh k h hk as ⟨z, hz⟩
  step with sealed_spec W m z.val.deref (short h f) as ⟨a, ha⟩
  refine spec_mono (same_spec _ _) fun r hr => ?_
  rw [hr, to_slice_val, to_slice_val, ← hz, ← deref_val z.val, ← ha]
  exact ⟨fun e => by rw [e], fun e => bytes_injective e⟩
theorem encode_spec' (W : Words64) (m : Moved) (h : Short m) : Moved.encode m ⦃ r => bytes r.val.val = storedMove m ⦄ := by
  have := umax W
  unfold Moved.encode
  step with room_spec W m h as ⟨n⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, lift, bind_tc_ok, uncurry_apply_pair, full_slice]
  step with names_spec m.names as ⟨v, hv⟩
  have lv : v.val.length = 132 := by rw [← bytes_length, hv, names_length]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 n) v.deref (by simp) as ⟨x1, h1⟩
  rw [with_capacity_val, List.nil_append, deref_val] at h1
  step with extend_spec x1 m.digest.to_slice (by simp [h1]; omega) as ⟨x2, h2⟩
  step with put_spec W m x2 h (by simp [h2, h1]; omega) as ⟨x3, h3⟩
  rw [h3, h2, h1, storedMove, ← hv]
  simp

end Refine.Frazil.Second.Proof
