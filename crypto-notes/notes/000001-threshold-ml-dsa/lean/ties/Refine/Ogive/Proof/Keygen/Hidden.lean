import Refine.Ogive.Proof.Keygen.Run
import Refine.Ogive.Proof.Nonce.Tools
import Refine.Mldsa.Proof.EncodeBase
/-! # The hidden images of round 3 -/
noncomputable section
namespace Refine.Ogive.Keygen
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly AllRed read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns}
open Refine.Mldsa (Written)
variable {x : keygen.KeyGen} {u : KeyRun}

omit X in
theorem bitAt_append (a b : Bytes) (e : ℕ) : bitAt (a ++ b) e = if e < 8 * a.length then bitAt a e else bitAt b (e - 8 * a.length) := by
  unfold bitAt
  simp only [List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), show (e - 8 * a.length) / 8 = e / 8 - a.length by omega,
      show (e - 8 * a.length) % 8 = e % 8 by omega]
omit X in
theorem bitString_append {a : List Bool} (b : List Bool) (h : a.length % 8 = 0) : bitString (a ++ b) = bitString a ++ bitString b := by
  refine bits_ext (by simp; omega) fun e => ?_
  rw [bitAt_append, bitAt_bitString, bitAt_bitString, bitAt_bitString, bitString_length, show 8 * ((a.length + 7) / 8) = a.length by omega]
  simp only [List.getD_eq_getElem?_getD]
  split
  · next c => rw [List.getElem?_append_left c]
  · rw [List.getElem?_append_right (by omega)]
theorem pack_succ (f : ℕ → ℕ) (l : ℕ) :
    pack 23 (upTo (256 * (l + 1)) f) = pack 23 (upTo (256 * l) f) ++ pack 23 (upTo 256 fun j => f (256 * l + j)) := by
  rw [pack, pack, pack, ← bitString_append _ (by rw [flat_len (m := 23) fun _ _ => lowBits_length ..]; simp; omega), ← List.flatMap_append]
  simp only [upTo, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
  rfl
omit X in
theorem packQ_length (w : Vec 6 Fq) : (packQ w).length = 4416 := by rw [packQ, pack_length]; simp
theorem put_polys_spec {v : alloc.vec.Vec Poly} {w : Vec 6 Fq} (hv : IsImage v.val w) (a : Usize) (out : Slice U8)
    (ha : a.val + 4416 ≤ out.val.length) :
    keygen.KeyGen.put_image_loop ⟨0#usize, v.len⟩ a out v ⦃ r => Written r.val out.val a.val (packQ w) ⦄ := by
  unfold keygen.KeyGen.put_image_loop
  have := out.property
  have n : v.len.val = 6 := by simpa using hv.1
  refine index_loop _ (fun k (o : Slice U8) => Written o.val out.val a.val (pack 23 (upTo (256 * k) (entry w)))) _ _ _ _ (by simp)
    (by simpa [pack, upTo, bitString] using Mldsa.Written.nil (i := a.val) out.val (by omega)) ?_ ?_
  · intro l it it' o hl en ho
    unfold nextOf at en
    simp only [keygen.KeyGen.put_image_loop.body, en, bind_tc_ok]
    have l6 := hv.1; have lo := ho.length
    step as ⟨p, hp⟩
    have hp : p = v.val[l.val]! := by rw [hp, getElem!_pos]
    step as ⟨i, hi⟩
    step as ⟨i1, e1⟩
    refine spec_bind (Mldsa.pack_spec p 23#u32 o i1 (by decide) (by decide) (fun j hj => (hp ▸ hv.2.1.2 l.val (by omega) j hj).trans (by decide))
      (by show _ + 32 * 23 ≤ _; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [simpleBitPack_eq] at ho'
    rw [pack_succ, show (upTo 256 fun j => entry w (256 * l.val + j)) = upTo 256 fun j => (p.val[j]!).val from
      List.map_congr_left fun j hj => by
        have : j < 256 := List.mem_range.1 hj
        rw [← hv.2.2, Fx.entry_fqs hv.2.1 (by omega), word, hp, show (256 * l.val + j) / 256 = l.val by omega,
          show (256 * l.val + j) % 256 = j by omega]]
    exact ho.append ho' (by rw [pack_length]; simp; omega)
  · intro it it' o en ho
    unfold nextOf at en
    simp only [keygen.KeyGen.put_image_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [n] at ho⟩
theorem own_image_spec (C : Computes φ) (h : IsKeyRun φ x u) {m A} (hm : IsMat m A) (c : U16) (a : Usize) (out : Slice U8)
    (ha : a.val + 4416 ≤ out.val.length) : keygen.KeyGen.put_image x m c a out ⦃ b r => r.val.length = out.val.length ∧
      match piece φ u.τ (u.seedOf φ c.val) u.t.sid c.val with
      | some y => b = true ∧ Written r.val out.val a.val (packQ (image A y))
      | none => b = false ⦄ := by
  unfold keygen.KeyGen.put_image
  simp only [terms_eq, bind_tc_ok, whole]
  refine spec_bind (dealt_seed_spec C h c) fun w hw => spec_bind (piece_spec C h.terms _ _ c) fun o ho => ?_
  rw [arr_bytes hw, h.t.sid] at ho
  generalize piece φ u.τ (u.seedOf φ c.val) u.t.sid c.val = z at ho
  cases ho with
  | none => exact (spec_ok _).2 ⟨rfl, rfl⟩
  | some hy =>
    refine spec_bind (image_spec hm (by decide) hy.1) fun v hv => spec_bind (put_polys_spec hv a out ha) fun r hr => ?_
    exact (spec_ok _).2 ⟨hr.length, rfl, hr⟩
theorem hidden_images_spec (C : Computes φ) (h : IsKeyRun φ x u) (h3 : 3 ≤ u.t.round) : keygen.KeyGen.hidden_images x
    ⦃ (Gave (fun v z => Same v z ∧ z.length = u.τ.hiddenLen u.i) · (u.hidden φ)) ⦄ := by
  unfold keygen.KeyGen.hidden_images KeyRun.hidden keygen.KeyGen.hidden_images_loop
  have := usize_big; have d5 := h.t.fit.dealt_le u.i; have hc := hidden_cases u.τ u.i
  have d1 : u.τ.deals u.i ≤ 1 := Nat.min_le_right ..
  have d5 : (u.τ.dealt u.i).length ≤ 5 := d5
  refine spec_bind (own_dealt_spec h) fun dealt hd => spec_bind (matrix_spec _) fun r hr => ?_
  rw [h.t.rho] at hr
  have n : dealt.len.val = (u.τ.dealt u.i).length := by rw [← hd]; simp
  refine try_then hr (fun _ => residual_err _ _) fun m A _ hm => spec_bind (deals_spec n) fun i1 e1 => ?_
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  rw [e4, n] at e5
  step as ⟨len, el⟩
  have el : len.val = u.τ.hiddenLen u.i := by rw [Terms.hiddenLen]; omega
  step as ⟨v, hv, lv⟩
  have hv : bytes v.val = zeros (u.τ.hiddenLen u.i) := by rw [hv, el, bytes_zeros]
  have lv : v.val.length = u.τ.hiddenLen u.i := (length_of hv).trans (zeros_length _)
  simp only [wiped_new, bind_tc_ok]
  generalize hf : (fun U => piece φ u.τ (u.seedOf φ U) u.t.sid U) = f
  refine spec_bind (Pₘ := fun y : Bool × alloc.vec.Vec U8 => y.2.val.length = v.val.length ∧ match (u.τ.dealt u.i).mapM f with
    | some l => y.1 = true ∧ Written y.2.val v.val (64 * u.τ.deals u.i) (l.flatMap (packQ <| image A ·)) ∧ l.length = (u.τ.dealt u.i).length
    | none => y.1 = false) ?_ fun ⟨good, o⟩ ⟨lo, ho⟩ => ?_
  · refine index_loop _ (fun k (y : Bool × alloc.vec.Vec U8) => y.2.val.length = v.val.length ∧ match ((u.τ.dealt u.i).take k).mapM f with
      | some l => y.1 = true ∧ Written y.2.val v.val (64 * u.τ.deals u.i) (l.flatMap (packQ <| image A ·)) ∧ l.length = k
      | none => y.1 = false) _ _ _ _ (by simp) ⟨rfl, rfl, Mldsa.Written.nil (i := 64 * u.τ.deals u.i) v.val (by omega), rfl⟩ ?_ ?_
    · rintro k it it' ⟨good, o⟩ hk en ⟨lo, ho⟩
      unfold nextOf at en
      simp only [keygen.KeyGen.hidden_images_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      dsimp only at lo ho
      refine spec_bind (nats_vec hd k (by omega)) fun c hc' => ?_
      step as ⟨i3, e3⟩
      step as ⟨i6, e6⟩
      rw [e3] at e6
      step as ⟨i7, e7⟩
      refine spec_bind (own_image_spec C h hm c i7 _ (by show _ ≤ o.val.length; omega)) fun ⟨b, r⟩ ⟨lr, hr⟩ => (spec_ok _).2 ⟨_, rfl, lr.trans lo, ?_⟩
      rw [List.take_succ_eq_append_getElem (by omega), List.mapM_append, ← hc']
      rw [show piece φ u.τ (u.seedOf φ c.val) u.t.sid c.val = f c.val from congrFun hf _] at hr
      revert ho hr
      cases ((u.τ.dealt u.i).take k.val).mapM f <;> cases e : f c.val <;> intro ho hr <;> simp [e]
      · simp [show good = false from ho]
      · simp [show good = false from ho]
      · simp [show b = false from hr]
      · refine ⟨ho.1, hr.1, ho.2.1.append hr.2 ?_, ho.2.2⟩
        rw [flat_len (m := 4416) fun _ _ => packQ_length _, ho.2.2]; omega
    · rintro it it' ⟨good, o⟩ en hy
      unfold nextOf at en
      simp only [keygen.KeyGen.hidden_images_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [n, List.take_length] at hy⟩
  revert ho
  cases (u.τ.dealt u.i).mapM f <;> intro ho
  · rw [show good = false from ho]; exact (spec_ok _).2 rfl
  rename_i l
  rw [show good = true from ho.1]
  have ll : (l.flatMap (packQ <| image A ·)).length = 4416 * (u.τ.dealt u.i).length := by
    rw [flat_len (m := 4416) fun _ _ => packQ_length _, ho.2.2]
  have e : bytes o.val = zeros (64 * u.τ.deals u.i) ++ l.flatMap (packQ <| image A ·) := by
    rw [ho.2.1.1, hv, List.drop_eq_nil_of_le (by simp [ll, Terms.hiddenLen]), List.append_nil, zeros, List.take_replicate,
      min_eq_left (by omega)]; rfl
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (opening_spec C h h3) fun w hw => spec_bind (image_pad_spec C h.t h3 x.i (deref_bytes hw) len) fun p hp => ?_
  rw [h.i.1, el] at hp
  have lp : p.deref.val.length = u.τ.hiddenLen u.i := (length_of (deref_bytes hp)).trans (H_length ..)
  refine spec_bind (xor_spec _ _ (by show o.val.length ≤ p.deref.val.length; dsimp only at lo; omega)) fun r hr => ?_
  refine spec_bind (vec_bytes (x := xor (bytes o.val) (bytes p.deref.val)) (by rw [deref_val]; exact hr.2)) fun z hz => (spec_ok _).2 ?_
  rw [e, deref_bytes hp] at hz
  exact ⟨hz, by simp [ll, Board.imagePad, Terms.hiddenLen]⟩
end Refine.Ogive.Keygen
