import Refine.RimeEarned.Proof.Respond.Masks
import Refine.RimeEarned.Proof.Accept
import Refine.RimeEarned.Proof.Wire
/-! # Responses -/
noncomputable section
namespace Refine.RimeEarned.Resp
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group} {T : Type}
variable {sx : signer.Signer} {a : Signer}
theorem unmasked_row (w : alloc.vec.Vec SignedPoly) (z : alloc.vec.Vec Poly) (l : Usize) (shift : alloc.vec.Vec I32) {n} {Y S : ℕ → ℤ}
    (hl : l.val < n) (hw : Holds n w.val Y) (ls : shift.val.length = 256) (hs : ∀ i < 256, (shift.val[i]!).val = S (256 * l.val + i))
    (hz : Words n z.val fun p => if p < 256 * l.val then (Y p + S p) % 2 ^ 32 else 0) :
    respond.unmasked_loop0_loop0 ⟨0#usize, 256#usize⟩ w z l shift
      ⦃ r => r.1 = w ∧ Words n r.2.val fun p => if p < 256 * (l.val + 1) then (Y p + S p) % 2 ^ 32 else 0 ⦄ := by
  unfold respond.unmasked_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec SignedPoly × alloc.vec.Vec Poly × alloc.vec.Vec I32) => s.1 = w ∧ s.2.2 = shift ∧
    Words n s.2.1.val fun p => if p < 256 * l.val + k then (Y p + S p) % 2 ^ 32 else 0) _ _ _ _ (by simp) ⟨rfl, rfl, hz⟩ ?_ ?_
  · rintro i it it' ⟨w', z, s'⟩ hi e ⟨a0, a0', h⟩
    have hi : i.val < 256 := hi
    dsimp only at a0 a0' h
    subst w' s'
    have lz := h.1
    unfold respond.unmasked_loop0_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (vec_index _ l (by rw [hw.1]; exact hl)) fun u hu => spec_bind (Mldsa.read_spec u i hi) fun i1 h1 => ?_
    refine spec_bind (vec_index _ i (by omega)) fun i2 h2 => spec_bind (Signed.vec_write z l (by omega)) ?_
    rintro ⟨t, back⟩ ⟨ht, hback⟩
    refine spec_bind (Array.update_spec t i _ (by simpa using hi)) fun t2 ht2 => (spec_ok _).2 ⟨_, rfl, rfl, rfl, ?_⟩
    dsimp only
    rw [hback]
    refine h.write (G := fun _ => 0) (by omega) (by omega) (by omega) ht ht2 ?_
    rw [← hw.at hl hi, ← hs _ hi, ← hu, ← h1, ← h2, IScalar.hcast_val_eq, core.num.I32.wrapping_add_val_eq, Int.bmod_def]
    simp only [UScalarTy.U32_numBits_eq, IScalarTy.I32_numBits_eq]
    split <;> omega
  · rintro it it' ⟨_, z, _⟩ e ⟨rfl, rfl, h⟩
    unfold respond.unmasked_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
theorem unmasked_spec {u z} (hu : IsReady ρ u z) (share : Slice SignedPoly) {X} (hx : Holds ρ.l share.val X ∧ Within (256 * ρ.l) (2 ^ 24) X) :
    respond.unmasked u share ⦃ r => Wraps ρ.l r.val fun p => z.y p + times z.c X p ⦄ := by
  have ln : share.len.val = ρ.l := by simpa using hx.1.1
  unfold respond.unmasked
  refine spec_bind (zero_rows _) fun v hv => ?_
  rw [ln] at hv
  step as ⟨w0, hw0⟩
  unfold respond.unmasked_loop0
  refine index_loop _ (fun k (s : session.Ready × alloc.vec.Vec Poly) => s.1 = u ∧ Words ρ.l s.2.val fun p =>
    if p < 256 * k then (z.y p + times z.c X p) % 2 ^ 32 else 0) _ _ _ _ (by simp) ⟨rfl, hw0 ▸ hv.start _⟩ ?_ ?_
  · rintro l it it' ⟨u', w⟩ hl e ⟨a0, a1⟩
    have hl : l.val < ρ.l := by omega
    dsimp only at a0 a1
    subst u'
    unfold respond.unmasked_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index _ l (by rw [hx.1.1]; exact hl)) fun t ht => ?_
    refine spec_bind (ht ▸ times_spec hu.c hx.1 hx.2 hl) fun t1 h1 => ?_
    simp only [lift, bind_tc_ok]
    obtain ⟨v1, e1, r1⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneI32 (Array.to_slice t1) fun _ _ => rfl)
    rw [e1, bind_tc_ok]
    step as ⟨sh, hsh⟩
    have es : sh.val = t1.val := by rw [hsh, ← Array.val_to_slice t1, r1]; rfl
    refine spec_bind (unmasked_row u.y w l sh hl hu.y.1 (by rw [es]; simp) (by rw [es]; exact h1) a1) fun ⟨w1, z1⟩ ⟨g1, g2⟩ => ?_
    dsimp only at g1 g2
    subst g1
    exact (spec_ok _).2 ⟨_, rfl, rfl, g2⟩
  · rintro it it' ⟨u', w⟩ e ⟨-, h⟩
    unfold respond.unmasked_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.stop (by rw [ln])⟩
theorem unmasked_small {u z} (hu : IsReady ρ u z) {X} (hx : Within (256 * ρ.l) (2 ^ 24) X) {p} (hp : p < 256 * ρ.l) :
    -2 ^ 30 ≤ z.y p + times z.c X p ∧ z.y p + times z.c X p ≤ 2 ^ 30 := by
  have a := abs_le.1 (hu.y.2 p hp); have b := abs_le.1 (times_within hu.c.2.2 hx p hp)
  push_cast at a b; omega

/-! ## In the clear -/
theorem put_clear_spec (hρ : a.g.ρ.Sizes) {u z} (hu : IsReady a.g.ρ u z) (share : Slice SignedPoly) {X}
    (hx : Holds a.g.ρ.l share.val X ∧ Within (256 * a.g.ρ.l) (2 ^ 24) X) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 2 ^ 20) :
    respond.put_clear share u out ⦃ b r => b = (a.clear X z).isSome ∧ bytes r.val = bytes out.val ++ (a.clear X z).getD [] ∧
      r.val.length ≤ out.val.length + 4256 ⦄ := by
  have := hρ.k
  have ln : share.len.val = a.g.ρ.l := by simpa using hx.1.1
  have small (p) := unmasked_small hu hx.2 (p := p)
  unfold respond.put_clear Signer.clear
  refine spec_bind (unmasked_spec hu share hx) fun w hw => spec_bind (places_spec _ (by omega)) fun k hk => ?_
  rw [ln] at hk
  generalize eZ : (fun p => z.y p + times z.c X p) = Z at hw
  replace eZ (p) : z.y p + times z.c X p = Z p := congrFun eZ p
  simp only [eZ] at small ⊢
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Poly × U32 => Words a.g.ρ.l r.1.val (fun p => (Z p + 2 ^ 18) % 2 ^ 32) ∧
    (r.2 = 0#u32 ↔ ∀ p < 256 * a.g.ρ.l, -2 ^ 18 ≤ Z p ∧ Z p < 2 ^ 18)) ?_ ?_
  · unfold respond.put_clear_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec Poly × U32) => Words a.g.ρ.l r.1.val (fun p => if p < k then (Z p + 2 ^ 18) % 2 ^ 32
      else Z p % 2 ^ 32) ∧ (r.2 = 0#u32 ↔ ∀ p < k, -2 ^ 18 ≤ Z p ∧ Z p < 2 ^ 18)) _ _ _ _ (by simp) ⟨hw.start _, by simp⟩ ?_ ?_
    · rintro p it it' ⟨r, o⟩ hp e ⟨h, a3⟩
      dsimp only at h a3
      have lr := h.1
      unfold respond.put_clear_loop.body
      simp only [e, bind_tc_ok, lift]
      refine spec_bind (div_spec p) fun i hi => spec_bind (vec_index r i (by omega)) fun t ht => spec_bind (rem_spec p) fun j hj => ?_
      refine spec_bind (Mldsa.read_spec t j (show _ < 256 by omega)) fun y hy => ?_
      refine spec_bind (Pₘ := fun s : U32 => s.val = 2 ^ 18) (by step*) fun i3 h3 => ?_
      have e6 := moved true y i3 (h.read (by omega) hi hj ht hy) (M := 2 ^ 18) (by rw [h3]; rfl)
      simp only [if_true] at e6
      generalize core.num.U32.wrapping_add y i3 = s at e6
      refine spec_bind (div_spec p) fun i' hi' => spec_bind (Signed.vec_write r i' (by omega)) ?_
      rintro ⟨a2, back⟩ ⟨e2, hback⟩
      refine spec_bind (rem_spec p) fun j' hj' => spec_bind (Array.update_spec a2 j' s (by simp; omega)) fun a3' e3 => ?_
      step as ⟨i8, h8⟩
      refine ⟨_, rfl, by dsimp only; rw [hback]; exact h.write (by omega) hi' hj' e2 e3 e6, ?_⟩
      have z8 : o ||| i8 = 0#u32 ↔ o = 0#u32 ∧ i8.val = 0 := by
        rw [UScalar.eq_equiv, UScalar.eq_equiv, UScalar.val_or]; exact Nat.or_eq_zero_iff
      have := small p.val (by omega)
      dsimp only
      rw [z8, a3, h8, Nat.shiftRight_eq_div_pow, Nat.forall_lt_succ_right]
      exact and_congr_right fun _ => by omega
    · rintro it it' ⟨r, o⟩ e ⟨h, a3⟩
      unfold respond.put_clear_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.stop hk, hk ▸ a3⟩
  rintro ⟨z1, o⟩ ⟨g1, g3⟩
  dsimp only at g1 g3
  simp only [uncurry_apply_pair, ct.open, bind_tc_ok, decide_eq_true_eq]
  split <;> rename_i c
  swap; · rw [if_neg fun e => c (g3.2 e)]; simp
  have fit := g3.1 c
  rw [if_pos fit]
  refine spec_bind (put_values_spec _ 19#u32 out (m := 19) (n := a.g.ρ.l) (Z := fun p => Z p + 2 ^ 18) rfl (by omega) (by omega)
    (by rw [deref_val]; exact g1.congr fun p hp => by have := fit p hp; omega) (fun p hp => by have := fit p hp; omega) (by omega))
    fun r hr => (spec_ok _).2 ⟨rfl, hr, ?_⟩
  have := congrArg List.length hr
  rw [List.length_append, packed_length _ _ _ (by omega), bytes_length, bytes_length] at this
  show r.val.length ≤ _
  omega
theorem bits_concat (l : List Bool) (b : Bool) : bitsToInteger (l ++ [b]) = bitsToInteger l + b.toNat * 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToInteger]
  | cons u l ih =>
    have e (l : List Bool) : bitsToInteger (u :: l) = 2 * bitsToInteger l + u.toNat := by rewrite [Fips204.bitsToInteger_fun]; rfl
    rw [List.cons_append, e, e, ih, List.length_cons, pow_succ]; ring
theorem bits_lt (l : List Bool) : bitsToInteger l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToInteger]
  | cons u l ih =>
    have e : bitsToInteger (u :: l) = 2 * bitsToInteger l + u.toNat := by rewrite [Fips204.bitsToInteger_fun]; rfl
    have := Bool.toNat_le u
    rw [e, List.length_cons, pow_succ]; omega
/-- The attempt at place m of the list is flagged. -/
theorem flagged_at {ready : Slice (Option session.Ready)} {f : ℕ → Option Ready}
    (hr : ∀ j (h : j < ready.val.length), Option.Rel (IsReady ρ) ready.val[j] (f j)) {list : Slice Usize}
    (hl : ∀ j ∈ nats list.val, j < ready.length ∧ (f j).isSome) {m : ℕ} (hm : m < list.val.length) :
    (list.val[m]!).val < ready.val.length ∧ ∃ u, ready.val[(list.val[m]!).val]! = some u ∧ IsReady ρ u ((f (list.val[m]!).val).getD default) := by
  have ⟨li, fi⟩ := hl _ (get_mem (j := m) (by rwa [nats_length]))
  rw [nats_at] at li fi
  have hu := hr _ li
  obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 fi
  rw [ez, ← getElem!_pos ready.val _ li] at hu
  refine ⟨li, ?_⟩
  generalize ready.val[(list.val[m]!).val]! = o at hu
  cases hu with
  | some hu => exact ⟨_, rfl, by rwa [ez]⟩
theorem put_all_clear_spec (hρ : a.g.ρ.Sizes) (share : Slice SignedPoly) {X}
    (hx : Holds a.g.ρ.l share.val X ∧ Within (256 * a.g.ρ.l) (2 ^ 24) X) (ready : Slice (Option session.Ready)) {f : ℕ → Option Ready}
    (hr : ∀ j (h : j < ready.val.length), Option.Rel (IsReady a.g.ρ) ready.val[j] (f j)) (list : Slice Usize)
    (hl : list.length ≤ 4 ∧ ∀ j ∈ nats list.val, j < ready.length ∧ (f j).isSome) (out : alloc.vec.Vec U8) (ho : out.length ≤ 2 ^ 16) :
    respond.put_all_clear share ready list out ⦃ r => let z := (nats list.val).map fun j => a.clear X ((f j).getD default)
      bytes r.val = bytes out.val ++ (le 1 (bitsToInteger (z.map (·.isSome))) ++ z.flatMap (·.getD [])) ⦄ := by
  have big := usize_big
  have l4 : list.val.length ≤ 4 := hl.1
  have ho : out.val.length ≤ 2 ^ 16 := ho
  unfold respond.put_all_clear respond.put_all_clear_loop
  refine spec_bind (alloc.vec.Vec.push_spec out 0#u8 (by omega)) fun out1 e1 => ?_
  refine index_loop _ (fun m (s : alloc.vec.Vec U8) => let z := ((nats list.val).take m).map fun j => a.clear X ((f j).getD default)
    ∃ h t, s.val = out.val ++ h :: t ∧ t.length ≤ 4256 * m ∧ h.val = bitsToInteger (z.map (·.isSome)) ∧ bytes t = z.flatMap (·.getD []))
    _ _ _ _ (by simp) ⟨0#u8, [], e1, by simp, by rewrite [bitsToInteger_form]; rfl, rfl⟩ ?_ ?_
  · rintro m it it' s hm e ⟨h, t, a3, a4, a5, a6⟩
    have hm : m.val < list.val.length := by simpa using hm
    have hm' : m.val < (nats list.val).length := by simpa using hm
    obtain ⟨li, u, eu, hu⟩ := flagged_at hr hl.2 hm
    unfold respond.put_all_clear_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index list m hm) fun i hi => spec_bind (slice_index ready i (hi ▸ li)) fun o eo => ?_
    rw [eo, hi, eu, map_take _ _ hm', nats_at]
    generalize (f (list.val[m.val]!).val).getD default = z at hu
    have lt : ((nats list.val).take m.val).length = m.val := by rw [List.length_take]; omega
    dsimp only
    refine spec_bind (put_clear_spec hρ hu share hx s (by rw [a3, List.length_append, List.length_cons]; omega)) fun ⟨b, o2⟩ ⟨g1, g2, g3⟩ => ?_
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    have e3 : (core.convert.num.FromU8Bool.from b).val = b.toNat := by cases b <;> rfl
    generalize core.convert.num.FromU8Bool.from b = i3 at e3
    step as ⟨i4, h4⟩
    have p : 2 ^ m.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have e4 : i4.val = b.toNat * 2 ^ m.val := by
      have := Bool.toNat_le b
      rw [h4, e3, Nat.shiftLeft_eq, show U8.size = 256 by simp [U8.size, U8.numBits]]
      exact Nat.mod_eq_of_lt (by nlinarith)
    have e2 : o2.val = out.val ++ h :: (t ++ unbytes ((a.clear X z).getD [])) :=
      bytes_injective (by rw [g2, a3]; simp [bytes_append])
    refine spec_bind (vec_mut o2 _ (by rw [e2, vec_len_val]; simp)) ?_
    rintro ⟨w, back⟩ ⟨hw, hback⟩
    dsimp only at hw hback
    have ew : w = h := by rw [hw, e2, vec_len_val]; simp
    refine (spec_ok _).2 ⟨_, rfl, w ||| i4, t ++ unbytes ((a.clear X z).getD []), by rw [hback, e2, vec_len_val]; simp,
      by rw [e2, a3] at g3; simp at g3 ⊢; omega, ?_, ?_⟩
    · have := bits_lt ((((nats list.val).take m.val).map fun j => a.clear X ((f j).getD default)).map (·.isSome))
      rw [List.length_map, List.length_map, lt, ← a5] at this
      rw [ew, Rust.Scalar.or_high this e4, a5, List.map_append, List.map_singleton, bits_concat, List.length_map, List.length_map, lt, g1]
    · rw [bytes_append, a6, List.flatMap_append]; simp
  · rintro it it' s e ⟨h, t, a3, -, a5, a6⟩
    unfold respond.put_all_clear_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a5 a6
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [a3, bytes_append, bytes_cons, ← a5, ← a6, le_one]; rfl
end Refine.RimeEarned.Resp
