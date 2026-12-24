import Refine.Graupel.Proof.WireRead
/-! # Residues modulo the primes of Q as bytes -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

namespace Residues
theorem limbs_val : graupel_fhe.opening.LIMBS = 6#usize := by unfold graupel_fhe.opening.LIMBS; rfl
@[step] theorem opening_degree_spec : graupel_fhe.opening.DEGREE ⦃ r => r.val = 15360 ⦄ := by
  unfold graupel_fhe.opening.DEGREE graupel_fhe.kernel.ROW
  step*
theorem bits_val : sharing.BITS = 28#u32 := by unfold sharing.BITS; rfl
theorem prime_bound : ∀ i < 6, 1 < prime i ∧ prime i < 2 ^ 28 := by decide +kernel
theorem primes_get : ∀ i < 6, (graupel_fhe.opening.PRIMES.val[i]!).val = prime i := by
  unfold graupel_fhe.opening.PRIMES; decide +kernel
theorem size_28 : (2 ^ 28 - 1 : ℕ).size = 28 := size_pow 28
theorem zz_mut {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem zz_get {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
theorem zz_new {Z : Type} (i : zeroize.Zeroize Z) (x : Z) : zeroize.Zeroizing.new i x = ok ⟨x⟩ := rfl
theorem residual_eq {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Residues
open Residues

@[step] theorem sharing_write_spec (x : Slice U32) (h : x.length % 2 = 0) (hl : x.length ≤ 2 ^ 24)
    (hx : ∀ y ∈ x.val, y.val < 2 ^ 28) : sharing.write x ⦃ r => bytes r.val.val = pack (2 ^ 28) (nats x.val) ⦄ := by
  have := usize_big
  have hx' : ∀ y ∈ nats x.val, y < 2 ^ 28 := fun y hy => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact hx z hz
  have h' : x.val.length % 2 = 0 := h
  have hl' : x.val.length ≤ 2 ^ 24 := hl
  unfold sharing.write
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  simp only [zz_new, bind_tc_ok]
  step as ⟨n, en⟩
  have en' : 2 * n.val = x.val.length := by scalar_tac
  refine index_loop _ (fun k o => bytes o.val.val = pack (2 ^ 28) ((nats x.val).take (2 * k))) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity, pack, le]) ?_ ?_
  · intro k it it' o hk e ho
    have hk' : k.val < n.val := hk
    have len : o.val.val.length = 7 * k.val := by
      have := congrArg List.length ho
      rw [bytes_length, pack_length, size_28, List.length_take_of_le (by simp; omega)] at this
      omega
    unfold sharing.write_loop.body
    simp only [e, bind_tc_ok, zz_mut, bits_val]
    step as ⟨i, ei⟩
    step as ⟨u, eu⟩
    step as ⟨u', eu'⟩
    step as ⟨i3, ei3⟩
    step as ⟨j, ej⟩
    step as ⟨v, ev⟩
    step as ⟨v', ev'⟩
    step as ⟨w, ew⟩
    have hu : u.val < 2 ^ 28 := hx u (eu ▸ List.getElem_mem _)
    have hv : v.val < 2 ^ 28 := hx v (ev ▸ List.getElem_mem _)
    have e1 : u'.val = u.val := by scalar_tac
    have e2 : w.val = v.val * 2 ^ 28 := by
      rw [ew, show v'.val = v.val by scalar_tac, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
    step as ⟨both, eo⟩
    have e3 : both.val = u.val + v.val * 2 ^ 28 := by rw [← e1, ← Rust.Scalar.or_high (e1 ▸ hu) e2]; exact eo
    step as ⟨arr, ear⟩
    step as ⟨s, es, ls⟩
    step as ⟨o', eo'⟩
    refine ⟨_, rfl, ?_⟩
    have two : (nats x.val).take (2 * (k.val + 1)) = (nats x.val).take (2 * k.val) ++ [u.val, v.val] := by
      rw [show 2 * (k.val + 1) = 2 * k.val + 1 + 1 by omega, List.take_add_one, List.take_add_one, List.append_assoc]
      simp only [nats, List.getElem?_map, eu, ev]
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simp [ei, ej, ei3]
    rw [two, pack_append _ _ (by rw [size_28, List.length_take_of_le (by simp; omega)]; omega)
      (fun y hy => hx' y (List.mem_of_mem_take hy)), ← ho, eo', bytes_append, es, List.slice, List.drop_zero, bytes_take,
      to_slice_val, ear, toLE_bytes 8 both.bv]
    congr 1
    rw [Nat.sub_zero, le_take _ (by norm_num), pack, size_28]
    rw [show both.bv.toNat = both.val from rfl, e3]; simp [Nat.ofDigits, Nat.mul_comm]
  · intro it it' o e ho
    unfold sharing.write_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, en', List.take_of_length_le (by simp)]⟩

namespace Residues
@[step] theorem sharing_length_spec (count : Usize) (h : count.val = 15360) : sharing.length count ⦃ r => r.val = 322560 ⦄ := by
  have := usize_big
  unfold sharing.length
  rw [limbs_val]
  step*
@[step] theorem share_bytes_spec : sharing.SHARE_BYTES ⦃ r => r.val = 322560 ⦄ := by
  unfold sharing.SHARE_BYTES
  step*
@[step] theorem low_spec : sharing.LOW ⦃ r => r.val = 2 ^ 28 - 1 ⦄ := by
  unfold sharing.LOW
  rw [bits_val]
  step as ⟨i, ei⟩
  have : i.val = 2 ^ 28 := by rw [ei]; simp [U64.size, U64.numBits]
  step*

theorem or_top32 (x y : U32) : (x ||| y).val / 2 ^ 31 = 0 ↔ x.val / 2 ^ 31 = 0 ∧ y.val / 2 ^ 31 = 0 := by
  rw [UScalar.val_or, Nat.or_div_two_pow]; simp

@[step] theorem over_spec (limb : Slice U32) (p : U64) (hp : 1 < p.val ∧ p.val < 2 ^ 28) (h : ∀ y ∈ limb.val, y.val < 2 ^ 28) :
    sharing.over limb p ⦃ r => (r.val / 2 ^ 31 = 0 ↔ ∀ y ∈ limb.val, y.val < p.val) ⦄ := by
  refine index_loop _ (fun k r => r.val / 2 ^ 31 = 0 ↔ ∀ y ∈ limb.val.take k, y.val < p.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk' : k.val < limb.val.length := by simpa using hk
    unfold sharing.over_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ea⟩
    have ea' : a.val = p.val := by scalar_tac
    step as ⟨b, eb⟩
    step as ⟨y, ey⟩
    have := h y (ey ▸ List.getElem_mem _)
    step as ⟨d, ed⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    have top : d.val / 2 ^ 31 = 0 ↔ y.val < p.val := by
      rw [ed, core.num.U32.wrapping_sub_val_eq, eb, ea', show UScalar.size .U32 = 2 ^ 32 by simp [U32.size, U32.numBits]]
      omega
    rw [show r'.val = (r ||| d).val from er, or_top32, hr, top, List.take_add_one, List.getElem?_eq_getElem hk', ← ey]
    simp only [Option.toList_some, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
  · intro it it' r e hr
    unfold sharing.over_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩

/-- Each word lies below the prime of its limb. -/
def InRange (v : List ℕ) : Prop := ∀ i < 6, ∀ y ∈ (v.drop (15360 * i)).take 15360, y < prime i

theorem read_loop0_spec (x : Slice U8) (n : Usize) (hn : n.val = 46080) (hx : x.val.length = 322560)
    (o : zeroize.Zeroizing (alloc.vec.Vec U32)) (ho : o.val.val = []) :
    sharing.read_loop0 ⟨0#usize, n⟩ x o ⦃ r => nats r.val.val = fields 28 92160 (number (bytes x.val)) ⦄ := by
  have := usize_big
  refine index_loop _ (fun k o => nats o.val.val = fields 28 (2 * k) (number (bytes x.val))) _ _ _ _ (by simp)
    (by simp [ho, fields, nats]) ?_ ?_
  · intro k it it' o hk e ho
    have len : o.val.val.length = 2 * k.val := by simpa using congrArg List.length ho
    unfold sharing.read_loop0.body
    simp only [e, bind_tc_ok, zz_mut, bits_val]
    refine spec_bind (index_mut_to _ 7#usize (by simp)) ?_
    rintro ⟨s, back⟩ ⟨es, eback⟩
    dsimp only at es eback ⊢
    have ls : s.val.length = 7 := by rw [es]; simp
    step as ⟨i, ei⟩
    step as ⟨i1, ei1⟩
    step as ⟨j, ej⟩
    step as ⟨s1, es1, ls1⟩
    step as ⟨s2, es2⟩
    step as ⟨both, eb⟩
    have eb' : both.val = number (bytes x.val) / 2 ^ (2 * k.val * 28) % 2 ^ 56 := by
      have : both = core.num.U64.from_le_bytes (back s2) := Rust.Scalar.ueq eb
      rw [this, u64_from_le, eback _ (by rw [es2]; scalar_tac), es2, es1, List.slice, ej, ei1, ei, Nat.add_sub_cancel_left,
        bytes_append, show bytes (List.drop (7#usize).val (Array.repeat 8#usize 0#u8).val) = List.replicate 1 0 from rfl,
        number_zeros, bytes_take, bytes_drop, number_part, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul]
      congr 3; omega
    step as ⟨m, em⟩
    step as ⟨a, ea⟩
    have ea' : a.val = both.val % 2 ^ 28 := by rw [← Rust.Scalar.and_low em]; exact ea
    step as ⟨a', ea2⟩
    step as ⟨v1, ev1⟩
    step as ⟨b, eb2⟩
    step as ⟨b', eb3⟩
    step as ⟨v3, ev3⟩
    refine ⟨_, rfl, ?_⟩
    have : both.val < 2 ^ 56 := eb' ▸ Nat.mod_lt _ (by positivity)
    have e1 : a'.val = both.val % 2 ^ 28 := by rw [← ea']; scalar_tac
    have e2 : b'.val = both.val / 2 ^ 28 := by
      rw [Nat.shiftRight_eq_div_pow] at eb2
      rw [← eb2]; scalar_tac
    rw [show 2 * (k.val + 1) = 2 * k.val + 1 + 1 by omega, fields_succ, fields_succ, ← ho, ev3, ev1]
    simp only [nats, List.map_append, List.map_cons, List.map_nil, e1, e2, eb']
    congr 3
    · exact Nat.mod_mod_of_dvd _ (by norm_num)
    · rw [show (2 : ℕ) ^ 56 = 2 ^ 28 * 2 ^ 28 by norm_num, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add,
        Nat.add_mul]
  · intro it it' o e ho
    unfold sharing.read_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, hn]⟩

theorem read_loop1_spec (count : Usize) (hc : count.val = 15360) (o : zeroize.Zeroizing (alloc.vec.Vec U32))
    (hl : o.val.val.length = 92160) (ho : ∀ y ∈ o.val.val, y.val < 2 ^ 28) :
    sharing.read_loop1 ⟨0#usize, 6#usize⟩ count o 0#u32 ⦃ r => (r.val / 2 ^ 31 = 0 ↔ InRange (nats o.val.val)) ⦄ := by
  have := usize_big
  refine index_loop _ (fun k r => r.val / 2 ^ 31 = 0 ↔ ∀ i < k, ∀ y ∈ ((nats o.val.val).drop (15360 * i)).take 15360, y < prime i)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk' : k.val < 6 := hk
    unfold sharing.read_loop1.body
    simp only [e, bind_tc_ok, zz_get]
    step as ⟨a, ea⟩
    step as ⟨j, ej⟩
    step as ⟨b, eb⟩
    step as ⟨s, es, ls⟩
    step as ⟨p, ep⟩
    have ep' : p.val = prime k.val := by rw [← primes_get _ hk', ep, getElem!_pos]
    have es' : s.val = (o.val.val.drop (15360 * k.val)).take 15360 := by
      rw [es, List.slice, ea, eb, ej, hc]; congr 1; omega; rw [Nat.mul_comm]
    have := ep' ▸ prime_bound _ hk'
    have : ∀ y ∈ s.val, y.val < 2 ^ 28 := fun y hy => ho y (List.mem_of_mem_drop (List.mem_of_mem_take (es' ▸ hy)))
    step as ⟨d, ed⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [show r'.val = (r ||| d).val from er, or_top32, hr, ed, es', ep', Nat.forall_lt_succ_right]
    simp only [nats, ← List.map_drop, ← List.map_take, List.forall_mem_map]
  · intro it it' r e hr
    unfold sharing.read_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

@[step] theorem sharing_read_spec (x : Slice U8) (count : Usize) (hc : count.val = 15360) (hx : x.val.length = 322560) :
    sharing.read x count ⦃ r => match r with
      | .Ok v => nats v.val.val = fields 28 92160 (number (bytes x.val)) ∧ InRange (nats v.val.val)
      | .Err k => k = .Malformed ∧ ¬ InRange (fields 28 92160 (number (bytes x.val))) ⦄ := by
  have := usize_big
  unfold sharing.read
  rw [limbs_val]
  step as ⟨n, en⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨a, ea⟩
  simp only [zz_new, bind_tc_ok]
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  refine spec_bind (read_loop0_spec x c (by omega) hx _ rfl) fun o ho => ?_
  refine spec_bind (read_loop1_spec count hc o (by simpa using congrArg List.length ho)
    fun y hy => fields_lt (by rw [← ho]; exact List.mem_map.2 ⟨y, hy, rfl⟩)) fun r hr => ?_
  step as ⟨r', er⟩
  step as ⟨t, et⟩
  step as ⟨f, ef⟩
  rw [er, Nat.shiftRight_eq_div_pow] at et
  split
  · exact (spec_ok _).2 ⟨ho, hr.1 (by rw [← et]; scalar_tac)⟩
  · exact (spec_ok _).2 ⟨rfl, fun h => by have := hr.2 (ho ▸ h); scalar_tac⟩
end Residues
end Refine.Graupel
