import Refine.MoulinMajorityFull.Proof.PackedDealRunStreams
open Common Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority Refine.MoulinMajorityFull
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem pk_streams_spec {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (hm : m = Moulin.P ∨ m = q)
    {H : Here G} {x : link.Link} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0)
    {b : Bool} {label : Str} {w : String} (hw : Spells label w) (nm : Slice U8)
    (hname : bytes nm.val = text (if b then "kept" else "plain")) (pairs : Slice (Array Usize 2#usize))
    (hp : ∀ a ∈ pairs.val, DealPairOk H x a) (count : Usize) (hc : count.val ≤ 2 ^ 21)
    (hbig : count.val * pairs.val.length ≤ Usize.max)
    (hu : ∀ k < pairs.val.length, (dealPairStream H w b m pairs.val k).Unspent' m 0 count.val) :
    packed.deal.streams I x label nm pairs count ⦃ r => r.val.length = count.val * pairs.val.length ∧ Goods L r.val ∧
      ∀ k < pairs.val.length, ∀ g < count.val,
        (r.val.map L.val).getD (count.val * k + g) 0 = ((dealPairStream H w b m pairs.val k).draw m g : ZMod m) ⦄ := by
  have hmod : dealMore b (m == q) = [text (if b then "kept" else "plain"), MoulinMajority.le 8 m] := by
    rcases hm with rfl | rfl <;> simp [dealMore, modulus]
  have hwid : (m.log2 + 8) / 8 = 3 ∨ (m.log2 + 8) / 8 = 6 := by
    rcases hm with rfl | rfl
    · exact .inr (by decide +kernel)
    · exact .inl (by decide +kernel)
  unfold packed.deal.streams
  obtain ⟨mo, emo, hmo⟩ := spec_imp_exists L.modulus
  simp only [emo, Std.lift, bind_tc_ok]
  have emod : bytes (core.num.U64.to_le_bytes mo).val = MoulinMajority.le 8 m := by rw [u64_to_le, hmo]
  step as ⟨i2, hi2⟩
  obtain ⟨z, ez, hz1, hz2⟩ := spec_imp_exists L.zero
  simp only [ez, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ z i2 (L.clone z) as ⟨v, ev, hvl⟩
  simp only [secret.Secret.new, bind_tc_ok]
  have hvr : v.val = List.replicate i2.val z := by simpa using ev
  refine spec_mono (pk_streams_outer L hwid f hx hl hn hw pairs hp nm (core.num.U64.to_le_bytes mo)
    (by rw [hname, emod, hmod]) count hc hbig hu v 0#usize (by simp) (by rw [hvr]; simp [hi2]) (by
      intro y hy; rw [hvr] at hy; rw [List.eq_of_mem_replicate hy]; exact hz1)
    (by intro i hi; rw [hvr]; simp [List.getD_eq_getElem?_getD, hz2])) ?_
  rintro r ⟨r1, r2, r3⟩
  refine ⟨r1, r2, fun k hk g hg => ?_⟩
  have hlt : count.val * k + g < count.val * pairs.val.length := by
    have := Nat.mul_le_mul_left count.val (show k + 1 ≤ pairs.val.length by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  rw [r3 _ hlt, ← dealAddedAt_eq, dealAddedAt_rows m H w b pairs.val (rowStarts count.val pairs.val.length) count.val
    true 0 (fun k hk => by rw [rowStarts_getD hk, Nat.zero_add]) k g hg, if_pos ⟨Nat.zero_le _, by omega⟩,
    if_pos rfl, one_mul, Nat.sub_zero]
end Refine.MoulinMajorityFull.Packed
