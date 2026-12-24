import Refine.GlazeLasting.Proof.Setup.Transfers.Base
import Refine.MoulinUnaided.Proof.ChannelTask
/-! # Links -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Turns
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (Words64 cshake)

theorem le_cast (a : Usize) : [byte (UScalar.cast .U8 a)] = le 1 a.val := by
  simp only [le, List.range_one, List.map, pow_zero, Nat.div_one]
  exact congrArg (· :: []) (Fin.ext (by simp [byte, Fin.ofNat]))
theorem le_byte (a : U8) : [byte a] = le 1 a.val := by
  simp only [le, List.range_one, List.map, pow_zero, Nat.div_one]
  exact congrArg (· :: []) (Fin.ext (by have : a.val < 256 := by scalar_tac
                                        simp [byte, Fin.ofNat, Nat.mod_eq_of_lt this]))
variable [X : Ext]
theorem name_spec (sid) (a b : Usize) : setup.links.pair_name sid a b ⦃ r => bytes r.val = psid (bytes sid.val) a.val b.val ⦄ := by
  unfold setup.links.pair_name
  refine spec_bind (Pₘ := fun n => bytes n.val = le 1 (min a.val b.val) ++ le 1 (max a.val b.val)) ?_ fun n hn => ?_
  · split <;> rename_i h <;> simp only [lift, bind_tc_ok, spec_ok]
    · have : a.val < b.val := h
      rw [min_eq_left this.le, max_eq_right this.le, ← le_cast, ← le_cast]; rfl
    · have : b.val ≤ a.val := by have : ¬ a.val < b.val := h
                                 omega
      rw [min_eq_right this, max_eq_left this, ← le_cast, ← le_cast]; rfl
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.draw_new_spec (l := "glaze-lasting/pair-sid") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _
    (by simp [Array.make])) fun d hd => ?_
  simp only [Array.to_slice_mut]
  step with Glaze.fill_spec d _ hd as ⟨d', y, h1, h2, _⟩
  have l : y.val.length = 64 := by simpa using h1
  rw [back_val _ _ l, h2]
  simp [psid, Glaze.digest, parts, Array.make, ← hn]

theorem xor_at (a b : List U8) (r : List U8) (hl : r.length = a.length) (hb : b.length = a.length)
    (h : ∀ j < a.length, r[j]! = a[j]! ^^^ b[j]!) : bytes r = MoulinUnaided.Wire.xor (bytes a) (bytes b) := by
  refine List.ext_getElem (by simp [MoulinUnaided.Wire.xor, hl, hb]) fun j h1 h2 => ?_
  have hj : j < a.length := by simpa [hl] using h1
  have := h j hj
  rw [getElem!_pos r j (hl ▸ hj), getElem!_pos a j hj, getElem!_pos b j (hb ▸ hj)] at this
  simp only [bytes, MoulinUnaided.Wire.xor, List.getElem_map, List.getElem_zipWith, this]
  refine Fin.ext ?_
  have : (a[j] ^^^ b[j]'(hb ▸ hj)).val < 256 := by scalar_tac
  simp only [byte_val, Fin.ofNat, UScalar.val_xor] at this ⊢
  exact (Nat.mod_eq_of_lt this).symm

variable [L : Streams.Laws] {p π} (hp : PairsIs p π) {o : Usize} (ho : o.val < π.set.length)
include hp ho
theorem pad_spec (nm) (i h : Usize) (r : U8) (m : Slice U8) : setup.links.pad p nm o (Array.make 2#usize [i, h]) r m ⦃ y => y.length = m.length ∧
    bytes y.val = MoulinUnaided.Wire.xor (bytes m.val) (read (π.stream o.val "glaze-lasting/link-pad" i.val h.val [bytes nm.val, le 1 r.val]) 0 m.length) ⦄ := by
  unfold setup.links.pad
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨v, hv⟩
  simp only [lift, bind_tc_ok, zn, zm]
  refine spec_bind (L.stream o _ _ hp (spells "glaze-lasting/link-pad" (by simp)) (by simp [Parts, Array.make]) ho) fun s hs => ?_
  simp only [alloc.vec.Vec.deref_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, z, h1, h2, _⟩
  have lz : z.val.length = m.val.length := by rw [h1]; show v.val.length = _; simp [hv]
  have e : bytes z.val = read (π.stream o.val "glaze-lasting/link-pad" i.val h.val [bytes nm.val, le 1 r.val]) 0 m.length := by
    rw [h2, ← h1, lz, ← le_byte]; simp [parts, Array.make]
  unfold setup.links.pad_loop
  refine index_loop _ (fun k (b : Slice U8) => b.val.length = m.val.length ∧ (∀ j < k, b.val[j]! = m.val[j]! ^^^ z.val[j]!) ∧ ∀ j, k ≤ j → b.val[j]! = m.val[j]!)
    _ _ _ _ (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro k it it' b hk e ⟨a1, a2, a3⟩
    have hk : k.val < m.val.length := by simpa using hk
    simp only [setup.links.pad_loop.body, e, bind_tc_ok, zd, lift]
    step with vec_at _ k (by show k.val < z.val.length; omega) as ⟨u, hu⟩
    step as ⟨c, hc⟩
    step as ⟨b', hb⟩
    refine ⟨_, rfl, by simp [hb, a1], fun j hj => ?_, fun j hj => ?_⟩
    · rw [hb]
      by_cases c' : j = k.val
      · subst c'; rw [← a3 _ le_rfl, hu, hc, vec_mk_val]; simp_lists
      · rw [← a2 j (by omega)]; simp_lists
    · rw [hb, ← a3 j (by omega)]; simp_lists
  · rintro it it' b e' ⟨a1, a2, -⟩
    simp only [setup.links.pad_loop.body, e', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, a1, e ▸ xor_at _ _ _ a1 lz (by simpa using a2)⟩
theorem tag_spec (nm dg) (i h : Usize) (r : U8) (x : Slice U8) (hx : x.length < 2 ^ 40) :
    setup.links.tag p (Array.make 2#usize [nm, dg]) o (Array.make 2#usize [i, h]) r x ⦃ y =>
      bytes y.val = read (π.stream o.val "glaze-lasting/link-tag" i.val h.val [bytes nm.val, le 1 r.val, bytes dg.val, bytes x.val]) 0 32 ⦄ := by
  unfold setup.links.tag
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  refine spec_bind (L.stream o _ _ hp (spells "glaze-lasting/link-tag" (by simp)) (by simpa [Parts, Array.make] using hx) ho) fun s hs => ?_
  simp only [Array.to_slice_mut]
  step with Mldsa.squeeze_spec s _ hs as ⟨t, z, h1, h2, _⟩
  have l : z.val.length = 32 := by simpa using h1
  rw [back_val _ _ l, h2, ← le_byte]
  simp [parts, Array.make, ha, hb]
omit X L in
theorem set_at : alloc.vec.Vec.index_usize p.set o ⦃ r => r.val = π.set[o.val]! ⦄ := by
  have e : π.set = nats p.set.val := by rw [hp.1]
  have : o.val < p.set.val.length := by simpa [e] using ho
  refine spec_mono (vec_at _ o this) fun r hr => ?_
  rw [hr, e]; simp [nats, this]

theorem seal_spec (w : Words64) (sid dg) (r : U8) (m : Slice U8) (hm : m.length < 2 ^ 40) : setup.links.«seal» p sid dg o r m ⦃ y =>
    bytes y.val = sealed π (bytes sid.val) (bytes dg.val) o.val r.val (bytes m.val) ∧ y.length = m.length + 32 ⦄ := by
  have big := max64 w
  have hm : m.val.length < 2 ^ 40 := hm
  unfold setup.links.«seal»
  step with L.own hp as ⟨i, hi⟩
  step with set_at hp ho as ⟨h, hh⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with name_spec as ⟨nm, hn⟩
  have := tag_val
  step as ⟨n, _⟩
  step with extend_spec (alloc.vec.Vec.with_capacity U8 n) m (by simp) as ⟨v, hv⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step with pad_spec hp ho as ⟨x, x1, x2⟩
  have lx : x.val.length = m.val.length := by have : x.val.length = v.val.length := x1
                                              simpa [hv] using this
  refine spec_bind (tag_spec hp ho nm dg i h r _ (by show (alloc.vec.Vec.deref _).val.length < _; rw [deref_val, vec_mk_val]; omega)) fun t ht => ?_
  rw [deref_val, vec_mk_val] at ht
  refine spec_bind (extend_spec _ _ (by show x.val.length + _ ≤ _; simp; omega)) fun y hy => ?_
  step
  have ev : v.slice.val = m.val := by show v.val = _; simpa using hv
  have e : bytes x.val = padded π (bytes sid.val) o.val r.val π.party π.set[o.val]! (bytes m.val) := by
    rw [x2, hn, ha, hb, padded, ← hi, ← hh]; simp [ev, Array.make]
  refine ⟨?_, by simp [hy]; exact lx⟩
  rw [hy, bytes_append, to_slice_val, ht, sealed, linkTag, ← e, hn, ha, hb, ← hi, ← hh]
  simp [Array.make]
theorem open_spec (sid dg) (r : U8) (y : Slice U8) (hy : y.length < 2 ^ 40) : setup.links.«open» p sid dg o r y ⦃ m =>
    m.map (bytes ·.val.val) = unsealed π (bytes sid.val) (bytes dg.val) o.val r.val (bytes y.val) ∧ ∀ x ∈ m, x.val.length + 32 = y.length ⦄ := by
  have hy : y.val.length < 2 ^ 40 := hy
  unfold setup.links.«open»
  step with set_at hp ho as ⟨h, hh⟩
  step with L.own hp as ⟨i, hi⟩
  have := tag_val
  step as ⟨c, hc⟩
  cases c with
  | none =>
    have : y.val.length < 32 := by simpa using hc
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok, unsealed]
    exact ⟨by rw [if_neg (by simp; omega)]; rfl, by simp⟩
  | some c =>
    obtain ⟨c1, c2⟩ : 32 ≤ y.val.length ∧ c.val = y.val.length - 32 := by simp at hc; exact ⟨hc.1, hc.2.1⟩
    simp only [branch_some, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with name_spec as ⟨nm, hn⟩
    step with slice_to y c (by omega) as ⟨x, hx⟩
    step with tag_spec hp ho nm dg h i r x (by show x.val.length < _; simp [hx]; omega) as ⟨t, ht⟩
    simp only [lift, bind_tc_ok]
    step with slice_from y c (by omega) as ⟨z, hz⟩
    step with MoulinUnaided.Wire.same_spec as ⟨same, hs⟩
    have en : bytes nm.val = psid (bytes sid.val) π.set[o.val]! π.party := by rw [hn, ha, hb, ← hi, ← hh]; simp [Array.make]
    have iff : same = true ↔ (bytes y.val).drop ((bytes y.val).length - 32) =
        linkTag π (bytes sid.val) (bytes dg.val) o.val r.val π.set[o.val]! π.party ((bytes y.val).take ((bytes y.val).length - 32)) := by
      rw [hs, bytes_length, ← c2, ← bytes_drop, ← bytes_take, ← hz, ← hx, linkTag, ← en, ← hi, ← hh, ← ht, bytes_inj, to_slice_val, eq_comm]
    split <;> rename_i b
    · step with slice_to y c (by omega) as ⟨x', hx'⟩
      step as ⟨v, hv⟩
      simp only [zn, zm, bind_tc_ok, alloc.vec.Vec.deref_mut]
      step with pad_spec hp ho as ⟨u, u1, u2⟩
      have ev : v.slice.val = y.val.take c.val := by show v.val = _; rw [hv, hx']
      refine ⟨?_, fun x hx => ?_⟩
      · rw [unsealed, if_pos ⟨by simpa using c1, iff.1 b⟩, bytes_length, ← c2, ← bytes_take, padded, ← en, ← hi, ← hh, ← ev]
        simpa using u2
      · obtain rfl := Option.some.inj hx
        have : u.val.length = v.slice.val.length := u1
        show u.val.length + 32 = y.val.length
        rw [this, ev]; simp; omega
    · simp only [spec_ok, unsealed]
      exact ⟨by rw [if_neg fun q => b (iff.2 q.2)]; rfl, by simp⟩
omit X L hp ho in
theorem _root_.Refine.GlazeLasting.Setup.Links.claim : Links.Claim := fun w _ =>
  ⟨name_spec, fun sid dg _ r m hp ho hm => seal_spec hp ho w sid dg r m hm, fun sid dg _ r y hp ho hy => open_spec hp ho sid dg r y hy⟩
end Refine.GlazeLasting.Setup.Turns
