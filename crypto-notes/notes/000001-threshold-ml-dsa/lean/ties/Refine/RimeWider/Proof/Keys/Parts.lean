import Refine.RimeWider.Proof.Keys.Opened
/-! # What a group and a signer show -/
noncomputable section
namespace Refine.RimeWider.Keys
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_from copies_spec get_set unpackAt_part unpackAt_add unpackAt_drop)
open Refine.Mldsa (set_get)

theorem co_at (v : List Long) (l j : ℕ) (hj : j < 256) : co v (256 * l + j) = ((v[l]!).val[j]!).val := by
  rw [co, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]
theorem co_set (v : List Long) (l : ℕ) (j : Usize) (x : I64) (hl : l < v.length) (hj : j.val < 256) (p : ℕ) :
    co (v.set l ((v[l]!).set j x)) p = if p = 256 * l + j.val then x.val else co v p := by
  unfold co
  rw [get_set _ _ _ _ hl]
  by_cases c : p / 256 = l
  · rw [if_pos c, set_get _ _ _ _ (by simpa using hj), c]
    split_ifs <;> first | rfl | omega
  · rw [if_neg c, if_neg (by omega)]
/-- The first k coefficients of the two vectors are f and f'. -/
def Upto (f f' : ℕ → ℤ) (k : ℕ) (t : alloc.vec.Vec Long × alloc.vec.Vec Long) : Prop :=
  t.1.val.length = 6 ∧ t.2.val.length = 6 ∧ ∀ p < k, co t.1.val p = f p ∧ co t.2.val p = f' p

theorem key_inner (low : alloc.vec.Vec SignedPoly) (l : Usize) (high : Poly) (t1 t0 : alloc.vec.Vec Long) {f f' : ℕ → ℤ}
    (hl : l.val < 6) (hw : low.val.length = 6) (hf : ∀ j < 256, ((high.val[j]!).val : ℤ) = f (256 * l.val + j))
    (hf' : ∀ j < 256, ((low.val[l.val]!).val[j]!).val = f' (256 * l.val + j)) (h : Upto f f' (256 * l.val) (t1, t0)) :
    parts.key_loop0_loop0 ⟨0#usize, 256#usize⟩ low t1 t0 l high ⦃ r => Upto f f' (256 * (l.val + 1)) r ⦄ := by
  unfold parts.key_loop0_loop0
  refine index_loop _ (fun k s => Upto f f' (256 * l.val + k) s) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro j it it' ⟨a, b⟩ hj e ⟨la, lb, hp⟩
    have hj' : j.val < 256 := by simpa using hj
    dsimp only at la lb hp
    unfold parts.key_loop0_loop0.body
    simp only [e, bind_tc_ok, lift]
    step with Refine.Mldsa.read_spec as ⟨u, hu⟩
    step as ⟨u', hu'⟩
    step as ⟨c, back, hc, hback⟩
    step as ⟨c', hc'⟩
    step as ⟨d, hd0⟩
    have hd : d = low.val[l.val]! := by rw [hd0, getElem!_pos]
    step with Refine.Mldsa.read_spec as ⟨w, hw'⟩
    step as ⟨c2, back2, hc2, hback2⟩
    step as ⟨c2', hc2'⟩
    have ec : c = a.val[l.val]! := by rw [hc, getElem!_pos]
    have ec2 : c2 = b.val[l.val]! := by rw [hc2, getElem!_pos]
    refine ⟨_, rfl, by simp [hback, la], by simp [hback2, lb], fun p hp' => ?_⟩
    simp only [hback, hback2, hc', hc2', ec, ec2, alloc.vec.Vec.set_val_eq]
    rw [co_set _ _ _ _ (by omega) hj', co_set _ _ _ _ (by omega) hj']
    split_ifs with q
    · rw [q, ← hf _ hj', ← hf' _ hj', hu', hu, ← hd, ← hw']; simp
    · exact hp p (by omega)
  · rintro it it' ⟨a, b⟩ e h
    simp only [parts.key_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem parts_key_spec {φ : Fns} {x : group.Group} {g : Group} (hg : IsGroup φ x g) : parts.key x ⦃ rho t1 t0 =>
    bytes rho.val = g.pk.take 32 ∧ Longs 6 t1.val (unpackAt g.pk 32 10 ·) ∧ Longs 6 t0.val fun p => g.t0 (.ofNat _ p) ⦄ := by
  obtain ⟨-, -, -, hlen, -⟩ := on_ok hg.read
  have lp : x.pk.val.length = 1952 := by
    rw [← bytes_length, hg.pk, Group.pk, part, List.length_take, List.length_drop, hlen, Group.tail]; omega
  unfold parts.key
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (vec_to x.pk _ (by simp [lp])) fun s1 hs1 => ?_
  have l1 : s1.val.length = 32 := by simp [hs1, lp]
  step as ⟨s2, hs2⟩
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun t1 h1 => ?_
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun t0 h0 => ?_
  rw [K_val] at h1 h0 ⊢
  have main : parts.key_loop0 ⟨0#usize, 6#usize⟩ x.pk x.low t1 t0
      ⦃ r => Upto (unpackAt g.pk 32 10 ·) (fun p => g.t0 (.ofNat _ p)) (256 * 6) r ⦄ := by
    unfold parts.key_loop0
    refine index_loop _ (fun k s => Upto (unpackAt g.pk 32 10 ·) (fun p => g.t0 (.ofNat _ p)) (256 * k) s) _ _ _ _ (by simp)
      ⟨by simp [h1], by simp [h0], by simp⟩ ?_ ?_
    · rintro l it it' ⟨a, b⟩ hl e h
      have hl' : l.val < 6 := by simpa using hl
      unfold parts.key_loop0.body
      simp only [e, bind_tc_ok]
      refine spec_bind (vec_from x.pk _ (by simp [lp])) fun s hs => ?_
      have ls : s.val.length = 1920 := by simp [hs, lp]
      step as ⟨i, hi⟩
      step as ⟨high, _, hh⟩
      refine spec_bind (key_inner x.low l high a b hl' hg.low.1 (fun j hj => ?_) (fun j hj => ?_) h) ?_
      · have k := Fips204.simpleBitUnpack_get (part (bytes s.val) i.val (32 * 10)) (2 ^ 10 - 1) ⟨j, hj⟩
        rw [← hh, Refine.Mldsa.bitlen_mask, Fin.getElem_fin, Refine.Mldsa.ri_getElem] at k
        have k' := unpackAt_part (bytes s.val) i.val 10 j hj
        rw [hs, bytes_drop, unpackAt_drop, hg.pk, ← hg.pk, ← bytes_drop, ← hs, hg.pk] at k'
        rw [show 256 * l.val = 8 * (32 * l.val) by ring, unpackAt_add, show 32 + 10 * (32 * l.val) = (32#usize).val + i.val by
          simp; omega, ← k']
        exact_mod_cast k
      · rw [← hg.low.2, AllLive.Tie.flat_apply, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), AllLive.Tie.int_at _ _ _ hj]
      · rintro ⟨a', b'⟩ h'
        exact (spec_ok _).2 ⟨_, rfl, h'⟩
    · rintro it it' ⟨a, b⟩ e h
      simp only [parts.key_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind main ?_
  rintro ⟨a, b⟩ ⟨la, lb, h⟩
  refine (spec_ok _).2 ⟨?_, ⟨la, fun p hp => (h p hp).1⟩, lb, fun p hp => (h p hp).2⟩
  rw [← hg.pk, ← bytes_take, hs2]
  rw [Array.from_slice_val _ _ (by simpa using l1), hs1]; rfl

variable [rime_wider.Ext] {φ : Fns} {x : party.Signer} {a : Signer} (h : IsKeyed φ x a)
include h
theorem pair_key_spec (j : U16) : parts.pair_key x j
    ⦃ (Gives (Same ·.val) · (do need (j.val ∈ a.g.ρ.parties.erase a.i) .refused; pure (a.key j.val))) ⦄ := by
  have hn := h.group.row.sizes.2.2.1
  have hi := h.party.1
  have mem : j.val ∈ a.g.ρ.parties.erase a.i ↔ j.val ≠ a.i ∧ 1 ≤ j.val ∧ j.val ≤ a.g.ρ.N := by
    rw [← mem_parties]; exact List.Nodup.mem_erase_iff (List.nodup_range' ..)
  have key := key_spec h j
  unfold party.Signer.key at key
  unfold parts.pair_key
  split
  · rw [need_neg (by rw [mem]; scalar_tac)]; exact (spec_ok _).2 rfl
  split
  · rw [need_neg (by rw [mem]; scalar_tac)]; exact (spec_ok _).2 rfl
  split
  · rw [need_neg (by rw [mem]; scalar_tac)]; exact (spec_ok _).2 rfl
  have c : j.val ≠ a.i ∧ 1 ≤ j.val ∧ j.val ≤ a.g.ρ.N := by scalar_tac
  rw [need_pos (mem.2 c)]
  have k := spec_bind (k := fun w : Array U8 32#usize => do
      let s ← lift (Array.to_slice w)
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let z ← zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      ok (core.result.Result.Ok z : Res _))
    (Pₖ := fun r => Gives (fun (w : zeroize.Zeroizing (alloc.vec.Vec U8)) z => Same w.val z) r (.ok (a.key j.val)))
    (key (mem_parties.2 c.2)) fun w hw => by
      simp only [lift, bind_tc_ok, zeroize.Zeroizing.new]
      exact spec_bind (to_vec_spec _) fun v hv => (spec_ok _).2 (show bytes v.val = _ by rw [hv, to_slice_val, hw])
  simp only [LawfulMonad.bind_assoc] at k
  exact k

/-- For a signer that serves s, and has its share and its rest there if s is a signer set that holds it. -/
theorem parts_share_spec (s : U64) (hs : x.serves s = ok true) (hy : a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val →
    x.share s ⦃ y => Both φ a.g.ρ a.piece a.noise a.i y (setOf s.val) ⦄) : parts.share x s ⦃ (Gives (fun r (S : Parties) =>
    Longs 11 r.1.val.val (coef (a.share φ S)) ∧ Longs 11 r.2.1.val.val (coef (a.rest φ S)) ∧ r.2.2.val = (a.g.ρ.D : ℤ)) ·
      (do need (a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val) .refused; pure (setOf s.val))) ⦄ := by
  have hr := h.group.row
  have ⟨_, ht, hn, _⟩ := hr.sizes
  unfold parts.share
  refine spec_bind (quorum_spec _ _ s x.i (by rw [hn]; exact (tame hr.listed).sizes.2.2.1)) fun b hb => ?_
  rw [ht, hn, h.party.1, ← and_assoc] at hb
  replace hb : b = true ↔ a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val := hb
  split
  swap
  · rename_i c; rw [need_neg (mt hb.2 c)]; exact (spec_ok _).2 rfl
  rename_i c
  have hq := hb.1 c
  rw [need_pos hq]
  simp only [hs, bind_tc_ok, if_true]
  refine spec_bind (hy hq) ?_
  rintro ⟨u, w⟩ ⟨h1, h2, -⟩
  have copy (v : Slice Long) : alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize core.clone.CloneI64) v ⦃ y => y.val = v.val ⦄ := by
    refine spec_mono (alloc.slice.Slice.to_vec_spec _ v fun z _ => ?_) fun y hy => by rw [hy]; rfl
    obtain ⟨z', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 z fun _ _ => rfl)
    exact e
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (copy _) fun v hv => spec_bind (copy _) fun v' hv' => spec_bind (scale_spec hr) fun d hd => ?_
  rw [deref_val] at hv hv'
  exact (spec_ok _).2 ⟨hv ▸ h1.longs, hv' ▸ h2.longs, hd⟩
end Refine.RimeWider.Keys
