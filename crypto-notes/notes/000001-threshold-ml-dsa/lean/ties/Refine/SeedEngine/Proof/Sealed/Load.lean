import Refine.SeedEngine.Proof.Sealed.Process
/-! # Sealed keys: the stored form is read -/
noncomputable section
namespace Refine.SeedEngine.Proof.Sealed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Seal Store
open Common (Bytes)
variable {k : keys.Keys} {s : sealed.Hedge} {p : sealed.Process} {q : Process}

theorem marks_loop (b : Slice U8) (n me a : Usize) (v : alloc.vec.Vec Id) (hm : me.val < n.val) (hv : v.val.length = n.val)
    (hb : a.val + 64 * (n.val - 1) ≤ b.val.length) : sealed.load_loop ⟨0#usize, n⟩ b me v a ⦃ r => r.val.length = n.val ∧
      r.val[me.val]? = v.val[me.val]? ∧
      ((r.val.map (bytes ·.val)).eraseIdx me.val).flatten = bytes ((b.val.drop a.val).take (64 * (n.val - 1))) ⦄ := by
  have := b.property
  unfold sealed.load_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec Id × Usize) => x.1.val.length = n.val ∧ x.1.val[me.val]? = v.val[me.val]? ∧ ∃ c,
    c + (if me.val < k then 1 else 0) = k ∧ x.2.val = a.val + 64 * c ∧
      (((x.1.val.map (bytes ·.val)).take k).eraseIdx me.val).flatten = bytes ((b.val.drop a.val).take (64 * c)))
    _ _ _ _ (by simp) ⟨hv, rfl, 0, by simp, by simp, by simp⟩ ?_ ?_
  · rintro l it it' ⟨x, p⟩ hl e ⟨h1, h2, c, h3, h4, h5⟩
    dsimp only at h1 h2 h4 h5
    simp only [sealed.load_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, Array.to_slice_mut]
    split
    · have ne : l.val ≠ me.val := by scalar_tac
      have room : c + 1 ≤ n.val - 1 := by split at h3 <;> omega
      step as ⟨y, back, hy, hback⟩
      step as ⟨q, hq⟩
      step as ⟨s, hs, ls⟩
      have ls : s.val.length = 64 := by scalar_tac
      step as ⟨s', es⟩
      step as ⟨q', hq'⟩
      subst s' back
      refine ⟨_, rfl, by simp [h1], ?_, c + 1, by split at h3 <;> split <;> omega, by dsimp only; omega, ?_⟩
      · simp [List.getElem?_set_ne ne, h2]
      · dsimp only
        rw [erase_next _ _ _ (by simp; omega), if_neg ne, List.flatten_append]
        simp only [alloc.vec.Vec.set_val_eq, List.map_set, List.getElem_set_self, List.take_set_of_le (Nat.le_refl _)]
        rw [h5, Array.from_slice_val _ _ ls, hs, List.slice, hq, h4, Nat.mul_add, List.take_add, List.drop_drop]
        simp
    · have : l.val = me.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, h1, h2, c, by split at h3 <;> split <;> omega, h4, ?_⟩
      rw [erase_next _ _ _ (by simp; omega), if_pos this, List.append_nil, h5]
  · rintro it it' ⟨x, p⟩ e ⟨h1, h2, c, h3, h4, h5⟩
    simp only [sealed.load_loop.body, e, bind_tc_ok]
    obtain rfl : c = n.val - 1 := by rw [if_pos hm] at h3; omega
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, by rwa [List.take_of_length_le (by simp [show x.val.length = _ from h1])] at h5⟩

/-- The last 64 bytes turned. -/
def flipped (x : Bytes) : Bytes := x.take (x.length - 64) ++ turned (x.drop (x.length - 64))
theorem flipped_append (x y : Bytes) (h : y.length = 64) : flipped (x ++ y) = x ++ turned y := by
  rw [flipped, List.length_append, h, Nat.add_sub_cancel, List.take_left, List.drop_left]
theorem flipped_flipped (x : Bytes) (h : 64 ≤ x.length) : flipped (flipped x) = x := by
  rw [flipped.eq_1 x, flipped_append _ _ (by rw [turned_length, List.length_drop]; omega), turned_turned, List.take_append_drop]
theorem form_eq (e : k.«seal» = some s) : form k = flipped (stored k) ++ bytes s.key.val ++ marks k s ++ delta k := by
  rw [form, e, stored, flipped_append _ _ (sealOf_length k)]; rfl
theorem first_byte (h : Fit (bare k)) {x : U8} {r r' : Bytes} (c : storedBody k ++ r = byte x :: r') : k.terms.n.val = x.val := by
  have n : k.terms.n.val ≤ 31 := h.valid.2.2.1
  simp only [storedBody, laidOut, termBytes, List.append_assoc] at c
  exact le_one_inj (by omega) x.hBounds ((List.append_inj (s₂ := [byte x]) c (by simp)).1.trans (le_one x).symm)

theorem loads_holds : Loads := by
  intro W p q L b
  have big := usize_max W
  have refuse (c : ¬ ∃ k, Sealed k ∧ form k = bytes b.val) : (ok (.Err .Malformed, p) : Result (core.result.Result keys.Keys Abort × sealed.Process))
      ⦃ r p' => if ∃ k, Sealed k ∧ form k = bytes b.val then ∃ k, form k = bytes b.val ∧ Gave r p' q k else r = .Err .Malformed ∧ p' = p ⦄ :=
    (spec_ok _).2 ((if_neg c).mpr ⟨rfl, rfl⟩)
  have size : ∀ k, Sealed k → form k = bytes b.val → 3 ≤ k.terms.n.val ∧ 357 + 64 * k.terms.n.val ≤ b.val.length ∧
      ∀ h : 0 < b.val.length, k.terms.n.val = b.val[0].val := fun k h c => by
    obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h.2
    have V : Valid k.terms := h.1.fit.valid
    have := form_length h.1.fit.by h.1.marks.1 e
    rw [c, bytes_length, stored_length h.1.fit] at this
    refine ⟨by unfold Valid at V; omega, by omega, fun h0 => ?_⟩
    rw [form, e, ← List.drop_zero (l := b.val), List.drop_eq_getElem_cons h0, bytes_cons] at c
    exact first_byte h.1.fit (by simpa only [Option.elim_some, List.append_assoc] using c)
  unfold sealed.load
  step as ⟨b1, hb1⟩
  split
  · exact refuse fun ⟨k, h, c⟩ => by have := size k h c; scalar_tac
  have h0 : 0 < b.val.length := by scalar_tac
  step as ⟨x, hx⟩
  have bx : x.val < 256 := x.hBounds
  have size' : ∀ k, Sealed k → form k = bytes b.val → 3 ≤ x.val ∧ 357 + 64 * x.val ≤ b.val.length := fun k h c => by
    obtain ⟨a1, a2, a3⟩ := size k h c
    rw [a3 h0, ← hx] at a1 a2
    exact ⟨a1, a2⟩
  split
  · exact refuse fun ⟨k, h, c⟩ => by have := size' k h c; scalar_tac
  simp only [lift, bind_tc_ok]
  step as ⟨x2, hx2⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  rw [U8.cast_Usize_val_eq, hx2, ← hx] at h4
  split
  · exact refuse fun ⟨k, h, c⟩ => by have := size' k h c; scalar_tac
  have long : 96 + 64 * x.val ≤ b.val.length := by scalar_tac
  have pos : 0 < x.val := by scalar_tac
  step as ⟨last, hlast⟩
  step as ⟨i8, h8⟩
  step as ⟨x3, hx3⟩
  step as ⟨i11, h11⟩
  rw [U8.cast_Usize_val_eq, hx3, ← hx] at h11
  step as ⟨plain, hp⟩
  have hp : plain.val + 32 + 64 * x.val = b.val.length := by scalar_tac
  have hlast : last.val = plain.val + 32 + 64 * (x.val - 1) := by scalar_tac
  step as ⟨u, hu, lu⟩
  have hu : u.val = b.val.take plain.val := hu.trans (by simp [List.slice])
  have lu : u.val.length = plain.val := lu
  simp only [to_vec_eq, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut, whole, Array.to_slice_mut]
  step with turn_spec u (by omega) as ⟨first, hf⟩
  have hf : bytes first.val = flipped (bytes u.val) := by rw [hf, flipped, bytes_length]
  have cut : bytes b.val = bytes u.val ++ bytes (b.val.slice plain.val (plain.val + 32)) ++
      bytes ((b.val.drop (plain.val + 32)).take (64 * (x.val - 1))) ++ bytes (b.val.drop last.val) := by
    rw [← bytes_append, ← bytes_append, ← bytes_append, hu, List.slice, Nat.add_sub_cancel_left, ← List.take_add, ← List.take_add, hlast,
      List.take_append_drop]
  have parts : ∀ k s, Sealed k → k.«seal» = some s → form k = bytes b.val → stored (bare k) = bytes first.val ∧
      bytes s.key.val = bytes (b.val.slice plain.val (plain.val + 32)) ∧
      marks k s = bytes ((b.val.drop (plain.val + 32)).take (64 * (x.val - 1))) ∧ delta k = bytes (b.val.drop last.val) := fun k s h e c => by
    have n := (size k h c).2.2 h0
    have lm := marks_length (marked h.1.fit.by h.1.marks.1 e) h.1.fit.me
    rw [form_eq e, cut] at c
    obtain ⟨c, c4⟩ := List.append_inj' c (by rw [delta_length, bytes_length, List.length_drop]; omega)
    obtain ⟨c, c3⟩ := List.append_inj' c (by rw [lm, n, ← hx]; simp; omega)
    obtain ⟨c1, c2⟩ := List.append_inj' c (by simp [List.slice]; omega)
    exact ⟨by rw [hf, ← c1, flipped_flipped _ (by rw [stored, List.length_append, sealOf_length]; omega)]; rfl, c2, c3, c4⟩
  step with decode_spec W (alloc.vec.Vec.deref ⟨first⟩) as ⟨r, hr⟩
  rcases r with val | err
  swap
  · obtain ⟨rfl, no⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact refuse fun ⟨k, h, c⟩ => by
      obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h.2
      exact no ⟨_, h.1.fit, by rw [(parts k s h e c).1]; simp⟩
  obtain ⟨F, st⟩ := hr
  rw [deref_val, vec_mk_val] at st
  have lf : first.val.length = plain.val := by
    rw [← bytes_length, hf, flipped, List.length_append, turned_length]; simp; omega
  have body : bytes u.val = flipped (stored val) := by rw [st, hf, flipped_flipped _ (by simp; omega)]
  have n : val.terms.n.val = x.val := by
    refine first_byte F.either.fit (r := turned (sealOf val)) (r' := bytes (u.val.drop 1)) ?_
    rw [← flipped_append _ _ (sealOf_length val), ← bytes_cons, ← stored, ← body, hx, show b.val[0] = u.val[0]'(by omega) by simp [hu],
      ← List.drop_eq_getElem_cons, List.drop_zero]
  rw [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  dsimp only
  step with blank_spec as ⟨y, _, hy, _⟩
  step as ⟨a, ha⟩
  step as ⟨key, hkey, lk⟩
  have lk : key.val.length = 32 := lk.trans (by omega)
  step with core.slice.Slice.copy_from_slice.step_spec _ y.key.to_slice key (by simpa using lk.symm) as ⟨key', e⟩
  subst key'
  step with marks_loop b val.terms.n val.me a y.marks F.me (by simp [hy]) (by omega) as ⟨m, m1, m2, m3⟩
  step as ⟨i12, h12⟩
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) ⟨first⟩ ⟨i12⟩ =
    core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨i12⟩ first from rfl]
  step as ⟨tail, ht, _⟩
  have ht : bytes tail.val = sealOf val := by
    have l : (storedBody val).length = i12.val := by
      have := congrArg List.length st
      rw [stored, List.length_append, sealOf_length, bytes_length] at this
      omega
    rw [ht, bytes_drop, ← st, ← l, stored, List.drop_left]
  step with end_spec W val { y with key := y.key.from_slice key, marks := m } tail F.valid.2.2.1 m1 as ⟨d, hd⟩
  step as ⟨e9, h9, _⟩
  step as ⟨same, hsame⟩
  have ek : (y.key.from_slice key).val = b.val.slice plain.val (plain.val + 32) := by rw [Array.from_slice_val _ _ lk, hkey, ha]
  have em : marks val { y with key := y.key.from_slice key, marks := m } = bytes ((b.val.drop (plain.val + 32)).take (64 * (x.val - 1))) := by
    rw [← n, ← ha]; exact m3
  rw [to_slice_val, h9, ← bytes_inj, hd, ht] at hsame
  split
  swap
  · refine refuse fun ⟨k, h, c⟩ => ‹¬ _› (hsame.2 ?_)
    obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h.2
    obtain ⟨c1, c2, c3, c4⟩ := parts k s h e c
    obtain rfl : bare k = val := stored_inj h.1.fit F (c1.trans st.symm)
    rw [em, ← c4, ← c3, ek, ← c2, delta, e]; rfl
  refine spec_mono (admit_spec W L (sealed.printed val _) (fun k => Sealed k ∧ form k = bytes b.val) ?_) ?_
  · refine spec_mono (printed_spec W (s := { y with key := y.key.from_slice key, marks := m }) F.either.fit.by m1 _) ?_
    rintro _ ⟨c, z, rfl, P⟩
    have S : Sealed { val with «seal» := some ⟨y.key.from_slice key, m, c, z⟩ } := either_sealed F.either.fit m1 (by
      have lt : val.me.val < m.val.length := m1 ▸ F.me
      rw [hy, List.getElem?_eq_getElem lt, List.getElem?_replicate, if_pos F.me] at m2
      rw [getElem!_pos _ _ (by simpa using lt), List.getElem_map, Option.some.inj m2]; rfl)
    refine ⟨⟨S, ?_⟩, S, P⟩
    rw [form_eq rfl, cut, body, ← ek, ← em, ← hsame.1 ‹_›]; rfl
  · rintro ⟨r, p'⟩ ⟨k, ⟨S, c⟩, G⟩
    exact (if_pos ⟨k, S, c⟩).mpr ⟨k, c, G⟩

end Refine.SeedEngine.Proof.Sealed
