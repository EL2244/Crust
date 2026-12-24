import Refine.MoulinHelped.Proof.Task.Share
open Common Refine.Moulin MoulinHelped
/-! # Shares by place -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)
open Result Refine.Helped.Code

theorem blockAt_eq {w p : ℕ} {row : Bytes} : blockAt w p row = (row.drop (w * p)).take w := rfl
/-- Writing a block changes that block alone. -/
theorem block_written {w k : ℕ} {row s : List U8} (hs : s.length = w) (hk : w * (k + 1) ≤ row.length) (p : ℕ) :
    blockAt w p (bytes (row.setSlice! (w * k) s)) = if p = k then bytes s else blockAt w p (bytes row) := by
  have e : row.setSlice! (w * k) s = row.take (w * k) ++ s ++ row.drop (w * k + w) := by
    simp only [List.setSlice!, hs]
    rw [show min w (row.length - w * k) = w by rw [Nat.mul_succ] at hk; omega, List.take_of_length_le hs.le]
  rw [Nat.mul_succ] at hk
  rw [e, blockAt, blockAt, ← bytes_drop, ← bytes_take, ← bytes_drop, ← bytes_take]
  split
  · subst p
    rw [List.append_assoc, List.drop_left' (by simp; omega), List.take_left' hs]
  · congr 1
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_take, List.getElem?_drop]
    split
    swap; · rfl
    rcases lt_or_gt_of_ne ‹p ≠ k› with h | h
    · have : w * (p + 1) ≤ w * k := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
    · have : w * (k + 1) ≤ w * p := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1; simp; omega
theorem blockAt_flat {w : ℕ} {α : Type} {f : α → Bytes} : ∀ {l : List α}, (∀ a ∈ l, (f a).length = w) → ∀ (p : ℕ) (hp : p < l.length),
    blockAt w p (l.flatMap f) = f l[p]
  | a :: l, h, 0, _ => by simp [blockAt, List.take_left' (h a List.mem_cons_self)]
  | a :: l, h, p + 1, hp => by
    have := blockAt_flat (l := l) (fun x hx => h x (List.mem_cons_of_mem _ hx)) p (by simpa using hp)
    rw [List.flatMap_cons, blockAt, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a List.mem_cons_self)]
    exact this
theorem blockAt_zero {w p n : ℕ} (h : w * (p + 1) ≤ n) : blockAt w p (bytes (List.replicate n 0#u8)) = List.replicate w 0 := by
  rw [Nat.mul_succ] at h
  simp only [blockAt, bytes, List.map_replicate, List.drop_replicate, List.take_replicate]
  rw [min_eq_left (by omega)]; rfl

theorem place_of_spec {g : group.Group} {t : MoulinHelped.Task G} (hg : GroupIs g t) (index : U8) : prepare.place_of g index ⦃ r =>
    (∀ j ∈ t.parties, G.point j = index.val → r.val = placeOf t j) ∧ ((∀ j ∈ t.parties, G.point j ≠ index.val) → r.val = t.partyList.length) ⦄ := by
  have hl := hg.old_length
  have pt (i : ℕ) (hi : i < t.partyList.length) : (g.old.val[i]'(hl ▸ hi)).val = G.point t.partyList[i] := by
    simpa [nats, hi, hl] using congrArg (·[i]?) hg.old
  have pl (i : ℕ) (hi : i < t.partyList.length) : placeOf t t.partyList[i] = i := by
    have := hg.sound.nodup
    rw [placeOf, show t.partyList[i] = (partyList t)[i]'(by simp [partyList]; omega) by simp [partyList, List.getElem_append_left hi], this.idxOf_getElem]
  unfold prepare.place_of prepare.place_of_loop
  refine index_loop _ (fun k (p : Usize) => (∀ j ∈ t.parties, G.point j = index.val → placeOf t j < k → p.val = placeOf t j) ∧
    ((∀ j ∈ t.parties, G.point j ≠ index.val) → p.val = t.partyList.length)) _ _ _ _ (by simp) ⟨by simp, fun _ => by simpa using hl⟩ ?_ ?_
  · rintro i it it' p hi e ⟨h1, h2⟩
    have hi : i.val < t.partyList.length := by simpa [hl] using hi
    have hm : t.partyList[i.val] ∈ t.parties := mem_olds.1 (List.getElem_mem hi)
    simp only [prepare.place_of_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hx : x.val = G.point t.partyList[i.val] := by rw [hx]; exact pt _ hi
    split
    · obtain rfl : x = index := ‹_›
      refine (spec_ok _).2 ⟨_, rfl, fun j hj ej _ => ?_, fun u => absurd hx.symm (u _ hm)⟩
      rw [(hg.sound.setup.2 t.committee).1.injOn (hg.sound.task.1 hj) (hg.sound.task.1 hm) (ej.trans hx), pl]
    · refine (spec_ok _).2 ⟨_, rfl, fun j hj ej lt => h1 j hj ej ?_, h2⟩
      refine lt_of_le_of_ne (by omega) fun eq => ‹¬ x = index› (UScalar.eq_of_val_eq ?_)
      rw [hx, ← ej, placeOf_inj (mem_partiesOf.2 (.inl hj)) (eq.trans (pl _ hi).symm)]
  · rintro it it' p e ⟨h1, h2⟩
    simp only [prepare.place_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj ej => h1 j hj ej (by
      simpa [hl] using (hg.sound.place_old (mem_partiesOf.2 (.inl hj))).2 hj), h2⟩
/-- The pair keys of a share by place, with no key yet for a new party. -/
theorem placed_spec (hG : Laid G) {s : committee.Share} {j : Party G} {key : KeyInfo} {y : Bytes} {x : Stored} (hs : ShareIs X s j key y x)
    {g : group.Group} {t : MoulinHelped.Task G} (hg : GroupIs g t) (ht : t.committee = key.committee) : prepare.placed s g ⦃ r =>
      ∀ keys : Party G → Bytes, (∀ i ∈ t.parties, keys i = x.keys (G.point i)) → (∀ i ∈ t.receivers, keys i = []) → ∀ i, KeysIn r.val t i keys ⦄ := by
  have := usize_big
  have hl := hg.old_length; have h256 := hg.sound.size_le
  have hsz : (partyList t).length = t.partyList.length + t.receiverList.length := by simp [partyList]
  have pt (i : ℕ) (hi : i < t.partyList.length) : (g.old.val[i]'(hl ▸ hi)).val = G.point t.partyList[i] := by
    simpa [nats, hi, hl] using congrArg (·[i]?) hg.old
  have hk : s.pair_keys.val.length = 64 * #(G.members key.committee) := by rw [← bytes_length, hs.keys, keys_length hs.sized]
  unfold prepare.placed prepare.placed_loop committee.KEY
  refine spec_bind hg.size_spec fun n hn => ?_
  step as ⟨m, hm⟩
  step as ⟨z, hz⟩
  simp only [secret_new, bind_tc_ok]
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = 64 * (partyList t).length ∧
    ∀ p (hp : p < t.partyList.length), p < k → blockAt 64 p (bytes r.val) = x.keys (G.point t.partyList[p])) _ _ _ _ (by simp) ⟨by scalar_tac, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < t.partyList.length := by simpa [hl] using hi
    have hp := hG.point_le (ht ▸ hg.sound.task.1 (mem_olds.1 (List.getElem_mem hi)))
    have h128 := hG.card_le key.committee
    simp only [prepare.placed_loop.body, e, bind_tc_ok, secret_deref, secret_deref_mut, uncurry_apply_pair, committee.KEY, Std.lift]
    step as ⟨a, ha⟩
    have ha : (UScalar.cast .Usize a).val = G.point t.partyList[i.val] := by rw [← pt _ hi, ← ha]; scalar_tac
    step as ⟨i3, h3⟩
    step as ⟨at', hat⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨sl, back, hsl, hlen, hback⟩
    step as ⟨i7, h7⟩
    step as ⟨s1, hs1, hl1⟩
    have hsame : sl.length = s1.length := by omega
    step as ⟨s2, hs2⟩
    have hb : (back s2).val = r.val.setSlice! (64 * i.val) s1.val := by rw [hback, hs2, h4]; exact alloc.vec.Vec.from_val ..
    refine ⟨_, rfl, by rw [hb]; simpa using h1, fun p hp' lt => ?_⟩
    rw [hb, block_written (w := 64) (by scalar_tac) (by omega)]
    split
    · subst p
      rw [hs1, List.slice, bytes_take, bytes_drop, hs.keys, show i7.val - at'.val = 64 by omega, hat, ← blockAt_eq,
        blockAt_flat (fun _ _ => hs.sized _) _ (by simp; omega), List.getElem_range]
      congr 1; omega
    · exact h2 p hp' (by omega)
  · rintro it it' r e ⟨h1, h2⟩
    simp only [prepare.placed_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun keys ho hn i => ⟨h1, fun k hk _ hne => ?_⟩⟩
    have hko : k ∈ t.parties := (mem_partiesOf.1 hk).resolve_right fun u => hne (hn k u)
    have lt := (hg.sound.place_old hk).2 hko
    rw [h2 _ lt (by simpa [hl] using lt), ho k hko]
    have := party_at hk
    rw [partyList, List.getElem?_append_left lt, List.getElem?_eq_getElem lt] at this
    rw [Option.some.inj this]
theorem nonces_spec {g : group.Group} {l : Link G} (hg : GroupIs g l.task) : prepare.nonces g ⦃ r => FieldIs l r .nonces ⦄ := by
  unfold prepare.nonces committee.KEY
  refine spec_bind hg.size_spec fun n hn => ?_
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  simp only [Std.lift, bind_tc_ok]
  refine plain_spec hg rfl rfl ?_ fun j _ => by simpa [ShapesAre, entryShape, ShapeIs] using hw
  show _ = placesOf l.task (partyList l.task)
  rw [hg.sound.places_all, deref_val, hv, List.range_eq_range', hn]; rfl
end Refine.Helped
