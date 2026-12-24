import Refine.MoulinHelpedSealed.Inner.Stands
open Common MoulinMajority MoulinHelped
/-! # Messages without tags -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep Refine.Helped.Circ
variable {G : Setup} {X : Tables} {H : Here G} {ch : channel.Channel} {early : Bool} {skew : ℕ}

/-- A field without tags, read at a link of the task t, in which party i sends the bytes y. -/
def Quiet (t : MoulinHelped.Task G) (i : Party G) (c : wire.Field) (e : alloc.vec.Vec U8) (y : Bytes) : Prop :=
  ∃ (l : Link G) (f : MoulinHelped.Field G), l.task = t ∧ RoundOk l ∧ f ∈ l.fields ∧ FieldIs l c f ∧ ¬ isTagged f ∧
    y = (if i ∈ f.senders t then bytes e.val else []) ∧ (i ∈ f.senders t → e.val.length =
      shapeSize (List.replicate (if routeOf f = .Hand then (f.targets t i).length else 1) (entryShape t l.n i f)).flatten)
theorem send_quiet (h : ChannelIs .live early skew (bareCh ch) H) (fields : alloc.vec.Vec wire.Field) (entries : alloc.vec.Vec (alloc.vec.Vec U8))
    (ys : List Bytes) (n1 : fields.val.length = ys.length) (n2 : entries.val.length = ys.length) (few : ys.length ≤ 8)
    (hq : ∀ k (a : k < fields.val.length) (b : k < entries.val.length) (c : k < ys.length), Quiet H.l.task H.l.party fields.val[k] entries.val[k] ys[k]) :
    channel.Channel.send (X := X.ext) ch (fields, entries) ⦃ r => bytes r.1.val = ys.flatten ∧ r.2 = { ch with fields := fields, listed := entries } ⦄ := by
  have S := h.group.sound; have mx := S.max
  unfold channel.Channel.send channel.Channel.send_loop
  simp only [Moulin.secret_new, Moulin.secret_deref, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U8) => z.val.length ≤ k * 2 ^ 41 ∧ bytes z.val = (ys.take k).flatten)
    (fun r : channel.Channel × alloc.vec.Vec U8 => r.1 = ch ∧ bytes r.2.val = ys.flatten) 0#usize fields.len _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' z hi u ⟨h1, h2⟩
    have hi' : i.val < fields.val.length := by simpa using hi
    obtain ⟨l, f, et, ok, m, F, nt, ey, sz⟩ := hq i.val hi' (by omega) (by omega)
    have t : (ys.take (i.val + 1)).flatten = (ys.take i.val).flatten ++ ys[i.val]'(by omega) := by
      rw [List.take_succ_eq_append_getElem (by omega), List.flatten_append]; simp
    have i8 : i.val < 8 := by omega
    simp only [channel.Channel.send_loop.body, u, Moulin.secret_deref, bind_tc_ok]
    step as ⟨c, hc⟩
    subst hc
    have ie : alloc.vec.Vec.index_usize (α := secret.Secret (alloc.vec.Vec U8)) entries i = .ok entries.val[i.val] :=
      vec_at' entries i (by omega)
    simp only [vec_at' fields i hi', ie, bind_tc_ok]
    clear ie
    generalize fields.val[i.val] = c at F
    generalize entries.val[i.val]'(by omega) = e at ey sz
    generalize ys[i.val]'(by omega) = y at ey t
    have mem : H.l.party ∈ partyList l.task := et ▸ h.member
    have me : ch.me.val = placeOf l.task H.l.party := et ▸ h.me_eq (by simp)
    refine spec_bind (show channel.Channel.among ch c.from.deref ⦃ _ ⦄ from
      h.among (et ▸ (ok.senders f m).2) (by rw [deref_val, ← et]; exact F.senders)) fun b hb => ?_
    rw [← et] at ey sz
    split
    · have c' : H.l.party ∈ f.senders l.task := et ▸ (of_decide_eq_true (hb ▸ ‹b = true›) : _ ∧ _).2
      have sz := sz c'
      have tl := FieldIs.targets_le ok m H.l.party
      have bd : e.val.length ≤ 2 ^ 40 := by
        rw [sz]
        have := (ok.small f m H.l.party).2.1
        have rep (n : ℕ) (s : List Shape) : shapeSize (List.replicate n s).flatten = n * shapeSize s := by
          induction n with
          | zero => simp [shapeSize]
          | succ n ih => rw [List.replicate_succ, List.flatten_cons, shapeSize_append, ih]; ring
        rw [rep]; exact (Nat.mul_le_mul (show _ ≤ 256 by split <;> omega) this).trans (by norm_num)
      refine spec_bind (F.sent_spec ok m mem me) fun v hv => ?_
      rw [if_pos c'] at hv
      refine spec_bind (ShapesAre.len_spec (v := v.deref) (by rwa [deref_val]) (by omega)) fun k hk => ?_
      have : alloc.vec.Vec.len e = k := UScalar.eq_of_val_eq (by rw [hk, ← sz]; simp)
      simp only [massert, this, if_true, bind_tc_ok]
      refine spec_bind (Code.secret_extend_spec z _ (by rw [deref_val]; omega)) fun z1 hz1 => ?_
      rw [deref_val] at hz1
      refine spec_bind (F.tags_spec ok m mem me) fun k' hk' => ?_
      rw [if_neg fun u => nt u.1] at hk'
      rw [if_neg (by scalar_tac)]
      refine (spec_ok _).2 ⟨_, rfl, by rw [hz1]; simp; omega, ?_⟩
      rw [hz1, t, bytes_append, h2, ey, if_pos c']
    · have c' : H.l.party ∉ f.senders l.task := fun w => ‹¬ b = true› (hb ▸ decide_eq_true ⟨by simp, et ▸ w⟩)
      exact (spec_ok _).2 ⟨_, rfl, h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), by rw [t, h2, ey, if_neg c', List.append_nil]⟩
  · rintro it it' z u ⟨-, h2⟩
    simp only [channel.Channel.send_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [n1])] at h2⟩
  · rintro ⟨c, z⟩ ⟨rfl, h2⟩
    step as ⟨v, hv⟩
    rw [hv, deref_val]; exact h2
end Refine.Helped.Shut
