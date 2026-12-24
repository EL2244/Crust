import Refine.RangeKeys.Proof.Echo
/-! # card.rs -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem card_check_spec [X : Ext] (U : Under X O grp g) (x : Slice U8) (hx : x.val.length < 2 ^ 61) : card.check grp x ⦃ r =>
    Gives id (fun k => (bytes k.pk.val, terms k.terms)) CardedGood r (checkCard O g (bytes x.val)) ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨-, a2, -, -, a5, -, -, a8⟩ := group_sizes U.group.ok
  have hf := U.group.f
  have hP : nilas.suite.PK_LEN = 1952#usize := by unfold nilas.suite.PK_LEN; rfl
  unfold card.check checkCard
  rw [hP, bytes_length]
  dsimp only
  split
  · exact (spec_ok _).2 (if_pos (by scalar_tac))
  have l0 : 1952 ≤ x.val.length := by scalar_tac
  rw [if_neg (by omega)]
  step with read_terms_spec x 1952#usize (by omega) as ⟨r, hr⟩
  rcases r with ⟨τ, a⟩ | k
  swap
  · exact (spec_ok _).2 (by rw [show readTerms (bytes x.val) 1952 = _ from hr]; rfl)
  obtain ⟨h1, h2, h3⟩ := hr
  rw [show readTerms (bytes x.val) 1952 = _ from h1]
  simp only [uncurry_apply_pair] at h2 h3 ⊢
  have eb {α β : Type} (a : α) (f : α → Except Spec.Abort β) : (Except.ok a >>= f) = f a := rfl
  simp only [eb]
  step as ⟨d, hd⟩
  step with sig_len_spec U.group as ⟨len, hlen⟩
  step as ⟨i2, hi2⟩
  have b1 : d.val * i2.val ≤ 43 * 4628 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  rw [← hf, ← hd, ← hlen, ← hi2]
  split
  · exact (spec_ok _).2 (if_pos (.inl (by scalar_tac)))
  have l1 : x.val.length = a.val + d.val * i2.val := by scalar_tac
  have b2 : d.val * i2.val = d.val + len.val * d.val := by rw [hi2]; ring
  step as ⟨i5, hi5⟩
  step as ⟨s, hs, hsl⟩
  have hs' : bytes s.val = cut (bytes x.val) a.val d.val := by rw [hs, slice_eq_cut, bytes_cut, hi5, Nat.add_sub_cancel_left]
  step with rising_spec U.group as ⟨b, hb⟩
  rw [hs'] at hb
  split
  swap
  · exact (spec_ok _).2 (if_pos (.inr fun c => ‹¬ b = true› (hb.2 c)))
  have hS := hb.1 ‹_›
  rw [if_neg (by simp [l1, hS])]
  step with fit_spec U.group as ⟨b1, hb1⟩
  split
  swap
  · exact (spec_ok _).2 (if_pos fun c => ‹¬ b1 = true› (hb1.2 c))
  rw [if_neg (not_not.2 (hb1.1 ‹_›))]
  step as ⟨s0, hs0, hsl0⟩
  have e0 : bytes s0.val = (bytes x.val).take 32 := by simp [hs0, bytes_take]
  simp only [shape.Group.rho, lift, bind_tc_ok]
  apply spec_bind (equal_spec U.runs s0 _)
  intro b0 hb0
  rw [e0, to_slice_val, ← ofFn_fixed 32 grp.basis.rho.val (by simp), U.group.rho] at hb0
  split
  swap
  · exact (spec_ok _).2 (if_pos fun c => ‹¬ b0 = true› (hb0.2 c))
  rw [if_neg (not_not.2 (hb0.1 ‹_›))]
  step as ⟨s1, hs1, hsl1⟩
  have e1 : bytes s1.val = (bytes x.val).take 1952 := by simp [hs1, bytes_take]
  step with statement_spec U.group U.wide s1 τ (by scalar_tac) (by omega) as ⟨v, hv⟩
  unfold card.check_loop
  apply spec_bind (all_loop _ (fun j => g.Signed O (numbers (cut (bytes x.val) a.val d.val))[j]! "range-keys/vouch"
    (statement g ((bytes x.val).take 1952) (terms τ)) (cut (bytes x.val) (a.val + d.val + len.val * j) len.val)) 0#usize d true
    (by simp) ?_ ?_)
  · intro good hgood
    step as ⟨s2, hs2, hsl2⟩
    have e2 : bytes s2.val = (bytes x.val).take 1952 := by simp [hs2, bytes_take]
    step with Refine.Mldsa.public_expand_spec as ⟨o, o1, o2⟩
    have o1 : o.isSome ↔ Expands ((bytes x.val).take 1952) := by
      rw [o1, e2]; exact and_iff_right (by show _ = 1952; scalar_tac)
    rcases o with _ | key
    · exact (spec_ok _).2 (if_neg fun c => by simpa using o1.2 c.2)
    dsimp only
    split
    swap
    · exact (spec_ok _).2 (if_neg fun c => ‹¬ good = true› (hgood.2 ⟨rfl, fun j _ hj => c.1 j hj⟩))
    step as ⟨s3, hs3, hsl3⟩
    step as ⟨v1, hv1⟩
    have e3 : bytes v1.val = (bytes x.val).take 1952 := by simp [hv1, hs3, bytes_take]
    refine ⟨?_, (o2 key rfl).1, by rw [e3, ← e2]; exact (o2 key rfl).2⟩
    rw [if_pos ⟨fun j hj => (hgood.1 ‹_›).2 j (by simp) hj, o1.1 rfl⟩, ← e3]
  · intro j it it' good _ hj e
    have b3 : len.val * (j.val + 1) ≤ len.val * d.val := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_succ] at b3
    unfold card.check_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j5, h5⟩
    step as ⟨j6, h6⟩
    step as ⟨fr, h7⟩
    step as ⟨j7, h8⟩
    step as ⟨p, hp⟩
    step as ⟨j9, h9⟩
    step as ⟨s2, hs2, hsl2⟩
    have hp' : (numbers (cut (bytes x.val) a.val d.val))[j.val]! = p.val := by
      rw [← bytes_cut, numbers, Refine.Nilas.map_val_bytes, nats_get, cut_get _ _ _ _ hj, hp, getElem!_pos x.val _ (by omega)]
      simp only [h8]
    have hm : p.val ∈ numbers (cut (bytes x.val) a.val d.val) := by
      rw [← hp', getElem!_pos _ _ (by simp [numbers]; omega)]; exact List.getElem_mem _
    step with vouched_spec U p v.deref s2 (hS.2 _ hm).1 (hS.2 _ hm).2 as ⟨b2, hb2⟩
    rw [deref_val, hv, e1, hs2, slice_eq_cut, bytes_cut, h9, Nat.add_sub_cancel_left, h7, h5, h6, ← hp'] at hb2
    split
    · exact (spec_ok _).2 ⟨_, rfl, (and_iff_left (hb2.1 ‹_›)).symm⟩
    · exact (spec_ok _).2 ⟨_, rfl, fun c => (Bool.false_ne_true c).elim, fun c => absurd (hb2.2 c.2) ‹_›⟩
  · intro it it' good e
    unfold card.check_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem cards (O : Oracles) (g : Group) : Cards O g := by
  refine ⟨fun _ U => card_check_spec U, fun k now ctx M σ hk => ?_⟩
  unfold card.Carded.verify
  step as ⟨b, hb⟩
  split
  · refine spec_mono (Refine.Mldsa.public_verify_spec k.key ctx M σ hk.2) fun r hr => ?_
    rw [hr, hk.1]
    exact ⟨fun h => ⟨(hb.1 ‹_›).1, (hb.1 ‹_›).2, h⟩, fun h => h.2.2⟩
  · exact (spec_ok _).2 ⟨by simp, fun h => absurd (hb.2 ⟨h.1, h.2.1⟩) ‹_›⟩

end Refine.RangeKeys
