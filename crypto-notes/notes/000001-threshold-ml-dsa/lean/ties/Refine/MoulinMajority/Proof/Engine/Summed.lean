import Refine.MoulinMajority.Proof.Engine.Shows
open MoulinMajority
/-! # A sum to which a party that is no dealer brings values too -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Circ Refine.Moulin.Eng Refine.Moulin.Pts
variable {G : Setup} {X : Tables} {role : Role} {skew : ℕ} {ch : channel.Channel} {H : Here G}

/-- A dealer's term of a sum. The values of any other party do not leave. -/
theorem engine_summed_any (hc : ChannelIs role true skew ch H) (hN : role ≠ .follower → H.Named X) (hk : ∀ S key ρ, H.l.task ≠ .reshare S key ρ)
    (hr : ch.round.val < 32) (v : alloc.vec.Vec U64) (count : Usize) (hn : count.val ≤ 2 ^ 21) {x : ℕ → Moulin.Fp}
    (hv : Deals role H.l.task H.l.party → Fps v.val count.val x) (ok : ∀ y ∈ v.val, FpOk y) (few : v.val.length ≤ 2 ^ 24) :
    engine.Engine.summed (X := X.ext) ch v count ⦃ m => ∀ (H' : Here G) (b : Message G), H'.l.task = H.l.task → H'.l.party = H.l.party →
      (∀ j < count.val, (b.sum j).1 = (H.own.padded H.l.task H.l.party ch.round.val count.val x j).1) →
      PartIs X role H' b [.sum H.l.task.dealers [(false, count.val)]] m ⦄ := by
  by_cases d : Deals role H.l.task H.l.party
  · exact engine_summed hc hN hk hr v count hn (by rw [if_pos d]; exact hv d)
  have de : H.l.task.dealers = H.l.task.partyList.take (2 * H.l.task.f + 1) := dealers_eq hk
  have ds : H.l.task.dealers.toFinset.sort (· ≤ ·) = H.l.task.dealers := by rw [de]; exact take_sort _ _
  have nd : H.l.task.dealers.Nodup := ds ▸ sort_nodup _ _
  have sub : H.l.task.dealers ⊆ H.l.task.partyList := de ▸ List.take_subset _ _
  unfold engine.Engine.summed engine.Engine.summed_loop engine.pad
  refine spec_bind hc.group.dealers_spec fun dealers hd => ?_
  have hd' : nats (alloc.vec.Vec.deref dealers).val = placesOf H.l.task H.l.task.dealers := by rwa [deref_val]
  refine spec_bind (Pₘ := FpOk) ?_ fun w hw => ?_
  · by_cases r : role = .follower
    · exact spec_mono (GroupIs.weight_out fpLaws (by rw [hd', hc.me, if_pos r]; exact size_not_mem dealers_sub)) fun _ h => h.1
    · exact spec_mono (hc.group.weight_spec (b := false) fpLaws nd (.inl sub) hd' hc.member (hc.me_eq r)) fun _ h => h.1
  simp only [secret_deref, secret_deref_mut, bind_tc_ok, Std.lift]
  refine spec_bind (span_loop _ (fun _ (u : alloc.vec.Vec U64) => u.val.length = v.val.length ∧ ∀ y ∈ u.val, FpOk y)
    (fun u : alloc.vec.Vec U64 => u.val.length = v.val.length ∧ ∀ y ∈ u.val, FpOk y) _ _ _ (by simp) ⟨rfl, ok⟩
    (fun k it it' u _ hk e I => ?_) fun it it' u e I => ?_) fun u hu => ?_
  · have hk : k.val < u.val.length := by simpa [I.1] using hk
    unfold engine.Engine.summed_loop.body
    simp only [e, bind_tc_ok, secret_deref, secret_deref_mut]
    step as ⟨f, ef⟩
    refine spec_bind (fp_mul_spec f w (ef ▸ I.2 _ (List.getElem_mem _)) hw) fun g hg => ?_
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    exact ⟨by simp [I.1], fun y hy => (List.mem_or_eq_of_mem_set hy).elim (I.2 y) (· ▸ hg.1)⟩
  · unfold engine.Engine.summed_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  simp only [alloc.vec.Vec.deref_mut, bind_assoc_eq]
  refine spec_bind (hc.among dealers_sub hd') fun am ha => ?_
  rw [ha, if_neg (by simpa [Deals] using d)]
  simp only [bind_tc_ok]
  step as ⟨v2, h2⟩
  refine spec_bind (plain_spec (f := .sum H.l.task.dealers [(false, count.val)]) hc.group rfl rfl hd' fun j _ => by rw [one_slice]; exact .cons h2 .nil)
    fun f hf => spec_bind (entry_spec (b := false) side_p (n := u.val.length) (z := ofP fun j => (u.val.map fpOf).getD j 0)
      (by rw [deref_val]; exact holdsIn_p.2 (Fps.holds (Fps.of rfl fun j hj => ⟨hu.2 _ (List.getElem_mem _), by
        show fpOf u.val[j] = (u.val.map fpOf).getD j 0
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map]⟩)))
      (by have := usize_big; omega)) fun y _ => ?_
  refine spec_mono (single_spec _ _) fun m ⟨m1, m2⟩ H' b ht hi _ => ⟨?_, ?_⟩
  · rw [m1]; exact .cons ⟨hf.route, trivial, ht ▸ hf.senders, ht ▸ hf.entry, ht ▸ hf.targets, ht ▸ hf.given⟩ .nil
  · rw [m2]; exact .cons (fun r m => absurd ⟨r, hi ▸ m⟩ d) .nil
end Refine.Moulin
