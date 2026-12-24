import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.QuorumWeight
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def dealStreamAt (H : Here G) (w : String) (b : Bool) (m : ℕ) (p j : ℕ) : MoulinMajority.Stream :=
  runStream H.l.task H.runs H.l.party w (placeParty H.l.task p H.l.party) (placeParty H.l.task j H.l.party) (dealMore b (m == q))

def rowVal (m : ℕ) [Fact m.Prime] (H : Here G) (b : Bool) (p : ℕ) (sd sent : List ℕ) (e0 : ℕ) (r g : ℕ) : ZMod m :=
  weighL (lagrL (sd.map fun j => (pointAt H.l.task j : ZMod m)) (((e0 :: sent.map (pointAt H.l.task)).getD r 0 : ℕ) : ZMod m))
    ((List.range sd.length).map fun k => ((dealStreamAt H "point" b m p (sd.getD k 0)).draw m g : ZMod m)) +
  if r = 0 then 0 else ((dealStreamAt H "deal" b m p (sent.getD (r - 1) 0)).draw m g : ZMod m)

theorem own_point_spec (ok : G.Ok) {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (hnp : NewPoints H.l.task)
    (places : core.ops.range.Range Usize) :
    engine.deal.own_point x places ⦃ r => r.val = if places.start.val ≤ x.place.val ∧ x.place.val < places.end.val
      then G.point H.l.party else 0 ⦄ := by
  unfold engine.deal.own_point engine.deal.within
  by_cases h1 : places.start ≤ x.place
  · have h1' : places.start.val ≤ x.place.val := by scalar_tac
    simp only [h1, if_true, bind_tc_ok]
    by_cases h2 : x.place < places.end
    · have h2' : x.place.val < places.end.val := by scalar_tac
      simp only [h2, decide_true, if_true]
      refine spec_mono (link_party_spec ok hx hnp) fun r hr => by rw [hr, if_pos ⟨h1', h2'⟩]
    · have h2' : ¬ x.place.val < places.end.val := by scalar_tac
      simp [h2, spec_ok]
      intro _ c; exact absurd c h2'
  · have h1' : ¬ places.start.val ≤ x.place.val := by scalar_tac
    simp [h1, spec_ok]
    intro a _; exact absurd a h1'

omit X in
theorem dealer_partner {t : MoulinMajority.Task G} (ht : t.Ok) {p j : ℕ} (hp : p < (allParties t).length) (hj : j < (allParties t).length)
    (hne : j ≠ p) (hd : p < dealersEnd t) : (allParties t)[j] ∈ t.partners (allParties t)[p] := by
  have hdl := (dealersEnd_parties ht hp).1 hd
  have nd := allParties_nodup ht
  unfold Task.partners
  rw [if_pos (.inl hdl)]
  refine (List.mem_erase_of_ne ?_).2 (by simpa [allParties] using List.getElem_mem hj)
  intro e; exact hne ((List.Nodup.getElem_inj_iff nd).1 e)

omit X in
theorem seeded_ne (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (b : Bool) {p j : ℕ} (hp : p < (allParties t).length)
    (hd : p < dealersEnd t) (hj : j ∈ seededOf t (dealSide t b) p) : j ≠ p := by
  rintro rfl
  have e := seededOf_parties ok ht b hd hp
  have hm : (allParties t)[j]? ∈ (seededOf t (dealSide t b) j).map ((allParties t)[·]?) := List.mem_map_of_mem hj
  rw [e, List.getElem?_eq_getElem hp] at hm
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 hm
  cases ey
  exact not_mem_seeded ok ht b ((dealersEnd_parties ht hp).1 hd) hy

theorem dealPairOk_of {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hd : x.place.val < dealersEnd H.l.task) (hr64 : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (a : Array Usize 2#usize) (j : ℕ) (ha : a.val.map (·.val) = [x.place.val, j]) (hj : j < (allParties H.l.task).length)
    (hne : j ≠ x.place.val) : DealPairOk H x a := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  have h0 : (a.val.getD 0 0#usize).val = x.place.val := by
    have := congrArg (·.getD 0 0) ha; simpa [List.getD_eq_getElem?_getD] using this
  have h1 : (a.val.getD 1 0#usize).val = j := by
    have := congrArg (·.getD 1 0) ha; simpa [List.getD_eq_getElem?_getD] using this
  have hpart : placeParty H.l.task j H.l.party ∈ H.l.task.partners H.l.party := by
    rw [placeParty_eq _ hj, ← hseat]; exact dealer_partner ht hpl hj hne hd
  refine ⟨by rw [h0]; exact hpl, by rw [h1]; exact hj, by rw [h0, h1]; exact fun e => hne e.symm,
    .inl h0, ?_, ?_⟩
  · rw [h0, h1, if_pos rfl]; exact hpart
  · rw [h0, h1, if_pos rfl]; exact hr64 _ hpart

omit X in
theorem dealMixApart (count n : ℕ) : MixApart count n 1 count := by
  intro g r g' r' hg _ hg' _ e
  have h1 : (1 * g + count * r) % count = g := by rw [one_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
  have h2 : (1 * g' + count * r') % count = g' := by rw [one_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg']
  have eg : g = g' := by rw [← h1, ← h2, e]
  subst eg
  refine ⟨rfl, ?_⟩
  have : count * r = count * r' := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

theorem rows_assemble {m : ℕ} [Fact m.Prime] (H : Here G) (b : Bool) (p count : ℕ) (sd sent : List ℕ) (e0 : ℕ)
    (G1 S13 : List (ZMod m)) (W : List (List (ZMod m))) (D : ℕ → ZMod m)
    (hG1 : ∀ g < count, colL G1 count g =
      (List.range sd.length).map (fun k => ((dealStreamAt H "point" b m p (sd.getD k 0)).draw m g : ZMod m)))
    (hW : ∀ rr < 1 + sent.length, W.getD rr [] = lagrL (sd.map fun j => (pointAt H.l.task j : ZMod m))
      (((e0 :: sent.map (pointAt H.l.task)).getD rr 0 : ℕ) : ZMod m))
    (hWl : W.length = 1 + sent.length)
    (hD : ∀ rr < 1 + sent.length, ∀ g < count, D (count * rr + g) =
      if rr = 0 then 0 else ((dealStreamAt H "deal" b m p (sent.getD (rr - 1) 0)).draw m g : ZMod m))
    (hS13 : ∀ i < count * (1 + sent.length), S13.getD i 0 =
      (mixL G1 count W (List.replicate (count * (1 + sent.length)) 0) 1 count).getD i 0 + D i) :
    ∀ rr < 1 + sent.length, ∀ g < count, S13.getD (count * rr + g) 0 = rowVal m H b p sd sent e0 rr g := by
  intro rr hrr g hg
  have hidx : count * rr + g < count * (1 + sent.length) := by
    have := Nat.mul_le_mul_left count (show rr + 1 ≤ 1 + sent.length by omega); linarith
  rw [hS13 _ hidx, hD rr hrr g hg, show count * rr + g = 1 * g + count * rr by ring,
    mixL_getD_at _ _ _ _ _ _ (dealMixApart count W.length) hg (by omega) (by simpa using (show 1 * g + count * rr < _ by linarith)),
    hW rr hrr, hG1 g hg]
  rfl

end Refine.MoulinMajorityFull
