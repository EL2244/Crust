import Refine.MoulinMajorityFull.Proof.DealRowsBase
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem dealPairStream_eq (H : Here G) (w : String) (b : Bool) (m : ℕ) (x : link.Link)
    (pairs : List (Array Usize 2#usize)) (k : ℕ) (hk : k < pairs.length) (j : ℕ)
    (e : (pairs[k]!).val.map (·.val) = [x.place.val, j]) :
    dealPairStream H w b m pairs k = dealStreamAt H w b m x.place.val j := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at e
  unfold dealPairStream dealStreamAt
  rw [List.getD_eq_getElem _ _ hk]
  have h0 : ((pairs[k]).val.getD 0 0#usize).val = x.place.val := by
    have := congrArg (·.getD 0 0) e; simpa [List.getD_eq_getElem?_getD] using this
  have h1 : ((pairs[k]).val.getD 1 0#usize).val = j := by
    have := congrArg (·.getD 1 0) e; simpa [List.getD_eq_getElem?_getD] using this
  rw [h0, h1]

theorem rows_given {m : ℕ} [Fact m.Prime] (H : Here G) (b : Bool)
    (x : link.Link) (count : ℕ) (sd : List ℕ) (pairs : List (Array Usize 2#usize)) (S : List ℕ)
    (V G1 : List (ZMod m)) (hV : V = List.replicate (count * sd.length) 0) (hpl : pairs.length = sd.length)
    (hpv : ∀ k < pairs.length, (pairs[k]!).val.map (·.val) = [x.place.val, sd.getD k 0])
    (hS : ∀ k < pairs.length, S.getD k 0 = count * (0 + k)) (hG1l : G1.length = count * sd.length)
    (hG1 : ∀ i < V.length, G1.getD i 0 = V.getD i 0 + dealAddedAt m H "point" b pairs S count true i) :
    ∀ g < count, colL G1 count g =
      (List.range sd.length).map (fun k => ((dealStreamAt H "point" b m x.place.val (sd.getD k 0)).draw m g : ZMod m)) := by
  intro g hg
  have hc0 : 0 < count := by omega
  have hdiv : G1.length / count = sd.length := by rw [hG1l, Nat.mul_div_cancel_left _ hc0]
  apply List.ext_getElem
  · simp only [colL, List.length_map, List.length_range]; rw [hdiv]
  · intro k h1 _
    have hk : k < sd.length := by
      have h3 := h1; simp only [colL, List.length_map, List.length_range] at h3; rw [hdiv] at h3; exact h3
    simp only [colL, List.getElem_map, List.getElem_range]
    have hidx : count * k + g < V.length := by
      rw [hV, List.length_replicate]
      have := Nat.mul_le_mul_left count (show k + 1 ≤ sd.length by omega); linarith
    have hv0 : (List.replicate (count * sd.length) (0 : ZMod m)).getD (count * k + g) 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [hG1 _ hidx, hV, hv0, zero_add, dealAddedAt_rows m H "point" b pairs S count true 0 hS k g hg,
      if_pos ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero, if_pos rfl, one_mul,
      dealPairStream_eq H "point" b m x pairs k (by omega) _ (hpv k (by omega))]

theorem rows_deals {m : ℕ} (H : Here G) (b : Bool) (x : link.Link) (count : ℕ) (sent : List ℕ)
    (pairs : List (Array Usize 2#usize)) (S : List ℕ) (hpl : pairs.length = sent.length)
    (hpv : ∀ k < pairs.length, (pairs[k]!).val.map (·.val) = [x.place.val, sent.getD k 0])
    (hS : ∀ k < pairs.length, S.getD k 0 = count * (1 + k)) :
    ∀ rr < 1 + sent.length, ∀ g < count, dealAddedAt m H "deal" b pairs S count true (count * rr + g) =
      if rr = 0 then 0 else ((dealStreamAt H "deal" b m x.place.val (sent.getD (rr - 1) 0)).draw m g : ZMod m) := by
  intro rr hrr g hg
  rw [dealAddedAt_rows m H "deal" b pairs S count true 1 hS rr g hg]
  rcases rr with _ | r
  · simp
  · have hr : r < pairs.length := by omega
    rw [if_pos ⟨by omega, by omega⟩, if_pos rfl, one_mul, if_neg (show r + 1 ≠ 0 by omega)]
    simp only [show r + 1 - 1 = r by omega]
    rw [dealPairStream_eq H "deal" b m x pairs r hr _ (hpv r hr)]

theorem rows_weights {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (W : List (List (ZMod m)))
    (ST : List F) (ND : List (ZMod m)) (pts : List ℕ) (hW : W = ST.map (fun e => lagrL ND (L.val e)))
    (hST : ST.map L.val = pts.map (Nat.cast : ℕ → ZMod m)) :
    ∀ rr < pts.length, W.getD rr [] = lagrL ND ((pts.getD rr 0 : ℕ) : ZMod m) := by
  intro rr hrr
  have hl : ST.length = pts.length := by simpa using congrArg List.length hST
  have h1 := congrArg (·[rr]?) hST
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show rr < ST.length by omega),
    List.getElem?_eq_getElem hrr, Option.map_some, Option.some.injEq] at h1
  rw [hW, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show rr < ST.length by omega),
    Option.map_some, Option.getD_some, h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrr, Option.getD_some]

theorem pairs_fit {m : ℕ} {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hdealer : x.place.val < dealersEnd H.l.task) (hr64 : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    {b : Bool} (hu : DealUnspent H b) (hm : m = Moulin.P ∨ m = q) (w : String) (hw : w ∈ ["point", "deal"])
    (pairs : List (Array Usize 2#usize)) (js : List ℕ) (hpl : pairs.length = js.length)
    (hpv : ∀ k < pairs.length, (pairs[k]!).val.map (·.val) = [x.place.val, js.getD k 0])
    (hjs : ∀ j ∈ js, j < (allParties H.l.task).length ∧ j ≠ x.place.val) :
    (∀ a ∈ pairs, DealPairOk H x a) ∧
    ∀ k < pairs.length, (dealPairStream H w b m pairs k).Unspent' m 0 (Check.ceilDiv (dealCount H.l.task b m) H.l.task.width) := by
  obtain ⟨hpl', hseat⟩ := place_party hx.place
  have hq : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  have hjk : ∀ k < pairs.length, js.getD k 0 ∈ js := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  refine ⟨fun a ha => ?_, fun k hk => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have e := hpv k hk
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at e
    exact dealPairOk_of hx ht hdealer hr64 _ _ e (hjs _ (hjk k hk)).1 (hjs _ (hjk k hk)).2
  · rw [dealPairStream_eq H w b m x pairs k hk _ (hpv k hk)]
    obtain ⟨h1, h2⟩ := hjs _ (hjk k hk)
    have hjp : placeParty H.l.task (js.getD k 0) H.l.party ∈ H.l.task.partners H.l.party := by
      rw [placeParty_eq _ h1, ← hseat]; exact dealer_partner ht hpl' h1 h2 hdealer
    have := (hu _ hjp w hw (m == q)).1
    unfold dealStreamAt
    rw [placeParty_eq _ hpl', hseat]
    rcases hm with rfl | rfl
    · simpa [modulus, dealCount, hq] using this
    · simpa [modulus, dealCount, hq] using this
end Refine.MoulinMajorityFull
