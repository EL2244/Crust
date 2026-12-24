import Refine.MoulinMajorityFull.Proof.DealMath
import Refine.MoulinMajorityFull.Proof.DealRowsBase
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem seeded_points (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (b : Bool) {p : ℕ} (hp : p < (allParties t).length)
    (hd : p < dealersEnd t) :
    (seededOf t (dealSide t b) p).map (pointAt t) = (t.seeded b (allParties t)[p]).map G.point := by
  have e := seededOf_parties ok ht b hd hp
  have hlt := seededOf_lt ok ht b p
  apply List.ext_getElem
  · simpa using congrArg List.length e
  · intro k h1 h2
    have hk : k < (seededOf t (dealSide t b) p).length := by simpa using h1
    have := congrArg (·[k]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      List.getElem?_eq_getElem (show k < (t.seeded b (allParties t)[p]).length by simpa using h2)] at this
    simp only [List.getElem_map]
    rw [pointAt_eq (hlt _ (List.getElem_mem hk))]
    rw [List.getElem?_eq_getElem (hlt _ (List.getElem_mem hk))] at this
    simp only [Option.some.injEq] at this
    rw [this]

theorem dealStream_keys_fst {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hdealer : x.place.val < dealersEnd H.l.task) {b : Bool} (hk : DealKeys H b) (w : String) (u : Use)
    (hu : u ∈ [Use.point b, Use.deal b]) (hw : w = if u = .point b then "point" else "deal")
    {j : ℕ} (hj : j < (allParties H.l.task).length) (hne : j ≠ x.place.val) {g : ℕ} (hg : g < 2 ^ 21) :
    (((dealStreamAt H w b Moulin.P x.place.val j).draw Moulin.P g : ℕ) : ZMod Moulin.P) =
      (nth ((H.own.streams (allParties H.l.task)[j]).1 u) g).1 := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  have hjp : (allParties H.l.task)[j] ∈ H.l.task.partners H.l.party := by
    rw [← hseat]; exact dealer_partner ht hpl hj hne hdealer
  have e := (hk _ hjp u hu ⟨g, hg⟩).1
  rw [show nth ((H.own.streams (allParties H.l.task)[j]).1 u) g = (H.own.streams (allParties H.l.task)[j]).1 u ⟨g, hg⟩ from dif_pos hg, e]
  unfold dealStreamAt
  rw [placeParty_eq _ hpl, placeParty_eq _ hj, hseat, ← hw]
  have e2 : (Moulin.P == q) = false := by simp
  rw [e2]

theorem dealStream_keys_snd {H : Here G} {x : link.Link} {s : Stage} (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hdealer : x.place.val < dealersEnd H.l.task) {b : Bool} (hk : DealKeys H b) (w : String) (u : Use)
    (hu : u ∈ [Use.point b, Use.deal b]) (hw : w = if u = .point b then "point" else "deal")
    {j : ℕ} (hj : j < (allParties H.l.task).length) (hne : j ≠ x.place.val) {g : ℕ} (hg : g < 2 ^ 21) :
    (((dealStreamAt H w b q x.place.val j).draw q g : ℕ) : ZMod q) =
      (nth ((H.own.streams (allParties H.l.task)[j]).1 u) g).2 := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  have hjp : (allParties H.l.task)[j] ∈ H.l.task.partners H.l.party := by
    rw [← hseat]; exact dealer_partner ht hpl hj hne hdealer
  have e := (hk _ hjp u hu ⟨g, hg⟩).1
  rw [show nth ((H.own.streams (allParties H.l.task)[j]).1 u) g = (H.own.streams (allParties H.l.task)[j]).1 u ⟨g, hg⟩ from dif_pos hg, e]
  unfold dealStreamAt
  rw [placeParty_eq _ hpl, placeParty_eq _ hj, hseat, ← hw]
  have e2 : (q == q) = true := by simp
  rw [e2]

theorem seeded_draws_fst {H : Here G} {x : link.Link} {s : Stage} (ok : G.Ok) (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hdealer : x.place.val < dealersEnd H.l.task) {b : Bool} (hk : DealKeys H b) {g : ℕ} (hg : g < 2 ^ 21) :
    (List.range (seededOf H.l.task (dealSide H.l.task b) x.place.val).length).map (fun k =>
      (((dealStreamAt H "point" b Moulin.P x.place.val ((seededOf H.l.task (dealSide H.l.task b) x.place.val).getD k 0)).draw Moulin.P g : ℕ)
        : ZMod Moulin.P)) = (H.l.task.seeded b H.l.party).map (fun a => (nth ((H.own.streams a).1 (.point b)) g).1) := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  have e := seededOf_parties ok ht b hdealer hpl
  rw [hseat] at e
  have hlt := seededOf_lt ok ht b x.place.val
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_map]; simpa using congrArg List.length e
  · intro k h1 h2
    have hk' : k < (seededOf H.l.task (dealSide H.l.task b) x.place.val).length := by
      rw [List.length_map, List.length_range] at h1; exact h1
    have hm := List.getElem_mem hk'
    have hk2 : k < (H.l.task.seeded b H.l.party).length := by rw [List.length_map] at h2; exact h2
    have ek : (allParties H.l.task)[(seededOf H.l.task (dealSide H.l.task b) x.place.val)[k]]'(hlt _ hm) =
        (H.l.task.seeded b H.l.party)[k] := by
      have e1 := congrArg (·[k]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some,
        List.getElem?_eq_getElem (hlt _ hm), List.getElem?_eq_getElem hk2, Option.some.injEq] at e1
      exact e1
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getD_eq_getElem _ _ hk',
      dealStream_keys_fst hx ht hdealer hk "point" (.point b) (List.mem_cons_self ..) (if_pos rfl).symm
      (hlt _ hm) (seeded_ne ok ht b hpl hdealer hm) hg, ek]
theorem seeded_draws_snd {H : Here G} {x : link.Link} {s : Stage} (ok : G.Ok) (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hdealer : x.place.val < dealersEnd H.l.task) {b : Bool} (hk : DealKeys H b) {g : ℕ} (hg : g < 2 ^ 21) :
    (List.range (seededOf H.l.task (dealSide H.l.task b) x.place.val).length).map (fun k =>
      (((dealStreamAt H "point" b q x.place.val ((seededOf H.l.task (dealSide H.l.task b) x.place.val).getD k 0)).draw q g : ℕ)
        : ZMod q)) = (H.l.task.seeded b H.l.party).map (fun a => (nth ((H.own.streams a).1 (.point b)) g).2) := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  have e := seededOf_parties ok ht b hdealer hpl
  rw [hseat] at e
  have hlt := seededOf_lt ok ht b x.place.val
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_map]; simpa using congrArg List.length e
  · intro k h1 h2
    have hk' : k < (seededOf H.l.task (dealSide H.l.task b) x.place.val).length := by
      rw [List.length_map, List.length_range] at h1; exact h1
    have hm := List.getElem_mem hk'
    have hk2 : k < (H.l.task.seeded b H.l.party).length := by rw [List.length_map] at h2; exact h2
    have ek : (allParties H.l.task)[(seededOf H.l.task (dealSide H.l.task b) x.place.val)[k]]'(hlt _ hm) =
        (H.l.task.seeded b H.l.party)[k] := by
      have e1 := congrArg (·[k]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some,
        List.getElem?_eq_getElem (hlt _ hm), List.getElem?_eq_getElem hk2, Option.some.injEq] at e1
      exact e1
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getD_eq_getElem _ _ hk',
      dealStream_keys_snd hx ht hdealer hk "point" (.point b) (List.mem_cons_self ..) (if_pos rfl).symm
      (hlt _ hm) (seeded_ne ok ht b hpl hdealer hm) hg, ek]

theorem rowVal_fst {H : Here G} {x : link.Link} {s : Stage} (ok : G.Ok) (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hdealer : x.place.val < dealersEnd H.l.task) {b : Bool} (hk : DealKeys H b) (sent : List ℕ)
    (hsent : ∀ j ∈ sent, j < (allParties H.l.task).length ∧ j ≠ x.place.val) (e0 r g : ℕ) (hr : r < 1 + sent.length)
    (hg : g < 2 ^ 21) :
    rowVal Moulin.P H b x.place.val (seededOf H.l.task (dealSide H.l.task b) x.place.val) sent e0 r g =
      (H.own.curve H.l.task H.l.party b ((e0 :: sent.map (pointAt H.l.task)).getD r 0) g).1 +
        if r = 0 then 0 else (nth ((H.own.streams (placeParty H.l.task (sent.getD (r - 1) 0) H.l.party)).1 (.deal b)) g).1 := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  have hA : (seededOf H.l.task (dealSide H.l.task b) x.place.val).map (fun j => ((pointAt H.l.task j : ℕ) : ZMod Moulin.P)) =
      (numL ((H.l.task.seeded b H.l.party).map G.point) : List (ZMod Moulin.P)) := by
    have e := seeded_points ok ht b hpl hdealer
    rw [hseat] at e
    rw [numL, ← e, List.map_map]; rfl
  unfold rowVal
  rw [hA, seeded_draws_fst ok hx ht hdealer hk hg, curve_fst ok ht b H.l.party H.own _ g]
  rcases r with _ | r
  · rw [if_pos rfl, if_pos rfl]
  · have hr' : r < sent.length := by omega
    have hm : sent.getD r 0 ∈ sent := by rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem _
    rw [if_neg (by omega), if_neg (by omega), show r + 1 - 1 = r by omega,
      dealStream_keys_fst hx ht hdealer hk "deal" (.deal b) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (if_neg (by simp)).symm (hsent _ hm).1 (hsent _ hm).2 hg,
      placeParty_eq _ (hsent _ hm).1]

theorem rowVal_snd {H : Here G} {x : link.Link} {s : Stage} (ok : G.Ok) (hx : LinkIs x H s) (ht : H.l.task.Ok)
    (hdealer : x.place.val < dealersEnd H.l.task) {b : Bool} (hk : DealKeys H b) (sent : List ℕ)
    (hsent : ∀ j ∈ sent, j < (allParties H.l.task).length ∧ j ≠ x.place.val) (e0 r g : ℕ) (hr : r < 1 + sent.length)
    (hg : g < 2 ^ 21) :
    rowVal q H b x.place.val (seededOf H.l.task (dealSide H.l.task b) x.place.val) sent e0 r g =
      (H.own.curve H.l.task H.l.party b ((e0 :: sent.map (pointAt H.l.task)).getD r 0) g).2 +
        if r = 0 then 0 else (nth ((H.own.streams (placeParty H.l.task (sent.getD (r - 1) 0) H.l.party)).1 (.deal b)) g).2 := by
  obtain ⟨hpl, hseat⟩ := place_party hx.place
  have hA : (seededOf H.l.task (dealSide H.l.task b) x.place.val).map (fun j => ((pointAt H.l.task j : ℕ) : ZMod q)) =
      (numL ((H.l.task.seeded b H.l.party).map G.point) : List (ZMod q)) := by
    have e := seeded_points ok ht b hpl hdealer
    rw [hseat] at e
    rw [numL, ← e, List.map_map]; rfl
  unfold rowVal
  rw [hA, seeded_draws_snd ok hx ht hdealer hk hg, curve_snd ok ht b H.l.party H.own _ g]
  rcases r with _ | r
  · rw [if_pos rfl, if_pos rfl]
  · have hr' : r < sent.length := by omega
    have hm : sent.getD r 0 ∈ sent := by rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem _
    rw [if_neg (by omega), if_neg (by omega), show r + 1 - 1 = r by omega,
      dealStream_keys_snd hx ht hdealer hk "deal" (.deal b) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (if_neg (by simp)).symm (hsent _ hm).1 (hsent _ hm).2 hg,
      placeParty_eq _ (hsent _ hm).1]
end Refine.MoulinMajorityFull
