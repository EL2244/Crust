import Refine.MoulinMajorityFull.Proof.DealTakeHeld
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem pts_place {x : link.Link} {H : Here G} (hx : ∃ s, LinkIs x H s) :
    x.place.val < (allParties H.l.task).length ∧ placeParty H.l.task x.place.val H.l.party = H.l.party := by
  obtain ⟨s, hx⟩ := hx
  obtain ⟨hp, e⟩ := place_party hx.place
  exact ⟨hp, by simp [placeParty, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, e]⟩

theorem pts_mem_pairs {me D : ℕ} {c : ℕ → Bool} {ps : List (Array Usize 2#usize)}
    (hps : ps.map (fun a => a.val.map (·.val)) = pairsBelow me D c) (p : Array Usize 2#usize) (ha : List.Mem p ps) :
    ∃ k < D, c k ∧ (p.val.getD 0 0#usize).val = k ∧ (p.val.getD 1 0#usize).val = me := by
  have hm : p.val.map (·.val) ∈ pairsBelow me D c := hps ▸ List.mem_map_of_mem ha
  simp only [pairsBelow, List.mem_map, List.mem_filter, List.mem_range] at hm
  obtain ⟨k, ⟨hk, hck⟩, e⟩ := hm
  have hl : p.val.length = 2 := p.property
  rcases hv : p.val with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, l⟩⟩⟩ <;> simp [hv] at hl
  rw [hv] at e
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
  refine ⟨k, hk, hck, ?_, ?_⟩
  · simp [hv, e.1]
  · simp [hv, e.2]

theorem pts_pairs_ok {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s)
    (hpart : ∀ k < dealersEnd H.l.task, k ≠ x.place.val → placeParty H.l.task k H.l.party ∈ H.l.task.partners H.l.party)
    (hrun : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) {D : ℕ} (hD : D ≤ dealersEnd H.l.task)
    {c : ℕ → Bool} (hc : ∀ k, c k → k ≠ x.place.val) {ps : List (Array Usize 2#usize)}
    (hps : ps.map (fun a => a.val.map (·.val)) = pairsBelow x.place.val D c) : ∀ a ∈ ps, DealPairOk H x a := by
  intro a ha
  obtain ⟨k, hk, hck, e0, e1⟩ := pts_mem_pairs hps _ ha
  obtain ⟨hp, _⟩ := pts_place (x := x) (H := H) ⟨s, hx⟩
  have hne := hc k hck
  have hkl : k < (allParties H.l.task).length := by
    have := dealersEnd_le H.l.task; simp only [allParties, List.length_append]; omega
  have hpk := hpart k (by omega) hne
  unfold DealPairOk
  simp only [e0, e1, if_neg hne]
  exact ⟨hkl, hp, hne, by simp, hpk, hrun _ hpk⟩

theorem pts_pairs_unspent {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) {b : Bool} {m : ℕ}
    (hm : m = Moulin.P ∨ m = q) (hu : DealUnspent H b) {w : String} (hw : w ∈ ["point", "deal"])
    (hpart : ∀ k < dealersEnd H.l.task, k ≠ x.place.val → placeParty H.l.task k H.l.party ∈ H.l.task.partners H.l.party)
    {D : ℕ} (hD : D ≤ dealersEnd H.l.task) {c : ℕ → Bool} (hc : ∀ k, c k → k ≠ x.place.val)
    {ps : List (Array Usize 2#usize)} (hps : ps.map (fun a => a.val.map (·.val)) = pairsBelow x.place.val D c) :
    ∀ j < ps.length, (dealPairStream H w b m ps j).Unspent' m 0 (Check.ceilDiv (dealCount H.l.task b m) H.l.task.width) := by
  intro j hj
  have ha : ps[j] ∈ ps := List.getElem_mem hj
  obtain ⟨k, hk, hck, e0, e1⟩ := pts_mem_pairs hps _ ha
  obtain ⟨_, hseat⟩ := pts_place (x := x) (H := H) ⟨s, hx⟩
  have hpk := hpart k (by omega) (hc k hck)
  have e : dealPairStream H w b m ps j =
      runStream H.l.task H.runs H.l.party w (placeParty H.l.task k H.l.party) H.l.party (dealMore b (m == q)) := by
    rw [List.getD_eq_getElem?_getD] at e0 e1
    simp only [dealPairStream, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [e0, e1, hseat]
  rw [e]
  have hq : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  have := (hu _ hpk w hw (m == q)).2
  rcases hm with rfl | rfl
  · simpa [dealCount, show (Moulin.P == q) = false by simp [hq.symm], modulus] using this
  · simpa [dealCount, hq, modulus] using this
omit X in
theorem pts_starts_fit {count D me : ℕ} {c : ℕ → Bool} {ps : List (Array Usize 2#usize)} {ss : List Usize}
    (hps : ps.map (fun a => a.val.map (·.val)) = pairsBelow me D c) (hss : ss.map (·.val) = startsBelow count D c) :
    ps.length ≤ ss.length ∧ ∀ k < ps.length, ss[k]!.val + count ≤ count * D := by
  have h1 := congrArg List.length hps
  have h2 := congrArg List.length hss
  simp only [List.length_map, pairsBelow, startsBelow] at h1 h2
  refine ⟨by omega, fun k hk => ?_⟩
  have hk' : k < ss.length := by omega
  have e := congrArg (·[k]?) hss
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some, startsBelow] at e
  have hkL : k < ((List.range D).filter fun k => c k).length := by omega
  rw [List.getElem?_eq_getElem hkL] at e
  simp only [Option.map_some, Option.some.injEq] at e
  have hmem := List.getElem_mem hkL
  simp only [List.mem_filter, List.mem_range] at hmem
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some, e]
  have := Nat.mul_le_mul_left count (show _ + 1 ≤ D from hmem.1)
  rw [Nat.mul_succ] at this; exact this
omit X in
theorem pts_range_zero (r : core.ops.range.Range Usize) (h : r.start.val = 0) : r = ⟨0#usize, r.end⟩ := by
  cases r with
  | mk st en =>
    simp only at h
    congr
    exact UScalar.eq_of_val_eq (by simpa using h)

omit X in
theorem pts_read_enough (c w : ℕ) (hw : 0 < w) : c ≤ 8 * ((c * w + 7) / 8) / w := by
  apply (Nat.le_div_iff_mul_le hw).2
  have := Nat.lt_div_mul_add (a := c * w + 7) (b := 8) (by norm_num)
  omega
end Refine.MoulinMajorityFull
