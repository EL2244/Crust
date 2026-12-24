import Refine.RangeKeys.Proof.Honest.Plan
/-! # From the joins to the dealings -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Spec Bridge Classical
open Refine.Nilas (label first)
variable {g : Group} {R : Run}

theorem cut_left {α : Type} (a b : List α) {p m : ℕ} (h : p + m ≤ a.length) : cut (a ++ b) p m = cut a p m := by
  rw [cut, cut, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
theorem cut_right {α : Type} (a b : List α) {k : ℕ} (h : a.length = k) (p m : ℕ) : cut (a ++ b) (k + p) m = cut b p m := by
  rw [cut, cut, ← List.drop_drop, List.drop_left' h]
theorem cut_within {α : Type} (x : List α) {a n p m : ℕ} (h : p + m ≤ n) : cut (cut x a n) p m = cut x (a + p) m := by
  rw [cut, cut, cut, List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]
/-- The parties other than l, by place. -/
theorem others_eq {l : ℕ} (hl : l ∈ g.parties) :
    g.parties.filter (· ≠ l) = (List.range (g.n - 1)).map fun j => if j + 1 < l then j + 1 else j + 2 := by
  obtain ⟨a, b⟩ := mem_parties.1 hl
  refine filter_eq ⟨List.pairwise_map.2 (List.pairwise_lt_range.imp fun c => by split_ifs <;> omega), fun p hp => ?_⟩ fun m hm => ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    have := List.mem_range.1 hj
    split <;> omega
  · obtain ⟨c, d⟩ := mem_parties.1 hm
    rw [decide_eq_true_iff, List.mem_map]
    refine ⟨fun e => ⟨if m < l then m - 1 else m - 2, List.mem_range.2 (by split <;> omega), by split_ifs <;> omega⟩, ?_⟩
    rintro ⟨j, -, rfl⟩
    split <;> omega
theorem Run.Fair.ek_length (h : R.Fair) (l i : ℕ) : (R.ek l i).length = 1568 := h.std.lengths.kemKey _
theorem Run.Fair.rest_rising (h : R.Fair) (i : ℕ) : R.g.Rising (R.rest i) :=
  ⟨h.rising.1.filter _, fun l hl => h.rising.2 l (Run.mem_rest.1 hl).1⟩
theorem Run.Fair.rest_length (h : R.Fair) {i : ℕ} (hi : i ∈ R.S) : (R.rest i).length + 1 = R.S.length := by
  have e : R.rest i = R.S.erase i := by
    rw [(rising_nodup h.rising).erase_eq_filter, Run.rest]
    exact List.filter_congr fun l _ => by by_cases c : l = i <;> simp [c]
  rw [e, List.length_erase_of_mem hi]
  have := List.length_pos_of_mem hi
  omega
/-- A signature of a listed identity has its length and verifies. -/
theorem Run.Fair.signed (h : R.Fair) {l : ℕ} (hl : l ∈ R.S) {c : String} {m r : Bytes}
    (e : ((R.id l).sign R.O c m r).toBool = true) :
    (got ((R.id l).sign R.O c m r)).length = R.g.sigLen ∧ R.g.Signed R.O l c m (got ((R.id l).sign R.O c m r)) := by
  obtain ⟨a, -, b⟩ := h.ids l hl
  unfold Identity.sign at e ⊢
  rw [a] at e ⊢
  split at e
  · next σ s => exact b _ _ σ s
  · cases e

theorem join_parts (h : R.Fair) {l : ℕ} (hl : l ∈ R.g.parties) :
    ((R.g.parties.filter (· ≠ l)).flatMap (R.ek l)).length = 1568 * (R.g.n - 1) ∧
    ∀ i ∈ R.g.parties, i ≠ l → keyIn (R.joinMsg l) i l = R.ek l i := by
  have len : ((R.g.parties.filter (· ≠ l)).flatMap (R.ek l)).length = 1568 * (R.g.n - 1) := by
    rw [length_flatMap fun i _ => h.ek_length l i, others_eq hl, List.length_map, List.length_range]
  refine ⟨len, fun i hi ne => ?_⟩
  obtain ⟨a, b⟩ := mem_parties.1 hl
  obtain ⟨c, d⟩ := mem_parties.1 hi
  have lt : (if i < l then i - 1 else i - 2) < R.g.n - 1 := by split <;> omega
  rw [keyIn, Run.joinMsg, cut_left _ _ (by rw [len, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt),
    cut_flatMap (fun i _ => h.ek_length l i) (by rw [others_eq hl]; simpa using lt), others_eq hl, range_map_get _ lt]
  congr 1
  split_ifs <;> omega
theorem admitted_eq (h : R.Joins) {l : ℕ} (hl : l ∈ R.g.parties) :
    admitted R.O R.g R.sid l (R.all R.joinMsg)[l - 1]! = if l ∈ R.S then R.keys l else [] := by
  rw [fill_at _ hl]
  obtain ⟨n4, -⟩ := group_sizes h.ok
  split
  · next c =>
    obtain ⟨len, key⟩ := join_parts h.toFair hl
    obtain ⟨s1, s2⟩ := h.toFair.signed c (h.join l c)
    have e : (R.g.parties.flatMap fun i => if i = l then zeros 64 else keyDig R.O (keyIn (R.joinMsg l) i l)) = R.keys l :=
      List.flatMap_congr fun i hi => by split; exacts [rfl, by rw [key i hi ‹_›]]
    unfold admitted
    dsimp only
    rw [e, if_pos ⟨by rw [Run.joinMsg, List.length_append, len]; exact congrArg _ s1,
      fun i hi ne => by rw [key i hi ne]; exact (h.std.kem _ []).1, by rw [Run.joinMsg, List.drop_left' len]; exact s2⟩]
  · exact if_neg fun c => by
      have := c.1
      rw [List.length_nil] at this
      omega
theorem opens (h : R.Joins) (G : R.Greets) :
    Opened.new R.O R.g R.sh R.τ R.lives (R.all R.joinMsg) = .ok (R.opened, R.all R.invite) := by
  obtain ⟨n4, -⟩ := group_sizes h.ok
  have keys : (R.g.parties.map fun l => admitted R.O R.g R.sid l (R.all R.joinMsg)[l - 1]!) = R.all R.keys :=
    List.map_congr_left fun l hl => admitted_eq h hl
  have P : (R.g.parties.filter fun l => decide ((R.all R.keys)[l - 1]! ≠ [])) = R.S := filter_eq h.rising fun l hl => by
    rw [decide_eq_true_iff, fill_at _ hl]
    split
    · next c => exact iff_of_true (fun e => by have := (G.keys l).1; rw [e, List.length_nil] at this; omega) c
    · next c => exact iff_of_false (fun e => e rfl) c
  unfold Opened.new
  dsimp only
  rw [show sessionId R.O R.g R.sh R.τ R.lives = R.sid from rfl, keys, P,
    if_neg (not_or.2 ⟨not_not.2 h.fits, not_not.2 G.lives.1⟩), if_neg (not_lt.2 h.quorum)]
  refine congrArg (fun x => Except.ok (R.opened, x)) (List.map_congr_left fun i hi => ?_)
  by_cases c : i ∈ R.S
  · rw [if_neg (not_not.2 c), if_pos c]
    refine congrArg _ (List.flatMap_congr fun l hl => ?_)
    obtain ⟨a, b⟩ := Run.mem_rest.1 hl
    have p := rising_mem h.rising a
    rw [fill_at _ p, fill_at _ p, if_pos a, if_pos a, (join_parts h.toFair p).2 i hi b.symm, Run.joinMsg,
      List.drop_left' (join_parts h.toFair p).1]
  · rw [if_pos c, if_neg c]

/-! ## The request of round 3 -/

/-- What dealer i is shown of party l. -/
def shownPart (R : Run) (i l : ℕ) : Bytes := R.keys l ++ R.ek l i ++ got (R.joinSign l)
theorem part_length (h : R.Joins) (G : R.Greets) {i l : ℕ} (hl : l ∈ R.rest i) : (shownPart R i l).length = cardLen R.g := by
  have c := (Run.mem_rest.1 hl).1
  rw [shownPart, List.length_append, List.length_append, (G.keys l).1, h.toFair.ek_length]
  exact congrArg _ (h.toFair.signed c (h.join l c)).1
theorem invite_drop (i : ℕ) : (R.invite i).drop R.g.n = (R.rest i).flatMap (shownPart R i) :=
  List.drop_left' (by rw [List.length_map, parties_length])
theorem invite_flag (i : ℕ) {l : ℕ} (hl : l ∈ R.g.parties) : (R.invite i)[l - 1]! = if l ∈ R.S then 1 else 0 := by
  obtain ⟨a, b⟩ := mem_parties.1 hl
  rw [Run.invite, append_get!, if_pos (by rw [List.length_map, parties_length]; omega), parties_at _ hl]
theorem admits (h : R.Joins) (G : R.Greets) {i : ℕ} (hi : i ∈ R.S) :
    (R.joined i).admit R.O R.g (R.invite i) = .ok (R.rest i) := by
  have P : others R.g i (R.invite i) = R.rest i := filter_eq (h.toFair.rest_rising i) fun l hl => by
    rw [decide_eq_true_iff, invite_flag i hl, Run.mem_rest]
    by_cases c : l ∈ R.S
    · simp [c]
    · simp [c]
  have len : (R.invite i).length = R.g.n + cardLen R.g * (R.rest i).length := by
    rw [Run.invite, List.length_append, List.length_map, parties_length]
    exact congrArg _ (length_flatMap (f := shownPart R i) fun _ => part_length h G)
  have fl : R.g.Flagged (R.invite i) := ⟨by omega, fun l hl => by
    have := invite_flag (R := R) i (l := l + 1) (mem_parties.2 ⟨by omega, hl⟩)
    rw [Nat.add_sub_cancel] at this
    rw [this]; split <;> decide⟩
  have q := h.quorum
  have r := h.toFair.rest_length hi
  unfold Joined.admit
  dsimp only [Run.joined]
  rw [P]
  refine (if_neg fun c => c rfl).trans ((if_neg (not_not.2 fl)).trans ((if_neg (by omega)).trans
    ((if_neg (not_not.2 len)).trans (if_pos fun j hj => ?_))))
  have m : (R.rest i)[j]! ∈ R.rest i := by rw [getElem!_pos _ j hj]; exact List.getElem_mem hj
  rw [Run.invite, cut_right _ _ (by rw [List.length_map, parties_length])]
  erw [cut_flatMap (f := shownPart R i) (fun _ => part_length h G) hj]
  generalize (R.rest i)[j]! = l at m
  obtain ⟨a, b⟩ := Run.mem_rest.1 m
  obtain ⟨k1, k2⟩ := G.keys l
  obtain ⟨c, d⟩ := mem_parties.1 (rising_mem h.rising hi)
  refine ⟨?_, ?_⟩
  · rw [shownPart, cut_append _ _ _ k1 (h.toFair.ek_length ..), List.append_assoc, cut_left _ _ (by rw [k1]; omega),
      k2 i (rising_mem h.rising hi) b.symm]
  · rw [shownPart, List.drop_left' (by rw [List.length_append, k1, h.toFair.ek_length]), List.append_assoc, List.take_left' k1]
    exact (h.toFair.signed a (h.join l a)).2
theorem keyFor_eq (h : R.Joins) (G : R.Greets) {i l : ℕ} (hl : l ∈ R.rest i) :
    keyFor R.g (R.rest i) ((R.invite i).drop R.g.n) l = R.ek l i := by
  have lt := List.idxOf_lt_length_of_mem hl
  have := cut_flatMap (f := shownPart R i) (fun _ => part_length h G) lt
  rw [getElem!_pos (R.rest i) _ lt, List.getElem_idxOf lt] at this
  rw [keyFor, invite_drop, ← cut_within (n := cardLen R.g) _ (by rw [cardLen]; omega), this, shownPart,
    cut_append _ _ _ (G.keys l).1 (h.toFair.ek_length ..)]

/-! ## The dealing -/

theorem draws (h : R.Joins) (G : R.Greets) {i : ℕ} (hi : i ∈ R.S) : Spec.dealing R.O R.g R.sh R.sid i (R.rest i)
    ((R.invite i).drop R.g.n) (R.seed i 3) ((R.joined i).rest (R.lasting i) (R.invite i)) = .ok (R.dealing i) ∧
    dealingOf R.O R.g (R.joined i) (R.invite i) (R.seed i 3) (R.lasting i) = some (R.dealing i) := by
  obtain ⟨d, hd⟩ : ∃ d, Spec.dealing R.O R.g R.sh R.sid i (R.rest i) ((R.invite i).drop R.g.n) (R.seed i 3)
      ((R.joined i).rest (R.lasting i) (R.invite i)) = .ok d := by
    have : ∀ coins, ∃ k, sealAll R.O R.g (R.rest i) ((R.invite i).drop R.g.n) coins = .ok k := fun coins =>
      ⟨_, if_pos fun l hl => by rw [sealFor, if_pos hl, keyFor_eq h G hl]; exact (h.std.kem ..).2⟩
    unfold Spec.dealing
    dsimp only
    obtain ⟨k, hk⟩ := this (first (R.O.g (label "range-keys/dealer") (R.seed i 3 ++ (R.joined i).rest (R.lasting i) (R.invite i)))
      (32 * R.g.n))
    rw [hk]; exact ⟨_, rfl⟩
  have e : dealingOf R.O R.g (R.joined i) (R.invite i) (R.seed i 3) (R.lasting i) = some d := by
    rw [dealingOf, admits h G hi]; exact congrArg Except.toOption hd
  have e' : R.dealing i = d := by rw [Run.dealing, e]; rfl
  rw [e']; exact ⟨hd, e⟩
theorem curve_points (hg : g.Ok) (i : ℕ) (rows : List Vals) : Curve g.f rows[0]!.length (pointsAt g i rows) :=
  .of_lt (fun _ => blend_length ..) fun k hk => by
    obtain ⟨L, h1, -, h3⟩ := interpolant (points (g.base i)) ((List.range (g.f + 1)).map fun j => (rows[j]!)[k]!)
      (base_points hg i) g.f (by simp [points, base_length])
    refine ⟨L, h1, fun l => ?_⟩
    show (pointsAt g i rows l)[k]! = _
    rw [pointsAt, blend_get _ _ _ hk, ← h3, Spec.inner, Nat.zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [range_map_get _ (by simpa [points, base_length] using hm)]

theorem invites (h : R.Joins) (G : R.Greets) : R.Invites := by
  have lots : ∀ i ∈ R.S, (R.dealing i).lots = (List.range (R.sh.lots R.g)).map (R.lot i) := fun i hi =>
    (dealing_ok (draws h G hi).1).2.1
  refine ⟨opens h G, fun _ => admits h G, fun _ hi => (draws h G hi).1, fun _ hi => (draws h G hi).2, fun i hi l hl => ?_, lots,
    fun i hi a ha => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨k1, -, k3, -⟩ := dealing_ok (draws h G hi).1
    unfold sealAll at k1
    split at k1
    swap; · cases k1
    next ok =>
    rw [← Except.ok.inj k1, k3, parties_at _ hl, parties_at _ hl]
    split
    · next c =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (ok l c)
      rw [hy, keyFor_eq h G c]
      rw [sealFor, if_pos c] at hy
      exact ⟨(h.std.lengths.encaps _ _ y hy).1, rfl⟩
    · next c => rw [sealFor, if_neg c]; rfl
  · have d := (draws h G hi).1
    have f := fun a => form_lengths (O := R.O) h.ok R.sh R.sid i a (cut (R.fresh i) (17 * a) 17)
    have lr : a < (List.range (R.sh.lots R.g)).length := by simpa using ha
    have at' : (List.range (R.sh.lots R.g))[a]! = a := by simp [ha]
    have len : ∀ b ∈ List.range (R.sh.lots R.g), (R.lot i b).values.length = 1314 := fun b hb => by
      have := List.mem_range.1 hb
      have lf : (R.fresh i).length = 17 * R.sh.lots R.g + 8 := by simp [Run.fresh, vals]
      simp only [Run.lot, Lot.values, List.length_append, List.length_ofFn, (f b).1, (f b).2.1, cut_length]; omega
    refine ⟨?_, ?_⟩
    · have p := pointsAt_base h.ok i (R.dealing i).rows (j := 0) (Nat.succ_pos _) rfl
      rw [show (R.g.base i)[0]! = 0 from rfl] at p
      rw [Run.pts, p, (dealing_ok d).2.2.2, baseRows, List.getElem!_cons_zero, lots i hi, List.flatMap_map,
        cut_left _ _ (by rw [length_flatMap len, List.length_range, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ha),
        cut_flatMap len lr, at']
    · rw [Dealing.cms, lots i hi, List.flatMap_map, cut_flatMap (f := fun a => (R.lot i a).cm) (fun b _ => (f b).2.2.1) lr, at']
  · have := curve_points h.ok i (R.dealing i).rows
    rwa [(rows_facts h.ok (draws h G hi).1).2 0 (Nat.succ_pos _)] at this
  · have d := (draws h G hi).1
    have o := h.once_ok hi
    unfold Joined.deal
    rw [admits h G hi]
    simp only [bind, Except.bind]
    rw [show Spec.dealing R.O R.g (R.joined i).shape (R.joined i).sid (R.joined i).me (R.rest i) _ _ _ = _ from d]
    simp only [show (R.joined i).once = R.onceSeed i from rfl, o]
    rw [show Identity.sign R.O (R.once i) "range-keys/deal" (headerDig R.O (R.joined i).sid (R.joined i).me
      ((R.dealing i).header R.O R.g (R.joined i).shape (R.joined i).sid (R.joined i).me)) (R.rnd i 3) = R.sealSign i from rfl]
    split
    · next k e =>
      rw [if_neg (by rw [e]; nofun)]
      unfold Run.sealSign Identity.sign at e
      split at e <;> cases e
      rfl
    · next σ e => rw [if_pos (by rw [e]; rfl), Run.dealMsg, e]; rfl

end Refine.RangeKeys.Honest
