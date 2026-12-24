import Refine.MoulinHelped.Core.Proof.Pack.Side
import Refine.MoulinHelped.Proof.Reads
import MoulinHelped.Proof.Packed.SizeSized
open MoulinMajority.Check MoulinHelped MoulinHelped.Packed
/-! # Parties by place, and the fields of each round -/
noncomputable section
namespace Refine.Helped
open Rust hiding le slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinHelped.Task G} {i j : Party G} {l : List (Party G)}

theorem Sound.max (h : Sound t) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, h.wide]
theorem mem_olds : j ∈ t.partyList ↔ j ∈ t.parties := Finset.mem_sort _
theorem mem_news : j ∈ t.receiverList ↔ j ∈ t.receivers := Finset.mem_sort _
theorem mem_partiesOf : j ∈ partyList t ↔ j ∈ t.parties ∨ j ∈ t.receivers := by simp [partyList, mem_olds, mem_news]
theorem take_sort (S : Finset (Party G)) (n : ℕ) : ((S.sort (· ≤ ·)).take n).toFinset.sort (· ≤ ·) = (S.sort (· ≤ ·)).take n :=
  (List.toFinset_sort _ ((S.sort_nodup _).sublist (List.take_sublist _ _))).2 ((S.pairwise_sort _).sublist (List.take_sublist _ _))
theorem idxOf_sort_lt {S : Finset (Party G)} (hi : i ∈ S) (hj : j ∈ S) : (S.sort (· ≤ ·)).idxOf i < (S.sort (· ≤ ·)).idxOf j ↔ i < j := by
  have a := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hi)
  have b := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj)
  have := (S.sortedLT_sort).getElem_lt_getElem_iff (hi := a) (hj := b)
  simpa using this.symm
theorem Sound.nodup (h : Sound t) : (partyList t).Nodup :=
  List.Nodup.append (sort_nodup _ _) (sort_nodup _ _) fun _ a b => disjoint_left.1 (disjoint_old_new h.task) (mem_olds.1 a) (mem_news.1 b)
theorem Sound.olds_le (h : Sound t) : t.partyList.length ≤ 128 := by
  rw [Task.partyList, length_sort]; exact (card_le_card h.task.1).trans (card_on_le h.setup _)
theorem Sound.news_le (h : Sound t) : t.receiverList.length ≤ 128 := by
  rw [Task.receiverList, length_sort]; cases t <;> first | exact card_on_le h.setup _ | simp [Task.receivers]
theorem Sound.size_le (h : Sound t) : (partyList t).length ≤ 256 := by
  have := h.olds_le; have := h.news_le; rw [partyList, List.length_append]; omega
theorem Sound.olds_pos (h : Sound t) : t.f + 1 ≤ t.partyList.length ∧ 1 ≤ t.f := by
  rw [Task.partyList, length_sort]; exact (f_lt h.setup h.task).symm
theorem Sound.olds_ge (h : Sound t) (hn : t.receivers = ∅) : 2 * t.f + 1 ≤ t.partyList.length := by
  rw [Task.partyList, length_sort]; exact (f_bounds h.setup h.task hn).2
theorem placeOf_lt (h : j ∈ partyList t) : placeOf t j < (partyList t).length := List.idxOf_lt_length_of_mem h
theorem party_at (h : j ∈ partyList t) : (partyList t)[placeOf t j]? = some j := List.getElem?_idxOf h
theorem Sound.placeOf_at (h : Sound t) {p : ℕ} (hp : p < (partyList t).length) : placeOf t (partyList t)[p] = p := h.nodup.idxOf_getElem p hp
theorem placeOf_inj (hi : i ∈ partyList t) (e : placeOf t i = placeOf t j) : i = j := (List.idxOf_inj hi).1 e
theorem placeOf_mem (hj : j ∈ partyList t) : placeOf t j ∈ placesOf t l ↔ j ∈ l :=
  ⟨fun h => let ⟨_, a, b⟩ := List.mem_map.1 h; placeOf_inj hj b.symm ▸ a, List.mem_map_of_mem⟩
theorem size_not_mem (hl : l ⊆ partyList t) : (partyList t).length ∉ placesOf t l := fun h =>
  let ⟨_, a, b⟩ := List.mem_map.1 h; (placeOf_lt (hl a)).ne b
theorem placesOf_nodup (hl : l ⊆ partyList t) (hn : l.Nodup) : (placesOf t l).Nodup := hn.map_on fun _ a _ _ e => placeOf_inj (hl a) e
theorem placesOf_erase (hl : l ⊆ partyList t) (hn : l.Nodup) (hi : i ∈ partyList t) :
    (placesOf t l).filter (· ≠ placeOf t i) = placesOf t (l.erase i) := by
  rw [hn.erase_eq_filter, placesOf, placesOf, List.filter_map]
  refine congrArg _ (List.filter_congr fun j hj => ?_)
  by_cases c : j = i
  · simp [c]
  · simp [c, mt (placeOf_inj (hl hj)) c]
theorem idxOf_places (hj : j ∈ partyList t) : (placesOf t l).idxOf (placeOf t j) = l.idxOf j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [placesOf, List.map_cons, List.idxOf_cons, List.idxOf_cons, ← placesOf, ih]
    by_cases c : a = j
    · simp [c]
    · rw [beq_false_of_ne c, beq_false_of_ne fun e => c (placeOf_inj hj e.symm).symm]
theorem Sound.places_olds (h : Sound t) : placesOf t t.partyList = List.range t.partyList.length :=
  List.ext_getElem (by simp [placesOf]) fun p h1 _ => by
    have hp : p < t.partyList.length := by simpa [placesOf] using h1
    have := h.placeOf_at (p := p) (by rw [partyList, List.length_append]; omega)
    simpa [placesOf, partyList, List.getElem_append_left hp] using this
theorem Sound.places_news (h : Sound t) : placesOf t t.receiverList = List.range' t.partyList.length t.receiverList.length :=
  List.ext_getElem (by simp [placesOf]) fun p h1 _ => by
    have hp : p < t.receiverList.length := by simpa [placesOf] using h1
    have := h.placeOf_at (p := t.partyList.length + p) (by rw [partyList, List.length_append]; omega)
    simpa [placesOf, partyList] using this
theorem Sound.places_all (h : Sound t) : placesOf t (partyList t) = List.range (partyList t).length :=
  List.ext_getElem (by simp [placesOf]) fun p h1 _ => by simpa [placesOf] using h.placeOf_at (p := p) (by simpa [placesOf] using h1)
theorem Sound.place_old (h : Sound t) (hj : j ∈ partyList t) : placeOf t j < t.partyList.length ↔ j ∈ t.parties := by
  rw [← List.mem_range, ← h.places_olds, placeOf_mem hj, mem_olds]
/-- Among the old parties, and by their numbers among all parties, places rise with the parties. -/
theorem Sound.place_lt_old (h : Sound t) (hi : i ∈ t.parties) (hj : j ∈ t.parties) : placeOf t i < placeOf t j ↔ i < j := by
  rw [placeOf, placeOf, partyList, List.idxOf_append_of_mem (mem_olds.2 hi), List.idxOf_append_of_mem (mem_olds.2 hj)]
  exact idxOf_sort_lt hi hj
theorem Sound.place_lt (h : Sound t) (hi : i ∈ partyList t) (hj : j ∈ partyList t) : placeOf t i < placeOf t j ↔ t.number i < t.number j := by
  have d := disjoint_left.1 (disjoint_old_new h.task)
  have pi := point_le h.setup i; have pj := point_le h.setup j
  have mono {ρ} (a : i ∈ G.members ρ) (b : j ∈ G.members ρ) : i < j ↔ G.point i < G.point j := ((h.setup.2 ρ).1.lt_iff_lt a b).symm
  unfold Task.number
  rcases mem_partiesOf.1 hi with a | a <;> rcases mem_partiesOf.1 hj with b | b
  · rw [h.place_lt_old a b, if_neg (d a), if_neg (d b), mono (h.task.1 a) (h.task.1 b)]
  · have := (h.place_old hi).2 a; have := mt (h.place_old hj).1 fun c => d c b
    rw [if_neg (d a), if_pos b]; omega
  · have := (h.place_old hj).2 b; have := mt (h.place_old hi).1 fun c => d c a
    rw [if_pos a, if_neg (d b)]; omega
  · rw [placeOf, placeOf, partyList, List.idxOf_append_of_notMem fun c => d (mem_olds.1 c) a,
      List.idxOf_append_of_notMem fun c => d (mem_olds.1 c) b, if_pos a, if_pos b, Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_left,
      Task.receiverList, idxOf_sort_lt a b]
    cases t <;> first | exact mono a b | simp [Task.receivers] at a
theorem Sound.number_le (h : Sound t) (j : Party G) : 1 ≤ t.number j ∧ t.number j ≤ 256 := by
  have := point_le h.setup j; unfold Task.number; split <;> omega
theorem holders_olds (t : MoulinHelped.Task G) : t.holders.sort (· ≤ ·) ⊆ t.partyList := fun _ a => mem_olds.2 (t.holders_subset ((mem_sort _).1 a))
theorem rounders_sort (t : MoulinHelped.Task G) : t.rounders.sort (· ≤ ·) = (t.holders.sort (· ≤ ·)).take (2 * t.f + 1) := take_sort _ _
theorem Sound.holders_le (t : MoulinHelped.Task G) : #t.holders ≤ t.partyList.length := by rw [Task.partyList, length_sort]; exact card_le_card t.holders_subset
theorem Sound.holders_ge (h : Sound t) (hn : t.receivers = ∅) : 2 * t.f + 1 ≤ #t.holders ∧ #t.holders ≤ t.partyList.length :=
  ⟨MoulinHelped.holders_ge h.setup h.task hn, Sound.holders_le t⟩
theorem dealers_sub : t.dealers ⊆ partyList t := fun _ h => mem_partiesOf.2 (.inl (dealers_subset t (List.mem_toFinset.2 h)))
theorem partners_sub : t.partners i ⊆ partyList t := fun _ h => by
  have := List.mem_of_mem_erase h
  split at this
  exacts [this, dealers_sub this]
theorem Sound.partners_nodup (h : Sound t) : (t.partners i).Nodup ∧ i ∉ t.partners i := by
  unfold Task.partners
  split
  exacts [⟨h.nodup.erase _, h.nodup.not_mem_erase⟩, ⟨(dealers_nodup t).erase _, (dealers_nodup t).not_mem_erase⟩]
theorem Sound.after (h : Sound t) : Sound t.afterCommit := ⟨h.setup, h.task.after h.setup, h.wide⟩
theorem Sound.attempts_ne (h : Sound t) : t.attempts ≠ 0 ↔ kindOf t = .Plain ∨ kindOf t = .Packed := by
  rcases t with _ | ⟨S, key, K, k, w⟩ | _
  · simp [Task.attempts, kindOf]
  · have := h.task.2.2.2.1
    refine iff_of_true (by show K ≠ 0; omega) ?_
    unfold kindOf; dsimp only; split <;> simp
  · simp [Task.attempts, kindOf]
/-- A list of parties of the session, and a form of few values. -/
def Good (t : MoulinHelped.Task G) (s : List (Party G)) : Prop := s.Nodup ∧ s ⊆ partyList t
def Slim (F : Form) : Prop := F.length ≤ 8 ∧ (F.map (·.2)).sum ≤ 2 ^ 29
theorem size_le_six : ∀ F : Form, F.size ≤ 6 * (F.map (·.2)).sum
  | [] => le_rfl
  | (h, n) :: F => by
    have := size_le_six F
    have w : MoulinHelped.width h ≤ 44 := (width_le h).2
    have : n * MoulinHelped.width h ≤ n * 44 := Nat.mul_le_mul_left _ w
    simp only [Form.size, List.map_cons, List.sum_cons] at *; omega
theorem shapeSize_inl (F : Form) : shapeSize (F.map .inl) = F.size := by simp [shapeSize, Form.size, Function.comp_def]
theorem Slim.size {F : Form} (h : Slim F) : F.size ≤ 6 * 2 ^ 29 := (size_le_six F).trans (Nat.mul_le_mul_left _ h.2)
theorem Slim.shape {F : Form} (h : Slim F) : (F.map (.inl : _ → Shape)).length ≤ 8 ∧ shapeSize (F.map .inl) ≤ 2 ^ 32 :=
  ⟨by simpa using h.1, by rw [shapeSize_inl]; exact h.size.trans (by norm_num)⟩
theorem Good.erase {s : List (Party G)} (h : Good t s) (i : Party G) : (s.erase i).Nodup ∧ s.erase i ⊆ partyList t ∧ i ∉ s.erase i :=
  ⟨h.1.erase _, fun _ a => h.2 (List.mem_of_mem_erase a), h.1.not_mem_erase⟩
theorem good_nil : Good t [] := ⟨.nil, by simp⟩
theorem good_sort {S : Finset (Party G)} (h : S ⊆ t.parties) : Good t (S.sort (· ≤ ·)) :=
  ⟨sort_nodup _ _, fun _ a => mem_partiesOf.2 (.inl (h ((mem_sort _).1 a)))⟩
theorem good_olds : Good t t.partyList := good_sort subset_rfl
theorem good_news : Good t t.receiverList := ⟨sort_nodup _ _, fun _ a => List.mem_append_right _ a⟩
theorem good_dealers : Good t t.dealers := ⟨dealers_nodup t, dealers_sub⟩
theorem good_rounders : Good t (t.rounders.sort (· ≤ ·)) := by
  rw [rounders_sort]; exact ⟨(sort_nodup _ _).sublist (List.take_sublist _ _), fun _ a => good_olds.2 (holders_olds t (List.mem_of_mem_take a))⟩
theorem good_keepers : Good t (dealtTo t true) := good_sort t.holders_subset
theorem good_signers : Good t (t.signers.sort (· ≤ ·)) := good_sort t.keepers_old
theorem Good.filter {s : List (Party G)} (h : Good t s) (p : Party G → Bool) : Good t (s.filter p) :=
  ⟨h.1.filter _, fun _ a => h.2 (List.mem_of_mem_filter a)⟩
theorem Sound.good_all (h : Sound t) : Good t (t.partyList ++ t.receiverList) := ⟨h.nodup, List.Subset.refl _⟩
/-- What RoundOk asks of one field. -/
@[irreducible] def Fine (t : MoulinHelped.Task G) (f : MoulinHelped.Field G) : Prop := Good t (f.senders t) ∧
  (∀ i, (f.targets t i).Nodup ∧ f.targets t i ⊆ partyList t ∧ i ∉ f.targets t i) ∧
  (∀ n j, (entryShape t n j f).length ≤ 8 ∧ shapeSize (entryShape t n j f) ≤ 2 ^ 32 ∧
    (f.pieceAt t j).1.length ≤ 8 ∧ (f.pieceAt t j).1.size + (f.pieceAt t j).2 ≤ 2 ^ 32) ∧
  ∀ w x, f = .batched w x → t.receivers = ∅ ∧ t.slots = 0
section
unseal Fine
variable {s s' : List (Party G)} {F M : Form} {n : ℕ}
theorem none_to (i : Party G) : ([] : List (Party G)).Nodup ∧ [] ⊆ partyList t ∧ i ∉ ([] : List (Party G)) := by simp
theorem no_piece : ([] : Form).length ≤ 8 ∧ Form.size [] + 0 ≤ 2 ^ 32 := by simp [Form.size]
theorem fine_nonces (h : Sound t) : Fine t .nonces := ⟨h.good_all, none_to, fun _ _ => ⟨by simp [entryShape], by simp [entryShape, shapeSize], no_piece⟩, by simp⟩
theorem fine_caps (a : Good t s) (b : Good t s') : Fine t (.ciphertexts s s') :=
  ⟨a, b.erase, fun _ _ => ⟨by simp [entryShape], by simp [entryShape, shapeSize], by simp [Field.pieceAt, Field.piece, Form.size]⟩, by simp⟩
theorem fine_sum (a : Good t s) (b : Slim F) : Fine t (.sum s F) := ⟨a, none_to, fun _ _ => ⟨b.shape.1, b.shape.2, no_piece⟩, by simp⟩
theorem fine_told (a : Good t s) (b : Slim F) : Fine t (.toCoordinator s F) := ⟨a, none_to, fun _ _ => ⟨b.shape.1, b.shape.2, no_piece⟩, by simp⟩
theorem fine_list (b : Slim F) : Fine t (.list F) := ⟨good_dealers, none_to, fun _ _ => ⟨b.shape.1, b.shape.2, no_piece⟩, by simp⟩
theorem fine_echo {w} (a : Good t s) (b : Good t s') (c : Slim (F ++ M)) : Fine t (.echo w s s' F M) := by
  refine ⟨a, b.erase, fun _ j => ?_, by simp⟩
  have : Slim ((Field.echo w s s' F M).entry t j) := by
    show Slim (F ++ if j ∈ (if t.slots = 0 then t.dealers else dealtTo t true) then M else [])
    generalize (if t.slots = 0 then t.dealers else dealtTo t true) = D
    split
    · exact c
    · simp only [Slim, List.length_append, List.map_append, List.sum_append, List.append_nil] at *; omega
  exact ⟨this.shape.1, this.shape.2, by simp [Field.pieceAt, Field.piece, Form.size]⟩
theorem groups_le (t : MoulinHelped.Task G) (n : ℕ) : t.groups n ≤ n := per_le_self _ _ (Nat.succ_pos _)
theorem fine_spread {w x} (a : t.receivers = ∅ ∧ t.slots = 0) (c : x.2 ≤ 2 ^ 29) : Fine t (.batched w x) := by
  have b : Slim [x] := ⟨by simp, by simpa using c⟩
  have d : Slim [(x.1, t.groups x.2)] := ⟨by simp, by simpa using (groups_le t _).trans c⟩
  exact ⟨good_olds, good_olds.erase, fun _ _ => ⟨b.shape.1, b.shape.2, d.1, by have := d.size; simp only [Field.pieceAt, Field.piece]; omega⟩,
    fun _ _ _ => a⟩
theorem fine_word (c : n ≤ 2 ^ 32) : Fine t (.word n) :=
  ⟨good_nil, none_to, fun _ _ => ⟨by simp [entryShape], by simpa [entryShape, shapeSize] using c, no_piece⟩, by simp⟩
theorem fine_image (c : n ≤ 2 ^ 29) : Fine t (.image n) :=
  have b : Slim [(true, n)] := ⟨by simp, by simpa using c⟩; ⟨good_nil, none_to, fun _ _ => ⟨b.shape.1, b.shape.2, no_piece⟩, by simp⟩
theorem fine_clear (c : n ≤ 2 ^ 29) : Fine t (.clear n) :=
  have b : Slim [(false, n)] := ⟨by simp, by simpa using c⟩; ⟨good_nil, none_to, fun _ _ => ⟨b.shape.1, b.shape.2, no_piece⟩, by simp⟩
theorem Sound.attempts_le (h : Sound t) : t.attempts ≤ 32 := by
  rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> first | exact Nat.zero_le _ | exact h.task.2.2.2.2.1
theorem Sound.audits_le (h : Sound t) : t.audits ≤ 32 := by have := h.attempts_le; unfold Task.audits; split <;> omega
theorem fine_octets (h : Sound t) (a : Good t s) : Fine t (.octets s) := by
  refine ⟨a, none_to, fun n j => ⟨by simp [entryShape], ?_, no_piece⟩, by simp⟩
  have := h.attempts_le; have := h.audits_le; have := h.size_le
  have := (h.partners_nodup (i := j)).1.length_le_of_subset partners_sub
  simp only [entryShape, shapeSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Task.candidates]
  split_ifs <;> omega
theorem Sound.lengths (h : Sound t) : t.plan.k1 + t.plan.k2 ≤ 3880 := by
  have := h.attempts_le
  refine (Plan.rounds_ok t.plan ?_ ?_).2.2.2 <;> rcases t with _ | ⟨S, key, K, k, w⟩ | _ <;> simp only [Task.plan, Task.attempts] at * <;>
    first | omega | (have := h.task.2.2.2.1; omega)
theorem fine_deal (h : Sound t) (b : Bool) : Fine t (.deal b) := by
  have w := width_eq h.setup h.task
  have k := h.lengths; have := h.attempts_le; have kl := Task.keepers_le h.setup h.task
  have : (8 + 8 * #t.signers) * t.attempts ≤ (8 + 8 * 128) * 32 := Nat.mul_le_mul (by omega) this
  have c : Slim (dealForm t b) := ⟨by simp [dealForm], by
    have a := per_le_self (t.plan.count t b).1 t.width (by omega)
    have a' := per_le_self (t.plan.count t b).2 t.width (by omega)
    have : (t.plan.count t b).1 ≤ 2 ^ 22 ∧ (t.plan.count t b).2 ≤ 2 ^ 22 := by
      have p : t.plan.signs + t.plan.masks ≤ 2 ^ 22 - 2 ^ 16 ∧ t.plan.kept ≤ 2 ^ 21 ∧ t.plan.keptModQ ≤ 2 ^ 21 := by
        rcases t with _ | ⟨S, key, K, _, _⟩ | _ <;> simp only [Task.plan, Task.attempts, Task.macCount] at * <;> omega
      generalize t.plan = P at k p
      cases t <;> cases b <;> simp only [Plan.count, if_true, Bool.false_eq_true, if_false] <;> omega
    simp only [dealForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega⟩
  refine ⟨good_dealers, fun i => ⟨(seats_nodup t b).filter _, fun j a => ?_, fun a => (of_decide_eq_true (List.mem_filter.1 a).2).2.2.1 rfl⟩,
    fun _ _ => ⟨c.shape.1, c.shape.2, c.1, c.size.trans (by norm_num)⟩, by simp⟩
  have := List.mem_of_mem_filter a
  unfold Task.dealtTo at this
  split_ifs at this
  exacts [good_olds.2 this, good_news.2 this, dealers_sub this]
theorem toldAt_le (F : Facts t) (i : Party G) (x : Bool × Bool × ℕ) : (toldAt t i x).length ≤ 2 * (x.2.2 + 128) := by
  have w := F.width_le
  have a : (toldAt t i x).length ≤ (dealtTo t x.1).length * ceilDiv x.2.2 (MoulinHelped.Packed.width t) := by
    rw [toldAt, List.length_flatMap, ← smul_eq_mul, ← List.length_map (f := fun _ => 0)]
    refine (List.sum_le_card_nsmul _ (ceilDiv x.2.2 (MoulinHelped.Packed.width t)) fun y hy => ?_).trans (by simp)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    rw [List.length_map]; exact (List.length_filter_le ..).trans (by simp)
  have b : (dealtTo t x.1).length ≤ 2 * MoulinHelped.Packed.width t := by
    have := card_le_card F.keepOld; have := F.old; have := F.k2
    unfold dealtTo MoulinHelped.Packed.width deg at *; rw [length_sort]; split <;> omega
  have c := mul_per_le x.2.2 (MoulinHelped.Packed.width t)
  calc _ ≤ 2 * MoulinHelped.Packed.width t * _ := a.trans (Nat.mul_le_mul_right _ b)
    _ ≤ _ := by rw [mul_assoc]; omega
theorem fine_packed (F : Facts t) (hn : 2 ≤ n ∧ n ≤ 11) : Fine t (.packed n) := by
  obtain ⟨-, c1, c2, c3, c4, c5, c6⟩ := F.counts
  have cl := F.claims; have k := F.k63
  have testVal (b) : gives t b n ≤ 2 ^ 22 := by
    by_cases e : n = 11
    · subst e; cases b <;> simp [gives]
    · exact (single_le_sum (f := gives t b) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans (c6 b)
  refine ⟨good_olds, none_to, fun _ j => ?_, by simp⟩
  have a : Slim ((packing t j n {}).map (·.1)) := by
    unfold packing
    split
    · refine ⟨by simp, ?_⟩
      by_cases e : n = 3
      · subst e; simp [openedIn, MoulinHelped.Packed.ahead, zeroed]; omega
      · have := single_le_sum (f := openedIn t) (fun _ _ => Nat.zero_le _) (mem_Icc.2 (show 4 ≤ n ∧ n ≤ 11 by omega))
        simp; omega
    · have t1 := toldAt_le F j (false, false, gives t false 2)
      have t2 := toldAt_le F j (true, false, gives t true 2)
      have t3 := toldAt_le F j (true, true, (count t true).2)
      have : (t.slots - 1) * coverDealings t ≤ 63 * 2 ^ 21 := Nat.mul_le_mul (by omega) c5
      simp only [gives, if_true] at t1 t2 t3
      refine ⟨by simp [vectors], ?_⟩
      simp [vectors, gives]; omega
  have g (x : Bool × Bool × ℕ) : (gotAt t j n x).length ≤ x.2.2 := (List.length_filter_le ..).trans (by simp)
  have b : Slim ((Field.packed n : MoulinHelped.Field G).pieceAt t j).1 := by
    have g1 := (g (false, false, gives t false n)).trans (testVal false)
    have g2 := (g (true, false, gives t true n)).trans (testVal true)
    have g3 := g (true, true, if n = 2 then (count t true).2 else 0)
    refine ⟨by simp [Field.pieceAt, vectors], ?_⟩
    simp only [Field.pieceAt, vectors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    dsimp only at g3
    split_ifs at * <;> omega
  refine ⟨by simpa [entryShape] using a.1, ?_, b.1, b.size.trans (by norm_num)⟩
  have := a.shape.2; rwa [List.map_map] at this
theorem RoundOk.of {l : Link G} (h : Sound l.task) {fs} (e : l.fields = fs) (hr : fs ≠ [] → l.n ≤ l.start + 32) (hf : ∀ f ∈ fs, Fine l.task f)
    (few : fs.length ≤ 8) (nd : fs.Nodup) (once : ∀ p ∈ ([isListed, (· matches .sum ..), (· matches .word _), (· matches .image _ | .clear _),
      (· matches .packed _), (· matches .batched .. | .deal false), (· matches .batched .. | .deal true),
      (· matches .word _ | .image _ | .clear _), (· matches .toCoordinator .. | .batched ..)] : List (MoulinHelped.Field G → Bool)), (fs.filter p).length ≤ 1)
    (sums : ∀ s f, .sum s f ∈ fs → l.task.receivers = ∅) : RoundOk l := by
  subst e
  exact ⟨⟨h, few, fun f a => (hf f a).1, fun f a => (hf f a).2.1, fun f a => (hf f a).2.2.1 _⟩, nd, once, fun w x a => (hf _ a).2.2.2 w x rfl, sums, hr⟩
end
set_option maxHeartbeats 2000000 in
/-- The fields of each round of a session before its online phases meet RoundOk, but for round 4 of resharing. -/
theorem roundOk_session {l : Link G} (h : Sound l.task) (hz : l.attempts = 0) (hs : l.task.receivers = ∅ ∨ l.n ≠ 3) : RoundOk l := by
  have e : l.fields = l.task.rounds.getD l.n [] := if_pos hz
  by_cases c : l.task.rounds.length ≤ l.n
  · exact .of h (e.trans (List.getD_eq_default _ _ c)) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have m : l.fields ∈ l.task.rounds := by rw [e, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have k := h.lengths; have tr := h.attempts_le; have au := h.audits_le
  have o := good_olds (t := l.task); have d := good_dealers (t := l.task); have r := good_rounders (t := l.task); have w := good_keepers (t := l.task)
  have nw := good_news (t := l.task); have al := h.good_all
  have sums : ∀ s f, Field.sum s f ∈ l.fields → l.task.receivers = ∅ := fun s f a => hs.elim id fun b => by
    rw [e] at a
    rcases et : l.task with _ | _ | _ <;> try rfl
    rw [et] at a
    generalize l.n = n at a b
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp [Task.rounds, tagTestRounds] at a b
  have hp := o.filter (· ∉ l.task.signers); have kl := Task.keepers_le h.setup h.task
  have g1 := groups_le l.task 1536; have g2 := groups_le l.task 2816
  have len : l.task.rounds.length ≤ 32 := by rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds, checkRounds, tagTestRounds]
  have rd : l.fields ≠ [] → l.n ≤ l.start + 32 := fun _ => by omega
  have all : ∀ fs ∈ l.task.rounds, l.fields = fs → RoundOk l := by
    rcases et : l.task with ρ | ⟨S, key, K, _ | k', w', T⟩ | ⟨S, key, ρ⟩
    all_goals
      simp only [Task.rounds, checkRounds, tagTestRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, ← et]
    on_goal 1 => have sp : l.task.receivers = ∅ ∧ l.task.slots = 0 := by rw [et]; exact ⟨rfl, rfl⟩
    on_goal 2 =>
      have sp : l.task.receivers = ∅ ∧ l.task.slots = 0 := by rw [et]; exact ⟨rfl, rfl⟩
      have hK : K ≤ 32 := by rw [et] at tr; exact tr
      have : (8 + 8 * #l.task.signers) * K ≤ (8 + 8 * 128) * 32 := Nat.mul_le_mul (by omega) hK
    on_goal 3 =>
      have F : Facts l.task := Ok.facts ⟨h.setup, h.task, by rw [et]; simp [Task.slots]⟩
      have hK : K ≤ 32 := by rw [et] at tr; exact tr
      have kk := (sized ⟨h.setup, h.task, by rw [et]; simp [Task.slots]⟩).check.2.2.2
      have cl : (k' + 1) * openedIn l.task 11 ≤ 63 * 2 ^ 22 := Nat.mul_le_mul (by have := F.k63; rwa [et] at this)
        ((single_le_sum (f := openedIn l.task) (fun _ _ => Nat.zero_le _) (show 11 ∈ Icc 4 11 by decide)).trans (by have := F.claims; omega))
      have ca := F.cands_le.1
    on_goal 4 =>
      have ne : l.task.partyList ≠ l.task.receiverList := fun c => by
        obtain ⟨j, hj⟩ := h.task.2.1
        exact disjoint_left.1 (disjoint_old_new h.task) hj (mem_news.1 (c ▸ mem_olds.2 hj))
    all_goals
      and_intros <;> intro e <;> refine .of h e (e ▸ rd) ?_ (by simp) (by first | simp; done | simp [ne]) (by simp [isListed, List.filter_cons]) (e ▸ sums) <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] <;>
      (repeat' apply And.intro) <;> first
        | exact fine_nonces h | exact fine_deal h _ | exact fine_word (by norm_num) | exact fine_octets h ‹_› | exact fine_caps ‹_› ‹_›
        | exact fine_packed F (by omega) | exact fine_image (by omega) | exact fine_clear (by omega) | exact fine_spread sp (by norm_num)
        | exact fine_list ⟨by simp, by simp⟩ | exact fine_sum ‹_› ⟨by simp, by simp <;> omega⟩ | exact fine_told ‹_› ⟨by simp, by simp <;> omega⟩
        | exact fine_echo ‹_› ‹_› ⟨by simp, by simp <;> omega⟩
  exact all _ m rfl
theorem roundOk_online {l : Link G} (h : Sound l.task) (hn : l.task.receivers = ∅) (hk : l.task.slots = 0) (hz : l.attempts ≠ 0) (hl : l.fast = false)
    (hc : l.attempts ≤ 255 ∧ l.live ≤ 255 ∧ l.taken ≤ 255) : RoundOk l := by
  have e : l.fields = (onlineRounds l.task l.attempts l.live l.taken).getD (l.n - l.start) [] := by rw [Link.fields, if_neg hz, hl]; rfl
  have o := good_olds (t := l.task); have g1 := groups_le l.task (1536 * l.attempts)
  rcases c : l.n - l.start with _ | _ | _ | _ | _ | _ | n <;> rw [c] at e <;>
    refine .of h e (fun _ => by first | omega | simp_all [onlineRounds]) ?_ (by simp [onlineRounds]) (by simp [onlineRounds]) (by simp [onlineRounds, isListed, List.filter_cons]) (fun _ _ _ => hn) <;>
    simp only [onlineRounds, List.getD_cons_zero, List.getD_cons_succ, List.forall_mem_singleton, List.getD_nil, List.not_mem_nil, IsEmpty.forall_iff, implies_true] <;>
    first | exact fine_spread ⟨hn, hk⟩ (by dsimp only; omega) | exact fine_echo o o ⟨by simp, by simp <;> omega⟩ | exact fine_told o ⟨by simp, by simp; omega⟩
theorem roundOk_short {l : Link G} (h : Sound l.task) (hn : l.task.receivers = ∅) (hz : l.attempts ≠ 0) (hl : l.fast = true)
    (hc : l.attempts ≤ 255 ∧ l.live ≤ 255) : RoundOk l := by
  have e : l.fields = (fastRounds l.task l.attempts l.live).getD (l.n - l.start) [] := by rw [Link.fields, if_neg hz, hl]; rfl
  have o := good_signers (t := l.task); have kl := Task.keepers_le h.setup h.task
  have : 8 * #l.task.signers * l.live ≤ 8 * 128 * 255 := Nat.mul_le_mul (by omega) hc.2
  rcases c : l.n - l.start with _ | _ | _ | _ | n <;> rw [c] at e <;>
    refine .of h e (fun _ => by first | omega | simp_all [fastRounds]) ?_ (by simp [fastRounds]) (by simp [fastRounds])
      (by simp [fastRounds, isListed, List.filter_cons]) (fun _ _ _ => hn) <;>
    simp only [fastRounds, List.getD_cons_zero, List.getD_cons_succ, List.forall_mem_singleton, List.getD_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true] <;> exact fine_sum o ⟨by simp, by simp; omega⟩
end Refine.Helped
