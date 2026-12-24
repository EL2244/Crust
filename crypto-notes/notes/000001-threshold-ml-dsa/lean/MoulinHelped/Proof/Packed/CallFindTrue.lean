import MoulinHelped.Proof.LinkFindEmptyTrue
import MoulinHelped.Proof.Packed.CallFindForm
import MoulinHelped.Proof.Packed.FindClean
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Linking.Keep MoulinHelped.Packed
variable {G : Setup} {g : Fix'} {t : Task G} {i j : Party G} {H : RoundLog G} {o : Party G → PartyState G} {n : ℕ} {y : Flown G}

def replyAt (H : RoundLog G) : ℕ → Broadcast G := Call.replyOf (H.map (·.2.2.2))
theorem replyAt_eq (e : H[n]? = some y) : replyAt H (n + 1) = y.2.2.2 := by simp [replyAt, Call.replyOf, List.getD_eq_getElem?_getD, e]
theorem fields_at {word} (e : H[n]? = some y) (h : Holding g t (H.take n) y word) : y.1.n = n ∧ y.1.fields = t.rounds.getD n [] := by
  have hn : y.1.n = n := h.n.trans (List.length_take_of_le (List.getElem?_eq_some_iff.1 e).1.le)
  exact ⟨hn, by rw [Link.fields, if_pos h.tries, hn, h.task]⟩
variable (F : Facts) (ok : Packed.Ok t) (b : Batch t) (fm : Formed' g t H) (rp : Replayed t H o)
section
include ok rp
theorem said_at (one : 1 ≤ n) (e : H[n]? = some y) (hi : i ∈ t.parties) : ∃ s f, (t.plan.party t i).after (heardOf ((H.take n).map (·.2.2.2))) = .send s f ∧
    s.body (o i) = said t (replyAt H) o (n + 1) i ∧ Find.sentAt t o (H.map (·.2.2.2)) i n = said t (replyAt H) o (n + 1) i ∧
    Same t i (said t (replyAt H) o (n + 1) i) (y.2.1 i) := by
  obtain ⟨s, f, a1, a2, a3⟩ := rp i hi n y one e
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have u : s.body (o i) = said t (replyAt H) o (n + 1) i := by
    rw [gots_eq] at a1
    rw [(Call.stage_fly stages ok a1).2.2, List.length_map, List.length_take_of_le lt.le, said, sentAt_congr i fun x hx => ?_]
    simp only [replyAt, Call.replyOf, List.getD_eq_getElem?_getD, List.map_take]
    rw [List.getElem?_take_of_lt (by omega)]
  exact ⟨s, f, gots_eq ▸ a1, u, by rw [Find.sentAt, a2]; exact u, u ▸ a3⟩
include b fm
omit ok rp in
theorem test_three' (h : 3 ≤ H.length) : Test t (replyAt H) 3 := by
  obtain ⟨y, e⟩ : ∃ y, H[2]? = some y := ⟨_, List.getElem?_eq_getElem h⟩
  rw [test_three, replyAt_eq e]; exact audited_true b fm e
theorem body_true (one : 1 ≤ n) (ten : n ≤ 10) (e : H[n]? = some y) (hi : i ∈ t.parties) : let s := said t (replyAt H) o (n + 1) i
    (bodies t y.2.1 i).covered = s.covered ∧ (bodies t y.2.1 i).deal = s.deal ∧ (n = 1 → (bodies t y.2.1 i).toCoordinator = s.toCoordinator) := by
  obtain ⟨word, h, -⟩ := fm n y e
  obtain ⟨-, -, -, -, -, sm⟩ := said_at ok rp one e hi
  have fs : ((y.2.1 i).map (·.1)).find? (· matches .packed _) = some (.packed (n + 1)) := by
    rw [(h.fitted.formed (h.task ▸ hi)).1, (fields_at e h).2]; exact packed_fields ok.packed one ten
  rcases one.eq_or_lt with rfl | two
  · rw [bodies, body_two fs sm]; exact ⟨rfl, rfl, fun _ => rfl⟩
  have lt := (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨v, d⟩ := van_said (i := i) (o := o i) (n := n + 1) ok (by omega) (by omega) fun _ => test_three' b fm (by omega)
  rw [bodies, body_show (by omega) fs sm v]
  exact ⟨rfl, d.symm, fun u => by omega⟩
theorem reads_true (one : 1 ≤ n) (ten : n ≤ 10) (e : H[n]? = some y) : let γ := replyAt H; let p := typed t (H.take n)
    (2 ≤ n → p.read t (n + 1) (bodies t y.2.1) = (past t γ o).read t (n + 1) (said t γ o (n + 1))) ∧
      p.gives t (n + 1) (bodies t y.2.1) = (past t γ o).gives t (n + 1) (said t γ o (n + 1)) := by
  intro γ p
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have A := readsAlike G t p (past t γ o) (n + 1) (bodies t y.2.1) (said t γ o (n + 1)) (by omega) (fun h3 i hi => ?_) (fun h4 => ?_)
    fun i hi => let u := body_true ok b fm rp one ten e hi; ⟨u.1, u.2.1⟩
  · exact ⟨fun h2 => A.1 (by omega), A.2⟩
  · obtain ⟨y1, e1⟩ : ∃ y1, H[1]? = some y1 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    simp only [p, typed, List.getElem?_map, List.getElem?_take_of_lt (show 1 < n by omega), e1, Option.map_some, Option.elim]
    exact (body_true ok b fm rp le_rfl (by omega) e1 hi).2.2 rfl
  · obtain ⟨y2, e2⟩ : ∃ y2, H[2]? = some y2 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    simp only [p, typed, List.getElem?_map, List.getElem?_take_of_lt (show 2 < n by omega), e2, Option.map_some, Option.elim]
    exact (replyAt_eq e2).symm
theorem hand_placed (one : 1 ≤ n) (ten : n ≤ 10) (e : H[n]? = some y) (d : Bool) : handOf y j d j =
    placed t j (n + 1) (Byte.givenParts t j (n + 1) fun d => due t (replyAt H) o (n + 1) d j).flatten d := by
  obtain ⟨word, h, view, -⟩ := fm n y e
  obtain ⟨hn, fs⟩ := fields_at e h
  have pk := packed_fields ok.packed one ten
  have gv := (reads_true ok b fm rp one ten e).2
  obtain rfl := h.task
  rw [viewOf, hn, gv] at view
  simp only [handOf, view]
  rw [cut_formed (l' := { y.1 with party := j }) b h.fitted h.fits rfl rfl]
  simp only [Link.received, Option.getD_some, ok.packed, ne_eq, not_false_eq_true, if_true, psOf]
  rw [← fs] at pk
  obtain ⟨-, L, L', e', no⟩ := List.find?_eq_some_iff_append.1 pk
  rw [e', List.zipIdx_append, List.flatMap_append, List.findSome?_append, List.findSome?_eq_none_iff.2, List.zipIdx_cons, List.flatMap_cons]
  · simp only [Option.none_or, Field.sources, if_true, List.map_cons, List.map_nil, List.cons_append, List.findSome?_cons, Option.getD_some, pieceAt]
    rw [List.flatMap_def]; rfl
  · rintro ⟨⟨f, i⟩, x⟩ m
    obtain ⟨z, mz, u⟩ := List.mem_flatMap.1 m
    obtain ⟨_, -, u⟩ := List.mem_map.1 u
    cases u
    have := no _ (List.fst_mem_of_mem_zipIdx mz)
    revert this; cases z.1 <;> simp
end
include F ok b fm rp
theorem trueUpTo (keys : ∀ i ∈ t.parties, ∀ j ∈ t.parties, i ≠ j → (o i).streams j = ((o j).streams i).swap) (hand : ∀ i, (o i).received = handedAt t H i)
    (two : 2 ≤ H.length) : TrueUpTo t (replyAt H) o H.length := by
  have get (n) (hn : n < H.length) : ∃ y, H[n]? = some y := ⟨_, List.getElem?_eq_getElem hn⟩
  have at' {n} (h1 : 1 ≤ n) (hn : n < H.length) (d) {j} {x} (hx : x < gives t d (n + 1)) : (o j).received d j (place t d (n + 1) + x) =
      placed t j (n + 1) (Byte.givenParts t j (n + 1) fun d => due t (replyAt H) o (n + 1) d j).flatten d x := by
    obtain ⟨y, e⟩ := get n hn
    have ten : n ≤ 10 := by_contra fun u => by rw [gives_high (by omega)] at hx; omega
    rw [hand, handedAt, Find.fold_at ok.packed (handOf · j) d j hx _ e, hand_placed ok b fm rp h1 ten e]
  have off {n d j x c} (hj : j ∈ dealtTo t d) (q) (lt : x < c) (u : x ∉ gotAt t j n (d, q, c)) : due t (replyAt H) o n d j x = 0 :=
    gives_off ok _ _ hj q lt (by rintro rfl i _; exact ⟨o i, rfl⟩) u
  refine ⟨keys, fun n a c d j hj x hx => ?_, fun j hj x hx => ?_, fun n a c => ?_, test_three' b fm, fun a x hx => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [at' (by omega) (by omega) d hx, Byte.placed_given]
    dsimp only; split_ifs with u
    exacts [rfl, by rw [off hj false hx u]; rfl]
  · have := at' (n := 1) (j := j) le_rfl two true (x := x) (hx.trans_le (sizes G t ok).counts.2.2.1)
    rw [place_2, zero_add] at this
    rw [this, Byte.placed_given]
    simp only [if_true, true_and]; split_ifs with u
    exacts [rfl, by rw [off hj true hx u]; rfl]
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨y, e⟩ := get n (by omega)
    obtain ⟨word, h, view, -⟩ := fm n y e
    obtain ⟨hn, fs⟩ := fields_at e h
    have lt := (List.getElem?_eq_some_iff.1 e).1
    have all (j) (hj : j ∈ t.parties) := said_at ok rp (n := n) (by omega) e hj
    have n18 : n < 18 := by
      obtain ⟨j₀, hj₀⟩ := b.1.2.1
      obtain ⟨s, f, a1, -⟩ := all j₀ hj₀
      have := (Call.stage_fly stages ok a1).1
      rwa [List.length_map, List.length_take_of_le lt.le] at this
    have fit (j) (hj : j ∈ t.parties) : (Fits t j y.1.fields (said t (replyAt H) o (n + 1) j) ∧ ((∀ f ∈ y.1.fields, ¬ Pure.Lists f) →
        (said t (replyAt H) o (n + 1) j).entry j = 0)) ∧ (n = 6 → j ∉ t.dealers → (said t (replyAt H) o (n + 1) j).sum = 0) := by
      obtain ⟨s, f, a1, a2, -⟩ := all j hj
      have len : ((H.take n).map (·.2.2.2)).length = n := (List.length_map ..).trans (List.length_take_of_le lt.le)
      have := fits_packed F ok b hj a1 (by omega) (o j)
      rwa [len, ← fs, a2] at this
    obtain rfl := h.task
    have sm (j) (m : j ∈ y.1.task.parties) : Same y.1.task j (said y.1.task (replyAt H) o (n + 1) j) (y.2.1 j) := let ⟨_, _, u⟩ := all j m; u.2.2.2
    rw [replyAt_eq e, h.heard, view, viewOf, cut_of b h.fitted h.fits]
    refine ⟨(heard_sum b h.tries (by omega) (by omega) h.fitted sm (fun j m => (fit j m).1) _ _ _).trans ?_,
      fun j m => heard_list b h.tries (by omega) (by omega) h.fitted sm (fun j m => (fit j m).1) _ _ _ m⟩
    split_ifs with u
    · exact sum_subset (fun j m => mem_olds.1 (dealers_sub (List.mem_toFinset.1 m))) fun j m n' =>
        (fit j m).2 (hn ▸ u.resolve_left ok.packed) (mt List.mem_toFinset.2 n')
    · rw [Task.partyList, sort_toFinset]
  · obtain ⟨y, e⟩ := get 10 (by omega)
    obtain ⟨word, h, view, clear⟩ := fm 10 y e
    obtain ⟨hn, fs⟩ := fields_at e h
    have rd := (reads_true ok b fm rp (by omega) le_rfl e).1 (by omega)
    obtain rfl := clear ok.packed (List.length_take_of_le (by omega))
    obtain rfl := h.task
    rw [replyAt_eq e, h.heard, view, viewOf, cut_of b h.fitted h.fits]
    obtain ⟨S, key, K, k, w, T, et⟩ := Task.packed ok.packed
    have f : y.1.fields = [.packed 11, .clear (y.1.task.slots * openedIn y.1.task 11), .echo "held" y.1.task.partyList (dealtTo y.1.task true)] := by rw [fs, et]; rfl
    simp only [heardAs, Link.common, Cut.find, csOf', f, List.zipIdx_cons, List.flatMap_cons, csAt, List.nil_append, List.map_append, List.map_cons,
      List.cons_append, List.findSome?_cons, Option.map_some, Option.elim_some, cleared]
    rw [Byte.unpack_pack, span_one, RoundLog.clear, RoundLog.clear, rd]
    exact if_pos hx
end MoulinHelped.ByteBlame.Road.Empty
