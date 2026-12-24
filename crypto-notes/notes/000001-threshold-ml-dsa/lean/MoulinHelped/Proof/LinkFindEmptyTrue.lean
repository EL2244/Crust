import MoulinHelped.Proof.CallWalkEarly
import MoulinHelped.Proof.Findings.Empty
import MoulinHelped.Proof.LinkFindEmptyForm
import MoulinHelped.Proof.Packed.FindAny
import MoulinHelped.Proof.PostPut
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Linking.Keep MoulinHelped.Linking.Empty
variable {G : Setup} {g : Fix'} {t : Task G} {i j : Party G} {H : RoundLog G} {o : Party G → PartyState G}

variable (g t) in
structure Answers (h : RoundLog G) (y : Flown G) (word : Bytes) : Prop where
  (holds : Holding g t h y word) (view : y.2.2.1 = viewOf y.1 h y.2.1 word) (clear : t.slots ≠ 0 → h.length = 10 → word = cleared y.1 h y.2.1)
variable (g t H) in
def Formed' : Prop := ∀ n y, H[n]? = some y → ∃ word, Answers g t (H.take n) y word
theorem Formed'.push {y word} (h : Formed' g t H) (u : Answers g t H y word) : Formed' g t (H ++ [y]) := fun n y' e => by
  rcases lt_or_ge n H.length with lt | ge
  · rw [List.getElem?_append_left lt] at e; rw [List.take_append_of_le_length lt.le]; exact h n y' e
  · obtain rfl : n = H.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
    rw [List.getElem?_concat_length] at e; cases e; exact ⟨word, by rwa [List.take_left' rfl]⟩
variable (t H o) in
def Replayed : Prop := ∀ i ∈ t.parties, ∀ n y, 1 ≤ n → H[n]? = some y → ∃ s f, (t.plan.party t i).after (gots (H.take n)) = .send s f ∧
  (replayed (t.plan.party t i) (H.map (·.2.2.2)))[n]? = some s ∧ Same t i (s.body (o i)) (y.2.1 i)
theorem replayed_after {β : Type} {p : PreCommit G β} {l : List (Broadcast G)} {n s} (h : (replayed p l)[n]? = some s) :
    ∃ f, p.after ((l.take n).map fun r => (r, r.list)) = .send s f := by
  induction l generalizing p n with
  | nil => cases p <;> cases h
  | cons r l ih =>
    cases p with
    | send s' k =>
      cases n with
      | zero => cases h; exact ⟨k, PartySteps.after_nil _⟩
      | succ n => exact ih (p := k r r.list) h
    | _ => cases h
theorem replayed_of (hi : ∀ i ∈ t.parties, H.length ≤ differs t H o i + 1) : Replayed t H o := fun i m n y one e => by
  have hd := hi i m
  rw [differs] at hd; erw [Find.bind_decide] at hd
  set R := replayed (t.plan.party t i) (H.map (·.2.2.2))
  set Z := List.zipWith (fun s (y : Flown G) => ¬ Same t i (s.body (o i)) (y.2.1 i)) R H with hZ
  have h2 := (List.getElem?_eq_some_iff.1 e).1
  have hlen : (Z.tail.map fun a => decide a).findIdx id ≤ Z.length - 1 := by
    simpa using List.findIdx_le_length (p := id) (xs := Z.tail.map fun a => decide a)
  have hZl : Z.length = min R.length H.length := by simp [hZ]
  have hR : n < R.length := by omega
  have hf := List.not_of_lt_findIdx (show n - 1 < (Z.tail.map fun a => decide a).findIdx id by omega)
  simp only [List.getElem_map, List.getElem_tail, id, decide_eq_false_iff_not, hZ, List.getElem_zipWith, not_not,
    show n - 1 + 1 = n by omega] at hf
  obtain ⟨f, a⟩ := replayed_after (List.getElem?_eq_getElem hR)
  refine ⟨R[n], f, by rw [← a, gots, ← List.map_take, List.map_map]; rfl, List.getElem?_eq_getElem hR, ?_⟩
  rwa [← Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans e)]
variable (F : Facts) (ok : G.Ok) (b : Batch t) (fm : Formed' g t H) (rp : Replayed t H o)
include F ok b fm rp
omit F ok rp in
theorem audited_true {y} (e : H[2]? = some y) : #y.2.2.2.audited = t.audits ∧ y.2.2.2.audited ⊆ range t.candidates := by
  obtain ⟨word, h, -⟩ := fm 2 y e
  have hn : y.1.n = 2 := h.n.trans (List.length_take_of_le (List.getElem?_eq_some_iff.1 e).1.le)
  obtain rfl := h.task
  rw [h.heard]
  exact (Byte.audit_count' _ (Nat.le_add_left ..) 0).symm
theorem replies_true (hk : t.slots = 0) : Find.Replies t o (H.map (·.2.2.2)) := fun n r one e => by
  rw [List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨y, e, rfl⟩ := e
  obtain ⟨word, h, view, -⟩ := fm n y e
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have hn : y.1.n = n := h.n.trans (List.length_take_of_le lt.le)
  obtain rfl := h.task
  have n16 : n ≤ 16 := by
    obtain ⟨j₀, hj₀⟩ := b.1.2.1
    obtain ⟨s, f, a1, -⟩ := rp j₀ hj₀ n y one e
    have := fly_early b hk (gots_eq ▸ a1)
    rwa [List.length_map, List.length_take_of_le lt.le] at this
  have fs : y.1.fields = y.1.task.rounds.getD n [] := by rw [Link.fields, if_pos h.tries, hn]
  have all (j) (hj : j ∈ y.1.task.parties) : Same y.1.task j (Find.sentAt y.1.task o (H.map (·.2.2.2)) j n) (y.2.1 j) ∧
      Fits y.1.task j y.1.fields (Find.sentAt y.1.task o (H.map (·.2.2.2)) j n) ∧ ((∀ f ∈ y.1.fields, ¬ Pure.Lists f) →
        (Find.sentAt y.1.task o (H.map (·.2.2.2)) j n).entry j = 0) := by
    obtain ⟨s, f, a1, a2, a3⟩ := rp j hj n y one e
    have len : ((H.take n).map (·.2.2.2)).length = n := (List.length_map ..).trans (List.length_take_of_le lt.le)
    have := fits_at F ok b hk hj (gots_eq ▸ a1) (by omega) (o j)
    rw [len, ← fs] at this
    rw [Find.sentAt, a2]; exact ⟨a3, this⟩
  refine ⟨?_, fun two => by subst two; simpa only [Task.audits_plain hk, Task.cands_plain hk] using audited_true b fm e⟩
  rw [h.heard, view, viewOf, cut_of b h.fitted h.fits]
  exact ⟨(heard_sum b h.tries (by omega) (by omega) h.fitted (fun j m => (all j m).1) (fun j m => (all j m).2) _ _ _).trans (by rw [if_pos (.inl hk)]),
    fun j m => heard_list b h.tries (by omega) (by omega) h.fitted (fun j m => (all j m).1) (fun j m => (all j m).2) _ _ _ m⟩
omit F ok b fm rp in
theorem handed_word {l : Link G} {M w w' given r r'} (b : Batch l.task) (fit' : Fitted l M) (u : WordFits l w) (u' : WordFits l w') :
    handOf (l, M, formReply l M w given, r) j = handOf (l, M, formReply l M w' given, r') j := by
  simp only [handOf]
  rw [cut_formed (l' := { l with party := j }) b fit' u rfl rfl, cut_formed (l' := { l with party := j }) b fit' u' rfl rfl]; rfl
omit F ok b fm rp in
theorem handed_one {y} (e : H[1]? = some y) : t.receives 1 0 (handedAt t H j) = t.receives 1 0 (handOf y j) := by
  induction H using List.reverseRecOn with
  | nil => cases e
  | append_singleton l a ih =>
    rw [handedAt_append]
    rcases Nat.lt_trichotomy l.length 1 with h | h | h
    · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)] at e; cases e
    · rw [← h, List.getElem?_concat_length] at e; cases e
      rw [h, Find.hands_hands]
    · rw [List.getElem?_append_left h] at e
      rw [Find.hands_later h, ih e]
omit F ok b fm rp in
theorem second_body {γ m f} (e : (t.plan.party t j).after γ = .send m f) (n : γ.length = 1) : m = Find.dealSent t j := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 n
  obtain ⟨K, a, u⟩ := Find.member_first t j
  obtain ⟨K', a'⟩ := u x.1 x.2
  rw [a, PartySteps.after_fly_cons, PartySteps.after_nil, a'] at e
  exact (PartySteps.send.inj e).1.symm
omit F ok in
theorem handed_true (hk : t.slots = 0) (two : 2 ≤ H.length) (d : Bool) (hi : i ∈ t.parties) : handedAt t H j d i = t.plan.entry t i (o i) d j := by
  obtain ⟨y, e⟩ : ∃ y, H[1]? = some y := ⟨_, List.getElem?_eq_getElem two⟩
  obtain ⟨word, h, view, -⟩ := fm 1 y e
  obtain ⟨s, f, a1, -, a3⟩ := rp i hi 1 y le_rfl e
  rw [second_body a1 (gots_length.trans (List.length_take_of_le (by omega))), Find.dealSent, if_pos hk] at a3
  obtain rfl := h.task
  have n1 : y.1.n = 1 := h.n.trans (List.length_take_of_le (by omega))
  have fs : y.1.fields = [.deal false, .deal true, .octets y.1.task.partyList, .word 64] := by
    obtain ⟨S, key, ⟨K, k, w⟩, e'⟩ := b.form
    obtain rfl : k = 0 := by rwa [e'] at hk
    rw [Link.fields, if_pos h.tries, n1, e']; rfl
  have one := handed_one (t := y.1.task) (j := j) e
  simp only [Task.hands_plain hk, if_true] at one
  simp only [one, handOf, view, viewOf]
  generalize RoundLog.gives _ _ _ _ = given
  rw [cut_formed (l' := { y.1 with party := j }) b h.fitted h.fits rfl rfl]
  simp only [Link.received, Option.getD_some, hk, ne_eq, not_true, if_false]
  generalize q : List.find? _ (psOf y.1 y.2.1 given j) = z
  rcases z with _ | z; swap
  · rw [Option.elim_some]
    obtain ⟨n, m1, m2, m4⟩ := mem_psOf.1 (List.mem_of_find?_eq_some q)
    have p := List.find?_some q; simp only [decide_eq_true_eq] at p
    obtain ⟨⟨f, i'⟩, x⟩ := z
    dsimp only at *
    obtain rfl := p.1
    have ef : f = .deal d := p.2.resolve_left fun u => by
      have := List.fst_mem_of_mem_zipIdx m1; rw [fs] at this; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl <;> cases u
    subst ef m4
    obtain ⟨m2, m3⟩ := (mem_sources fun _ u => by cases u).1 m2
    have a := a3 _ ((h.fitted.formed hi).at m1)
    have len := (at_fits b h.fitted m1 m2).length_eq
    have un : y.1.task.Unseeded d i' j := of_decide_eq_true (List.mem_filter.1 m3).2
    simp only [sentForm, m2, not_true, if_false, List.length_map] at len
    rcases a with a | a
    · rw [show atN y.2.1 i' n = [] from List.eq_nil_of_subset_nil a] at len; rw [List.length_eq_zero_iff.1 len] at m3; cases m3
    have k := List.idxOf_lt_length_of_mem m3
    rw [if_neg (Ne.symm un.2.2.1), pieceAt, show atN y.2.1 i' n = _ from a, List.getD_eq_getElem _ _ (by simpa using k), List.getElem_map, List.getElem_idxOf,
      Field.piece, Byte.unpack_pack]
    show cut _ (Plan.entry _ _ _ _ _ _) = _
    rw [Plan.entry, if_pos un]
    exact ((van_cut _ _).mono (by simp [dealForm, Form.span, span]) (by simp [dealForm, Form.span, span])).cut.symm
  · rw [Option.elim_none]
    have z : y.1.task.plan.entry y.1.task i (o i) d j = 0 := if_neg fun un => by
      have m : (Field.deal d, if d then 1 else 0) ∈ y.1.fields.zipIdx := by rw [fs]; cases d <;> simp
      exact List.find?_eq_none.1 q ((.deal d, i), pieceAt y.1 y.2.1 given j (.deal d) (if d then 1 else 0) i)
        (mem_psOf.2 ⟨_, m, (mem_sources fun _ u => by cases u).2 ⟨un.1, List.mem_filter.2 ⟨un.2.1, decide_eq_true un⟩⟩, rfl⟩) (by simp)
    rw [z, h.last]; split_ifs
    exacts [rfl, rfl]
omit F ok in
theorem told_true {n y s x k} (one : 1 ≤ n) (e : H[n]? = some y) (m : (Field.toCoordinator s x, k) ∈ (t.rounds.getD n []).zipIdx) (sub : s ⊆ t.partyList)
    (no : ∀ f ∈ (t.rounds.getD n []).take k, ¬ (f matches .toCoordinator .. | .batched ..)) (hi : i ∈ s) :
    (y.2.1 i).toCoordinator = cut (Form.span x) (Find.sentAt t o (H.map (·.2.2.2)) i n).toCoordinator := by
  obtain ⟨word, h, -⟩ := fm n y e
  obtain rfl := h.task
  have fs : y.1.fields = y.1.task.rounds.getD n [] := by
    rw [Link.fields, if_pos h.tries, h.n, List.length_take_of_le (List.getElem?_eq_some_iff.1 e).1.le]
  refine told_eq (b := fun j => Find.sentAt y.1.task o (H.map (·.2.2.2)) j n) b h.fitted (fun j hj => ?_) (fs ▸ m) hi (fs ▸ no)
  obtain ⟨s, f, -, a2, a3⟩ := rp j hj n y one e
  rwa [Find.sentAt, a2]
end MoulinHelped.ByteBlame.Road.Empty
