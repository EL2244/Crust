import ExactSeeds.Robust.Witness.IdealPaths
import ExactSeeds.Robust.Witness.IdealProfiles
import ExactSeeds.Robust.Proof.Rules
import ExactSeeds.Proof.ValuesExact
/-! # Controls: the number of holders, the quorum of Top and the size of the online set

Each control is on the steps of the bookkeeping, where the values that places show are free and the true value of Top is 0. It is not a
whole game. `IdealValues` says what two openings show on true values. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Robust.Proof
namespace Drive
variable {Γ : Profile} {K : Knobs} {C : Finset (Fin Γ.N)} {k : ℕ} {st : State Γ Unit} {O : Finset (Fin Γ.N)} {m : Bytes}
/-- A value of Low at which the count is decided, for the reply 0 to Top, each challenge and each key. -/
def high : Vec 6 Fq := fun _ => 323072
theorem high_decides (f : Γ.f ≤ 118) (H pk) (a : ℕ) : let e := hintOf H pk (one O m a) (some (.tops 0)) 0
    ¬ Shut Γ.setting.B 0 e (lift high) ∧ Decided Γ.setting.B 0 e (lift high) := by
  intro e
  have he k : |e k| ≤ 200704 := by
    simp only [e, hintOf, chalOf, show 0 < (one O m a).attempts.length from Nat.one_pos, if_true]
    exact ExactSeeds.Proof.abs_hint_shift _ _ k
  have hB : (0 : ℤ) ≤ Γ.setting.B ∧ (Γ.setting.B : ℤ) ≤ 122368 := by simp only [Online.Setting.B, Profile.setting]; omega
  generalize (Γ.setting.B : ℤ) = B at hB
  have v k : lift high k = 323072 := by unfold lift high; rfl
  have n k : ¬ Hints 0 (e k) (lowEnd B 323072) ∧ ¬ Hints 0 (e k) (highEnd 323072) := by
    have := abs_le.1 (he k)
    simp only [Hints, lowEnd, highEnd, G, if_true]; omega
  have s : sure B 0 e (lift high) = ∅ := by simp [sure, v, n]
  have d : doubt B 0 e (lift high) = ∅ := by simp [doubt, v, n, Xor]
  exact ⟨by simp only [Shut, s, v, G]; simp; omega, by simp [Decided, s, d]⟩
/-- An honest party has entered the round of Release in a run on the request, for its first attempt. -/
def Released (H : Bytes → Out) (pk : Online.Key) (C : Finset (Fin Γ.N)) (st : State Γ Unit) (r : Request Γ) : Prop :=
  ∃ v, Holds C st r v ∧ stepAt (hintOf H pk) r v = .release 0
theorem quorum_of {r : Request Γ} (P : Finset (Fin Γ.N)) (c : K.quorum ≤ #P) (h : ∀ j ∈ P, j ∈ r.O ∧ (j ∈ C ∨ HasSent st j r [])) :
    K.Quorum C st r :=
  c.trans (card_le_card fun j hj => mem_filter.2 ⟨(h j hj).1, (h j hj).2.imp_right fun ⟨x, a, b, _⟩ => ⟨x, a, b⟩⟩)
/-- Two online sets with no honest party in common run one attempt and one gate to Release, on a message each. -/
theorem both_release (H pk) (N : 2 * Γ.f + 1 ≤ Γ.N) (f : Γ.f ≤ 118) {O' m'} (ad : Γ.admits m) (ad' : Γ.admits m')
    (big : K.online ≤ #O) (big' : K.online ≤ #O') (ne : (O \ C).Nonempty) (ne' : (O' \ C).Nonempty) (apart : ∀ j ∈ O, j ∈ O' → j ∈ C) :
    ∃ st, K.Walk C 1 (hintOf H pk) st ∧ Released H pk C st (one O m 0) ∧ Released H pk C st (one O' m' 0) ∧
      Sent C st (one O m 0) (toLow (one O m 0)) ∧ Sent C st (one O' m' 0) (toLow (one O' m' 0)) := by
  obtain ⟨s, g, -, a⟩ := prepared K C 1 (hintOf H pk) N fun j => if j ∈ O then m else m'
  have out j (hj : j ∈ O' \ C) : j ∉ O := fun o => (mem_sdiff.1 hj).2 (apart j o (mem_sdiff.1 hj).1)
  obtain ⟨s₁, t, e⟩ := upToRelease g (fun j hj => by
    simpa only [if_pos (mem_sdiff.1 hj).1] using (a j (mem_sdiff.1 hj).2).can Nat.one_pos) big ad Nat.one_pos ne
    (high_decides f H pk 0).1 (high_decides f H pk 0).2
  obtain ⟨s₂, t', e'⟩ := upToRelease t.good (fun j hj => by
    rw [t.outside j fun o => out j hj (mem_sdiff.1 o).1]
    simpa only [if_neg (out j hj)] using (a j (mem_sdiff.1 hj).2).can Nat.one_pos) big' ad' Nat.one_pos ne'
    (high_decides f H pk 0).1 (high_decides f H pk 0).2
  obtain ⟨j, hj⟩ := ne
  obtain ⟨j', hj'⟩ := ne'
  have p (r : Request Γ) : toLow r <+: toRelease r high := by simp [toRelease]
  exact ⟨s₂, t'.good.walk, ⟨_, ⟨j, (mem_sdiff.1 hj).2, t'.grow.sent _ _ _ ((t.inside j hj).sent List.prefix_rfl)⟩, e⟩,
    ⟨_, ⟨j', (mem_sdiff.1 hj').2, (t'.inside j' hj').sent List.prefix_rfl⟩, e'⟩, t'.grow.allSent (sent_of t.inside (p _)),
    sent_of t'.inside (p _)⟩
theorem two_honest {n : ℕ} (h : #C + 2 * n ≤ Γ.N) : ∃ S S' : Finset (Fin Γ.N), #S = n ∧ #S' = n ∧ Disjoint C S ∧ Disjoint C S' ∧
    Disjoint S S' := by
  obtain ⟨S, a, b⟩ := exists_subset_card_eq (s := Cᶜ) (n := n) (by simp [card_compl]; omega)
  obtain ⟨S', a', b'⟩ := exists_subset_card_eq (s := Cᶜ \ S) (n := n) (by simp [card_sdiff_of_subset a, card_compl]; omega)
  exact ⟨S, S', b, b', disjoint_right.2 fun j h => mem_compl.1 (a h), disjoint_right.2 fun j h => mem_compl.1 (mem_sdiff.1 (a' h)).1,
    disjoint_right.2 fun j h => (mem_sdiff.1 (a' h)).2⟩
end Drive
open Drive

variable (H : Bytes → Out) (pk : Online.Key) {Γ : Profile} {m m' : Bytes}
/-- Control: with `3f + 2` holders or more, and all rules of the parties kept, two requests on one attempt and one gate, on any two
admitted messages, both reach the quorum of Top, and an honest party enters the round of Release in each. At most `f` parties are corrupt.
This is a control on the steps of the bookkeeping. -/
theorem more_holders_release_twice (N : 3 * Γ.f + 2 ≤ Γ.N) (small : Γ.N ≤ 255) (ad : Γ.admits m) (ad' : Γ.admits m') :
    ∃ (C : Finset (Fin Γ.N)) (st : State Γ Unit) (r r' : Request Γ), #C ≤ Γ.f ∧ Reach C 1 (hintOf H pk) (fun _ _ => 0) st ∧
      r.msg = m ∧ r'.msg = m' ∧ r ≠ r' ∧ r.attempts = r'.attempts ∧ r.gates = r'.gates ∧ Quorum C st r ∧ Quorum C st r' ∧
      Released H pk C st r ∧ Released H pk C st r' := by
  obtain ⟨C, O, O', c, o, o', apart⟩ := online_sets_apart N
  have ne {O : Finset (Fin Γ.N)} (o : #O = 2 * Γ.f + 1) : (O \ C).Nonempty := card_pos.1 (by have := le_card_sdiff C O; omega)
  obtain ⟨st, w, a, a', s, s'⟩ := both_release (K := standard Γ.f) H pk (by omega) (by omega) ad ad' o.ge o'.ge (ne o) (ne o') apart
  have q {O m} (o : #O = 2 * Γ.f + 1) (s : Sent C st (one O m 0) (toLow (one O m 0))) : Quorum C st (one O m 0) :=
    quorum_of (K := standard Γ.f) O o.ge fun j hj => ⟨hj, (Classical.em _).imp_right fun n => (s j hj n).imp fun _ h => ⟨h.1, h.2.1, List.nil_prefix⟩⟩
  refine ⟨C, st, one O m 0, one O' m' 0, c, walk_standard.1 w, rfl, rfl, fun e => ?_, rfl, rfl, q o s, q o' s', a, a'⟩
  obtain rfl : O = O' := congrArg Request.O e
  obtain ⟨j, hj⟩ := ne o
  exact (mem_sdiff.1 hj).2 (apart j (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).1)
/-- Control: if Top runs on `2f` parties or fewer, in place of `2f + 1`, two requests on one attempt, on any two different admitted
messages, both reach this quorum. The profile is valid, `f` parties are corrupt, and all other rules are kept. This is a control on the
steps of the bookkeeping. -/
theorem low_quorum_two_requests (V : Γ.Valid) {C : Finset (Fin Γ.N)} (c : #C = Γ.f) {q : ℕ} (hq : q ≤ 2 * Γ.f) (ad : Γ.admits m)
    (ad' : Γ.admits m') (ne : m ≠ m') : let K : Knobs := { standard Γ.f with quorum := q }
    ∃ (st : State Γ Unit) (r r' : Request Γ), K.Walk C 1 (hintOf H pk) st ∧ r.msg = m ∧ r'.msg = m' ∧ r ≠ r' ∧
      r.attempts = r'.attempts ∧ K.Quorum C st r ∧ K.Quorum C st r' := by
  intro K
  have N := V.holders
  obtain ⟨S, S', n, n', d, d', e⟩ := two_honest (C := C) (n := Γ.f) (by omega)
  obtain ⟨s, g, -, a⟩ := prepared K C 1 (hintOf H pk) (by omega) fun j => if j ∈ S then m else m'
  have big : K.online ≤ #(univ : Finset (Fin Γ.N)) := by simp [K, standard]; omega
  obtain ⟨s₁, t⟩ := allStart (P := S) g (fun j hj => ⟨disjoint_right.1 d hj, mem_univ _, by
    simpa only [if_pos hj] using (a j (disjoint_right.1 d hj)).can Nat.one_pos⟩) big ad
  obtain ⟨s₂, t'⟩ := allStart (P := S') t.good (fun j hj => ⟨disjoint_right.1 d' hj, mem_univ _, by
    rw [t.outside j (disjoint_right.1 e hj)]
    simpa only [if_neg (disjoint_right.1 e hj)] using (a j (disjoint_right.1 d' hj)).can Nat.one_pos⟩) big ad'
  refine ⟨s₂, one univ m 0, one univ m' 0, t'.good.walk, rfl, rfl, fun h => ne (congrArg Request.msg h), rfl,
    quorum_of (C ∪ S) (by rw [card_union_of_disjoint d]; simp [K]; omega) fun j hj => ⟨mem_univ _, (mem_union.1 hj).imp_right fun h => ?_⟩,
    quorum_of (C ∪ S') (by rw [card_union_of_disjoint d']; simp [K]; omega) fun j hj => ⟨mem_univ _, (mem_union.1 hj).imp_right fun h => ?_⟩⟩
  exacts [t'.grow.sent _ _ _ ((t.inside j h).sent List.prefix_rfl), (t'.inside j h).sent List.prefix_rfl]
/-- Control: if Top runs on `f + 1` parties or fewer, an attempt settles on a message, and the message is signed, while one honest party
alone has approved it. The profile is valid and admits the message, `f` parties are corrupt, and all other rules are kept. This is a
control on the steps of the bookkeeping. -/
theorem low_quorum_one_approval (V : Γ.Valid) {C : Finset (Fin Γ.N)} (c : #C = Γ.f) {q : ℕ} (hq : q ≤ Γ.f + 1) (ad : Γ.admits m) :
    ∃ st : State Γ Unit, ({ standard Γ.f with quorum := q } : Knobs).Walk C 1 (hintOf H pk) st ∧ st.settled (0, 0) = some m ∧
      m ∈ st.signed ∧ #{j ∉ C | m ∈ (st.party j).approves} = 1 := by
  have N := V.holders
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  obtain ⟨s, g, z, a⟩ := prepared { standard Γ.f with quorum := q } C 1 (hintOf H pk) (by omega) fun j => if j = i then m else 0 :: m
  obtain ⟨s₁, t, e⟩ := starts (O := univ) g hi (mem_univ _) (by simpa using (a i hi).can Nat.one_pos) (by simp [standard]; omega) ad
  obtain ⟨e, e'⟩ := e (quorum_of (insert i C) (by rw [card_insert_of_notMem hi]; simpa [c] using hq) fun j hj => ⟨mem_univ _,
    (mem_insert.1 hj).symm.imp_right fun h : j = i => h ▸ (t.inside i (mem_singleton_self i)).sent List.prefix_rfl⟩) (by rw [z])
  refine ⟨s₁, t.good.walk, e, e', card_eq_one.2 ⟨i, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_compl.2 hi, ?_⟩, fun j hj => ?_⟩⟩⟩
  · simp [(t.inside i (mem_singleton_self i)).approves, (a i hi).approves]
  · by_contra n
    have := (mem_filter.1 hj).2
    rw [t.outside j (notMem_singleton.2 n), (a j (mem_compl.1 (mem_filter.1 hj).1)).approves] at this
    simp [n] at this
/-- Control: if a run needs only `f + 1` online parties, one honest party passes check 1 alone beside the `f` corrupt ones, and another
honest party does so on the same attempt and gate for another message. Both go on to Release. This holds for each quorum of Top, and both
requests reach a quorum of `f + 1` or less. The profile is valid with `f ≥ 1`. This is a control on the steps of the bookkeeping, which let
the reply to Top be true also where Top has not run. -/
theorem few_online_pass_alone (V : Γ.Valid) (f : 1 ≤ Γ.f) {C : Finset (Fin Γ.N)} (c : #C = Γ.f) (q : ℕ) (ad : Γ.admits m)
    (ad' : Γ.admits m') : let K : Knobs := { standard Γ.f with online := Γ.f + 1, quorum := q }
    ∃ (st : State Γ Unit) (i i' : Fin Γ.N) (r r' : Request Γ), K.Walk C 1 (hintOf H pk) st ∧ i ≠ i' ∧ r.O \ C = {i} ∧ r'.O \ C = {i'} ∧
      r.msg = m ∧ r'.msg = m' ∧ r.attempts = r'.attempts ∧ r.gates = r'.gates ∧
      (∃ v, HasSent st i r v ∧ stepAt (hintOf H pk) r v = .low 0 0) ∧ (∃ v, HasSent st i' r' v ∧ stepAt (hintOf H pk) r' v = .low 0 0) ∧
      Released H pk C st r ∧ Released H pk C st r' ∧ (q ≤ Γ.f + 1 → K.Quorum C st r ∧ K.Quorum C st r') := by
  intro K
  have N := V.holders
  have := V.small
  obtain ⟨S, S', n, n', d, d', e⟩ := two_honest (C := C) (n := 1) (by omega)
  obtain ⟨i, rfl⟩ := card_eq_one.1 n
  obtain ⟨i', rfl⟩ := card_eq_one.1 n'
  rw [disjoint_singleton_right] at d d'
  rw [disjoint_singleton] at e
  have big {i} (d : i ∉ C) : Γ.f + 1 ≤ #(insert i C) := by rw [card_insert_of_notMem d, c]
  have alone {i} (d : i ∉ C) : insert i C \ C = {i} := by rw [insert_sdiff_of_notMem _ d]; simp
  obtain ⟨st, w, a, a', s, s'⟩ := both_release (K := K) H pk (by omega) (by omega) ad ad' (big d) (big d') (by simp [alone d])
    (by simp [alone d']) fun j h h' => (mem_insert.1 h).elim (fun x => (mem_insert.1 h').resolve_left fun y => e (x.symm.trans y)) id
  have k {i m} (d : i ∉ C) (s : Sent C st (one (insert i C) m 0) (toLow (one (insert i C) m 0))) (l : q ≤ Γ.f + 1) :
      K.Quorum C st (one (insert i C) m 0) := quorum_of _ (l.trans (big d)) fun j hj =>
    ⟨hj, (Classical.em _).imp_right fun n => (s j hj n).imp fun _ h => ⟨h.1, h.2.1, List.nil_prefix⟩⟩
  exact ⟨st, i, i', one (insert i C) m 0, one (insert i' C) m' 0, w, e, alone d, alone d', rfl, rfl, rfl, rfl,
    ⟨_, s i (mem_insert_self ..) d, step_low⟩, ⟨_, s' i' (mem_insert_self ..) d', step_low⟩, a, a', fun l => ⟨k d s l, k d' s' l⟩⟩
/-- Contrast: under a valid profile, at most `f` corrupt parties and the rules of the protocol, the same steps never bring two requests
on one attempt to the quorum, and a signed message has `2f + 1 - |C|` honest approvals. -/
theorem standard_one_request (V : Γ.Valid) {C : Finset (Fin Γ.N)} (c : #C ≤ Γ.f) {cap E} {st : State Γ Unit}
    (w : (standard Γ.f).Walk C cap E st) :
    (∀ r r' a, (standard Γ.f).Quorum C st r → (standard Γ.f).Quorum C st r' → a ∈ r.attempts → a ∈ r'.attempts → r = r') ∧
      ∀ m ∈ st.signed, 2 * Γ.f + 1 ≤ #C + #{j ∉ C | m ∈ (st.party j).approves} :=
  let k := (walk_standard.1 w).core V c
  ⟨fun _ _ _ => quorum_one V c k.runs, fun _ h => (k.settles.signed h).2⟩
end ExactSeeds.Robust.Witness
