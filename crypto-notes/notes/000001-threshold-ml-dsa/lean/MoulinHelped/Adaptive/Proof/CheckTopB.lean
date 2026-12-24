import MoulinHelped.Adaptive.Proof.CheckTopA
/-! # What the crew holds in the view, and the list of sets -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk.Top
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}

theorem tame_one (ht : Tame z) {b b' : PrepRun G} (hb : b ∈ z.w.runs) (hb' : b' ∈ z.w.runs) (e : b.party = b'.party)
    (s : b.transcript.sid = some I) (s' : b'.transcript.sid = some I) : b = b' := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem hb
  obtain ⟨c', hc'⟩ := List.getElem?_of_mem hb'
  have h1 := ((ht c b hc).2.1 I s).1
  have h2 := ((ht c' b' hc').2.1 I s').1
  rw [e, h2] at h1
  obtain rfl : c' = c := by simpa using h1
  exact Option.some.inj (hc.symm.trans hc')
theorem seen_mask (ht : Tame z) (hc : z.w.runs[c]? = some a) (hj : a.party ∈ S.crew) (s : a.transcript.sid = some S.I) :
    seen S z c a = mask S z a := by
  let _ := Bad.of z.fallen
  rw [seen, if_pos ⟨hj, (Stop.task_of_rid s).symm, ((ht c a hc).2.1 _ s).1⟩, if_pos s]
theorem view_mem {b : PrepRun G} (hb : b ∈ (view S z).runs) (s : b.transcript.sid.isSome) :
    ∃ a ∈ z.w.runs, a.transcript.sid = some S.I ∧ b = mask S z a := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem hb
  simp only [view, List.getElem?_mapIdx, Option.map_eq_some_iff] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  unfold seen at s ⊢
  split_ifs at s ⊢ with h1 h2
  · exact ⟨a, List.mem_of_getElem? ha, h2, rfl⟩
  all_goals simp [idle, Transcript.sid] at s
theorem view_peer (ht : Tame z) {d : Transcript G} {j : Party G} (hd : d.sid = some S.I) (hj : j ∈ S.crew) :
    (view S z).peerRun d j = (z.w.peerRun d j).map (mask S z) := by
  let _ := Bad.of z.fallen
  rcases e : (view S z).peerRun d j with _ | b
  · rcases e' : z.w.peerRun d j with _ | a
    · rfl
    obtain ⟨ma, rfl, s1, s2⟩ := mate_spec e'
    obtain ⟨c, hc⟩ := List.getElem?_of_mem ma
    have : mask S z a ∈ (view S z).runs := List.mem_of_getElem? (i := c) (by
      simp only [view, List.getElem?_mapIdx, hc, Option.map_some, seen_mask ht hc hj (s2.trans hd)])
    exact absurd (decide_eq_true ⟨rfl, s1, s2⟩) (List.find?_eq_none.1 e _ this)
  · obtain ⟨mb, p1, s1, s2⟩ := mate_spec e
    obtain ⟨a, ma, sa, rfl⟩ := view_mem mb s1
    rcases e' : z.w.peerRun d j with _ | a'
    · exact absurd (decide_eq_true ⟨p1, s1, s2⟩) (List.find?_eq_none.1 e' a ma)
    obtain ⟨ma', p2, -, s3⟩ := mate_spec e'
    rw [tame_one ht ma ma' (p1.trans p2.symm) sa (s3.trans hd)]; rfl
theorem view_owns (ht : Tame z) (hl : Live S z) (ha : a ∈ z.w.runs) (hj : a.party ∈ S.crew) (s : a.transcript.sid = some S.I) :
    @World.own (Bad.of S.C) G (view S z) (mask S z a) = owned z a := by
  have tab : (view S z).tables = [(S.I, table S z)] := if_pos ⟨a, ha, hj, s⟩
  have ks : keys S z a.party = (owned z a).streams := by
    unfold keys
    rcases e : z.w.runs.find? fun b => b.party = a.party ∧ b.transcript.sid = some S.I with _ | b
    · exact absurd (decide_eq_true ⟨rfl, s⟩) (List.find?_eq_none.1 e a ha)
    · have := List.find?_some e
      simp only [decide_eq_true_eq] at this
      rw [e, tame_one ht (List.mem_of_find?_eq_some e) ha this.1 this.2 s]; rfl
  have key (i : Party G) : (@World.own (Bad.of S.C) G (view S z) (mask S z a)).streams i = (owned z a).streams i := by
    have s' : (mask S z a).transcript.sid = some S.I := s
    simp only [World.own, s', tab, Option.bind_some, List.lookup, beq_self_eq_true, Option.getD_some, corrupt_of]
    show (if i ∈ S.C then some ((owned z a).streams i) else if i ∈ S.I.1.parties then a.own.1.named i else none).getD
      (if i ∈ S.C then 0 else (table S z a.party i, table S z i a.party)) = _
    by_cases h1 : i ∈ S.C
    · rw [if_pos h1]; rfl
    rw [if_neg h1, if_neg h1]
    by_cases h2 : i ∈ S.I.1.parties
    · have hi : i ∈ S.crew := mem_sdiff.2 ⟨h2, h1⟩
      have hF : i ∉ z.fallen := fun q => disjoint_left.1 hl.1 q hi
      simp only [if_pos h2, table, hi, hj, and_self, if_true, owned, World.own, s, Option.bind_some, corrupt_of, if_neg hF]
    · have hi : i ∉ S.crew := fun q => h2 (mem_sdiff.1 q).1
      simp only [if_neg h2, table, hi, hj, and_false, false_and, if_false, if_true, ks, Option.getD_none]
  have := funext key
  show PartyState.mk _ _ _ = PartyState.mk _ _ _
  congr 1
theorem view_holds (ht : Tame z) (hl : Live S z) {d : Transcript G} {j : Party G} (hd : d.sid = some S.I) (hj : j ∈ S.crew) :
    @World.holds (Bad.of S.C) G (view S z) d j = @World.holds (Bad.of z.fallen) G z.w d j := by
  let _ := Bad.of z.fallen
  simp only [World.holds, view_peer ht hd hj]
  rcases e : z.w.peerRun d j with _ | a
  · rfl
  obtain ⟨ma, rfl, -, s⟩ := mate_spec e
  exact view_owns ht hl ma hj (s.trans hd)

/-- Each set of at most f members of a committee stands in the list. -/
theorem pick_all {ρ : ℕ} {C : Finset (Party G)} (ne : (G.members ρ).Nonempty) (hC : C ⊆ G.members ρ) (hf : #C ≤ G.f ρ) :
    ∃ i < G.sets, pick G i ρ = C := by
  set L := (G.members ρ).powerset.filter fun C => #C ≤ G.f ρ with hL
  have mem : C ∈ L.toList := mem_toList.2 (mem_filter.2 ⟨mem_powerset.2 hC, hf⟩)
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem mem
  refine ⟨i, ?_, by rw [pick, ← hL, List.getD_eq_getElem _ _ hi, e]⟩
  obtain ⟨j, hj⟩ := ne
  have com : G.committee j = ρ := by simpa [Setup.members] using hj
  have card : #L ≤ ∑ n ∈ range (G.f ρ + 1), (#(G.members ρ)).choose n := by
    have : L ⊆ (range (G.f ρ + 1)).biUnion fun n => powersetCard n (G.members ρ) := fun X hX => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hX
      exact mem_biUnion.2 ⟨#X, mem_range.2 (by omega), mem_powersetCard.2 ⟨mem_powerset.1 h1, rfl⟩⟩
    exact (card_le_card this).trans (card_biUnion_le.trans (by simp only [card_powersetCard, le_refl]))
  rw [length_toList] at hi
  refine hi.trans_le (card.trans ?_)
  subst com
  exact le_sup (f := fun j : Party G => ∑ i ∈ range (G.f (G.committee j) + 1), (#(G.members (G.committee j))).choose i) (mem_univ j)
/-- A table has a number below the cap on runs. -/
theorem table_no (hz : z.Sane) (hT : (z.w.tables.lookup I).isSome) : ∃ k < G.maxRuns, z.w.ridAt k = some I := by
  let _ := Bad.of z.fallen
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hT
  have mem : (I, T) ∈ z.w.tables.reverse := List.mem_reverse.2 (by
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hT
    rw [e]; simp)
  obtain ⟨k, hk⟩ := List.getElem?_of_mem mem
  have lt := (List.getElem?_eq_some_iff.1 hk).1
  rw [List.length_reverse] at lt
  have := hz.tidy.count
  exact ⟨k, lt.trans_le (this.2.trans (List.countP_le_length.trans this.1)), by rw [World.ridAt, hk]; rfl⟩
end MoulinHelped.Adaptive.Chk.Top
