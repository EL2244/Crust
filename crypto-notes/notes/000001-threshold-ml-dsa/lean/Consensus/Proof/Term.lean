import Consensus.Proof.Log
/-! Safety inside one term, for a state s of the run in which the term has few faulty members. -/
namespace Consensus
open Common Finset Classical

variable (G : Setting) (L s : Log) (T : Term)

def Hashed (h : Header) : Prop := hd h ∈ hashed L

/-- A subject is carried at time t: a quorum of members, each of whose keys that had not leaked by s had voted for it. -/
def Carried (t : Log) (sub : Subject) : Prop :=
  ∃ A : Finset ℕ, quorum T.size ≤ A.card ∧ (∀ j ∈ A, j < T.size) ∧
    ∀ j ∈ A, ∀ i, Holds L T j i → ¬ Did s (.corrupt i) → ∃ g, Did t (.vote i T j sub g)

/-- A member of the term whose key i is honest at s, has not leaked and has not voted twice in the epoch e. -/
def Good (e : U64) (j i : ℕ) : Prop := Holds s T j i ∧ ¬ Did s (.corrupt i) ∧ ¬ Twice s T e j i

variable {G L s T}

theorem Carried.mono {t t' : Log} (h : t <:+ t') {sub : Subject} (hc : Carried L s T t sub) : Carried L s T t' sub := by
  obtain ⟨A, h1, h2, h3⟩ := hc
  exact ⟨A, h1, h2, fun j hj i hi hn => (h3 j hj i hi hn).imp fun g d => d.mono h⟩

theorem Carried.mono_s {s' t : Log} (h : s <:+ s') {sub : Subject} (hc : Carried L s T t sub) : Carried L s' T t sub := by
  obtain ⟨A, h1, h2, h3⟩ := hc
  exact ⟨A, h1, h2, fun j hj i hi hn => h3 j hj i hi (fun d => hn (d.mono h))⟩

theorem faults_lt (n : ℕ) (h : 1 ≤ n) : faults n < quorum n ∧ n + faults n < 2 * quorum n := by
  unfold quorum faults; omega

/-- Among more than f members of the term, one is good in the epoch e. -/
theorem exists_good (hF : Few s T) (e : U64) (A : Finset ℕ) (hA : ∀ j ∈ A, j < T.size) (hc : faults T.size < A.card) :
    ∃ j ∈ A, ∃ i, Good s T e j i := by
  by_contra hn
  push Not at hn
  have hsub : A ⊆ {j ∈ range T.size | ¬ ∃ i, Holds s T j i ∧ ¬ Did s (.corrupt i) ∧ ¬ Twice s T e j i} := by
    intro j hj
    simp only [mem_filter, mem_range]
    exact ⟨hA j hj, fun ⟨i, h⟩ => hn j hj i h⟩
  have := card_le_card hsub
  have := hF e
  omega

theorem one_good (hF : Few s T) (h1 : 1 ≤ T.size) (e : U64) {t : Log} {sub : Subject} (hc : Carried L s T t sub)
    (hL : s <:+ L) : ∃ j i g, Good s T e j i ∧ Did t (.vote i T j sub g) := by
  obtain ⟨A, hq, hA, hv⟩ := hc
  obtain ⟨j, hj, i, hg⟩ := exists_good hF e A hA (by have := faults_lt T.size h1; omega)
  obtain ⟨g, hd⟩ := hv j hj i (hg.1.mono hL) hg.2.1
  exact ⟨j, i, g, hg, hd⟩

theorem two_good (hF : Few s T) (h1 : 1 ≤ T.size) (e : U64) {t t' : Log} {sub sub' : Subject}
    (hc : Carried L s T t sub) (hc' : Carried L s T t' sub') (hL : s <:+ L) :
    ∃ j i g g', Good s T e j i ∧ Did t (.vote i T j sub g) ∧ Did t' (.vote i T j sub' g') := by
  obtain ⟨A, hq, hA, hv⟩ := hc
  obtain ⟨A', hq', hA', hv'⟩ := hc'
  have hu : (A ∪ A').card ≤ T.size := by
    calc (A ∪ A').card ≤ (range T.size).card := card_le_card (fun j hj => by
            rcases mem_union.1 hj with h | h
            · exact mem_range.2 (hA j h)
            · exact mem_range.2 (hA' j h))
      _ = T.size := card_range _
  have hi := card_union_add_card_inter A A'
  obtain ⟨j, hj, i, hg⟩ := exists_good hF e (A ∩ A') (fun j hj => hA j (mem_inter.1 hj).1)
    (by have := faults_lt T.size h1; omega)
  obtain ⟨g, hd⟩ := hv j (mem_inter.1 hj).1 i (hg.1.mono hL) hg.2.1
  obtain ⟨g', hd'⟩ := hv' j (mem_inter.1 hj).2 i (hg.1.mono hL) hg.2.1
  exact ⟨j, i, g, g', hg, hd, hd'⟩

/-- Two carried votes of one epoch do not conflict. -/
theorem no_conflict (hF : Few s T) (h1 : 1 ≤ T.size) (hL : s <:+ L) {e : U64} {t t' : Log} (ht : t <:+ s)
    (ht' : t' <:+ s) {sub sub' : Subject} (hc : Carried L s T t sub) (hc' : Carried L s T t' sub') :
    ¬ Conflict e sub sub' := by
  intro hx
  obtain ⟨j, i, g, g', hg, hd, hd'⟩ := two_good hF h1 e hc hc' hL
  exact hg.2.2 ⟨sub, sub', g, g', hx, hd.mono ht, hd'.mono ht'⟩


section rules

theorem carried_of_passes (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hs : s <:+ L) {c : Call}
    {r : Option Bytes} {t : Log} (hc : (c, r) :: t <:+ s) (hT : T.Fits (S G)) (h1 : hd T.turn ∈ c.inputs)
    (h2 : cd T.seats ∈ c.inputs) {sub : Subject} {cert : Cert} (hp : Passes (S G) T sub cert)
    (hq : quorum T.size ≤ cert.length)
    (hsh : ∀ x ∈ cert, KeyCall.shown ((T.seats[x.1]?.map (·.key)).getD []) (message (S G) T x.1 sub) x.2 ∈ c.shows G) :
    Carried L s T t sub := by
  refine ⟨(cert.map Prod.fst).toFinset, ?_, ?_, ?_⟩
  · have hn : (cert.map Prod.fst).Nodup := by
      have := hp.1
      exact (List.pairwise_map.2 this).imp (fun h => ne_of_lt h)
    rw [List.toFinset_card_of_nodup hn, List.length_map]; exact hq
  · intro j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    obtain ⟨m, hm, -⟩ := hp.2 x hx
    exact (List.getElem?_eq_some_iff.1 hm).1
  · intro j hj i hi hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    have htL : (c, r) :: t <:+ L := hc.trans hs
    exact cast_of_shown hS hC hA htL hT h1 h2 (hsh x hx) (hp.2 x hx) hi
      (fun d => hn (d.mono (suffix_of_cons hc)))

theorem shows_vote {i : ℕ} {T' : Term} {j : ℕ} {sub : Subject} {g : Grounds} {l : Subject × Cert} (hl : l ∈ g.lists)
    {x : ℕ × Bytes} (hx : x ∈ l.2) :
    KeyCall.shown ((T'.seats[x.1]?.map (·.key)).getD []) (message (S G) T' x.1 l.1) x.2 ∈ (Call.vote i T' j sub g).shows G := by
  simp only [Call.shows, List.mem_flatMap, List.mem_map]
  exact ⟨l, hl, x, hx, rfl⟩

theorem shows_accept {T' : Term} {h : Header} {why : Reason} {l : Subject × Cert} (hl : l ∈ why.lists G h)
    {x : ℕ × Bytes} (hx : x ∈ l.2) :
    KeyCall.shown ((T'.seats[x.1]?.map (·.key)).getD []) (message (S G) T' x.1 l.1) x.2 ∈ (Call.accept T' h why).shows G := by
  simp only [Call.shows, List.mem_flatMap, List.mem_map]
  exact ⟨l, hl, x, hx, rfl⟩

/-- What a vote that was cast shows: it passed its rule at its time, on lists that were carried then. -/
theorem vote_rule (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hs : s <:+ L) {t : Log} (ht : t <:+ s)
    {i j : ℕ} {sub : Subject} {g : Grounds} (hv0 : Did t (.vote i T j sub g)) :
    ∃ r t', (Call.vote i T j sub g, r) :: t' <:+ t ∧ T.Fits (S G) ∧ (∀ l ∈ g.lists, Carried L s T t' l.1) ∧
      Rule G t' T g sub ∧ Hashed L g.block ∧ Hashed L g.parent ∧ hd T.turn ∈ hashed L ∧
      cd T.seats ∈ hashed L := by
  obtain ⟨r, t', hv⟩ := did_iff.1 hv0
  have hvs := hv.trans ht
  have hal := hS _ _ _ (hvs.trans hs)
  obtain ⟨-, hT, -, hl, hrule⟩ := hal
  have hm : (Call.vote i T j sub g, r) ∈ L := (hvs.trans hs).subset (by simp)
  refine ⟨r, t', hv, hT, fun l hl' => ?_, hrule, mem_hashed hm (by simp [Call.inputs]),
    mem_hashed hm (by simp [Call.inputs]), mem_hashed hm (by simp [Call.inputs]), mem_hashed hm (by simp [Call.inputs])⟩
  exact carried_of_passes hS hC hA hs hvs hT (by simp [Call.inputs]) (by simp [Call.inputs]) (hl l hl').1 (hl l hl').2
    (fun x hx => shows_vote hl' hx)

end rules
end Consensus
