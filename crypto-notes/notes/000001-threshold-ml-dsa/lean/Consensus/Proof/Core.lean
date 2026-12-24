import Consensus.Proof.Accept
/-! Safety across terms. -/
namespace Consensus
open Common Finset Classical

variable {G : Setting} {L s s' : Log} {T : Term}

theorem Path.mono' (hss : s <:+ s') {o x : Header} {q : Proposal} (hp : Path G L s T o q x) : Path G L s' T o q x := by
  have hc : ∀ {sub}, Carried L s T s sub → Carried L s' T s' sub := fun h => (h.mono_s hss).mono hss
  have hn : ∀ {q}, Nulls L s T q → Nulls L s' T q := fun h w h1 h2 => hc (h w h1 h2)
  induction hp with
  | first0 a b c d e f g h i j k => exact .first0 (hc a) b c (hn d) e f g h i j k
  | first a b c d e f g h i j k ih => exact .first (hc a) b c (hn d) e f ih h i j k
  | again a b c d e f g h i j ih => exact .again (hc a) b c (hn d) e f ih h i j

theorem OnT.mono' (hss : s <:+ s') {h : Header} (hh : OnT G L s T h) : OnT G L s' T h := by
  induction hh with
  | root => exact .root
  | step _ a b c d e ih => exact .step ih ((a.mono_s hss).mono hss) (b.mono' hss) c d e


section global
variable (G L)

/-- A term whose headers were hashed by honest parties. -/
def InT (T : Term) : Prop := T.Fits (S G) ∧ hd T.turn ∈ hashed L ∧ cd T.seats ∈ hashed L

/-- The turns of the true chain, by depth: the launched genesis, then the top turn of the chain of a term seated by a
turn of the depth below. -/
inductive Root : ℕ → Header → Prop
  | zero {g} : Did L (.launch g) → Root 0 g
  | succ {k T s z} : Root k T.turn → InT G L T → s <:+ L → Few s T → OnT G L s T z → z ≠ T.turn → z.IsTurn →
      Root (k + 1) z

/-- Headers of the true chain: genesis, and headers on the chain of a term seated by a root. -/
def Line (h : Header) : Prop :=
  Did L (.launch h) ∨ ∃ k T s, Root G L k T.turn ∧ InT G L T ∧ s <:+ L ∧ Few s T ∧ OnT G L s T h

variable {G L}
variable (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hL : 2 ≤ G.length)
include hS hC hA hL

omit hC hA hL in
/-- The chain is launched once, at height 0. -/
theorem launch_unique {g g' : Header} (h : Did L (.launch g)) (h' : Did L (.launch g')) : g = g' := by
  obtain ⟨r, t, ht⟩ := did_iff.1 h
  obtain ⟨r', t', ht'⟩ := did_iff.1 h'
  rcases List.suffix_or_suffix_of_suffix ht ht' with e | e
  · rcases List.suffix_cons_iff.1 e with e | e
    · simp only [List.cons.injEq, Prod.mk.injEq, Call.launch.injEq] at e; exact e.1.1
    · exact absurd ⟨r, e.subset (by simp)⟩ ((hS _ _ _ ht').2 g)
  · rcases List.suffix_cons_iff.1 e with e | e
    · simp only [List.cons.injEq, Prod.mk.injEq, Call.launch.injEq] at e; exact e.1.1.symm
    · exact absurd ⟨r', e.subset (by simp)⟩ ((hS _ _ _ ht).2 g')

omit hC hA hL in
theorem launch_height {g : Header} (h : Did L (.launch g)) : (g.height : ℕ) = 0 := by
  obtain ⟨r, t, ht⟩ := did_iff.1 h
  exact congrArg Fin.val (hS _ _ _ ht).1

omit hS hC hL in
theorem InT.eq (h : InT G L T) {T' : Term} (h' : InT G L T') (e : T.turn = T'.turn) : T = T' :=
  Term.eq_of_domain hA h.1 h'.1 h.2.1 h.2.2 h'.2.1 h'.2.2 (by simp [Term.domain, e])

omit hS hC hA hL in
/-- A link inside a term is a link of the chain. -/
theorem TExt.above {a b : Header} (hab : TExt G L T a b) : Above G L a b := by
  induction hab with
  | refl => exact .refl
  | tail _ hl ih => exact ih.tail ⟨hl.1, hl.2.2⟩

omit hS hC hA hL in
theorem OnT.above {h : Header} (hh : OnT G L s T h) : Above G L T.turn h := TExt.above hh.root_le

omit hC hA hL in
theorem Root.above_genesis {g : Header} (hg : Did L (.launch g)) {k : ℕ} {z : Header} (hz : Root G L k z) :
    Above G L g z := by
  induction hz with
  | zero h => rw [launch_unique hS hg h]; exact .refl
  | succ _ _ _ _ hon _ _ ih => exact ih.trans hon.above

omit hC hL in
theorem Root.unique (hLL : 2 ≤ G.length) (hC' : Clean G L) {k : ℕ} {z z' : Header} (hz : Root G L k z)
    (hz' : Root G L k z') : z = z' := by
  induction hz generalizing z' with
  | zero h => cases hz' with | zero h' => exact launch_unique hS h h'
  | @succ k T s z hk hT hs hF hon hne hturn ih =>
    cases hz' with
    | @succ _ T' s' _ hk' hT' hs' hF' hon' hne' hturn' =>
      have := InT.eq hA hT hT' (ih hk')
      subst this
      rcases List.suffix_or_suffix_of_suffix hs hs' with h | h
      · have a := OnT.top hS hC' hA hs' hF' hT.1 hLL (hon.mono' h) hne hturn (hon'.mono' (List.suffix_refl _))
        have b := OnT.top hS hC' hA hs' hF' hT.1 hLL hon' hne' hturn' (hon.mono' h)
        exact TExt.eq_of_height b (TExt.height_le a)
      · have a := OnT.top hS hC' hA hs hF hT.1 hLL hon hne hturn (hon'.mono' h)
        have b := OnT.top hS hC' hA hs hF hT.1 hLL (hon'.mono' h) hne' hturn' hon
        exact TExt.eq_of_height b (TExt.height_le a)

end global

section global2
variable (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hL : 2 ≤ G.length)
include hS hC hA hL

omit hS hC hA hL in
theorem Root.line {k : ℕ} {z : Header} (hz : Root G L k z) : Line G L z := by
  cases hz with
  | zero h => exact Or.inl h
  | @succ k T s _ hk hT hs hF hon _ _ => exact Or.inr ⟨k, T, s, hk, hT, hs, hF, hon⟩

omit hS hC hA hL in
theorem Line.root {T : Term} (hT : InT G L T) (h : Line G L T.turn) : ∃ k, Root G L k T.turn := by
  rcases h with h | ⟨k, T', s, hk, hT', hs, hF, hon⟩
  · exact ⟨0, .zero h⟩
  · by_cases e : T.turn = T'.turn
    · exact ⟨k, e ▸ hk⟩
    · exact ⟨k + 1, .succ hk hT' hs hF hon e hT.1.1⟩

omit hS hC hA hL in
theorem suffix_split {a : Call × Option Bytes} {t early : Log} (h1 : a :: t <:+ L) (h2 : early <:+ L) :
    a :: t <:+ early ∨ early <:+ t := by
  rcases List.suffix_or_suffix_of_suffix h1 h2 with h | h
  · exact Or.inl h
  · rcases List.suffix_cons_iff.1 h with e | h
    · exact Or.inl (e ▸ List.suffix_refl _)
    · exact Or.inr h

omit hC hA hL in
/-- A key that was erased before it leaked never leaks, and all its votes precede its erasure. -/
theorem erased_key {early : Log} (he : early <:+ L) {i : ℕ} (her : Did early (.erase i))
    (hnc : ¬ Did early (.corrupt i)) : ¬ Did L (.corrupt i) ∧
      ∀ {T j sub g}, Did L (.vote i T j sub g) → Did early (.vote i T j sub g) := by
  constructor
  · intro hd
    obtain ⟨r, t, ht⟩ := did_iff.1 hd
    rcases suffix_split ht he with h | h
    · exact hnc ⟨r, h.subset (by simp)⟩
    · exact (hS _ _ _ ht).2 (her.mono h)
  · intro T j sub g hd
    obtain ⟨r, t, ht⟩ := did_iff.1 hd
    rcases suffix_split ht he with h | h
    · exact ⟨r, h.subset (by simp)⟩
    · exact absurd (her.mono h) (hS _ _ _ ht).1.2

omit hC hA hL in
theorem accept_facts {T : Term} {h : Header} {why : Reason} (hd : Did L (.accept T h why)) :
    InT G L T ∧ Hashed L h := by
  obtain ⟨r, t, ht⟩ := did_iff.1 hd
  have hm : (Call.accept T h why, r) ∈ L := ht.subset (by simp)
  exact ⟨⟨(hS _ _ _ ht).1, mem_hashed hm (by simp [Call.inputs]), mem_hashed hm (by simp [Call.inputs])⟩,
    mem_hashed hm (by simp [Call.inputs])⟩

/-- A header accepted on attestations of a quorum in a settled term lies on the term's chain as it stood when the
term was settled. -/
theorem settled_on {T : Term} {h : Header} {c : Cert} (hd : Did L (.accept T h (.attested c)))
    (hq : quorum T.size ≤ c.length) {early : Log} (he : early <:+ L) (hF : Few early T)
    (hR : faults T.size < #{j ∈ range T.size | ∃ i, Holds early T j i ∧ Did early (.erase i) ∧ ¬ Did early (.corrupt i)}) :
    OnT G L early T h := by
  obtain ⟨hT, hh⟩ := accept_facts hS hd
  obtain ⟨r, t, ht⟩ := did_iff.1 hd
  obtain ⟨-, -, hpass, hen⟩ := hS _ _ _ ht
  have hl : (Subject.attest h.height (digest (S G) h).1, c) ∈ Reason.lists G h (.attested c) := by simp [Reason.lists]
  obtain ⟨A, hAc, hA1, hA2⟩ := cast_set hS hC hA (List.suffix_refl L) hT.1 ht (by simp [Call.inputs])
    (by simp [Call.inputs]) (hpass _ hl) (fun x hx => shows_accept hl hx)
  set R := {j ∈ range T.size | ∃ i, Holds early T j i ∧ Did early (.erase i) ∧ ¬ Did early (.corrupt i)}
  have hne : (A ∩ R).Nonempty := by
    apply inter_nonempty_of_card_lt_card_add_card (s := range T.size)
    · intro j hj; exact mem_range.2 (hA1 j hj)
    · intro j hj; exact (mem_filter.1 hj).1
    · rw [card_range, hAc]; dsimp only; unfold quorum at hq; omega
  obtain ⟨j, hj⟩ := hne
  obtain ⟨hjA, hjR⟩ := mem_inter.1 hj
  obtain ⟨-, i, hi1, hi2, hi3⟩ := mem_filter.1 hjR
  obtain ⟨hnc, hvb⟩ := erased_key hS he hi2 hi3
  obtain ⟨g, hv⟩ := hA2 j hjA i (hi1.mono he) hnc
  have hv' := hvb (hv.mono (suffix_of_cons ht))
  obtain ⟨r', t', hv2, -, -, hrule, hblk, -⟩ := vote_rule hS hC hA he (List.suffix_refl _) hv'
  obtain ⟨hacc, -, hdg⟩ := hrule
  have hbh : g.block = h := eq_of_digest hA hblk hh (by rw [hdg])
  subst hbh
  rcases hacc with hacc | hdom
  · exact (accepted_on hS hC hA he hF hT.1 hL early (List.suffix_refl _) g.block
      (let ⟨w, d⟩ := hacc; ⟨w, d.mono ((List.suffix_cons _ _).trans hv2)⟩)).1
  · exact absurd hen.2 hdom

end global2

section global3
variable (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hL : 2 ≤ G.length)
include hS hC hA hL

omit hS hC hA hL in
theorem Root.zero_eq {z : Header} (h : Root G L 0 z) : Did L (.launch z) := by cases h with | zero h => exact h

omit hS hC hA hL in
theorem Root.succ_inv {k : ℕ} {z : Header} (h : Root G L (k + 1) z) : ∃ T s, Root G L k T.turn ∧ InT G L T ∧
    s <:+ L ∧ Few s T ∧ OnT G L s T z ∧ z ≠ T.turn ∧ z.IsTurn := by
  cases h with
  | succ a b c d e f g => exact ⟨_, _, a, b, c, d, e, f, g⟩

omit hC hL in
/-- The parent of a header of the true chain is on it. -/
theorem Line.parent {x y : Header} (hx : Line G L x) (hf : Did L (.fetch x y)) : Line G L y := by
  obtain ⟨r, t, ht⟩ := did_iff.1 hf
  obtain ⟨hxp, hx0⟩ := hS _ _ _ ht
  have hm : (Call.fetch x y, r) ∈ L := ht.subset (by simp)
  have hy : Hashed L y := mem_hashed hm (by simp [Call.inputs])
  suffices ∀ k T s, Root G L k T.turn → InT G L T → s <:+ L → Few s T → OnT G L s T x → Line G L y by
    rcases hx with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
    · exact absurd (Fin.ext (launch_height hS e)) hx0
    · exact this k T s hk hT hs hF hon
  intro k
  induction k with
  | zero =>
    intro T s hk hT hs hF hon
    cases hon with
    | root => exact absurd (Fin.ext (launch_height hS (Root.zero_eq hk))) hx0
    | @step o p z _ ho hfin hpz hox hne hxz =>
      rcases Relation.ReflTransGen.cases_tail_iff _ _ _ |>.1 hox with e | ⟨w, how, hwx⟩
      · exact absurd e.symm hne
      · have hwy : w = y := eq_of_digest hA hwx.2.2.1 hy (by rw [← hwx.1.1.2.1, hxp])
        subst hwy
        by_cases hwo : o = w
        · subst hwo; exact Or.inr ⟨0, T, s, hk, hT, hs, hF, ho⟩
        · exact Or.inr ⟨0, T, s, hk, hT, hs, hF, .step ho hfin hpz how hwo (Relation.ReflTransGen.head hwx hxz)⟩
  | succ k ih =>
    intro T s hk hT hs hF hon
    cases hon with
    | root =>
      obtain ⟨T', s', hk', hT', hs', hF', hon', -⟩ := Root.succ_inv hk
      exact ih T' s' hk' hT' hs' hF' hon'
    | @step o p z _ ho hfin hpz hox hne hxz =>
      rcases Relation.ReflTransGen.cases_tail_iff _ _ _ |>.1 hox with e | ⟨w, how, hwx⟩
      · exact absurd e.symm hne
      · have hwy : w = y := eq_of_digest hA hwx.2.2.1 hy (by rw [← hwx.1.1.2.1, hxp])
        subst hwy
        by_cases hwo : o = w
        · subst hwo; exact Or.inr ⟨k + 1, T, s, hk, hT, hs, hF, ho⟩
        · exact Or.inr ⟨k + 1, T, s, hk, hT, hs, hF, .step ho hfin hpz how hwo (Relation.ReflTransGen.head hwx hxz)⟩

/-- Each trusted header lies on the true chain. -/
theorem Trusted.line {h : Header} (ht : Trusted L h) : Line G L h := by
  induction ht with
  | genesis hl => exact Or.inl hl
  | @few T h _ hacc hF ih =>
    obtain ⟨why, hd⟩ := hacc
    obtain ⟨hT, -⟩ := accept_facts hS hd
    obtain ⟨k, hk⟩ := Line.root hT ih
    exact Or.inr ⟨k, T, L, hk, hT, List.suffix_refl _, hF,
      (accepted_on hS hC hA (List.suffix_refl _) hF hT.1 hL L (List.suffix_refl _) h ⟨why, hd⟩).1⟩
  | @settled T h c _ hd hq hset ih =>
    obtain ⟨hT, -⟩ := accept_facts hS hd
    obtain ⟨k, hk⟩ := Line.root hT ih
    obtain ⟨early, he, hF, hR⟩ := hset
    exact Or.inr ⟨k, T, early, hk, hT, he, hF, settled_on hS hC hA hL hd hq he hF hR⟩
  | parent _ hf ih => exact Line.parent hS hA ih hf

omit hS hC hA hL in
theorem Root.reach {m : ℕ} {w : Header} (hw : Root G L m w) {k : ℕ} (hk : k < m) :
    ∃ z, Root G L (k + 1) z ∧ Above G L z w := by
  induction hw with
  | zero _ => omega
  | @succ m T s w hm hT hs hF hon hne hturn ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · obtain ⟨z, hz, hza⟩ := ih h
      exact ⟨z, hz, hza.trans hon.above⟩
    · subst h; exact ⟨w, .succ hm hT hs hF hon hne hturn, .refl⟩

/-- Two headers of the true chain lie one above the other. -/
theorem Line.cmp {h h' : Header} (hh : Line G L h) (hh' : Line G L h') : Above G L h h' ∨ Above G L h' h := by
  have gen : ∀ {g x}, Did L (.launch g) → Line G L x → Above G L g x := by
    intro g x hg hx
    rcases hx with e | ⟨k, T, s, hk, -, -, -, hon⟩
    · rw [launch_unique hS hg e]; exact .refl
    · exact (Root.above_genesis hS hg hk).trans hon.above
  rcases hh with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
  · exact Or.inl (gen e hh')
  rcases hh' with e | ⟨k', T', s', hk', hT', hs', hF', hon'⟩
  · exact Or.inr (gen e (Or.inr ⟨k, T, s, hk, hT, hs, hF, hon⟩))
  -- two headers of one term
  have same : ∀ {k T s s' x x'}, Root G L k T.turn → InT G L T → s <:+ L → Few s T → OnT G L s T x →
      s' <:+ L → Few s' T → OnT G L s' T x' → Above G L x x' ∨ Above G L x' x := by
    intro k T s s' x x' hk hT hs hF hx hs' hF' hx'
    rcases List.suffix_or_suffix_of_suffix hs hs' with hh | hh
    · exact (OnT.cmp hS hC hA hs' hF' hT.1 hL (hx.mono' hh) hx').imp TExt.above TExt.above
    · exact (OnT.cmp hS hC hA hs hF hT.1 hL hx (hx'.mono' hh)).imp TExt.above TExt.above
  -- a header below the top turn of its term
  have under : ∀ {k T s x z}, Root G L k T.turn → InT G L T → s <:+ L → Few s T → OnT G L s T x →
      Root G L (k + 1) z → Above G L x z := by
    intro k T s x z hk hT hs hF hx hz
    cases hz with
    | @succ _ T'' s'' _ hk'' hT'' hs'' hF'' hon'' hne'' hturn'' =>
      have := InT.eq hA hT'' hT (Root.unique hS hA hL hC hk'' hk)
      subst this
      rcases List.suffix_or_suffix_of_suffix hs hs'' with hh | hh
      · exact TExt.above (OnT.top hS hC hA hs'' hF'' hT''.1 hL hon'' hne'' hturn'' (hx.mono' hh))
      · exact TExt.above (OnT.top hS hC hA hs hF hT''.1 hL (hon''.mono' hh) hne'' hturn'' hx)
  rcases lt_trichotomy k k' with hkk | rfl | hkk
  · obtain ⟨z, hz, hzw⟩ := Root.reach hk' hkk
    exact Or.inl ((under hk hT hs hF hon hz).trans (hzw.trans hon'.above))
  · have := InT.eq hA hT hT' (Root.unique hS hA hL hC hk hk')
    subst this
    exact same hk hT hs hF hon hs' hF' hon'
  · obtain ⟨z, hz, hzw⟩ := Root.reach hk hkk
    exact Or.inr ((under hk' hT' hs' hF' hon' hz).trans (hzw.trans hon.above))

omit hL in
/-- Evidence passes only against a member whose key leaked or voted twice. -/
theorem not_framed : ¬ Framed L := by
  rintro ⟨T, j, s, sig, s', sig', i, e, hac, hx, hi, hnc, hnt⟩
  obtain ⟨r, t, ht⟩ := did_iff.1 hac
  obtain ⟨hT, -, hs1, hs2⟩ := hS _ _ _ ht
  have hnc' : ¬ Did t (.corrupt i) := fun d => hnc (d.mono (suffix_of_cons ht))
  have h1 : hd T.turn ∈ (Call.accuse T j s sig s' sig').inputs := by simp [Call.inputs]
  have h2 : cd T.seats ∈ (Call.accuse T j s sig s' sig').inputs := by simp [Call.inputs]
  obtain ⟨g, hv⟩ := cast_of_shown hS hC hA ht hT h1 h2 (by simp [Call.shows]) hs1 hi hnc'
  obtain ⟨g', hv'⟩ := cast_of_shown hS hC hA ht hT h1 h2 (by simp [Call.shows]) hs2 hi hnc'
  exact hnt ⟨s, s', g, g', hx, hv.mono (suffix_of_cons ht), hv'.mono (suffix_of_cons ht)⟩

omit hS hC hA in
/-- A header on the chain of a term, other than its turn, lies at or under a finalized header of that term. -/
theorem OnT.final {T : Term} {s : Log} {x : Header} (ht : FinalUnder G L T.turn) (hT : InT G L T) (hs : s <:+ L)
    (hF : Few s T) (hx : OnT G L s T x) (hne : x ≠ T.turn) : FinalUnder G L x := by
  cases hx with
  | root => exact absurd rfl hne
  | @step o p y _ ho hfin hpy hox hne' hxy =>
    obtain ⟨A, hq, hA, hv⟩ := hfin
    exact .under ht hT.1 hs hF (hpy.facts hL).payload hq hA hv (hpy.facts hL).hx (TExt.above hxy)

omit hS hC hA in
/-- Each turn of the true chain is covered. -/
theorem Root.final {k : ℕ} {z : Header} (hz : Root G L k z) : FinalUnder G L z := by
  induction hz with
  | zero h => exact .launch h
  | succ _ hT hs hF hon hne _ ih => exact OnT.final hL ih hT hs hF hon hne

omit hS hC hA in
/-- Each header of the true chain is genesis or lies at or under a finalized header. -/
theorem Line.final {h : Header} (hh : Line G L h) : FinalUnder G L h := by
  rcases hh with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
  · exact .launch e
  by_cases e : h = T.turn
  · rw [e]; exact Root.final hL hk
  · exact OnT.final hL (Root.final hL hk) hT hs hF hon e

end global3

theorem finality_core : ∀ (G : Setting) (L : Log), 2 ≤ G.length → Sound G L → Clean G L → Apart G L →
    ∀ h, Trusted L h → FinalUnder G L h := by
  intro G L hL hS hC hA h ht
  exact Line.final hL (Trusted.line hS hC hA hL ht)

theorem core : Core := by
  intro G L hL hS hC hA
  refine ⟨?_, not_framed hS hC hA⟩
  rintro ⟨x, y, hx, hy, h1, h2⟩
  rcases Line.cmp hS hC hA hL (Trusted.line hS hC hA hL hx) (Trusted.line hS hC hA hL hy) with h | h
  · exact h1 h
  · exact h2 h

end Consensus

namespace Consensus
open Common Finset Classical

theorem strict_trusted : StrictTrusted := by
  intro log hprem h hs
  induction hs with
  | genesis hl => exact .genesis hl
  | @turn T h c hst hd hq ih =>
    rcases hprem T h hst ⟨_, hd⟩ with hF | hset
    · exact .few ih ⟨_, hd⟩ hF
    · exact .settled ih hd hq hset

theorem accountable_lists : Accountable := by
  intro S T e s s' c c' hcf hp hp' hq hq'
  set A := (c.map Prod.fst).toFinset
  set A' := (c'.map Prod.fst).toFinset
  have hA : A.card = c.length := by
    rw [List.toFinset_card_of_nodup ((List.pairwise_map.2 hp.1).imp (fun h => ne_of_lt h)), List.length_map]
  have hA' : A'.card = c'.length := by
    rw [List.toFinset_card_of_nodup ((List.pairwise_map.2 hp'.1).imp (fun h => ne_of_lt h)), List.length_map]
  have hin : ∀ {d : Cert} {u : Subject}, Passes S T u d → ∀ j ∈ (d.map Prod.fst).toFinset, j < T.size := by
    intro d u hd j hj
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    obtain ⟨m, hm, -⟩ := hd.2 x hx
    exact (List.getElem?_eq_some_iff.1 hm).1
  have hu : (A ∪ A').card ≤ T.size := by
    calc (A ∪ A').card ≤ (range T.size).card := card_le_card (fun j hj => by
            rcases mem_union.1 hj with h | h
            · exact mem_range.2 (hin hp j h)
            · exact mem_range.2 (hin hp' j h))
      _ = T.size := card_range _
  have hi := card_union_add_card_inter A A'
  have hsub : A ∩ A' ⊆ {j ∈ range T.size | ∃ sig sig', (j, sig) ∈ c ∧ (j, sig') ∈ c' ∧
      Evidence S T j s sig s' sig'} := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_inter.1 hj
    obtain ⟨x, hxm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
    obtain ⟨x', hxm', ex⟩ := List.mem_map.1 (List.mem_toFinset.1 h2)
    have hx'' : (x.1, x'.2) ∈ c' := by rw [← ex]; exact hxm'
    refine mem_filter.2 ⟨mem_range.2 (hin hp _ h1), x.2, x'.2, hxm, hx'', ⟨e, hcf⟩, hp.2 x hxm, ?_⟩
    have := hp'.2 x' hxm'
    rw [ex] at this; exact this
  have := card_le_card hsub
  unfold quorum at hq hq'
  omega

end Consensus
