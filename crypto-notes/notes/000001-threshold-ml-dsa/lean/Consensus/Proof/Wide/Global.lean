import Consensus.Proof.Wide.Frame
/-! From the chains of terms to one chain, for any rules of voting. -/
namespace Consensus.Frame
open Common Finset Classical

variable {G : Setting} {L s : Log} {T : Term} {P : Segments}

variable (G L P) in
/-- The turns of the true chain, by depth. -/
inductive Root : ℕ → Header → Prop
  | zero {g} : Did L (.launch g) → Root 0 g
  | succ {k T s z} : Root k T.turn → InT G L T → s <:+ L → Few s T → On G L P s T z → z ≠ T.turn → z.IsTurn →
      Root (k + 1) z
variable (G L P) in
/-- Headers of the true chain. -/
def Line (h : Header) : Prop :=
  Did L (.launch h) ∨ ∃ k T s, Root G L P k T.turn ∧ InT G L T ∧ s <:+ L ∧ Few s T ∧ On G L P s T h

theorem Root.reach {m : ℕ} {w : Header} (hw : Root G L P m w) {k : ℕ} (hk : k < m) :
    ∃ z, Root G L P (k + 1) z ∧ Above G L z w := by
  induction hw with
  | zero _ => omega
  | @succ m T s w hm hT hs hF hon hne hturn ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · obtain ⟨z, hz, hza⟩ := ih h
      exact ⟨z, hz, hza.trans hon.above⟩
    · subst h; exact ⟨w, .succ hm hT hs hF hon hne hturn, .refl⟩
theorem Line.root (hT : InT G L T) (h : Line G L P T.turn) : ∃ k, Root G L P k T.turn := by
  rcases h with h | ⟨k, T', s, hk, hT', hs, hF, hon⟩
  · exact ⟨0, .zero h⟩
  · by_cases e : T.turn = T'.turn
    · exact ⟨k, e ▸ hk⟩
    · exact ⟨k + 1, .succ hk hT' hs hF hon e hT.1.1⟩

namespace Run
variable (R : Run G L P)
include R

theorem launch_unique {g g' : Header} (h : Did L (.launch g)) (h' : Did L (.launch g')) : g = g' := by
  obtain ⟨r, t, ht⟩ := did_iff.1 h
  obtain ⟨r', t', ht'⟩ := did_iff.1 h'
  rcases suffix_split ht ht' with e | e
  · rcases List.suffix_cons_iff.1 e with e | e
    · cases e; rfl
    · exact absurd ⟨r, e.subset List.mem_cons_self⟩ ((R.sound _ _ _ ht').2 g)
  · exact absurd ⟨r', e.subset List.mem_cons_self⟩ ((R.sound _ _ _ ht).2 g')
theorem launch_height {g : Header} (h : Did L (.launch g)) : g.height = 0 := by
  obtain ⟨r, t, ht⟩ := did_iff.1 h
  exact (R.sound _ _ _ ht).1
theorem above_genesis {g : Header} (hg : Did L (.launch g)) {k : ℕ} {z : Header} (hz : Root G L P k z) :
    Above G L g z := by
  induction hz with
  | zero h => rw [R.launch_unique hg h]; exact .refl
  | succ _ _ _ _ hon _ _ ih => exact ih.trans hon.above

theorem unique {k : ℕ} {z z' : Header} (hz : Root G L P k z) (hz' : Root G L P k z') : z = z' := by
  induction hz generalizing z' with
  | zero h => cases hz' with | zero h' => exact R.launch_unique h h'
  | @succ k T s z hk hT hs hF hon hne hturn ih =>
    cases hz' with
    | @succ _ T' s' _ hk' hT' hs' hF' hon' hne' hturn' =>
      obtain rfl := InT.eq R.apart hT hT' (ih hk')
      exact TExt.eq_of_height (R.on_top hs' hF' hs hF hT hon' hne' hturn' hon)
        (TExt.height_le (R.on_top hs hF hs' hF' hT hon hne hturn hon'))

/-- A key that was erased before it leaked never leaks, and all its votes precede its erasure. -/
theorem erased_key {early : Log} (he : early <:+ L) {i : ℕ} (her : Did early (.erase i))
    (hnc : ¬ Did early (.corrupt i)) : ¬ Did L (.corrupt i) ∧
      ∀ {T j sub g}, Did L (.vote i T j sub g) → Did early (.vote i T j sub g) := by
  constructor
  · intro hd
    obtain ⟨r, t, ht⟩ := did_iff.1 hd
    rcases suffix_split ht he with h | h
    · exact hnc ⟨r, h.subset (by simp)⟩
    · exact (R.sound _ _ _ ht).2 (her.mono h)
  · intro T j sub g hd
    obtain ⟨r, t, ht⟩ := did_iff.1 hd
    rcases suffix_split ht he with h | h
    · exact ⟨r, h.subset (by simp)⟩
    · exact absurd (her.mono h) (R.sound _ _ _ ht).1.2

theorem settled_on {h : Header} {c : Cert} (hac : Did L (.accept T h (.attested c)))
    (hq : quorum T.size ≤ c.length) {early : Log} (he : early <:+ L) (hF : Few early T)
    (hR : faults T.size < #{j ∈ range T.size | ∃ i, Holds early T j i ∧ Did early (.erase i) ∧ ¬ Did early (.corrupt i)}) :
    On G L P early T h := by
  obtain ⟨hT, hh⟩ := R.accept_facts hac
  obtain ⟨r, t, ht⟩ := did_iff.1 hac
  obtain ⟨-, -, hpass, -, hdom⟩ := R.sound _ _ _ ht
  have hl : (Subject.attest h.height (digest (S G) h).1, c) ∈ Reason.lists G h (.attested c) := List.mem_cons_self
  obtain ⟨A, hAc, hA1, hA2⟩ := cast_set R.sound R.apart (List.suffix_refl L) (suffix_of_cons ht) hT (hpass _ hl)
    fun x hx => cleanAt_of_clean R.clean ht (shows_accept hl hx)
  obtain ⟨j, hj⟩ := inter_nonempty_of_card_lt_card_add_card (s := range T.size)
    (fun j hj => mem_range.2 (hA1 j hj)) (filter_subset _ _)
    (lt_of_lt_of_le (by rw [card_range, hAc]; dsimp only; unfold quorum at hq; omega) (Nat.add_le_add_left hR _))
  obtain ⟨hjA, hjR⟩ := mem_inter.1 hj
  obtain ⟨-, i, hi1, hi2, hi3⟩ := mem_filter.1 hjR
  obtain ⟨hnc, hvb⟩ := R.erased_key he hi2 hi3
  obtain ⟨g, hv⟩ := hA2 j hjA i (hi1.mono he) hnc
  exact (R.accepted_on he hF hT early (List.suffix_refl _) h
    (R.attested he hh hdom (hvb (hv.mono (suffix_of_cons ht))))).1

theorem line_parent {x y : Header} (hx : Line G L P x) (hf : Did L (.fetch x y)) :
    Line G L P y := by
  obtain ⟨r, t, ht⟩ := did_iff.1 hf
  obtain ⟨hxp, hx0⟩ := R.sound _ _ _ ht
  have hy : Hashed L y := mem_hashed (ht.subset List.mem_cons_self) (by simp [Call.inputs])
  have root : ∀ {k z}, Root G L P k z → z = x → Line G L P y := by
    intro k z hz e
    cases hz with
    | zero h => exact absurd (e ▸ R.launch_height h) hx0
    | succ hk hT hs hF hon hne _ => exact .inr ⟨_, _, _, hk, hT, hs, hF, (e ▸ hon).parent R.apart (e ▸ hne) hy hxp⟩
  rcases hx with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
  · exact absurd (R.launch_height e) hx0
  · by_cases e : x = T.turn
    · exact root hk e.symm
    · exact .inr ⟨k, T, s, hk, hT, hs, hF, hon.parent R.apart e hy hxp⟩

theorem trusted_line {h : Header} (ht : Trusted L h) : Line G L P h := by
  induction ht with
  | genesis hl => exact Or.inl hl
  | @few T h _ hacc hF ih =>
    obtain ⟨why, hd⟩ := hacc
    obtain ⟨hT, -⟩ := R.accept_facts hd
    obtain ⟨k, hk⟩ := Line.root hT ih
    exact Or.inr ⟨k, T, L, hk, hT, List.suffix_refl _, hF,
      (R.accepted_on (List.suffix_refl _) hF hT L (List.suffix_refl _) h ⟨why, hd⟩).1⟩
  | @settled T h c _ hd hq hset ih =>
    obtain ⟨hT, -⟩ := R.accept_facts hd
    obtain ⟨k, hk⟩ := Line.root hT ih
    obtain ⟨early, he, hF, hR⟩ := hset
    exact Or.inr ⟨k, T, early, hk, hT, he, hF, R.settled_on hd hq he hF hR⟩
  | parent _ hf ih => exact R.line_parent ih hf

theorem line_cmp {h h' : Header} (hh : Line G L P h) (hh' : Line G L P h') : Above G L h h' ∨ Above G L h' h := by
  have gen : ∀ {g x}, Did L (.launch g) → Line G L P x → Above G L g x := by
    intro g x hg hx
    rcases hx with e | ⟨k, T, s, hk, -, -, -, hon⟩
    · rw [R.launch_unique hg e]; exact .refl
    · exact (R.above_genesis hg hk).trans hon.above
  rcases hh with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
  · exact Or.inl (gen e hh')
  rcases hh' with e | ⟨k', T', s', hk', hT', hs', hF', hon'⟩
  · exact Or.inr (gen e (Or.inr ⟨k, T, s, hk, hT, hs, hF, hon⟩))
  have under : ∀ {k T s x z}, Root G L P k T.turn → InT G L T → s <:+ L → Few s T → On G L P s T x →
      Root G L P (k + 1) z → Above G L x z := by
    intro k T s x z hk hT hs hF hx hz
    cases hz with
    | @succ _ T'' s'' _ hk'' hT'' hs'' hF'' hon'' hne'' hturn'' =>
      obtain rfl := InT.eq R.apart hT'' hT (R.unique hk'' hk)
      exact TExt.above (R.on_top hs'' hF'' hs hF hT hon'' hne'' hturn'' hx)
  rcases lt_trichotomy k k' with hkk | rfl | hkk
  · obtain ⟨z, hz, hzw⟩ := Root.reach hk' hkk
    exact Or.inl ((under hk hT hs hF hon hz).trans (hzw.trans hon'.above))
  · obtain rfl := InT.eq R.apart hT hT' (R.unique hk hk')
    exact (R.on_cmp₂ hs hF hs' hF' hT hon hon').imp TExt.above TExt.above
  · obtain ⟨z, hz, hzw⟩ := Root.reach hk hkk
    exact Or.inr ((under hk' hT' hs' hF' hon' hz).trans (hzw.trans hon.above))

theorem not_framed : ¬ Framed L := by
  rintro ⟨T, j, s, sig, s', sig', i, e, hac, hx, hi, hnc, hnt⟩
  obtain ⟨r, t, ht⟩ := did_iff.1 hac
  obtain ⟨hT, -, hs1, hs2⟩ := R.sound _ _ _ ht
  have ht' := suffix_of_cons ht
  have hnc' : ¬ Did t (.corrupt i) := fun d => hnc (d.mono ht')
  have hm := ht.subset List.mem_cons_self
  have hI : InT G L T := ⟨hT, mem_hashed hm (by simp [Call.inputs]), mem_hashed hm (by simp [Call.inputs])⟩
  obtain ⟨g, hv⟩ := cast_at R.sound R.apart ht' hI (cleanAt_of_clean R.clean ht (by simp [Call.shows])) hs1 hi hnc'
  obtain ⟨g', hv'⟩ := cast_at R.sound R.apart ht' hI (cleanAt_of_clean R.clean ht (by simp [Call.shows])) hs2 hi hnc'
  exact hnt ⟨s, s', g, g', hx, hv.mono ht', hv'.mono ht'⟩

theorem on_final {T : Term} {s : Log} {x : Header} (ht : FinalUnder G L T.turn) (hT : InT G L T) (hs : s <:+ L)
    (hF : Few s T) (hx : On G L P s T x) (hne : x ≠ T.turn) : FinalUnder G L x := by
  cases hx with
  | root => exact absurd rfl hne
  | @step o e y _ _ hseg _ _ hxy =>
    obtain ⟨p, hp, A, hq, hA, hv⟩ := R.final hseg
    exact .under ht hT.1 hs hF hp hq hA hv (R.top_hashed hseg) (TExt.above hxy)

theorem root_final {k : ℕ} {z : Header} (hz : Root G L P k z) : FinalUnder G L z := by
  induction hz with
  | zero h => exact .launch h
  | succ _ hT hs hF hon hne _ ih => exact R.on_final ih hT hs hF hon hne

theorem line_final {h : Header} (hh : Line G L P h) : FinalUnder G L h := by
  rcases hh with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
  · exact .launch e
  by_cases e : h = T.turn
  · rw [e]; exact R.root_final hk
  · exact R.on_final (R.root_final hk) hT hs hF hon e

omit R in
theorem _root_.Consensus.Frame.all_trusted (hS : Sound₀ G L) (few : ∀ T h, Accepted L T h → Few L T) :
    ∀ early, early <:+ L → ∀ T h, Accepted early T h → Trusted L h := by
  intro early
  induction early with
  | nil => rintro _ T h ⟨_, _, hx⟩; cases hx
  | cons x early ih =>
    rintro he T h ⟨why, r, hx⟩
    have he' := suffix_of_cons he
    rcases List.mem_cons.1 hx with rfl | hx'
    · have acc : Accepted L T h := ⟨why, r, he.subset hx⟩
      refine .few ?_ acc (few T h acc)
      rcases (hS _ _ _ he).2.1 with e | ⟨T', a⟩
      · exact .genesis (e.mono he')
      · exact ih he' T' _ a
    · exact ih he' T h ⟨why, r, hx'⟩

theorem safe : ¬ Forked G L ∧ ¬ Framed L :=
  ⟨fun ⟨_, _, hx, hy, h1, h2⟩ => (R.line_cmp (R.trusted_line hx) (R.trusted_line hy)).elim h1 h2, R.not_framed⟩

end Run
end Consensus.Frame
