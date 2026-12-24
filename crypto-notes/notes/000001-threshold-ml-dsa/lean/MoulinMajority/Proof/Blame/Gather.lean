import MoulinMajority.Proof.Blame.Wp
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {U : Above G} {μ : Mode G (Laws U)} {m m' : CoordRuns G} {z z' : St U} {t : Task G}

theorem step_look (ρ : Task G → Plan) : step ρ μ .look z = PMF.pure ((z.1.tags, z.1.runs.length), z) :=
  PMF.pure_map _ _
theorem step_after (ρ : Task G → Plan) (x : OnlineMove G) : step ρ μ (.online x) z = (μ.online x z.2).map fun r => (r.1, z.1, r.2) := by
  unfold step
  rw [show (answer ρ μ (.online x) z.1).run z.2 = (μ.online x z.2).bind fun r => PMF.pure ((r.1, z.1), r.2) from rfl, PMF.map_bind]
  simp only [PMF.pure_map]
  rfl
theorem after_world {ρ : Task G → Plan} {x : OnlineMove G} {r} (h : r ∈ (step ρ μ (.online x) z).support) : r.2.1 = z.1 := by
  rw [step_after] at h
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rfl
theorem Gives.oracles {p : X α} {Q : α → CoordRuns G → St U → Prop} (h : ∀ a z', z'.1 = z.1 → Q a m z') :
    Gives μ (MoulinMajority.oracles p) m z Q := by
  refine Wp.bind (p := p.via _) ?_
  induction p generalizing z with
  | ret a => exact h a z rfl
  | draw p k ih => exact fun b _ => ih b h
  | ask x k ih => exact fun r hr => ih _ fun a z' e => h a z' (e.trans (after_world hr))
theorem Gives.visit {x : Coordinator G (Response G)} {Q : Response G × ℕ × ℕ → CoordRuns G → St U → Prop}
    (h : ∀ z₁ n, z₁.1 = z.1 → Gives μ x m z₁ fun w m₁ z₂ => ∀ z₃ n', z₃.1 = z₂.1 → Q (w, z.1.runs.length, n)
      { m₁ with prep := m₁.prep ++ List.Ico z.1.runs.length z₂.1.runs.length, online := m₁.online ++ List.Ico n n' } z₃) :
    Gives μ (MoulinMajority.visit x) m z Q := by
  refine Gives.bind (Gives.move fun r hr => Gives.bind (Gives.move fun r₁ h₁ => Gives.bind ?_))
  rw [step_look, PMF.mem_support_pure_iff] at hr
  subst hr
  refine (h r₁.2 r₁.1.2.1.length (after_world h₁)).mono fun w m₁ z₂ h₂ => Gives.bind (Gives.move fun r hr => Gives.bind (Gives.move
    fun r₃ h₃ => Gives.bind (Gives.modify (Gives.pure ?_))))
  rw [step_look, PMF.mem_support_pure_iff] at hr
  subst hr
  exact h₂ r₃.2 _ (after_world h₃)

variable {v : View G} {opens : Bool} {x : Party G → Coordinator G (Response G)}
theorem Gives.gather (I : CoordRuns G → St U → Prop) (Pre : Party G → CoordRuns G → St U → Prop)
    (Post : Party G → Response G × ℕ × ℕ → CoordRuns G → St U → Prop)
    (turn : ∀ j ∈ t.parties \ G.corrupt, ∀ m z, I m z → Pre j m z → Gives μ (MoulinMajority.visit (x j)) m z fun y m' z' =>
      m.Le m' ∧ I m' z' ∧ Post j y m' z' ∧
        ∀ j' ∈ t.parties \ G.corrupt, j' ≠ j → (Pre j' m z → Pre j' m' z') ∧ ∀ y', Post j' y' m z → Post j' y' m' z')
    (free : ∀ m m' z z', Free μ m z z' → m.Le m' → I m z → I m' z' ∧ ∀ j ∈ t.parties \ G.corrupt, ∀ y, Post j y m z → Post j y m' z')
    (hI : I m z) (hP : ∀ j ∈ t.parties \ G.corrupt, Pre j m z) :
    Gives μ (MoulinMajority.gather t v opens x) m z fun y m' z' => m.Le m' ∧ I m' z' ∧ ∃ said, Heard t opens y said m' ∧
      ∀ j ∈ t.parties \ G.corrupt, Post j (said j, y.2.2 j) m' z' := by
  refine Gives.bind ((Gives.each (f := fun j => if j ∈ t.parties \ G.corrupt then MoulinMajority.visit (x j) else Pure.pure (.quiet, 0))
    (fun m' z' => m.Le m' ∧ I m' z') (fun j m z => j ∈ t.parties \ G.corrupt → Pre j m z) (fun j y m z => j ∈ t.parties \ G.corrupt → Post j y m z)
    (fun j m₁ z₁ h₁ h₂ => ?_) ⟨.refl m, hI⟩ hP).mono fun y m₁ z₁ h₁ => Gives.bind (Gives.hear fun a z₂ hf =>
      Gives.bind (Gives.modify (Gives.pure ?_))))
  · split_ifs with hj
    · exact (turn j hj m₁ z₁ h₁.2 (h₂ hj)).mono fun y m' z' h => ⟨⟨h₁.1.trans h.1, h.2.1⟩, fun _ => h.2.2.1, fun j' e =>
        ⟨fun p hj' => (h.2.2.2 j' hj' e).1 (p hj'), fun y' p hj' => (h.2.2.2 j' hj' e).2 y' (p hj')⟩⟩
    · exact Gives.pure ⟨h₁, fun e => absurd e hj, fun _ _ => ⟨id, fun _ => id⟩⟩
  · have le : m₁.Le { m₁ with missed := m₁.missed ∪ a.mute ∪ {j ∈ t.parties | opens ∧ (y j).1 matches .quiet} } :=
      ⟨List.Subset.refl _, List.Subset.refl _, subset_union_left.trans subset_union_left⟩
    obtain ⟨h₃, h₄⟩ := free _ _ _ _ hf le h₁.1.2
    refine ⟨h₁.1.1.trans le, h₃, fun j => (y j).1, ⟨fun _ => rfl, subset_union_right.trans subset_union_left,
      fun j hj o e => mem_union_right _ (mem_filter.2 ⟨hj, o, by simp only [e]⟩)⟩, fun j hj => h₄ j hj _ (h₁.2 j hj)⟩

variable {y : CorruptReply G × (Party G → Response G) × (Party G → ℕ × ℕ)} {said : Party G → Response G} {due : Response G → Prop}
theorem mem_list {j : Party G} : j ∈ t.sortedParties ↔ j ∈ t.parties := mem_sort _
theorem list_toFinset (t : Task G) : t.sortedParties.toFinset = t.parties := sort_toFinset _ _
variable {S : Finset (Party G)}
theorem mem_pairs {w : Party G → Response G} {e} : e ∈ (sortMessages t w due S).disputes ↔ ∃ j ∈ t.parties, ∃ i ∈ S.erase j, w j = .complaint i ∧ e = {j, i} := by
  simp only [sortMessages, List.mem_filterMap, mem_list]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rcases w j with _ | _ | i | _ <;> simp [eq_comm, and_left_comm]
theorem pairs_true (h : Heard t opens y said m) (hs : ∀ j ∈ t.parties \ G.corrupt, ∀ i, said j = .complaint i → i ∈ G.corrupt)
    (hS : t.parties ⊆ S := by exact Finset.Subset.refl _) :
    ∀ e ∈ (sortMessages t y.2.1 due S).disputes, #e = 2 ∧ e ⊆ (S.sort (· ≤ ·)).toFinset ∧ ¬ Disjoint e G.corrupt := by
  intro e he
  obtain ⟨j, hj, i, hi, hw, rfl⟩ := mem_pairs.1 he
  refine ⟨card_pair (mem_erase.1 hi).1.symm, ?_, fun hd => ?_⟩
  · rw [sort_toFinset]; exact insert_subset (hS hj) (singleton_subset_iff.2 (mem_of_mem_erase hi))
  · rw [disjoint_insert_left, disjoint_singleton_left] at hd
    rw [h.1 j, if_neg hd.1] at hw
    split_ifs at hw
    exact hd.2 (hs j (mem_sdiff.2 ⟨hj, hd.1⟩) i hw)
theorem taken_holds (h : Heard t opens y said m) (hs : ∀ j ∈ t.parties \ G.corrupt, (opens ∧ said j = .quiet) ∨ Blames t j (said j) S ∨
    (due (said j) ∧ said j ≠ .quiet ∧ ∀ i, said j ≠ .complaint i)) (hS : t.parties ⊆ S := by exact Finset.Subset.refl _) :
    (sortMessages t y.2.1 due S).Sound t.committee G.corrupt (G.corrupt ∪ m.missed) (S.sort (· ≤ ·)) := by
  refine ⟨fun j hj => ?_, pairs_true h (fun j hj i e => ?_) hS, ⟨(sort_nodup _ _).filter _, fun j hj => ?_⟩, nofun⟩
  · obtain ⟨hj, hn⟩ := List.mem_filter.1 hj
    refine ⟨(mem_sort _).2 (hS (mem_list.1 hj)), by_contra fun hc => of_decide_eq_true hn ?_⟩
    rw [h.1 j, if_neg hc]
    split_ifs
    · exact .inr (.inl rfl)
    · rcases hs j (mem_sdiff.2 ⟨mem_list.1 hj, hc⟩) with e | ⟨i, hi, e⟩ | e
      · exact .inr (.inl (by rw [e.2]))
      · exact .inr (.inr ⟨i, (mem_inter.1 hi).1, e⟩)
      · exact .inl e.1
  · rcases hs j hj with e' | ⟨i', hi, e'⟩ | e'
    · rw [e] at e'; cases e'.2
    · rw [e] at e'; cases e'; exact (mem_inter.1 hi).2
    · exact absurd e (e'.2.2 i)
  · obtain ⟨hj, hq⟩ := List.mem_filter.1 hj
    refine ⟨(mem_sort _).2 (hS (mem_list.1 hj)), by_contra fun hc => ?_⟩
    rw [mem_union, not_or] at hc
    rw [h.1 j, if_neg fun e => hc.2 (h.2.1 e), if_neg hc.1] at hq
    have e : said j = .quiet := by revert hq; cases said j <;> simp
    rcases hs j (mem_sdiff.2 ⟨mem_list.1 hj, hc.1⟩) with e' | ⟨i, -, e'⟩ | e'
    · exact hc.2 (h.2.2 j (mem_list.1 hj) e'.1 e)
    · rw [e] at e'; cases e'
    · exact e'.2.1 e
theorem taken_none (h : Heard t opens y said m) (hn : ¬ (sortMessages t y.2.1 due S).Nonempty) {j : Party G} (hj : j ∈ t.parties \ G.corrupt) :
    y.2.1 j = said j ∧ said j ≠ .quiet ∧ ¬ Blames t j (said j) S ∧ due (said j) := by
  simp only [Finding.Nonempty, not_or, ne_eq, not_not] at hn
  obtain ⟨h1, h2, h3, -⟩ := hn
  obtain ⟨ho, hc⟩ := mem_sdiff.1 hj
  have q : y.2.1 j ≠ .quiet := fun e => by
    have : j ∈ (sortMessages t y.2.1 due S).silent := List.mem_filter.2 ⟨mem_list.2 ho, by simp only [e]⟩
    rw [h3] at this; cases this
  have e : y.2.1 j = said j := by
    have := h.1 j
    rw [if_neg hc] at this
    split_ifs at this
    · exact absurd this q
    · exact this
  have b : ¬ ∃ i ∈ S.erase j, y.2.1 j = .complaint i := fun ⟨i, hi, e'⟩ => by
    have : ({j, i} : Finset _) ∈ (sortMessages t y.2.1 due S).disputes := mem_pairs.2 ⟨j, ho, i, hi, e', rfl⟩
    rw [h2] at this; cases this
  refine ⟨e, e ▸ q, fun ⟨i, hi, e'⟩ => b ⟨i, (mem_inter.1 hi).1, e.trans e'⟩, by_contra fun hd => ?_⟩
  have : j ∈ (sortMessages t y.2.1 due S).blamed := List.mem_filter.2 ⟨mem_list.2 ho, decide_eq_true fun h' => by
    rcases h' with h' | h' | h'
    · exact hd (e ▸ h')
    · revert h' q; cases y.2.1 j <;> simp
    · exact b h'⟩
  rw [h1] at this; cases this
end MoulinMajority
