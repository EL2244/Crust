import MoulinMajority.Witness.PackedCoordinator.ShowEnd
import MoulinMajority.Witness.PackedCoordinator.ShowPlan
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {h : RoundLog G} {c : Party G → ℕ} {m : CoordRuns G} {w : World G}

theorem taken_shown {x : Party G → Response G} (hx : ∀ j ∈ t.parties, ∃ k d, x j = .disclosed k d) : ¬ (sortMessages t x IsShow).Nonempty := by
  have hl : ∀ j ∈ t.sortedParties, ∃ k d, x j = .disclosed k d := fun j hj => hx j ((mem_sort _).1 hj)
  rintro (e | e | e | e)
  · refine e (List.filter_eq_nil_iff.2 fun j hj => ?_)
    obtain ⟨k, d, hk⟩ := hl j hj; simp [hk]
  · refine e (List.filterMap_eq_nil_iff.2 fun j hj => ?_)
    obtain ⟨k, d, hk⟩ := hl j hj; simp [hk]
  · refine e (List.filter_eq_nil_iff.2 fun j hj => ?_)
    obtain ⟨k, d, hk⟩ := hl j hj; simp [hk]
  · simp [sortMessages] at e

theorem keys_honest (hw : w.Sane Task.plan) (hb : t.Batch) (tied : Tied t h c m w) {i j : Party G} (hi : i ∈ t.parties \ G.corrupt)
    (hj : j ∈ t.parties \ G.corrupt) {a b : PrepRun G} (ha : w.runs[c i]? = some a) (hb' : w.runs[c j]? = some b) :
    (w.own a).streams j = ((w.own b).streams i).swap := by
  obtain ⟨-, a', ha', s₁, d₁, -⟩ := tied.runs i hi
  obtain ⟨-, b', hb'', s₂, d₂, -⟩ := tied.runs j hj
  cases ha.symm.trans ha'
  cases hb'.symm.trans hb''
  simp only [World.own, named_none hw hb (List.mem_of_getElem? ha) (by rw [d₁]; rfl) (mem_sdiff.1 hj).2,
    named_none hw hb (List.mem_of_getElem? hb') (by rw [d₂]; rfl) (mem_sdiff.1 hi).2, d₁, d₂, s₁, s₂,
    (mem_sdiff.1 hi).2, (mem_sdiff.1 hj).2, if_false, Option.getD_none, Prod.swap]

theorem shown_congr {x x' : Party G → Response G} {i : Party G} (e : x i = x' i) : h.shown t x i = h.shown t x' i := by
  simp only [RoundLog.shown, e]
theorem verdict_one (hG : G.Ok) (hb : t.Batch) (hw : w.Sane Task.plan) (tied : Tied t h c m w)
    (three : 3 ≤ h.rounds.length) {i₀ : Party G} (hC : G.corrupt = {i₀}) (hi₀ : i₀ ∈ t.parties) {said : Party G → Response G}
    (hs0 : said i₀ = .disclosed (h.streams i₀) (h.dither i₀))
    (hsj : ∀ j ∈ t.parties \ G.corrupt, ∃ a, w.runs[c j]? = some a ∧ said j = .disclosed (w.own a).streams a.own.2)
    (hkeys : ∀ j ∈ t.parties \ G.corrupt, ∀ a ∈ w.runs[c j]?, (w.own a).streams i₀ = (h.streams i₀ j).swap)
    (hdiff : h.differs t (fun _ => h.shown t (fun _ => .disclosed (h.streams i₀) (h.dither i₀)) i₀) i₀ + 1 < h.rounds.length) :
    h.verdict t (h.shown t said) = { blamed := [i₀] } := by
  have k0 : (h.shown t said i₀).streams = h.streams i₀ := by simp [RoundLog.shown, hs0]
  have d0 : (h.shown t said i₀).dither = h.dither i₀ := by simp [RoundLog.shown, hs0]
  have hag : ∀ j ∈ t.parties \ G.corrupt, ∃ a, w.runs[c j]? = some a ∧ (h.shown t said j).streams = (w.own a).streams ∧
      ∀ z ∈ a.log, z.1.body (h.shown t said j) = z.1.body (w.own a) := fun j hj => by
    obtain ⟨a, ha, hx⟩ := hsj j hj
    exact ⟨a, ha, shown_agrees hG hb hw tied three hj ha hx⟩
  have hon : ∀ j ∈ t.parties, j ≠ i₀ → j ∈ t.parties \ G.corrupt := fun j hj hne =>
    mem_sdiff.2 ⟨hj, by rw [hC, mem_singleton]; exact hne⟩
  have hun : h.unbound t (h.shown t said) = [] := List.filter_eq_nil_iff.2 fun i _ => by
    rw [decide_eq_true_iff]
    rintro ⟨hiC, hx⟩
    rw [hC, mem_singleton] at hiC
    subst hiC
    rcases hx with ⟨j, -, hj⟩ | ⟨-, c', -, hc'⟩
    · exact hj (by rw [k0])
    · exact hc' (by rw [d0])
  have heq : unequal t (h.shown t said) = [] := List.filterMap_eq_nil_iff.2 fun ⟨i, j⟩ hp => by
    obtain ⟨hi, hj⟩ := List.pair_mem_product.1 hp
    have hi' := (mem_sort _).1 hi
    have hj' := (mem_sort _).1 hj
    dsimp only
    rw [if_neg]
    rintro ⟨hlt, -, hne⟩
    apply hne
    by_cases e1 : i = i₀
    · have e2 : j ≠ i₀ := fun e => by rw [e1, e] at hlt; exact lt_irrefl _ hlt
      obtain ⟨b, hb', kb, -⟩ := hag j (hon _ hj' e2)
      rw [e1, k0, kb, hkeys j (hon _ hj' e2) b hb', Prod.swap_swap]
    · by_cases e2 : j = i₀
      · obtain ⟨a, ha, ka, -⟩ := hag i (hon _ hi' e1)
        rw [e2, ka, k0, hkeys i (hon _ hi' e1) a ha]
      · obtain ⟨a, ha, ka, -⟩ := hag i (hon _ hi' e1)
        obtain ⟨b, hb', kb, -⟩ := hag j (hon _ hj' e2)
        rw [ka, kb]
        exact keys_honest hw hb tied (hon _ hi' e1) (hon _ hj' e2) ha hb'
  have hd0 : h.differs t (h.shown t said) i₀ + 1 < h.rounds.length := by
    have e : h.shown t said i₀ = h.shown t (fun _ => .disclosed (h.streams i₀) (h.dither i₀)) i₀ := shown_congr hs0
    exact (show h.differs t (h.shown t said) i₀ = h.differs t (fun _ => h.shown t (fun _ => .disclosed (h.streams i₀) (h.dither i₀)) i₀) i₀
      by simp only [RoundLog.differs, e]) ▸ hdiff
  have hdj : ∀ j ∈ t.parties \ G.corrupt, h.differs t (h.shown t said) j + 1 = h.rounds.length := fun j hj => by
    obtain ⟨a, ha, -, hz⟩ := hag j hj
    exact differs_honest hG hb hw tied hj ha hz
  unfold RoundLog.verdict
  rw [if_neg (by simp [hun, heq])]
  congr 1
  have hP : ∀ j ∈ t.sortedParties, ((h.differs t (h.shown t said) j + 1 < h.rounds.length ∧
      ∀ j' ∈ t.parties, h.differs t (h.shown t said) j ≤ h.differs t (h.shown t said) j') ↔ j = i₀) := fun j hj => by
    have hj' := (mem_sort _).1 hj
    constructor
    · rintro ⟨h1, -⟩
      by_contra hne
      have := hdj j (hon j hj' hne); omega
    · intro e
      rw [e]
      refine ⟨hd0, fun j' hj'' => ?_⟩
      by_cases e' : j' = i₀
      · rw [e']
      · have := hdj j' (hon j' hj'' e'); omega
  have hP' : ∀ j ∈ t.sortedParties, decide ((h.differs t (h.shown t said) j + 1 < h.rounds.length ∧
      ∀ j' ∈ t.parties, h.differs t (h.shown t said) j ≤ h.differs t (h.shown t said) j')) = decide (j = i₀) := by
    intro j hj
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact hP j hj
  rw [List.filter_congr hP']
  have hnd : t.sortedParties.Nodup := sort_nodup _ _
  have hm : i₀ ∈ t.sortedParties := (mem_sort _).2 hi₀
  rw [List.filter_eq, List.count_eq_one_of_mem hnd hm, List.replicate_one]
theorem endNames : EndNames := by
  intro G t g xs A e h c m m₀ w s i₀ hG hb hk hw tied three few hC hi₀ hmute hsaid hkeys hdiff
  obtain ⟨said, cc, m', w', hg, hCs, hH⟩ := stops_gather g xs A e hmute hG hb hk hw tied three few s m
  have hs0 : said i₀ = .disclosed (h.streams i₀) (h.dither i₀) := (hCs i₀ (by rw [hC]; exact mem_singleton_self _)).trans hsaid
  have hsj : ∀ j ∈ t.parties \ G.corrupt, ∃ a, w.runs[c j]? = some a ∧ said j = .disclosed (w.own a).streams a.own.2 := fun j hj => by
    obtain ⟨a, ha, e, -⟩ := hH j hj; exact ⟨a, ha, e⟩
  have hall : ∀ j ∈ t.parties, ∃ k d, said j = .disclosed k d := fun j hj => by
    by_cases e : j = i₀
    · subst e; exact ⟨_, _, hs0⟩
    · obtain ⟨a, -, e'⟩ := hsj j (mem_sdiff.2 ⟨hj, by rw [hC, mem_singleton]; exact e⟩); exact ⟨_, _, e'⟩
  have hnt := taken_shown hall
  have hv := verdict_one hG hb hw tied three hC hi₀ hs0 hsj hkeys hdiff
  refine ⟨m', w', ?_, fun j hj => ?_⟩
  · rw [ending_eq t h c]
    apply More.Goes.bind hg
    dsimp only
    split
    · rename_i hS; exact absurd hS hnt
    · rw [hv]; exact More.Goes.pure _ _ _
  · obtain ⟨a, ha, -, hz⟩ := hH j hj; exact ⟨a, ha, hz⟩
end MoulinMajority.Packed.CoordinatorWitness.Show
