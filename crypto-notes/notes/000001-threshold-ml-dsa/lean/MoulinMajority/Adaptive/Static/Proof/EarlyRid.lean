-- Counterpart under static corruption: `MoulinMajority.Proof.EarlyRid`.
import MoulinMajority.Adaptive.Static.Proof.EarlyGrow
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Check (back back_cons)
variable {G : Setup} {U : Above G}

theorem index_stays {w w' : World G} (h : w.tables <:+ w'.tables) {d : Transcript G} {n : ℕ} (e : w.index d = some n) :
    w'.index d = some n := by
  obtain ⟨l, h⟩ := h
  rw [index_eq] at e ⊢
  obtain ⟨R, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  rw [e1, Option.bind_some, ← h]
  clear h
  induction l with
  | nil => exact e2
  | cons y l ih => rw [List.cons_append, back_cons, ih]; rfl
theorem rid_of_index {w : World G} {d d' : Transcript G} {n : ℕ} (e : w.index d = some n) (e' : w.index d' = some n) :
    d.sid = d'.sid ∧ d.task = d'.task := by
  obtain ⟨R, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨R', e3, e4⟩ := Option.bind_eq_some_iff.1 e'
  obtain ⟨_, a, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e2
  obtain ⟨_, b, -⟩ := List.findIdx?_eq_some_iff_getElem.1 e4
  obtain rfl : R = R' := (beq_iff_eq.1 a).symm.trans (beq_iff_eq.1 b)
  refine ⟨e1.trans e3.symm, ?_⟩
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨_, -, t⟩ := Option.map_eq_some_iff.1 e3
  exact (congrArg Prod.fst t).symm
theorem rid_stays {d d' : Transcript G} (t : d'.task = d.task) (h : d.past <:+ d'.past) (n : d.past ≠ []) : d'.sid = d.sid := by
  obtain ⟨l, h⟩ := h
  rw [Transcript.sid, Transcript.sid, t, ← h, List.getLast?_append_of_ne_nil _ n]
theorem index_congr (w : World G) {d d' : Transcript G} (h : d'.sid = d.sid) : w.index d' = w.index d := by
  rw [index_eq, index_eq, h]
theorem early_mate_congr (w : World G) {d d' : Transcript G} (h : d'.sid = d.sid) (j : Party G) : w.peerRun d' j = w.peerRun d j := by
  simp only [World.peerRun, h]
theorem drew_grows {w w' : World G} (g : EarlyGrows w w') {k : ℕ} {j : Party G} (h : ∃ a ∈ w.runs, a.party = j ∧ w.Drew k a) :
    ∃ a ∈ w'.runs, a.party = j ∧ w'.Drew k a := by
  obtain ⟨a, ha, m0, m1, m2, m3, m4⟩ := h
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  obtain ⟨b, e, e1, e2, e3⟩ := g.2 c a hc
  have n : a.transcript.past ≠ [] := fun z => by simp [z] at m3
  exact ⟨b, List.mem_of_getElem? e, e1.trans m0, by rwa [e1, e2], (index_congr _ (rid_stays e2 e3 n)).trans (index_stays g.1 m2),
    m3.trans e3.length_le, by rwa [e2]⟩

theorem pass_shape (μ : Mode G (Laws U)) (w : World G) (a : PrepRun G) (κ : PrepResult G) (s : U.σ) :
    ∀ y ∈ (w.commit μ a κ s).support, y.1.2.runs = w.runs ∧ y.1.2.tables = w.tables := by
  intro y hy
  cases h : a.transcript.sid with
  | none => rw [pass_none (μ := μ) (w := w) h, early_run_pure] at hy; rw [mem_pure hy]; exact ⟨rfl, rfl⟩
  | some I =>
    rw [pass_eq (μ := μ) (w := w) h, early_run_bind] at hy
    obtain ⟨z, hz, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [early_run_map] at hy
    obtain ⟨u, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
    rw [mem_pure hy]
    unfold World.firstAt at hz
    split_ifs at hz
    · rw [early_run_pure] at hz; rw [mem_pure hz]; exact ⟨rfl, rfl⟩
    · rw [early_run_map] at hz
      obtain ⟨v, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      rw [mem_pure hz]; exact ⟨rfl, rfl⟩
theorem settle_shape (μ : Mode G (Laws U)) (w : World G) (c : ℕ) (b : PrepRun G) (p : PreCommit G (PrepResult G)) (s : U.σ) :
    ∀ y ∈ (w.settle μ c b p s).support, ∃ b' : PrepRun G, b'.party = b.party ∧ b'.transcript = b.transcript ∧
      y.1.2.runs = w.runs.set c b' ∧ y.1.2.tables = w.tables := by
  intro y hy
  cases p with
  | send f k =>
    rw [settle_fly, early_run_pure] at hy; rw [mem_pure hy]
    exact ⟨{ b with wait := some k, log := (f, f.body (w.own b)) :: b.log }, rfl, rfl, rfl, rfl⟩
  | fail => rw [settle_fail, early_run_pure] at hy; rw [mem_pure hy]; exact ⟨b, rfl, rfl, rfl, rfl⟩
  | done κ =>
    rw [settle_done] at hy
    have := pass_shape μ _ _ κ s y hy
    exact ⟨{ b with result := some κ }, rfl, rfl, this.1, this.2⟩
  | ask x k => exact x.elim
theorem drawn_shape (μ : Mode G (Laws U)) (w : World G) (d : Transcript G) (s : U.σ) :
    ∀ y ∈ (w.drawn μ d s).support, w.tables <:+ y.1.tables ∧ y.1.runs = w.runs := by
  intro y hy
  unfold World.drawn at hy
  cases hd : d.sid with
  | none => simp only [hd, early_run_pure] at hy; rw [mem_pure hy]; exact ⟨List.suffix_rfl, rfl⟩
  | some I =>
    simp only [hd] at hy
    split_ifs at hy
    · rw [early_run_pure] at hy; rw [mem_pure hy]; exact ⟨List.suffix_rfl, rfl⟩
    · rw [early_run_map] at hy
      obtain ⟨T, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      rw [mem_pure hy]; exact ⟨List.suffix_cons _ _, rfl⟩
end MoulinMajority.Adaptive
