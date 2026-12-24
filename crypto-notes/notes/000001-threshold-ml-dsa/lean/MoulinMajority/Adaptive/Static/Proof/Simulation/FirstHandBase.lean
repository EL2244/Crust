-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FirstHandBase`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.FirstBase
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkBase
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Up
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w₀ w : World G} {s : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}

theorem first_facts (firsts : Firsts) (hG : G.Ok) (W : Well w₀ g s ds) (ps : w₀.Passing s.takes w a κ I)
    (hn : w₀.committed.lookup I = none) : a.transcript.task.Ok ∧ (w.due a κ s).base.sid = some I ∧ (∃ n ∈ w.index a.transcript, n < G.maxRuns) ∧
      w.committed.countP (·.1.1.cap.1 = a.transcript.task.cap.1) < a.transcript.task.cap.2 := by
  have sane := ps.sane
  rw [hn, if_neg (by simp)] at sane
  have owes : w.Owes ds := by
    unfold World.Owes; rw [ps.grows.passed]
    exact W.owes.imp fun D y h => ⟨h.1, ps.grows.pays D h.2⟩
  obtain ⟨h1, -, h3, h4, -⟩ := firsts G w ds a κ I s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
  obtain ⟨y, hy, hr, pay⟩ := (h1 0).get (List.getElem?_concat_length ..)
  rw [owes.length, World.with, List.getElem?_concat_length] at hy
  obtain rfl := Option.some.inj hy
  exact ⟨pay.ok, hr, h3, h4⟩
theorem fill_sub (t : Task G) (j : Party G) (k k' : Vals) (o v v' : OutputShares) :
    fill t j (k - k') (o + v') = fill t j k (o + v) - fill t j k' (v - v') := by
  funext x
  cases t with
  | keygen => show _ = (o + v) x - (v - v') x; simp only [fill, Pi.add_apply, Pi.sub_apply]; abel
  | batch =>
    by_cases e : x = .key
    · subst e; simp only [fill, Pi.sub_apply, update_self]
    · simp only [fill, Pi.sub_apply, update_of_ne e, Pi.add_apply]; abel
  | reshare S =>
    by_cases e : j ∈ S
    · cases x <;> simp only [fill, e, not_true_eq_false, if_false, Pi.sub_apply, Pi.add_apply, sub_zero] <;> abel
    · by_cases e' : x = .keyMask <;> simp only [fill, e, e', not_false_eq_true, if_true, if_false, Pi.sub_apply, Pi.add_apply, sub_zero]
      abel
theorem mean_lift {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B] (δ : B → B) (c : B → A)
    (hδ : ∀ u u', δ (u + δ u') = δ u) (hc : ∀ u u', c (u + δ u') = c u) (Φ : B → A → ℝ≥0∞) :
    avg (unif B) (fun u => avg (unif A) fun π => Φ u π) = avg (unif (A × B)) fun x => Φ (x.2 + δ x.2) (x.1 + c x.2) := by
  rw [Up.mean_comm, ← Up.mean_unif_prod fun x : A × B => Φ x.2 x.1]
  exact (mean_shear (fun x : A × B => (c x.2, δ x.2)) (fun x y => Prod.ext (hc _ _) (hδ _ _)) _).symm
def toFin (n : ℕ) (x : Vals) : Fin n → Twin := fun k => x k
theorem cut_nth_add {n : ℕ} {m : ℕ × ℕ} (h1 : m.1 ≤ n) (h2 : m.2 ≤ n) (u : Fin n → Twin) (x : Vals) :
    cut m (nth (u + toFin n x)) - cut m (nth u) = cut m x := by
  funext k
  refine Prod.ext ?_ ?_ <;> simp only [cut, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub] <;> split_ifs with c
  · rw [nth_eq, nth_eq, dif_pos (c.trans_le h1), dif_pos (c.trans_le h1)]; exact add_sub_cancel_left ..
  · exact sub_zero _
  · rw [nth_eq, nth_eq, dif_pos (c.trans_le h2), dif_pos (c.trans_le h2)]; exact add_sub_cancel_left ..
  · exact sub_zero _
theorem cut_big {m : ℕ × ℕ} (h1 : m.1 ≤ 2 ^ 21) (h2 : m.2 ≤ 2 ^ 21) (x : Vals) : cut m (cut (2 ^ 21, 2 ^ 21) x) = cut m x := by
  rw [cut_cut, min_eq_left h1, min_eq_left h2]
theorem sum_leads (hG : G.Ok) {t : Task G} (ht : t.Ok) (x : Vals) : ∑ j ∈ t.parties \ G.corrupt, (if t.IsLeader j then x else 0) = x := by
  obtain ⟨h, hh⟩ := leads_exists hG ht
  rw [sum_eq_single h (fun j _ e => if_neg fun c => e (leads_unique c hh)) fun c => absurd (leads_mem hG ht hh).1 c, if_pos hh]
theorem sum_split (hG : G.Ok) {t : Task G} (ht : t.Ok) {D : Finset (Party G)} (hD : D ⊆ t.parties) (hf : t.f + 1 ≤ #D) (c : Twin) (x : Vals) :
    ∑ j ∈ t.parties \ G.corrupt, c • ((if t.IsLeader j then x else 0) - weightIn D j • vanishing t.committee j • x) = 0 := by
  rw [← smul_sum, sum_sub_distrib, sum_leads hG ht]
  simp only [smul_smul]
  rw [← sum_smul, sum_weightIn_Z hG ht hD hf, one_smul, sub_self, smul_zero]
end MoulinMajority.Adaptive.Up
