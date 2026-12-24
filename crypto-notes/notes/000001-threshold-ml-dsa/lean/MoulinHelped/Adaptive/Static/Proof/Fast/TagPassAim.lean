-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagPassAim`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPassLaw
import MoulinHelped.Adaptive.Static.Proof.Fast.UpFirstAlg
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open scoped ENNReal
attribute [local irreducible] Check.instFintypeF4 instFintypeF8
variable {G : Setup} {s : State G} {Γ : Ghost G} {w : World G} {a : PrepRun G} {κ : PrepResult G}

theorem mean_trade {U V : Type} [Fintype U] [AddCommGroup U] [AddCommGroup V] (f : U →+ V) (p : V →+ V) (e : Loc →+ V) {In : V → Prop}
    (hf : ∀ v, In v ↔ ∃ u, f u = v) (h1 : ∀ v x, In v → In (p v + e x)) (h2 : ∀ v, In v → ∃ x, p v + e x = v)
    (q : Loc → V) (hq : ∀ x, In (q x)) (F : V → ℝ≥0∞) :
    avg (unif U) (fun u => F (f u)) = avg (unif Loc) fun x => avg (unif U) fun u => F (p (f u + q x) + e x) := by
  have sh (x) : avg (unif U) (fun u => F (p (f u + q x) + e x)) = avg (unif U) fun u => F (p (f u) + e x) := by
    obtain ⟨u₀, h⟩ := (hf _).1 (hq x)
    rw [← h]
    simpa only [map_add] using Up.mean_unif_add u₀ fun u => F (p (f u) + e x)
  simp only [sh]
  rw [← Up.mean_unif_prod fun y : Loc × U => F (p (f y.2) + e y.1)]
  refine mean_alike (f' := fun y : Loc × U => p (f y.2) + e y.1) (map_add f) (fun x y => ?_) (fun u => ?_) (fun y => ?_) F
  · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  · obtain ⟨x, h⟩ := h2 _ ((hf _).2 ⟨u, rfl⟩); exact ⟨(x, u), h⟩
  · exact (hf _).1 (h1 _ _ ((hf _).2 ⟨_, rfl⟩))
def cutA (m : ℕ) (n : ℕ × ℕ) : (Fin m → Twin) →+ Vals := (cutL n).toAddMonoidHom.comp (nthA m)
theorem cutA_range {m : ℕ} {n : ℕ × ℕ} (h1 : n.1 ≤ m) (h2 : n.2 ≤ m) (v : Vals) : cut n v = v ↔ ∃ u, cutA m n u = v :=
  ⟨fun h => ⟨upTo m v, (cut_upTo h1 h2 v).trans h⟩, fun ⟨_, h⟩ => h ▸ (cut_cut ..).trans (by rw [min_self, min_self]; rfl)⟩
theorem aimed_add (t : Task G) (tot A B : OutputShares) (j : Party G) : shiftTo t tot (A + B) j = shiftTo t tot A j + shiftTo t 0 B j := by
  funext x
  cases t <;> cases x <;> simp only [shiftTo, Pi.add_apply, Pi.zero_apply, sub_zero, ← smul_add, add_sub_right_comm]
  split_ifs <;> simp only [add_zero]
theorem padOn_add (S : Finset (Party G)) (π c : Table G) (j : Party G) : padOn S (π + c) j = padOn S π j + padOn S c j := by
  unfold padOn padOver
  split_ifs
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [Pi.add_apply, nth_add_fun]; split_ifs <;> abel
  · exact (add_zero _).symm
theorem padOn_none (S : Finset (Party G)) (j : Party G) : padOn S 0 j = 0 := by
  have := padOn_add S 0 0 j
  rw [show (0 : Table G) + 0 = 0 from funext₂ fun _ _ => add_zero _] at this; exact left_eq_add.1 this
def gained (w : World G) (d : Transcript G) (B : OutputShares) (c : Table G) (j : Party G) : OutputShares := shiftTo d.task 0 B j + Pi.single .pad (padOn (w.pads d j) c j)
theorem added_add (A B : OutputShares) (π c : Table G) : w.added a κ (A + B) (π + c) = w.added a κ A π + gained w a.transcript B c := by
  funext j
  show shiftTo _ _ _ j + Pi.single .pad (padOn _ _ j) = shiftTo _ _ _ j + Pi.single .pad (padOn _ _ j) + _
  rw [aimed_add, padOn_add, Pi.single_add, gained]; abel
def coinAim (t : Task G) (ε : Vals) : OutputShares := match t with
  | .keygen _ => Pi.single .tagTest ε | .reshare .. => Pi.single .keyMask (cat (5912, 2608) 0 ε) | _ => 0
theorem gained_coin (ε : Vals) : gained w a.transcript (coinAim a.transcript.task ε) 0 = bump a.transcript.task ε := by
  funext j x
  rw [gained, padOn_none, Pi.single_zero, add_zero]
  cases a.transcript.task <;> cases x <;> simp [shiftTo, coinAim, bump, Task.committee]
def coinRow (t : Task G) (st : Prop) (e : Elt) : Vals := if st then 0 else row (Pi.single (match t with | .reshare .. => 7 | _ => 6) e)
theorem coupling_of {μ : PMF OutputShares} {st mk mk' : Prop} (B : OutputShares → Loc → OutputShares) (c : OutputShares → Loc → Table G)
    (real : ∀ (z : Loc) (F : OutputShares → ℝ≥0∞), avg μ F = avg (unif Loc) fun x => avg μ fun y =>
      F (a.transcript.task.untagged y + coinAim a.transcript.task (coinRow a.transcript.task st (x 5)) + B y (trim mk' (mix mk z x))))
    (ideal : ∀ (e : Elt) (F : OutputShares → ℝ≥0∞), avg μ (fun y => F (a.transcript.task.untagged y)) =
      avg μ fun y => F (a.transcript.task.untagged y + coinAim a.transcript.task (coinRow a.transcript.task st e))) :
    Coupling μ (w.added a κ) a.transcript.task.untagged (coinOf a.transcript.task st) mk mk' fun y x => gained w a.transcript (B y x) (c y x) := by
  have coin (A π e) : w.added a κ (A + coinAim a.transcript.task (coinRow a.transcript.task st e)) π = w.added a κ A π + coinOf a.transcript.task st e := by
    conv_lhs => rw [show π = π + 0 from funext₂ fun _ _ => (add_zero _).symm]
    rw [added_add, gained_coin]; rfl
  refine ⟨fun z Ψ => (real z _).trans (Up.mean_congr _ fun x _ => Up.mean_congr _ fun y _ => ?_),
    fun e Ψ => (ideal e fun y => avg (unif (Table G)) fun π => Ψ (w.added a κ y π)).trans (by simp only [coin])⟩
  simp only [← coin, ← added_add]
  exact (Up.mean_unif_add _ fun π => Ψ (w.added a κ _ π)).symm
theorem couples_batch {S key K} (ht : a.transcript.task = .batch S key K) (μ : PMF OutputShares) : Couples s Γ w a κ μ := by
  have un : a.transcript.task.untagged = id := by rw [ht]; rfl
  have co (e) : coinOf a.transcript.task False e = 0 := by rw [ht]; rfl
  refine ⟨False, 0, 0, 0, ⟨fun z Ψ => ?_, fun e Ψ => ?_⟩, fun y _ π => ?_⟩
  · simp only [un, co, id, Pi.zero_apply, add_zero, Up.mean_const]
  · simp only [co, add_zero]
  · have T : ¬ Tests (fresh w (w.due a κ s) (w.added a κ (a.transcript.task.untagged y) π)) := by
      rw [Tests, fresh_t, ht, not_not]; rcases K with ⟨_, _ | _, _, _⟩ <;> rfl
    exact ⟨fun h => absurd h T, (if_neg T).mpr rfl⟩
end MoulinHelped.Adaptive.Tags
