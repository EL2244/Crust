import KeyMoves.Bytes.Witness.LifeReal
import KeyMoves.Bytes.Witness.LifeIdeal
import KeyMoves.Bytes.Witness.LifeFaults
import KeyMoves.Bytes.Witness.Chance
import KeyMoves.Bytes.Witness.Met

/-! # An honest course on bytes can occur in both games

The environment `course` reads its answers only. It runs two committees of four through a whole set-up with Admit, a birth, genesis, a bare load, reads of the
signer, a resharing, a repair, two more set-ups, a bare and two padded loads, claims, three erasures, disputes, a complaint and a disclosure. It returns a true
result only if each step passes, each planned refusal comes and each read gives the key.

* `course_passes`: a true result has a positive chance in the real and in the ideal game.
* `course_stands`: with a positive chance the premises of `NotLost` hold at the end, after three erasures.
* `loss_occurs`: under the toy KEM, which hides nothing, the event of `NotLost` has a positive chance.
* `course_met`: these environments make at most 4,096 short moves and meet all premises, and the terms that are no advantages sum to less than `2 ^ -24`.

Each run is checked on one choice of keys, coins and tables. So the chances are shown to be positive, and no more. The line of the network follows the steps. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
open KeyMoves.Witness (T₀ rings)

def course : @Network T₀ Prop := fun P => (· = some (some true)) <$> clip 7 (life P).go 4096
def courseEnd : @Network T₀ Unit := fun P => (fun _ => ()) <$> clip 7 (life P).go 4096
def robbery : @Network T₀ Unit := fun P => (fun _ => ()) <$> clip 7 (robbed P).go 4096
theorem course_short (P : Public) : Short 7 (course P) 4096 ∧ Short 7 (courseEnd P) 4096 ∧ Short 7 (robbery P) 4096 :=
  ⟨(clip_short ..).map _, (clip_short ..).map _, (clip_short ..).map _⟩

theorem course_met : let e : ℝ := 2 / 2305843009213693951; let m := 4096
    (Premises F₀ (picks F₀) course e e tiny (1 / 2 ^ 256) (m * 7695) (m * 15) (m * 2 ^ 19) m m m ∧
      rest F₀ (1 / 2 ^ 256) (m * 7695) (m * 15) (m * 2 ^ 19) + (m * 128 ^ 2 * e + m * e + m * tiny) < 1 / 2 ^ 24) ∧
    ∀ A ∈ [courseEnd, robbery], Counted (lostCode (F := F₀) (picks F₀) A) (m * 7695) (m * 15) ∧ ∀ P, Weighs Move.weight (A P) (m * 2 ^ 19) := by
  have lost (A) (h) := small_met_lost 7 (by decide) 16 (by decide) false false 4096 (by decide) A h
  refine ⟨small_met 7 (by decide) 16 (by decide) false false 4096 (by decide) _ fun P => (course_short P).1, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩
  exacts [let h := lost _ fun P => (course_short P).2.1; ⟨h.2.1, h.2.2.1⟩, let h := lost _ fun P => (course_short P).2.2; ⟨h.2.1, h.2.2.1⟩]

theorem keys_mem (a p) : keysAt a p ∈ pairs.support := mem_pairs.2 rfl
theorem sign_mem (p d) : sign₀ p d ∈ (signOf (F := F₀) (keysAt 2000) p d).support := by
  unfold sign₀ signOf
  by_cases h : p < 7
  · rw [if_pos h, dif_pos (show p < F₀.n from h)]; exact (PMF.mem_support_pure_iff ..).2 rfl
  · rw [if_neg h, dif_neg (show ¬ p < F₀.n from h)]; exact (PMF.mem_support_pure_iff ..).2 rfl
theorem kem_eq : kemOf (F := F₀) (keysAt 1000) coins₀ = kem₀ := by funext a; cases a <;> rfl
variable {α β : Type} {B : Public → Prog (@Move T₀) (fun _ => @Answer T₀) α} {m : ℕ}
/-- What holds at the end of a run on the chosen oracles has a positive chance. -/
theorem real_of_end (f : Option α → β) (W : Public → β × State (On T₀) × (ℕ → T₀.V) → Prop) (h : ∃ r ∈ realEnd rings (B P₀) m, W P₀ (f r.1, r.2)) :
    0 < realChance (F := F₀) fun P => W P <$> (f <$> clip 7 (B P) m).serve (world (step P (picks F₀ P))) ({}, 0) := by
  obtain ⟨y, a, w⟩ := h
  obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 ((realEnd_eq ..).symm.trans a)
  refine real_pos (coins := coins₀) (t := table₀ rings) (keys_mem 1000) (keys_mem 2000) sign_mem ⟨(W P₀ (f r.1.1, r.1.2), r.2), ?_, w⟩
  rw [Option.mem_def, Fixed.run_map, serve_map, Fixed.run_map, kem_eq]
  exact congrArg (Option.map _ <| Option.map _ ·) e
theorem course_passes : 0 < realChance (realCode (F := F₀) (picks F₀) course) ∧ 0 < idealChance (idealCode (F := F₀) (picks F₀) course) := by
  refine ⟨real_of_end _ (fun _ => Prod.fst) (life_real.imp fun _ h => ⟨h.1, h.2.1⟩), ?_⟩
  obtain ⟨r, e, w⟩ := Option.map_eq_some_iff.1 ((idealEnd_eq ..).symm.trans life_ideal)
  refine ideal_pos (coins := coins₀) (t := table₀ rings) (keys_mem 1000) (keys_mem 2000) (fun _ => rfl) sign_mem ⟨(r.1.1 = some (some true), r.2), ?_, w⟩
  rw [Option.mem_def, idealCode, course, Fixed.run_map, serve_map, Fixed.run_map, kem_eq]
  exact congrArg (Option.map _ <| Option.map _ ·) e
theorem course_stands : 0 < realChance (F := F₀) fun P => (fun r => ∃ σ G, Standing F₀ P r.2.1 σ G ∧ r.2.1.past.triggers.length = 3) <$>
    (courseEnd P).serve (world (step P (picks F₀ P))) ({}, 0) :=
  real_of_end _ (fun P r => ∃ σ G, Standing F₀ P r.2.1 σ G ∧ r.2.1.past.triggers.length = 3)
    (life_real.imp fun _ h => ⟨h.1, _, h.2.2.imp fun _ g => g.2⟩)
theorem loss_occurs : 0 < realChance (lostCode (F := F₀) (picks F₀) robbery) := by
  rw [funext fun P => lostCode_eq F₀ P (picks F₀) robbery]
  exact real_of_end _ (fun P r => ∃ σ G, Standing F₀ P r.2.1 σ G ∧ ¬ Kept F₀ P r.2.1 σ G)
    (robbed_real.imp fun _ h => ⟨h.1, _, h.2.imp fun _ g => ⟨g.2.1, not_kept _ _ _ _ _ g.2.2⟩⟩)

end KeyMoves.Bytes.Witness
