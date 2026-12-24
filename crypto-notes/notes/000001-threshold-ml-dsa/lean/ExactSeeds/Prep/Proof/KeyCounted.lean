import ExactSeeds.Prep.Proof.KeyRealTop
import Common.Tools.Calls
/-! # The simulator of key generation asks for few draws -/
noncomputable section
namespace ExactSeeds.Prep.Key.Sim
open Classical Finset Function KeyBatch
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open Prep.Proof.Sim (Tame mean_pi_split pi_mem pi_unif pick_plus known_pick pick_pick streams_eq values_hand note_self put_cases)
open ExactSeeds.Proof.Batch (leaves_any mean_kernel)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {c g : ℕ} {K : Key.Link G c g} {X : G.Profile} {L : Key.Reading G} {A : Rho → Mat}
  {M : G.Program → G.Matching}
/-- The calls of draw. -/
def draws : Ask G → Bool := fun | .draw _ => true | _ => false
theorem via_none {α : Type} (p : Prog G.Hash (Hash.Ans G) α) :
    (p.via fun z => call (R := Ask.Ans) (Ask.hash (G := G) z)).Calls draws 0 := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
theorem plays_none (s x s') : (plays (G := G) M s x s').Calls draws 0 := by
  rw [plays_eq]
  refine (via_none _).bind_le (b := 0) (fun r => Prog.Calls.bind_le (a := 0) (b := 0) ?_ (fun _ => trivial) le_rfl) le_rfl
  unfold hand
  split
  exacts [.ite trivial (.call_zero rfl _), .call_zero rfl _, trivial]
theorem mends_none (s rid) (y : Page G c g) : (mends K s rid y).Calls draws 0 := by
  refine (Prog.Calls.call_zero (x := Ask.spoil rid) rfl 0).bind_le (b := 0) (fun r => ?_) le_rfl
  rcases r with _ | ⟨_, _, _⟩
  exacts [trivial, fun _ _ => trivial]
theorem asks_calls (rid) (y : Page G c g) : (asks rid y).Calls draws 1 ∧ (y.seen ≠ none → (asks rid y).Calls draws 0) :=
  ⟨.ite (Prog.Calls.call_one _).map trivial, fun h => by rw [asks, if_neg h]; trivial⟩
theorem unspoiled_calls (s rid x) (y : Page G c g) {n} (h : (asks rid y).Calls draws n) : (unspoiled K M s rid x y).Calls draws n := by
  unfold unspoiled
  split
  · dsimp only
    split_ifs
    exacts [h.bind_le (b := 0) (fun _ => trivial) le_rfl, trivial]
  · refine .ite (h.bind_le (b := 0) (fun y => .ite ?_ (Prog.Calls.call_zero rfl _).map) le_rfl) (Prog.Calls.call_zero rfl _).map
    exact (Prog.Calls.call_zero rfl 0).bind_le (b := 0) (fun _ => trivial) le_rfl
  · exact (plays_none ..).map.mono (Nat.zero_le _)
theorem simulator_calls (x : G.Adv) (book : Book G c g) {n} (h : ∀ s rid y, (unspoiled K M s rid x y).Calls draws n) :
    (simulator K M x book).Calls draws n := by
  by_cases hx : Prep.Proof.Sim.Plays x
  · rw [simulator_eq hx]
    refine (Prog.Calls.call_zero (x := Ask.look) rfl 0).bind_le (b := n) (fun s => ?_) (Nat.zero_add n).le
    unfold body
    split
    · exact (plays_none ..).map.mono (Nat.zero_le _)
    refine Prog.Calls.bind_le (a := 0) (b := n) ?_ (fun y => Prog.Calls.bind_le (a := 0) (b := n) (.ite (mends_none ..) trivial)
      (fun y => Prog.Calls.bind_le (a := n) (b := 0) (.ite (h ..) ((plays_none ..).map.mono (Nat.zero_le _))) (fun r =>
        Prog.Calls.bind_le (a := 0) (b := 0) (.ite (mends_none ..) trivial) (fun _ => trivial) le_rfl) le_rfl) (Nat.zero_add n).le)
      (Nat.zero_add n).le
    cases book _
    exacts [fun _ => trivial, trivial]
  · cases x
    all_goals first | exact (hx trivial).elim | exact (Prog.Calls.call_zero rfl _).map
theorem _root_.ExactSeeds.Prep.Proof.keyCounted : Counted := fun G _ M c g K x book => by
  refine ⟨simulator_calls x book fun s rid y => unspoiled_calls s rid x y (asks_calls rid y).1,
    fun h => simulator_calls x book fun s rid y => ?_, fun s rid y h => unspoiled_calls s rid x y ((asks_calls rid y).2 h),
    fun s rid places y h => ?_⟩
  · unfold unspoiled
    split
    exacts [h.elim, h.elim, (plays_none ..).map]
  · simp only [unspoiled]
    rw [if_neg fun ⟨p, _, a, _, b⟩ => (h p a.1).not_ge b]
    trivial
end ExactSeeds.Prep.Key.Sim
