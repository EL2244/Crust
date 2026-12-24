import RobustTables.Proof.Both.Rows
import RobustTables.Proof.Run.Points

/-! # The account of a run: if all accounts hold on one view with honest replies, the entries sum to zero -/
noncomputable section
namespace RobustTables.Rowing
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Firm.Course
open RobustTools (Checks Wording word holding)
open RobustTables.Run.Points (words_zero frame_crew)
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}
  {w : (J.R.words C).Table} {G : J.R.Ground} {b : Name} {ε : ℝ} {u : J.R.Sight} {m : p.Party → J.R.Msg}

theorem trueAt_last (g : J.R.Dg) (y) : Sight.TrueAt U.1 G b { u with last := g } y ↔ u.TrueAt U.1 G b y := by
  have e (j) : Sight.terms U.1 G b j { u with last := g } = u.terms U.1 G b j := by
    have f (l n) : Sight.folded U.1 G b j { u with last := g } l n = u.folded U.1 G b j l n :=
      Passes.folded_congr (v := { u with last := g }) (u := u) (fun _ _ => rfl) j l
    unfold Sight.terms
    simp only [f]
  cases y <;> simp only [Sight.TrueAt, e] <;> rfl
variable (sent : ∀ j ∈ X.crew b, ∀ x, j ∈ (u.frame b x).P → m j x = Wording.real w (u.sending C U.1 G b j) x)
include sent
/-- Words drop out of a sum at an unpacked place. -/
theorem sum_loose {x} (h : (u.frame b (.inr x)).P ≠ ∅) : ∑ j ∈ X.crew b, m j (.inr x) = ∑ j ∈ X.crew b, u.terms U.1 G b j (.inr x) := by
  have crew := frame_crew h
  have σ : (u.frame b (.inr x)).σ = {default} := by cases x <;> rfl
  rw [sum_congr rfl fun j hj => (sent j hj _ (crew ▸ hj)).trans (sent_loose (crew ▸ hj)), sum_add_distrib, crew, σ,
    words_zero _ (card_pos.2 (nonempty_iff_ne_empty.2 (crew ▸ h))), add_zero]
/-- A reply that true messages decode or add to is true. -/
theorem trueAt_of (hX : X.Ok ε) (ok : J.R.Ok) {y} (due : u.Takes b y) (adds : Adds b u m y) : u.TrueAt U.1 G b y := by
  obtain ⟨j₀, h₀⟩ := card_pos.1 (show 0 < #(X.crew b) by have := Passes.wide hX U.2 (b := b); omega)
  cases y with
  | first e K =>
    intro a ha c
    have crew : (u.frame b (.inl (J.R.group a, c))).P = X.crew b := if_pos ⟨due.1, ((ok.layout b).2 a ha).2.1⟩
    have := Passes.decode_first (u := u) (G := G) hX.rings ok.twice (ok.layout b) U.2 j₀ ha c
      (mixed (holding p.f C) (w u.label (.inl (J.R.group a, c))) (G.known.words u.label (.inl (J.R.group a, c))))
    have same : J.R.slots₁.decode (X.crew b) (fun j => m j (.inl (J.R.group a, c))) (J.R.slotOf a) =
        J.R.slots₁.decode (X.crew b) (fun j => u.terms U.1 G b j (.inl (J.R.group a, c))) (J.R.slotOf a) := by
      rw [Passes.true_first hX.rings ok.twice (ok.layout b) U.2 j₀ ha, ← this]
      refine sum_congr rfl fun j hj => congrArg _ ?_
      beta_reduce
      rw [sent j hj _ (crew ▸ hj), sent_packed (crew ▸ hj), crew]; rfl
    have back (y : Short) : X.R.pr₁ (X.R.up₁ y) = y := by simpa [hX.rings.linear.2.1] using hX.rings.linear.1 y 1
    rw [adds a ha c, same, Passes.true_first hX.rings ok.twice (ok.layout b) U.2 j₀ ha, back]
  | level g => exact fun i hi => (adds i hi).trans (sum_loose sent hi)
  | opened x =>
    refine fun s hs => (adds s hs).trans (sum_loose sent ?_)
    rw [show (u.frame b (.inr (.inr s))).P = X.crew b from if_pos ⟨due.1, hs⟩]
    exact ne_empty_of_mem h₀
end RobustTables.Rowing

namespace RobustTables
open Rowing Finset Firm Firm.Joint
/-- **Under an honest coordinator, entries that do not sum to zero leave a false or missing account.** -/
theorem runCleared : RunCleared := by
  intro p X J _ _ C U ε W G b u d m e h y fine ok ties hand len v adds sound
  have true' (j) (hj : j ∈ X.crew b) : Faithful U W.2.words W.2.tally G b j ⟨u, (List.range u.said.length).map fun n => (v n, m n j), some (e j)⟩ := by
    have reads := hand j .word ▸ reads_hand (U := U) (j := j) fine.ok ok ties.1 ties.2.1 ties.2.2.1 ties.2.2.2
    exact ((holds_run reads ok fine.ok _ _).1 ((sound_word _ _ _).1 (sound j hj))).2
  have all : u.AllTrue U.1 G b := fun n hn => by
    have due := (adds n hn).1
    have := trueAt_of (u := v n) (m := m n) (fun j hj => (true' j hj).1 (v n, m n j) (List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩)) fine.ok ok.course due
      (adds n hn).2
    refine ⟨?_, (trueAt_last (u := { u with said := u.said.take n }) (d n) _).1 this⟩
    generalize u.said[n].1 = y at due
    cases y <;> exact due
  rw [sum_congr rfl fun j hj => ((true' j hj).2 (e j) rfl).trans entered_eq]
  dsimp only
  exact (runPasses p X J.R C U ε G b u fine ok.course).2 len all _ _
end RobustTables
