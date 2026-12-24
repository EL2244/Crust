import MoulinMajority.Adaptive.Counted.Proof.PatchFind
import MoulinMajority.Adaptive.Counted.Proof.TablesBase
/-! # The hand-over at the runs of the party that falls and of its heir -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

theorem heir_made : Made (2 ^ 11) fun c => ∀ E β π [Lends E G k β π] D j S d w (h : Party G), Scope β D j S d w → Heir D j d h →
    Ev E w h seat c (2 ^ 20 + π) :=
  ⟨_, fun E β π _ D j S d w h hw e => by
    have := hw.readFallen.out E; have := hw.readParty.out E; have := hw.readSaid.out E
    have g : Ev (α := Option (Party G)) E w ((d.task.parties \ D).erase j).min (maybe seat) _ _ := inferInstance
    rw [← sdiff_insert, show _ = _ from e] at g
    exact (g.comp (c' := .snd) (m' := 1) fun _ q => ⟨_, _, rfl, q.2, le_rfl⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩
/-- A run after the hand-over in session number no. -/
def handed (D : Finset (Party G)) (j : Party G) (t : Task G) (y : Moved G) (ω : Coins G) (no : ℕ) (b : OnlineRun G) : OnlineRun G :=
  if b.own.1 = no then { b with own := (no, Patch.handOver D j t y ω b.party b.own.2) } else b
theorem count_two {α : Type} (p q r : α → Bool) (h : ∀ x, (p x → r x ∧ ¬ q x) ∧ (q x → r x)) : ∀ l : List α, l.countP p + l.countP q ≤ l.countP r
  | [] => le_rfl
  | x :: l => by have := count_two p q r h l; have := h x; simp only [List.countP_cons]; split_ifs <;> first | omega | tauto
theorem hand_made (H : HandOver k) : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) D j S d w h y ω no wy wω ws wn, n < 2 ^ 300 →
    Scope β D j S d w → Heir D j d h → moved y wy → coinsAt d.task ω wω → state β n s ws → cnt no wn →
    Ev E (pair (pair w (pair wy wω)) (pair ws wn)) { s with runs := s.runs.map (handed D j d.task y ω no) } (state β n) c
      (2 ^ 21 + π + s.runs.countP (fun b => b.own.1 = no ∧ (b.party = j ∨ (d.task.parties \ insert j D).min = some b.party)) * handFee π) := by
  obtain ⟨c, H, sz⟩ := H
  have : Sized c (2 ^ 14) := ⟨sz⟩
  apply Exists.intro; refine ⟨fun E β π _ _ n s D j S d w h y ω no wy wω ws wn lt hw e hy hω hs hn => ?_, ?_⟩
  generalize eV : s.runs.countP _ = V
  have ne : h ≠ j := fun x => by simpa [x] using mem_of_min e
  have le : (numbers (placeOf · = (j, no)) s.runs).length + (numbers (placeOf · = (h, no)) s.runs).length ≤ V := by
    rw [numbers_length (i := fun _ => propDecidable _), numbers_length (i := fun _ => propDecidable _), ← eV]
    exact count_two _ _ _ (fun b => by simp +contextual [placeOf, show _ = _ from e, ne.symm, WithTop.some_eq_coe]) _
  have low : V.size ≤ 300 := Nat.size_le.2 ((eV ▸ List.countP_le_length.trans hs.1.1).trans_lt lt)
  have f₀ : Ev E (pair (pair w (pair wy wω)) (pair ws wn)) () (same w) _ _ := part_of w
  have f₁ : Ev E (pair (pair w (pair wy wω)) (pair ws wn)) s (state β n) _ _ := fetch hs
  have f₂ : Ev E (pair (pair w (pair wy wω)) (pair ws wn)) no cnt _ _ := fetch hn
  have f₃ := f₀.comp fun _ q => (show _ = w from q) ▸ hw.readParty.out E
  have f₄ := f₀.comp fun _ q => (show _ = w from q) ▸ (heir_made k).spec E β π D j S d w h hw e
  have f₅ := ((ev_latesAt (ev s.runs) (codePair (h := f₃) (h' := f₂))).fewer (b := V) (by omega)).revAppend (ev_latesAt (ev s.runs) (codePair (h := f₄) (h' := f₂)))
  have f₆ := ev_mapAt (f := handed D j d.task y ω no) (a := 2 ^ 41 + 5 * π) (fun x y => placeOf x = placeOf y) (f₅.fewer (b := V) (by simpa using le)) (ev s.runs)
    (fun i hi u q => (evCase (use2 (ev s.runs).inRound (ev_snd q) ((lateAt_made k).spec E β π _ s.runs i)) (fun x => evNone.as fun _ p => by rw [x]; exact p)
      fun b wb x p => by
        have : Has _ b wb := ⟨p⟩
        have o : Ev E (pair (pair (pair (pair w (pair wy wω)) (pair ws wn)) u) wb) b.own (Cost.both cnt keep) _ _ := inferInstance
        have i₀ : b.own.1 = no := by
          simp only [List.mem_append, List.mem_reverse, mem_numbers, x, Option.mem_def, Option.some.injEq, exists_eq_left', placeOf, Prod.mk.injEq] at hi
          tauto
        exact (use2 (ev_snd p) (use2 f₀.inRound.inRound (((fetch hy).two ((fetch hω).two ((ev b.party).party.two (ev b.own.2)))).as (e' := (y, ω, b.party, b.own.2))
          (by rintro _ ⟨_, _, rfl, p₀, _, _, rfl, p₁, _, _, rfl, p₂, p₃⟩; exact ⟨p₀, p₁, p₂, p₃⟩))
          fun _ _ a q => (show _ = w from a) ▸ H E β π D j S d w _ _ hw q trivial) ((reown_made G).spec E β b _)).some.as fun _ p => by
            rw [x, Option.map_some, handed, if_pos i₀, ← i₀]; exact p).le (by omega))
    ((lateSet_made k).spec E β π) (fun b => ⟨by unfold handed; split_ifs with x; exacts [Prod.ext rfl x.symm, rfl], rfl⟩) fun i b x hi => by
      simp only [List.mem_append, List.mem_reverse, mem_numbers, x, Option.mem_def, Option.some.injEq, exists_eq_left', placeOf, Prod.mk.injEq, not_or] at hi
      unfold handed; split_ifs with i₀
      · simp only [Patch.handOver, show _ = _ from e, Option.elim, if_neg fun a => hi.1 ⟨a, i₀⟩, if_neg fun a => hi.2 ⟨a, i₀⟩, ite_self, ← i₀]
      · rfl
  refine (ev_state (s := { s with runs := s.runs.map (handed D j d.task y ω no) }) (by simpa using hs.1.1) hs.1.2 f₆ (ev s.tags) (ev s.stored)
    (ev s.reports) (ev s.sessions) (state_flags f₁)).le ?_
  · have := Nat.mul_le_mul_left V (show 5 + V.size + 23 + (2 ^ 41 + 5 * π + (46 * 2 ^ 33 + 2 ^ 13 + π) + V.size + 60) ≤ handFee π by
      unfold handFee; omega)
    rw [Nat.mul_add V (5 + V.size + 23)] at this; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code
