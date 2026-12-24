-- Counterpart under static corruption: `MoulinHelped.Proof.LinkStepTake`.
import Common.Hops.Proof.LawVia
import MoulinHelped.Proof.ByteGa
import MoulinHelped.Adaptive.OnBytes.Proof.ByteFacts
import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepWorld
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {H O Q β : Type} {R : Q → Type}

theorem take_eq [Bad] {a a' : Run G H O Q R β} {tags : List (Tag G)} {ok apart : Party G → Prop} {r : Broadcast G} {p p' p'' : Private G}
    (e : a' = { a with own := a'.own }) (h : Logged a tags ok r p) (ha : ∀ j, j ∉ G.corrupt → ok j → ¬ apart j)
    (h1 : p'.received = p.received ∧ p'.spoiled = p.spoiled) (h2 : p''.received = p.received ∧ p''.spoiled = p.spoiled) :
    a'.take tags apart r p' = a.heard r p'' := by
  rw [e]; unfold Run.heard Run.take
  rcases hw : a.wait with _ | k
  · rfl
  rcases hl : a.log.head? with _ | ⟨s, b⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, h1.1, h1.2, h2.1, h2.2]
  congr 4
  refine filter_congr fun j hj => or_congr_right' fun hb => and_congr_right fun hc => iff_of_false ?_ ?_
  · obtain ⟨u, τ, hτ, v⟩ := h _ hl j hj hb hc
    exact fun x => x.elim (ha j hc u) fun x => x τ hτ v
  · rintro (x | x)
    · exact x
    · refine x (j, a.transcript, fun _ => (if s.spread then p.received false else r.list) j) ?_ ⟨rfl, rfl, rfl⟩
      simp only [List.mem_flatMap, mem_toList, mem_univ, true_and]
      refine ⟨j, ?_⟩
      split_ifs <;> simp
theorem heard_some [Bad] {a : Run G H O Q R β} {r p} (hw : a.wait.isSome) (hl : a.log ≠ []) : (a.heard r p).isSome := by
  unfold Run.heard Run.take
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨x, l, e⟩ := List.exists_cons_of_ne_nil hl
  simp [hk, e]
theorem heard_inr [Bad] {a : Run G H O Q R β} {r p y} (h : a.heard r p = some (.inr y)) : ∃ k ∈ a.wait, ∃ l, y = k r l := by
  unfold Run.heard Run.take at h
  rcases hw : a.wait with _ | k
  · simp [hw] at h
  rcases hl : a.log.head? with _ | ⟨s, b⟩
  · simp [hw, hl] at h
  simp only [hw, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  split_ifs at h
  all_goals
    generalize Finset.min (α := Party G) _ = m at h
    cases m with
    | top => exact ⟨k, rfl, _, (Sum.inr.inj h).symm⟩
    | coe j => cases h

section
variable {Z γ ι : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem fixed_sample' (p : PMF γ) : fixed g (sample p : Prog Z V γ) = p := PMF.bind_pure p
theorem avg_mapM [Zero γ] (p : PMF γ) (l : List ι) : ∀ n, l.length ≤ n → ∀ (F : List γ → ℝ≥0∞) (F' : (Fin n → γ) → ℝ≥0∞),
    (∀ d v, (∀ c < l.length, d.getD c 0 = nth v c) → F d ≤ F' v) →
    avg (fixed g (l.mapM fun _ => (sample p : Prog Z V γ))) F ≤ avg (each n fun _ => p) F' := by
  induction l with
  | nil =>
    intro n _ F F' h
    refine (avg_pure ..).trans_le ((avg_const (each n fun _ => p) _).ge.trans (avg_le_avg fun v _ => h _ v (by simp)))
  | cons x l ih =>
    intro n hn F F' h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [List.mapM_cons, fixed_bind, fixed_sample', avg_bind]
    refine le_of_le_of_eq (avg_le_avg fun y _ => ?_) (avg_bind ..).symm
    rw [fixed_bind, avg_bind]
    refine le_of_le_of_eq ?_ (avg_bind ..).symm
    refine ih n (by simpa using hn) _ _ fun d v hd => ?_
    refine (avg_pure ..).trans_le (le_of_le_of_eq (h _ _ fun c hc => ?_) (avg_pure ..).symm)
    cases c with
    | zero => rfl
    | succ c =>
      have := hd c (by simpa using hc)
      simp only [List.getD_cons_succ, this, nth, Nat.add_lt_add_iff_right]
      split_ifs <;> rfl
end
theorem fixed_wide (g : Oracles) : fixed g drawWideMask = (unif (Fin 4 → Stream)).map wideOf := by
  rw [drawWideMask, fixed_map, fixed_sample', Byte.wide_law]
variable {tabs : Tabs G} {names : ℕ → Party G → Prop} {w w' : World G} {a a' : PrepRun G} {c : ℕ}
theorem settled_le [Bad] (g : Oracles) (hG : G.Ok) (h : WRel names tabs w w') (u : RunRel (realOf tabs) (names c) a a') (hs : a.party ∉ G.corrupt) {I} (hI : a.transcript.sid = some I)
    {y : PreCommit G (PrepResult G)} (hy : Reads a.transcript.task a.party (Outs a.transcript.task a.party) y) (s : State G) {C : Prop} [Decidable C]
    (hC : ∀ κ, y = .done κ → (C ↔ a.transcript.task matches .keygen _)) {F F' : Response G × GameState G → ℝ≥0∞}
    (hF : ∀ x w₁ w₁' s₁, WRel names tabs w₁ w₁' → F (x, w₁, s₁) ≤ F' (x, w₁', s₁)) :
    avg (if C then (unif (Fin 4 → Stream)).map wideOf else .pure 0) (fun v => avg (fixed g (settled (given v) w c a y s)) F) ≤
      avg (fixed g (settled realHooks w' c a' y s)) F' := by
  rcases settle_cases hG h u hs hI hy s with ⟨x, w₁, w₁', r, e⟩ | ⟨κ, e, w₁, w₁', rfl, et, r, he⟩
  · simp only [(e _).1, (e _).2, fixed_pure, avg_pure, avg_const]; exact hF _ _ _ _ r
  · simp only [(he _).1, (he _).2, fixed_map, avg_map]
    by_cases m : a.transcript.task matches .keygen _
    · rw [if_pos ((hC κ rfl).2 m), enter_make e s (by rw [et, after_make]; exact m), fixed_bind, fixed_wide, avg_bind]
      exact avg_le_avg fun v _ => avg_le_avg fun _ _ => hF _ _ _ _ r
    · rw [if_neg fun c => m ((hC κ rfl).1 c), avg_pure, enter_other e s _ (by rw [et, after_make]; exact m)]
      exact avg_le_avg fun _ _ => hF _ _ _ _ r
end MoulinHelped.Adaptive.OnBytes.Linking.Step
