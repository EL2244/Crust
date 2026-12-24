import MoulinMajority.Adaptive.Proof.MoreEarly
import MoulinMajority.Adaptive.Proof.MoreStories
/-! # One more party from the matching of runs -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {ω ω' : ℕ → Coins G} {tot : ℕ → OutputShares}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}

/-- The states of the machines beside the ideal signer. -/
abbrev Spot' (G : Setup) := ((Stand G × Notes G) × Bool) × List KeyState
theorem patches_keep (L : List ℕ) (y : Stand G × Notes G) :
    (L.foldl (Stand.patchAt D j) y).1.falls = y.1.falls ∧ (L.foldl (Stand.patchAt D j) y).1.w.committed = y.1.w.committed := by
  induction L generalizing y with
  | nil => exact ⟨rfl, rfl⟩
  | cons no L ih =>
    refine ⟨(ih _).1.trans (Stand.patchAt_falls y no), (ih _).2.trans ?_⟩
    rcases Stand.patchAt_form (D := D) (j := j) y no with e | ⟨k, ω, s, e⟩ <;> rw [e]
    rfl
/-- A move keeps the flag and the falls, or adds one party that has not fallen. -/
theorem machine_falls {x : Act G} {r : x.Reply} {y y₁ : (Stand G × Notes G) × Bool} (h : Goes (box G g) (machine ω D x y) l τ (r, y₁) l₁) :
    (y.2 = true → y₁.2 = true) ∧ (y₁.1.1.falls = y.1.1.falls ∨ ∃ i, x = .fall i ∧ i ∉ y.1.1.falls ∧ y₁.1.1.falls = y.1.1.falls ++ [i]) := by
  obtain ⟨a, go, e⟩ := goes_map.1 h
  clear h
  cases e
  refine ⟨fun e => by simp [e], ?_⟩
  cases x with
  | move x =>
    obtain ⟨⟨⟨r, z₁⟩, n₁⟩, h, rfl⟩ := goes_map.1 go
    exact .inl h.steps.1
  | fall i =>
    obtain ⟨-, rfl, -⟩ := goes_pure.1 go
    by_cases may : y.1.1.May i
    · refine .inr ⟨i, rfl, fun m => may.1 (List.mem_toFinset.2 m), ?_⟩
      simp only [if_pos may]
      split_ifs
      · rfl
      · exact congrArg (· ++ [i]) (patches_keep _ _).1
    · exact .inl (by simp only [if_neg may])
theorem val_pure {α : Type} {x : Act G} {r : x.Reply} {y y₁ : (Stand G × Notes G) × Bool} (fin : α → Spot' G → ℝ≥0∞) (k : x.Reply → Prog (Act G) Act.Reply α)
    (e : machine ω D x y = pure (r, y₁)) : Hop.val (beside (box G g) (machine ω D)) fin (.ask x k) (y, l) =
      Hop.val (beside (box G g) (machine ω D)) fin (k r) (y₁, l) := by
  rw [val_beside, e]; exact avg_pure _ _
theorem calm {z z' : Stand G} (e : z'.w.committed.length ≤ z.w.committed.length) : ¬ z.Spoils z' := fun h => h.1.not_ge e
theorem fall_told (hj : j ∈ D) (may : z.May j) (b : Bool) :
    machine ω D (.fall j) ((z, n), b) = pure (some (z.history j), (z.without j, n), b) := by
  have : ¬ z.Spoils (z.without j) := calm le_rfl
  simp only [machine, told, Sim.answer, if_pos may, if_pos hj, map_pure, this, decide_false, Bool.or_false]
theorem fall_refused (may : ¬ z.May j) (b : Bool) : machine ω D (.fall j) ((z, n), b) = pure (none, (z, n), b) := by
  have : ¬ z.Spoils z := calm le_rfl
  simp only [machine, told, Sim.answer, if_neg may, map_pure, this, decide_false, Bool.or_false]
theorem fall_patched (hj : j ∉ P) (may : z'.May j) (all : z'.fallen = P) (e : patch P j (z', n') = (z, n)) (b : Bool) :
    machine ω P (.fall j) ((z', n'), b) = pure (some (z.history j), (z.without j, n), b) := by
  have : ¬ z'.Spoils (z.without j) := calm (by
    have := (patches_keep (D := P) (j := j) (List.range z'.w.committed.length) (z', n')).2
    rw [show List.foldl _ _ _ = (z, n) from e] at this
    exact (congrArg List.length this).le)
  have e' : (List.range z'.w.committed.length).foldl (Stand.patchAt (z'.fallen ∪ P) j) (z', n') = (z, n) := by rw [all, union_self]; exact e
  simp only [machine, told, Sim.answer, if_pos may, if_neg hj, map_pure, e', this, decide_false, Bool.or_false]

variable (P j) in
/-- The flag is set, or no later falls make j the next after P. -/
def Lost (y : Spot' G) : Prop := y.1.2 = true ∨ y.1.1.1.falls.Nodup ∧ ∀ m, (y.1.1.1.falls ++ m).Nodup → ¬ Next P j (y.1.1.1.falls ++ m)
variable (g P j) in
/-- The payoff on the event. -/
def pay (o : Win) (y : Spot' G) : ℝ≥0∞ := if (shape y).2 = false ∧ Next P j (shape y).1.1.falls then simWin g o (shape y).1 else 0
theorem nodup_snoc {L : List (Party G)} {i : Party G} (h : L.Nodup) (hi : i ∉ L) : (L ++ [i]).Nodup :=
  List.nodup_append.2 ⟨h, List.nodup_singleton _, fun a ha b hb ab => hi (by rw [← List.mem_singleton.1 hb, ← ab]; exact ha)⟩
theorem Lost.val {y : Spot' G} (h : Lost P j y) (A : Prog (Act G) Act.Reply Win) : Hop.val (beside (box G g) (machine ω D)) (pay g P j) A y = 0 := by
  refine val_dead (Dead := Lost P j) machine_noDraw (fun x y τ r s l h go => ?_) (fun o y h => if_neg fun ⟨e, next⟩ => ?_) A h
  · obtain ⟨flag, falls⟩ := machine_falls go
    refine h.imp flag fun ⟨nd, no⟩ => ?_
    rcases falls with e | ⟨i, -, hi, e⟩ <;> simp only [e]
    · exact ⟨nd, no⟩
    · exact ⟨nodup_snoc nd hi, fun m hm => by rw [List.append_assoc] at hm ⊢; exact no _ hm⟩
  · rcases h with h | ⟨nd, no⟩
    · exact Bool.false_ne_true (e.symm.trans h)
    · exact no [] (by simpa using nd) (by rw [List.append_nil]; exact next)
theorem next_at {L m : List (Party G)} (nd : (L ++ [j] ++ m).Nodup) (h : Next P j (L ++ [j] ++ m)) : L.toFinset = P := by
  have e : (L ++ [j] ++ m)[L.length]? = some j := by simp
  obtain ⟨lt, e₁⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨lt', e₂⟩ := List.getElem?_eq_some_iff.1 h.2
  have : #P = L.length := (List.Nodup.getElem_inj_iff nd).1 (e₂.trans e₁.symm)
  rw [← h.1, this, List.append_assoc, List.take_left']; rfl
theorem next_sub {L m : List (Party G)} (hj : j ∉ L) (h : Next P j (L ++ m)) : L.toFinset ⊆ P := by
  have le : L.length ≤ #P := not_lt.1 fun lt => hj (by
    have := h.2
    rw [List.getElem?_append_left lt] at this
    exact List.mem_of_getElem? this)
  rw [← h.1, List.take_append, List.take_of_length_le le]
  exact fun i hi => List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 hi))
theorem before_fall {H y} (h : Runs (box G g) (machine ω D) start H y) (free : ∀ e ∈ H, ¬ e.1 = .fall j) : y.1.1.1.falls.Nodup ∧ j ∉ y.1.1.1.falls := by
  refine h.keeps (I := fun y => y.1.1.1.falls.Nodup ∧ j ∉ y.1.1.1.falls) (fun e he y s l hy go => ?_) ⟨List.nodup_nil, List.not_mem_nil⟩
  rcases (machine_falls go).2 with e' | ⟨i, ei, hi, e'⟩ <;> simp only [e']
  · exact hy
  · refine ⟨nodup_snoc hy.1 hi, fun m => (List.mem_append.1 m).elim hy.2 fun m => free e he ?_⟩
    rw [ei, List.mem_singleton.1 m]

theorem oneMore_of (core : Core) : OneMore := by
  intro G g P j A fit out bears
  unfold simOn
  rw [early fit, early fit]
  refine stories (box G g) _ (fun v => machine (spread v) (insert j P)) (fun v => machine (spread v) P) (pay g P j) (pay g P j) (· = .fall j) start
    (fun v y i => (patch P j y.1).2.coins[i.val]?.getD (v i)) (fun _ => machine_noDraw) (fun v H y o h free => if_neg fun e => ?_) ?_ A
  · exact (before_fall h free).2 (List.mem_of_getElem? e.2.2)
  rintro v H ⟨⟨⟨z, n⟩, b⟩, l⟩ x k h free rfl ne
  obtain ⟨nd, hj⟩ : z.falls.Nodup ∧ j ∉ z.falls := before_fall h free
  obtain rfl : b = false := by
    cases b
    · rfl
    · exact absurd (Lost.val (.inl rfl) _) ne
  have may : z.May j := by_contra fun no => ne (by
    rw [val_pure _ k (fall_refused no false)]
    exact Lost.val (.inr ⟨nd, fun m _ next => no ⟨fun e => hj (List.mem_toFinset.1 e), bears.mono (insert_subset_insert j (next_sub hj next))⟩⟩) _)
  rw [val_pure _ k (fall_told (mem_insert_self j P) may false)] at ne ⊢
  have all : z.fallen = P := by_contra fun no => ne (Lost.val (.inr ⟨nodup_snoc nd hj, fun m hm next => no (next_at hm next)⟩) _)
  obtain ⟨len, coins, ω', z', n', run, falls, e, same, law⟩ := core G g P j fit out bears _ H z n l h all
  have sp : spread (fun i : Fin G.maxRuns => ω' i) = ω' := funext fun k => by
    by_cases lt : k < G.maxRuns
    · simp only [spread, dif_pos lt]
    · rw [same k (len.trans (not_lt.1 lt))]; simp only [spread, dif_neg lt]
  have at' (i : Fin G.maxRuns) : spread v i = v i := dif_pos i.2
  have fallen : z'.fallen = z.fallen := congrArg List.toFinset falls
  refine ⟨fun i => ω' i, ((z', n'), false), by rwa [sp], funext fun i => ?_, le_of_eq ?_, le_of_eq ?_⟩
  · simp only [e]
    by_cases lt : i.val < n.coins.length
    · rw [coins, List.getElem?_map, List.getElem?_range lt]; exact at' i
    · rw [List.getElem?_eq_none (not_lt.1 lt)]; exact (same i (not_lt.1 lt)).trans (at' i)
  · simp only [each_apply, law, at']
  · rw [sp, val_pure _ k (fall_patched out (by unfold Stand.May at may ⊢; rwa [fallen]) (fallen.trans all) e false)]
    exact after_fall _ _ false (by rw [Stand.fallen_without, all]) same
end MoulinMajority.Adaptive.More
