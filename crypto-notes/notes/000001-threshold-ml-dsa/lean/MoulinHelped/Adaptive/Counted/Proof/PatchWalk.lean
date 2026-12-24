import MoulinHelped.Adaptive.Counted.Proof.PatchPlan
/-! # Walks over a list of places -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α γ : Type} {E : Library} {v : Val} {c c' c'' g s : Code} {a b m m' m'' n : ℕ} {l : List α} {d : List ℕ}

theorem evCase {o : Option α} {y : γ} {r : Cost.Rep α} {r' : Cost.Rep γ} (h : Ev E v o (maybe r) c m) (h' : o = none → Ev E v y r' c' m')
    (h'' : ∀ x w, o = some x → r x w → Ev E (pair v w) y r' c'' m'') : Ev E v y r' (onSome c c' c'') (m + max m' m'' + 11) :=
  (h.keep fun u t => Ev.branch (p := o ≠ none) (t := ()) (rt := fun _ s => s = u) ⟨_, 1, rfl, rfl, le_rfl⟩
    (fun _ e => by
      subst e; cases o
      exacts [⟨fun _ g => g rfl, fun _ => t⟩, ⟨fun e => absurd (e ▸ t.1) (by simp [Val.fst]), fun g => (g (by simp)).elim⟩])
    (fun g => by cases o; exacts [absurd rfl g, (h'' _ _ rfl t.2).under])
    fun g => (h' (not_not.1 g)).inRound).le (by omega)
/-- f at the places d. -/
def mapAt (f : α → α) (d : List ℕ) (l : List α) : List α := l.mapIdx fun i x => if i ∈ d then f x else x
theorem mapAt_get (f : α → α) (i : ℕ) : (mapAt f d l)[i]? = l[i]?.map fun x => if i ∈ d then f x else x := List.getElem?_mapIdx
/-- A map that moves members at the places d alone. K holds of a member and the one that it replaces. -/
theorem ev_mapAt {L : Cost.Rep (List α)} {r : Cost.Rep α} {f : α → α} (K : α → α → Prop) (hd : Ev E v d (many cnt n) c m) (hl : Ev E v l L c' m')
    (get : ∀ i ∈ d, ∀ u, cnt i u → Ev E (pair v u) (l[i]?.map f) (maybe r) g a)
    (set : ∀ l' (i : ℕ) x wl wi wx, L l' wl → cnt i wi → r x wx → (∃ y ∈ l'[i]?, K x y) → Ev E (tuple [wl, wi, wx]) (l'.set i x) L s b)
    (hK : ∀ x, K (f x) x ∧ K (f x) (f x)) (cover : ∀ (i : ℕ) x, l[i]? = some x → i ∉ d → f x = x) :
    Ev E v (l.map f) L (walk c c' (onSome (atCell g) (.comp .snd .fst) (.comp s (three (.comp (.comp .snd .fst) .fst) (.comp .snd .fst) .snd))))
      (m + m' + n * (a + b + n.size + 60) + 16) := by
  refine (Ev.walk (fun d => L (mapAt f d l)) hd hl (fun _ h => ?_) (fun d' i t e u w q q' => ?_) (m'' := a + b + 37) fun _ h => ?_).le (by
    rw [show a + b + 37 + n.size + 23 = a + b + n.size + 60 by omega])
  · rwa [show mapAt f [] l = l from List.ext_getElem? fun i => by simp [mapAt_get]]
  · refine Ev.le (evCase (m'' := 5 + 3 + 1 + b + 5) (get i (by simp [e]) u q).atCell (fun z => Ev.soFar ?_)
      fun x wx z p => Ev.as (e := mapAt f (d' ++ [i]) l) (r := L) ?_ fun _ => id) (by omega)
    · rwa [show mapAt f (d' ++ [i]) l = mapAt f d' l from List.ext_getElem? fun j => by
        by_cases h : j = i
        · simp [mapAt_get, h, Option.map_eq_none_iff.1 z]
        · simp [mapAt_get, h]]
    · obtain ⟨y, z', rfl⟩ := Option.map_eq_some_iff.1 z
      rw [show mapAt f (d' ++ [i]) l = (mapAt f d' l).set i (f y) from List.ext_getElem? fun j => by
        by_cases h : i = j
        · subst h; rw [List.getElem?_set_self (by simpa [mapAt] using (List.getElem?_eq_some_iff.1 z').1)]; simp [mapAt_get, z']
        · simp [List.getElem?_set_ne h, mapAt_get, Ne.symm h]]
      exact use3 (Ev.soFar q').inRound (Ev.soFar q) (ev_snd p) fun _ _ _ h₀ h₁ h₂ => set _ _ _ _ _ _ h₀ h₁ h₂
        ⟨if i ∈ d' then f y else y, by rw [mapAt_get, z']; rfl, by split_ifs; exacts [(hK y).2, (hK y).1]⟩
  · rwa [show l.map f = mapAt f d l from List.ext_getElem? fun i => by
      rw [mapAt_get, List.getElem?_map]
      cases e : l[i]? with
      | none => rfl
      | some x => by_cases h : i ∈ d <;> simp [h, cover i x e]]
/-- The first place that meets p, where d holds all such places. -/
theorem ev_findIdx {p : α → Bool} (hd : Ev E v d (many cnt n) c m) (hl : Ev E v l.length cnt c' m')
    (test : ∀ i ∈ d, ∀ u, cnt i u → Ev E (pair v u) (∃ x ∈ l[i]?, p x) (sized 2) g a) (cover : ∀ (i : ℕ) x, l[i]? = some x → p x → i ∈ d) :
    Ev E v (l.findIdx p) cnt (walk c c' (.ite (.ite (atCell g) (ap .sub (.comp .snd .fst) .snd) (.num 0)) .snd (.comp .snd .fst)))
      (m + m' + n * (a + n.size + 650) + 16) := by
  refine (Ev.walk (fun d w => ∃ i, cnt i w ∧ i ≤ l.length ∧ (i < l.length → ∃ x ∈ l[i]?, p x) ∧ ∀ j ∈ d, (∃ x ∈ l[j]?, p x) → i ≤ j) hd hl
    (fun _ h => ⟨_, h, le_rfl, by simp, by simp⟩) (fun d' j t e u w q ⟨i, h₀, h₁, h₂, h₃⟩ => ?_) (m'' := a + 627) fun _ ⟨i, h₀, h₁, h₂, h₃⟩ => ?_).le (by
    rw [show a + 627 + n.size + 23 = a + n.size + 650 by omega])
  · have f₀ : Ev E (pair (pair v w) u) i cnt _ _ := Ev.soFar h₀
    have f₁ : Ev E (pair (pair v w) u) j cnt _ _ := ev_snd q
    have f₂ : Ev E (pair (pair v w) u) (i - j) cnt (ap .sub (.comp .snd .fst) .snd) _ := inferInstance
    have f₃ := Ev.branch (e := ()) (r := fun _ x => x = num 0 ↔ ¬ ((∃ x ∈ l[j]?, p x) ∧ j < i)) (test j (by simp [e]) u q).atCell (fun _ => test_zero)
      (fun h => f₂.as fun _ g => by rw [g.1, and_iff_right h]; simp [code]; omega) fun h => evEnd.as fun _ g => iff_of_true g fun y => h y.1
    refine (Ev.branch f₃ (fun _ => id) (fun h => f₁.as fun _ g => ⟨j, g, by omega, fun _ => h.1, ?_⟩)
      fun h => f₀.as fun _ g => ⟨i, g, h₁, h₂, ?_⟩).le (by omega)
    · simp only [List.mem_append, List.mem_singleton]; rintro j' (m | rfl) z; exacts [h.2.le.trans (h₃ j' m z), le_rfl]
    · simp only [List.mem_append, List.mem_singleton]; rintro j' (m | rfl) z; exacts [h₃ j' m z, not_lt.1 fun y => h ⟨z, y⟩]
  · have low (j : ℕ) (h : j < l.length) (y : p l[j]) : i ≤ j := h₃ j (cover j _ (List.getElem?_eq_getElem h) y) ⟨_, List.getElem?_eq_getElem h, y⟩
    have : l.findIdx p = i := by
      rcases h₁.lt_or_eq with h | rfl
      · obtain ⟨x, e, y⟩ := h₂ h
        exact (List.findIdx_eq h).2 ⟨by rwa [(List.getElem?_eq_some_iff.1 e).2], fun j z => Bool.eq_false_iff.2 fun y => (low j (z.trans h) y).not_gt z⟩
      · exact List.findIdx_eq_length.2 fun x e => Bool.eq_false_iff.2 fun y => by
          obtain ⟨j, h, rfl⟩ := List.getElem_of_mem e; exact (low j h y).not_gt h
    exact this ▸ h₀
end MoulinHelped.Adaptive.Code
