import Moulin.Proof.Chain.OneHold
import Moulin.Proof.Chain.Plan
open Common.Hop
noncomputable section
namespace Moulin.Proof.OneKey
open Classical Function Common Moulin.Proof.Box Moulin.Proof.Chain
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal
variable {α : Type}

variable (C : Caps) (κ : ℕ)
def only (o : Output) : Output := ⟨o.forgery.bind fun f => if f.1 = κ then some (0, f.2) else none,
  (o.guesses.filter (·.1 = κ)).map fun g => (0, g.2)⟩
theorem verdict_le (g : (z : Ora) → z.Ans) (o : Output) (l : List KeyState) (hl : l.length ≤ C.keys) :
    fixed g (verdict o l) true ≤ ∑ κ ∈ Finset.range C.keys, fixed g (verdict (only κ o) l[κ]?.toList) true := by
  have one (κ : ℕ) (k : KeyState) (hk : l[κ]? = some k) : fixed g (verdict (only κ o) [k]) true ≤
      ∑ κ ∈ Finset.range C.keys, fixed g (verdict (only κ o) l[κ]?.toList) true := by
    have hκ : κ < C.keys := (List.getElem?_eq_some_iff.1 hk).1.trans_le hl
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun κ => fixed g (verdict (only κ o) l[κ]?.toList) true)
      (fun _ _ => zero_le) (Finset.mem_range.2 hκ))
    simp only [hk, Option.toList_some]
  rw [fixed_verdict]
  split_ifs with hG
  · obtain ⟨gu, hg, k, hk, x, hx, hf⟩ := hG
    refine le_trans (le_of_eq ?_) (one gu.1 k hk)
    rw [fixed_verdict, if_pos]
    exact ⟨(0, gu.2), List.mem_map.2 ⟨gu, List.mem_filter.2 ⟨hg, by simp⟩, rfl⟩, k, rfl, x, hx, hf⟩
  · obtain ⟨_ | ⟨κ, m, σ⟩, gs⟩ := o
    · simp [forged, fixed_pure]
    rcases hk : l[κ]? with _ | ⟨cls, s, runs, shown, _ | ⟨pk, T⟩, t⟩
    · simp [forged, hk, fixed_pure]
    · simp [forged, hk, fixed_pure]
    refine le_trans ?_ (one κ _ hk)
    rw [fixed_verdict]
    split_ifs
    · exact PMF.coe_le_one ..
    · simp [forged, hk, only]

def Apart' (l : List KeyState) (t : List KeyState × List KeyState) : Prop :=
  t.1.length = l.length ∧ (∀ j, j ≠ κ → t.1[j]? = l[j]?) ∧ t.2 = l[κ]?.toList
theorem serve_below (G : (z : Empty ⊕ Ora) → Two Nothing Ora.Ans z) (code) (p : X α) (m : List KeyState) :
    fixed G ((below p).serve (under Nothing (answer (one C) code)) m) = (fixed (fun z => G (.inr z)) p).map (·, m) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, m) a).symm
  | draw p k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
def oneHost : (x : Call) → List KeyState → Prog (Call ⊕ Empty) (Two Call.Reply Nothing) (x.Reply × List KeyState) := (toOne C κ).host
theorem oneHost_key (cls : Class) (l : List KeyState) : oneHost C κ (.key cls) l = if l.length = κ ∧ κ < C.keys then
    .ask (.inl (.key cls)) fun _ => .ret (some κ, l ++ [⟨cls, 0, [], none, none, ⟨[], []⟩⟩])
    else below (answer C (step C) (.key cls) l) := rfl
theorem oneHost_under (j : ℕ) (y : Step) (l : List KeyState) : oneHost C κ (.under j y) l = if j = κ then
    .ask (.inl (.under 0 y)) fun v => .ret (v, l) else below (answer C (step C) (.under j y) l) := rfl
theorem split_step (G : (z : Empty ⊕ Ora) → Two Nothing Ora.Ans z) (x : Call) (l : List KeyState) (t : List KeyState × List KeyState)
    (F : x.Reply × List KeyState → ℝ≥0∞) (F' : x.Reply × List KeyState × List KeyState → ℝ≥0∞) (r : Apart' κ l t)
    (hF : ∀ r s t, Apart' κ s t → F (r, s) ≤ F' (r, t)) :
    avg (fixed (fun z => G (.inr z)) (answer C (step C) x l)) F ≤
      avg (fixed G (Law.nest (oneHost C κ) (under Nothing (answer (one C) (step C))) x t)) F' := by
  obtain ⟨l', m⟩ := t
  obtain ⟨e1, e2, e3⟩ := r
  dsimp only at e1 e2 e3
  subst e3
  have side (x : Call) (e : oneHost C κ x l' = below (answer C (step C) x l')) :
      fixed G (Law.nest (oneHost C κ) (under Nothing (answer (one C) (step C))) x (l', l[κ]?.toList)) =
        (fixed (fun z => G (.inr z)) (answer C (step C) x l')).map fun r => (r.1, r.2, l[κ]?.toList) := by
    rw [Law.nest, fixed_map]; dsimp only; rw [e, serve_below, PMF.map_comp]; rfl
  cases x with
  | ora z =>
    refine le_of_eq_of_le (avg_pure ..) (le_of_le_of_eq (hF _ _ _ ⟨e1, e2, rfl⟩) (avg_pure ..).symm)
  | key cls =>
    by_cases h : l'.length = κ ∧ κ < C.keys
    · have hl : l[κ]? = none := List.getElem?_eq_none (by omega)
      have : fixed G (Law.nest (oneHost C κ) (under Nothing (answer (one C) (step C))) (.key cls) (l', l[κ]?.toList)) =
          keyLaw.map fun s => (some κ, l' ++ [⟨cls, 0, [], none, none, ⟨[], []⟩⟩], [⟨cls, s, [], none, none, ⟨[], []⟩⟩]) := by
        rw [Law.nest, fixed_map, oneHost_key, if_pos h, fixed_below_ask, hl]
        simp only [answer, one, Option.toList_none, List.length_nil, Nat.lt_one_iff, if_true, fixed_map, fixed_sample',
          PMF.map_comp]
        rfl
      rw [this]
      simp only [answer, if_pos (show l.length < C.keys by omega), fixed_map, fixed_sample']
      refine avg_le_maps _ _ hF fun s _ => ⟨congrArg some (by omega), by simp [e1], fun j hj => ?_, ?_⟩
      · simp only [List.getElem?_append, e1]
        split_ifs
        · exact e2 j hj
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      · simp [show κ = l.length by omega]
    · rw [side _ ((oneHost_key ..).trans (if_neg h))]
      simp only [answer, e1]
      split_ifs with hk
      · simp only [fixed_map, fixed_sample', PMF.map_comp]
        refine avg_le_maps _ _ hF fun s _ => ⟨rfl, by simp [e1], fun j hj => ?_, ?_⟩
        · simp only [comp, List.getElem?_append, e1]
          split_ifs
          · exact e2 j hj
          · rfl
        · simp only [comp, List.getElem?_append]
          split_ifs
          · rfl
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      · simp only [fixed_pure, PMF.pure_map, avg_pure]
        exact hF _ _ _ ⟨e1, e2, rfl⟩
  | under j y =>
    by_cases h : j = κ
    · subst h
      have : fixed G (Law.nest (oneHost C j) (under Nothing (answer (one C) (step C))) (.under j y) (l', l[j]?.toList)) =
          (fixed (fun z => G (.inr z)) (answer (one C) (step C) (.under 0 y) l[j]?.toList)).map fun r => (r.1, l', r.2) := by
        rw [Law.nest, fixed_map, oneHost_under, if_pos rfl, fixed_below_ask, PMF.map_comp]; rfl
      rw [this]
      rcases hk : l[j]? with _ | k
      · simp only [answer, hk, Option.toList_none, List.getElem?_nil, fixed_pure, PMF.pure_map, avg_pure]
        exact hF _ _ _ ⟨e1, e2, by simp [hk]⟩
      · simp only [answer, hk, Option.toList_some, List.getElem?_cons_zero, fixed_map, PMF.map_comp]
        have hj := (List.getElem?_eq_some_iff.1 hk).1
        refine avg_le_maps _ _ hF fun a _ => ?_
        rcases a with _ | a
        · exact ⟨rfl, e1, e2, by simp [hk]⟩
        · refine ⟨rfl, by simp [e1], fun i hi => ?_, by simp [hj]⟩
          simp only [comp, List.getElem?_set_ne (Ne.symm hi)]; exact e2 i hi
    · rw [side _ ((oneHost_under ..).trans (if_neg h))]
      simp only [answer, e2 j h]
      rcases hk : l[j]? with _ | k
      · simp only [fixed_pure, PMF.pure_map, avg_pure]
        exact hF _ _ _ ⟨e1, e2, rfl⟩
      · simp only [fixed_map, PMF.map_comp]
        refine avg_le_maps _ _ hF fun a _ => ?_
        rcases a with _ | a
        · exact ⟨rfl, e1, e2, rfl⟩
        · refine ⟨rfl, by simp [e1], fun i hi => ?_, by simp [List.getElem?_set_ne h]⟩
          simp only [comp, List.getElem?_set, e1]
          split_ifs
          exacts [rfl, rfl, e2 i hi]
theorem answer_length (g : (z : Ora) → z.Ans) (code) (x : Call) (l : List KeyState) (hl : l.length ≤ C.keys) :
    ∀ r ∈ (fixed g (answer C code x l)).support, r.2.length ≤ C.keys := by
  intro r hr
  cases x with
  | ora z => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hl
  | key cls =>
    simp only [answer] at hr
    split_ifs at hr with h
    · rw [fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨s, -, rfl⟩ := hr; simpa using h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hl
  | under j y =>
    simp only [answer] at hr
    split at hr
    · rw [fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨_ | a, -, rfl⟩ := hr
      exacts [hl, by simpa using hl]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hl
theorem splits (T : Tools) : Chain.Splits := by
  intro C B
  let ν : (z : Empty ⊕ Ora) → PMF (Two Nothing Ora.Ans z) := laws (fun e => e.elim) Ora.law
  let run (κ : ℕ) : Prog (Empty ⊕ Ora) (Two Nothing Ora.Ans) Bool := play (pure ((), [], []))
    (Law.nest (oneHost C κ) (under Nothing (answer (one C) (step C)))) (fun o s => second (verdict (only κ o) s.2)) B
  have right (κ : ℕ) : (signs (one C)).chance ((toOne C κ).run B) = (lazy ν (run κ) (fun _ => none) true).toReal :=
    (comp_on ..).trans (chance_on ..)
  simp only [right]
  rw [signs, chance_on, ← lazy_second T (V₀ := Nothing) (fun e => e.elim),
    ← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) (lazy_le_sum ν _ fun G => ?_)
  simp only [run, fixed_second', fixed_play, fixed_pure, avg_pure]
  refine (val_le_rel (fun s t => s = t ∧ s.length ≤ C.keys)
    (h' := fun x s => fixed (fun z => G (.inr z)) (answer C (step C) x s)) (fin' := fun o l => ∑ κ ∈ Finset.range C.keys,
    fixed (fun z => G (.inr z)) (verdict (only κ o) l[κ]?.toList) true) ?_ ?_ _ [] [] ⟨rfl, Nat.zero_le _⟩).trans ?_
  · rintro o l _ ⟨rfl, hl⟩; exact verdict_le C _ o l hl
  · rintro x l _ F F' ⟨rfl, hl⟩ hF
    exact avg_le_avg fun r hr => hF _ _ _ ⟨rfl, answer_length C _ _ x l hl r hr⟩
  rw [val_fsum]
  refine Finset.sum_le_sum fun κ _ => val_le_rel (Apart' κ) ?_ (split_step C κ G) _ _ _ ⟨rfl, fun _ _ => rfl, rfl⟩
  rintro o l ⟨l', m⟩ ⟨-, -, rfl⟩
  exact le_rfl
end Moulin.Proof.OneKey
