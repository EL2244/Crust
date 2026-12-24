import NistP.OverScript.If
import NistP.OverScript.Sound
/-! # Soundness of scripts with premises about the results -/
namespace NistP.OverScript
open FPoly Sched

variable {F : Type*} [Field F] [DecidableEq F] {a b : ℤ}

theorem checkIf_sound {m n : ℕ} [CharP F m] (h2 : (2 : F) ≠ 0) (ho : Orders (Pt (a : F) (b : F)) n)
    {s ghost more given hyps claims script} (h : checkIf m n a b s ghost more given hyps claims script = true)
    (x : List F) (hx : x.length = s.nIn) (P : List (Pt (a : F) (b : F)))
    (hg : All (fun i => x.getD i 0) P given) (hh : All (fun i => (s.eval x).getD i 0) P hyps) :
    ∃ g : List F, All (fun i => (s.eval x ++ g).getD i 0) P claims := by
  simp only [checkIf, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h0, ht⟩, hout⟩, h⟩ := h
  have hm : (m : F) = 0 := CharP.cast_eq_zero F m
  set env := Slp.runLines x (s.lines ++ ghost) with henv
  set ρ : ℕ → F := fun i => env.getD i 0 with hρ
  have G : Good ⟨n, a, b, vars m 0 s.nIn ++ (s.lines ++ ghost).map poly⟩ ρ a b := by
    refine ⟨inferInstance, h0, h2, fun v => ?_, rfl, rfl, ho⟩
    simp only [List.getD_eq_getElem?_getD]
    by_cases h1 : v < s.nIn
    · rw [List.getElem?_append_left (by rwa [length_vars]), List.getElem?_eq_getElem (by rwa [length_vars]),
        getElem_vars, zero_add, Option.getD_some, val_var]
    · rw [List.getElem?_append_right (by rw [length_vars]; omega), length_vars]
      by_cases h3 : v - s.nIn < (s.lines ++ ghost).length
      · have := lines_val hm h0 _ x (hx ▸ ht) _ h3
        rw [List.getElem?_eq_getElem (by simpa using h3), Option.getD_some, List.getElem_map, this, hx]
        simp only [hρ]; congr 1; omega
      · rw [List.getElem?_eq_none (by simpa using h3), Option.getD_none, val_var]
  have e : s.eval x = s.outs.map ρ := by
    refine List.map_congr_left fun o hoo => ?_
    obtain ⟨t, e, -⟩ := runLines_eq (Slp.runLines x s.lines) ghost
    obtain ⟨t', e', l'⟩ := runLines_eq x s.lines
    simp only [hρ, henv, runLines_append, e, Int.cast_zero]
    exact (getD_prefix _ _ (by rw [e']; simpa [hx, l'] using hout o hoo) _).symm
  split at h
  · rename_i fs hr
    have A := run_sound (P := P) G (fun f hf => by
      rcases List.mem_append.1 hf with hf | hf <;> obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hf <;> rw [Fact.holds_rename]
      · convert hh f (List.mem_reverse.1 hf') using 2 with i
        rw [e, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases s.outs[i]? <;> simp [ev]
      convert hg f (List.mem_reverse.1 hf') using 2 with i
      obtain ⟨t, e, -⟩ := runLines_eq x (s.lines ++ ghost)
      cases hb : Nat.blt i s.nIn
      · have : ¬ i < s.nIn := by simpa [← Nat.blt_eq] using hb
        simp [ev, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show x.length ≤ i by omega)]
      · simp only [cond, ev, hρ, henv, e]
        exact getD_prefix _ _ (by simpa [hx, Nat.blt_eq] using hb) _) hr
    refine ⟨more.map ρ, fun c hc => ?_⟩
    obtain ⟨f, hf, hcf⟩ := List.any_eq_true.1 (List.all_eq_true.1 h c hc)
    have := Fact.follows_sound ho hcf (A f hf)
    rw [Fact.holds_rename] at this
    convert this using 2 with i
    rw [e, ← List.map_append, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (s.outs ++ more)[i]? <;> simp [ev]
  · cases h

/-- STATUS: if a script passes the check, its claims follow from the facts given of the inputs and those assumed of the results. -/
theorem provesIf_sound {m n : ℕ} [CharP F m] (h2 : (2 : F) ≠ 0) (ho : Orders (Pt (a : F) (b : F)) n)
    {s : Script} {t given hyps claims} (h : s.provesIf m n a b t given hyps claims = true)
    (x : List F) (hx : x.length = t.nIn) (P : List (Pt (a : F) (b : F)))
    (hg : All (fun i => x.getD i 0) P given) (hh : All (fun i => (t.eval x).getD i 0) P hyps) :
    ∃ g : List F, All (fun i => (t.eval x ++ g).getD i 0) P claims := by
  unfold Script.provesIf at h
  split at h
  · rename_i f hs
    obtain ⟨e1, e2⟩ := flat_eval hs x hx
    exact e2 ▸ checkIf_sound h2 ho h x (hx.trans e1.symm) P hg (e2 ▸ hh)
  · cases h

end NistP.OverScript
