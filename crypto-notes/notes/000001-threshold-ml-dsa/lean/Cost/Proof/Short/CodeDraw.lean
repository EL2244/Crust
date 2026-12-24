import Cost.Proof.Short.SamplerPlan
/-! # Draws from the tables of the samplers, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common Common.Ladder ShortLived Val Cost.Mldsa Cost.Ladder
open Data (code)

/-- A draw from a table, at any input. -/
theorem tab_made (ν : PMF ℤ) (B : ℕ) (hB : B < q) : Made ((2 * B + 1) * 259 + 240) fun c => ∀ (O : Oracles) v,
    Ex O.library 0 O.port v (sample (tab ν B)) (sized 40) c ((2 * B + 1) * 888 + 420) := by
  obtain ⟨c, hc, hs⟩ := table_draws 1 ν B 256 hB
  refine ⟨.comp c (.pair .id (.num 0)), fun O v => ((hc O v 0).after (v := v) (c' := .pair .id (.num 0)) rfl).mono (fun _ _ => id)
    (by simp only [Nat.size_zero]; omega), ?_⟩
  simp only [Code.size, Nat.size_zero]; omega
variable {O : Oracles} {v : Val}
instance : Fact (2304 < q) := ⟨by decide⟩
instance : Fact (4608 < q) := ⟨by decide⟩
instance : Fact (1152 < q) := ⟨by decide⟩
instance : Fact (60 < q) := ⟨by decide⟩
instance : Fact (190 < q) := ⟨by decide⟩
def tabCode (ν : PMF ℤ) (B : ℕ) : Code := if h : B < q then (tab_made ν B h).code else .id
instance {ν : PMF ℤ} {B : ℕ} : Sized (tabCode ν B) ((2 * B + 1) * 259 + 240) := ⟨by
  unfold tabCode; split_ifs; exacts [Sized.out, (by decide : Code.size .id ≤ 240).trans (Nat.le_add_left _ _)]⟩
instance (priority := 1100) evTab {ν : PMF ℤ} {B : ℕ} [h : Fact (B < q)] :
    Ex O.library 0 O.port v (sample (tab ν B)) (sized 40) (tabCode ν B) ((2 * B + 1) * 888 + 420) := by
  rw [tabCode, dif_pos h.out]; exact (tab_made ν B h.out).spec O v
theorem sized_up {α : Type} [Data α] {a b : ℕ} (h : a ≤ b) {x : α} {w : Val} (u : sized a x w) : sized b x w := ⟨u.1, u.2.trans h⟩
instance (priority := 1100) {s : ℝ} : Ex O.library 0 O.port v (sample (narrow s)) (sized 40) (tabCode (gauss s) 2304) 4093212 :=
  evTab
/-- The table that both nonce widths share. It is written once and read from the input. -/
def base : List ℕ := thresholds (gauss 200) 3600 256
theorem base_fits : many (sized 258) 7200 base (code base) ∧ (code base).size ≤ 7200 * 259 + 1 :=
  many_thresholds (k := 256) (by simp [base, thresholds]) fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact level_le _ _ _ _
theorem wide_made (y : ℝ) : Made 2388200 fun c => ∀ (O : Oracles) u, many (sized 258) 7200 base u →
    Ex O.library 0 O.port u (sample (wide y)) (sized 54) c 12670000 := by
  apply Exists.intro
  refine ⟨fun O u p => ?_, ?_⟩
  · have d := Ex.map (f := lookUp base 3600) (s := fun _ => sized 40) (h := bits_ex O u 256)
      (h' := fun z => (lookUp_made 3600 (by decide)).spec O.library 256 base z.a u z.w p z.ok)
    have : Ex O.library 0 O.port u (sample (tab (gauss 200) 3600)) (sized 40) _ _ := Ex.alike (alike_map _ _) d
    unfold wide
    exact Ex.mono (r := sized _) inferInstance (fun _ _ => sized_up (by decide +kernel)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1100) {y : ℝ} {c m} [h : Ev O.library v base (many (sized 258) 7200) c m] :
    Ex O.library 0 O.port v (sample (wide y)) (sized 54) (.comp (wide_made y).code c) (m + 12670000 + 1) := Ex.from h ((wide_made y).spec O)
theorem share_made (s s' : ℝ) : Made 2388100 fun c => ∀ (O : Oracles) v,
    Ex O.library 0 O.port v (sample (indep₂ (fun _ => narrow s) fun _ => narrow s')) (pairOf 40) c 11527000000 := by
  apply Exists.intro
  refine ⟨fun O v => ?_, ?_⟩
  · unfold indep₂
    exact Ex.mono inferInstance (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem nonce_made (y y' : ℝ) : Made 6641500 fun c => ∀ (O : Oracles) v,
    Ex O.library 0 O.port v (sample (indep₂ (fun _ => wide y) fun _ => wide y')) (pairOf 54) c 35682000000 := by
  have : Sized (quote (code base)) (7200 * 259 + 1) := ⟨(size_quote _).trans_le base_fits.2⟩
  apply Exists.intro
  refine ⟨fun O v => ?_, ?_⟩
  · exact (Ex.from (⟨_, _, run_quote _ _ _, base_fits⟩ : Ev O.library v base _ (quote (code base)) _) fun u p => by
      have : Has _ base u := ⟨p⟩
      unfold indep₂; infer_instance).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def hinted (c : Fin 256 → ℤ) (s y : Pair) : Pair := (scale c s.1 + y.1, scale c s.2 + y.2)
theorem hinted_made : Made 1700 fun k => ∀ E c s y w, both ball (both (pairOf 40) (pairOf 54)) (c, s, y) w →
    Ev E w (hinted c s y) (pairOf 60) k 1890000000 :=
  ⟨_, fun E c s y w p => (ev_id p).once (f := fun z => hinted z.1 z.2.1 z.2.2) (fun z => by unfold hinted; infer_instance) |>.mono
    (fun _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Cost.Short
