import Refine.MoulinMajorityFull.Stock.Controls.Statement
import Refine.MoulinMajorityFull.Stock.Proof.Size
import Refine.MoulinMajorityFull.Stock.Proof.Streams
/-! # The program that refuses each start meets the claims -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Controls
open Classical Finset Common Shared.Games Moulin.Proof MoulinMajority MeasureTheory
open scoped ENNReal
variable {G : Setup}

/-- Nothing has run. -/
def Untouched {P : Program G} {g : Tables} (w : World P g) : Prop :=
  (∀ h, w.proc h = none) ∧ (∀ h a, w.disk h a = none) ∧ w.log = [] ∧ w.broke = false
theorem blank_safe (k : Kit G) {P : Program G} (g : Tables) (o : Forgery G) (w : World P g) (hw : Untouched w) :
    ¬ (w.broke = true ∨ Defeated k g o w) := by
  obtain ⟨-, hd, hl, hb⟩ := hw
  rintro (h | ⟨r, ⟨⟨-, -, b, e, -⟩, -⟩, -⟩ | ⟨rep, ⟨e, he, -⟩, -⟩ | ⟨h, a, r, x, ⟨-, -, b, e, -⟩, -⟩ | ⟨h, a, b, -, e, -⟩)
  · simp [hb] at h
  · simp [hd] at e
  · simp [hl] at he
  · simp [hd] at e
  · simp [hd] at e
theorem upper_zero : upper (fun _ => 0) = 0 := by
  unfold upper
  rw [ENNReal.toReal_eq_zero_iff]
  exact .inl (le_antisymm (iInf_le_of_le (fun _ => 0) (iInf_le_of_le measurable_const (iInf_le_of_le le_rfl (by simp)))) bot_le)
theorem move_blank (k : Kit G) (N : ℕ) (g : Tables) (u : Fin 3 → Sixty) (x : Move G) (w : World (refuses G) g) (hw : Untouched w) :
    Untouched (World.move k N (refuses G) g u x w).2 := by
  rcases x with z | f | ⟨ρ, data⟩ | ⟨h, c, hedge, n, f⟩ | ⟨h, x, f, c⟩
  · exact hw
  · exact hw
  · simp only [World.move]; split_ifs <;> exact hw
  · simp only [World.move]
    split_ifs
    · have : returned ((refuses G).start g (List.ofFn (w.seeds h)) hedge c n ⟨u, f, w.disk h, n⟩) = some none :=
        TopWitness.returned_ok _
      simp only [World.spawn, this]; exact hw
    · exact hw
  · simp only [World.move, hw.1 h]; exact hw
theorem run_blank {α : Type} (k : Kit G) (N : ℕ) (g : Tables) (p : Common.Prog (Move G) Move.Reply α) : ∀ w : World (refuses G) g, Untouched w →
    ∀ e ∈ (distOn (fun x w => (PMF.uniformOfFintype (Fin 3 → Sixty)).map fun u => World.move k N (refuses G) g u x w) p w).support,
      Untouched e.2 := by
  induction p with
  | ret a => intro w hw e he; simp only [distOn, PMF.support_pure, Set.mem_singleton_iff] at he; subst he; exact hw
  | draw q f ih =>
    intro w hw e he
    simp only [distOn, PMF.support_bind, Set.mem_iUnion] at he
    obtain ⟨b, -, he⟩ := he
    exact ih b w hw e he
  | ask x f ih =>
    intro w hw e he
    simp only [distOn, PMF.support_bind, Set.mem_iUnion, PMF.support_map] at he
    obtain ⟨y, ⟨u, -, rfl⟩, he⟩ := he
    exact ih _ _ (move_blank k N g u x w hw) e he
theorem play_zero (k : Kit G) (N : ℕ) (g : Tables) (A : Attacker G (Forgery G)) :
    (play k N (refuses G) g A).toOuterMeasure {e | e.2.broke ∨ Defeated k g e.1 e.2} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro e he
  simp only [play, PMF.support_bind, Set.mem_iUnion] at he
  obtain ⟨s, -, he⟩ := he
  exact blank_safe k _ _ _ (run_blank k N _ _ _ ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩ e he)
theorem refuses_zero (k : Kit G) (N : ℕ) (r : Rest) (A : Attacker G (Forgery G)) : chance k N (refuses G) r (Defeated k) A = 0 := by
  simp only [chance, play_zero, upper_zero]
theorem bound_nonneg (k : Kit G) (v : Gains) (q d h M : ℕ) (Y Z : ℝ) : 0 ≤ bound k v q d h M Y Z :=
  add_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (stops_nonneg _ _) (clashes_nonneg _)) (le_max_left _ _))
theorem refusalMeets (N : ℕ) : RefusalMeets N := by
  have h : OnCode N refuses := fun G k M _ _ _ _ r Y Z =>
    ⟨fun A q d h _ _ _ _ _ _ => (refuses_zero k N r _).trans_le (bound_nonneg ..),
      fun A h _ _ _ _ => (refuses_zero k N r _).trans_le (bound_nonneg ..)⟩
  have s {G : Setup} (k : Kit G) (r : Rest) (A : Reader G (Forgery G)) {x : ℝ} (x0 : 0 ≤ x) :
      streamChance k N (refuses G) r (Defeated k) A ≤ x + 30 / 2 ^ 1144 :=
    streams_le k N _ r _ A (fun _ => 0) (fun _ => le_rfl) (fun _ _ _ => (refuses_zero k N _ _).le) x x0
      (by simp only [ENNReal.ofReal_zero, mul_zero, tsum_zero, zero_le])
  exact ⟨h, fun G k M _ _ _ _ r Y Z => ⟨fun A q d h _ _ _ _ _ _ => s k r _ (bound_nonneg ..), fun A h _ _ _ _ => s k r _ (bound_nonneg ..)⟩,
    plain_of h⟩
end Refine.MoulinMajorityFull.Stock.Controls
