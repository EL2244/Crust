import MoulinHelped.Adaptive.Proof.LinkFamily
import MoulinHelped.Adaptive.Proof.LinkLiftBase
/-! # A move after the commit point, for the two families -/
open Common Common.Hop Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags (Elt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {h : Held G} {ds : List (Due G)} {Φ : Fam G}

/-- What the first commits added on the simulator's side, the tag keys, and the simulator's state. -/
abbrev Far (G : Setup) := Passed' G × (ℕ → Elt) × Held G × Notes G × List KeyState
structure Akin (g : Oracles) (w : World G) (ds : List (Due G)) (Φ : Fam G) (h : Held G) (t : Noise G → Far G) : Prop where
  mem : Members g w ds Φ h
  tied : ∀ δ, letI := Φ.side δ (t δ).2.1; Tied g w ds (t δ).1 h (t δ).2.2
def Linked (g : Oracles) (z : Noise G → World G × Held G) (z' : Noise G → World G × Held G × Notes G × List KeyState) : Prop :=
  ∃ w h ds Φ t, Akin g w ds Φ h t ∧ (z = fun u => Φ.member u (w, h)) ∧ z' = fun δ => ({ w with committed := (t δ).1 }, (t δ).2.2)
variable {t : Noise G → Far G}
theorem Akin.well (K : Akin g w ds Φ h t) : Well w g h.s ds := let ⟨_, _, W, _⟩ := K.tied 0; W
theorem side_none {u tk} (no : ℕ) : (Φ.side u tk).pin no = none ↔ no ∈ Φ.shut := by
  show (if _ then _ else _) = none ↔ _
  split_ifs with c <;> simp [c]

variable (x : OnlineMove G) (F : x.Reply × World G × Held G → ℝ≥0∞) (F' : x.Reply × World G × Held G × Notes G × List KeyState → ℝ≥0∞)
/-- The mean after the move x in the game. -/
def leftAfter (g : Oracles) (z : World G × Held G) : ℝ≥0∞ :=
  avg (fixed g (Held.answer (plainHooks midWide State.ideal) pure x z.2)) fun r => F (r.1, z.1, r.2)
/-- The mean after the move x at the simulator. -/
def rightAfter (g : Oracles) (w : World G) (y : Far G) : ℝ≥0∞ :=
  avg (onBox G g (Held.answer Sim.freeHooks Sim.addLate x y.2.2.1 y.2.2.2.1) y.2.2.2.2) fun r => F' (r.1.1.1, { w with committed := y.1 }, r.1.1.2, r.1.2, r.2)
variable {x F F'} (hG : G.Ok) (afters : Afters) (lifts : Lifts)
  (rel : ∀ r z z', Linked g z z' → avg (unif (Noise G)) (fun u => F (r, z u)) ≤ avg (unif (Noise G)) fun δ => F' (r, z' δ))
include hG afters lifts rel
theorem late_calm (K : Akin g w ds Φ h t) (st : HeldStill g w h.s ds (· ∈ Φ.shut) x) :
    avg (unif (Noise G)) (fun u => leftAfter x F g (Φ.member u (w, h))) ≤ avg (unif (Noise G)) fun δ => rightAfter x F' g w (t δ) := by
  obtain ⟨_, _, W, -, -, -, B⟩ := K.tied 0
  obtain ⟨lift, mem⟩ := lifts G g w ds _ h _ Φ x hG W B K.mem st
  let H (r : x.Reply × Held G) := if Members g w ds Φ r.2 then avg (unif (Noise G)) fun u => F (r.1, Φ.member u (w, r.2)) else 0
  have left : avg (unif (Noise G)) (fun u => leftAfter x F g (Φ.member u (w, h))) =
      avg (fixed g (Held.answer (plainHooks midWide State.ideal) pure x h)) H := by
    refine (congrArg _ (funext fun u => (congrArg (avg · _) (lift u)).trans (Up.mean_map ..))).trans ((Up.mean_comm ..).trans ?_)
    exact Up.mean_congr _ fun r hr => (if_pos (mem r hr)).symm
  rw [left]
  refine avg_family _ (fun δ => onBox G g (Held.answer Sim.freeHooks Sim.addLate x (t δ).2.2.1 (t δ).2.2.2.1) (t δ).2.2.2.2)
    (fun δ a b => b.1.1.1 = a.1 ∧ letI := Φ.side δ (t δ).2.1; Tied g w ds (t δ).1 a.2 (b.1.1.2, b.1.2, b.2)) (fun δ E E' e => ?_) H _ fun a y hy => ?_
  · let _ := Φ.side δ (t δ).2.1
    refine afters G g w ds _ h _ _ _ x hG (K.tied δ) (fun c r o e c0 c' r' o' a C e' f => (side_none _).2 (st c r o e c0 c' r' o' a C e' f)) E E'
      fun r h h' n l T => e _ _ ⟨rfl, T⟩
  · simp only [H]
    split_ifs with m
    · refine (rel a.1 _ _ ⟨w, a.2, ds, Φ, fun δ => ((t δ).1, (t δ).2.1, (y δ).1.1.2, (y δ).1.2, (y δ).2), ⟨m, fun δ => (hy δ).2⟩, rfl, rfl⟩).trans_eq ?_
      exact congrArg _ (funext fun δ => by rw [(hy δ).1])
    · exact zero_le
theorem late_le (matching : Matches) (dead : ∀ r z, Void z → F (r, z) = 0) (K : Akin g w ds Φ h t) :
    avg (unif (Noise G)) (fun u => leftAfter x F g (Φ.member u (w, h))) ≤ avg (unif (Noise G)) fun δ => rightAfter x F' g w (t δ) := by
  by_cases st : HeldStill g w h.s ds (· ∈ Φ.shut) x
  · exact late_calm hG afters lifts rel K st
  simp only [HeldStill, Still, not_forall] at st
  obtain ⟨c, r, o, rfl, c0, c', r', o', a, C, e, four, op⟩ := st
  cases e
  rcases matching G g w ds h Φ _ r o a C t hG K.mem K.tied four op with bad | ⟨no, φ, e, good⟩
  · refine le_of_eq_of_le (le_zero_iff.1 (Up.mean_le _ fun u _ => Up.mean_le _ fun y hy => ?_)) zero_le
    simp only [Held.answer, if_pos c0] at hy
    rw [Up.fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    exact (dead _ _ (.inr (.inr (bad u y hy)))).le
  rw [mean_update no, mean_update no fun δ => rightAfter _ F' g w (t δ), ← Up.mean_unif_equiv φ]
  refine Up.mean_mono _ fun d _ => ?_
  obtain ⟨M, eq, T⟩ := good d
  simp only [← eq]
  refine late_calm hG afters lifts rel (t := fun δ => t (update δ no d)) ⟨M, T⟩ fun c₁ r₁ o₁ e₁ _ c₂ r₂ o₂ a' C' e₂ f => ?_
  cases e₁; cases e₂
  obtain ⟨_, -, -, n1, -⟩ := due_of_crowd four.run.2
  obtain ⟨_, -, -, n2, -⟩ := due_of_crowd f.run.2
  have := f.run.1
  rw [Fam.held_s, List.getElem?_map, four.run.1] at this
  obtain rfl := Option.some.inj this
  exact mem_insert.2 (.inl (n2.trans n1.symm))
end MoulinHelped.Adaptive.Link
