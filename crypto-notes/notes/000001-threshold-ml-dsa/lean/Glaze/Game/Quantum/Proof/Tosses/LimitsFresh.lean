import Glaze.Game.Quantum.Statement.TossLimits
import Glaze.Game.Quantum.Proof.Wire.Fixed
/-! # A settled value is a fresh draw -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Freshly
open Common hiding box
open Common.Hop Classical Function
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses Sessions.Desks
open scoped ENNReal
variable {P : Plan} {Z : Type} {V : Z → Type} {σ : Source P V} {g : (z : Z) → V z} (s : P.S) (E : P.κ → Set (P.V × P.U)) (ε : ℝ≥0∞)

/-- Only late holders wait, a holder who has opened waits no more, and all late holders of a settled step have opened. -/
structure Tidy (z : State P) : Prop where
  waits : ∀ i c, z.vowed (s, i) = some (c, none) → i ∈ P.late s
  opened : ∀ i, z.opened (s, i) ≠ none → ∃ c r, z.vowed (s, i) = some (c, some r)
  done : z.done s ≠ none → ∀ i ∈ P.late s, z.opened (s, i) ≠ none
/-- The chance that is left. -/
def left (z : State P) : ℝ≥0∞ := (z.done s).elim (min ε 1) fun y => ind (y.2 ∈ E y.1)
def worth (z : State P) : ℝ≥0∞ := if Tidy s z then left s E ε z else 1
theorem worth_le (z : State P) : worth s E ε z ≤ 1 := by
  unfold worth left; split_ifs
  · cases z.done s
    exacts [min_le_right _ _, ind_le_one _]
  · exact le_rfl
variable {s E ε}
theorem worth_same {z z' : State P} (t : Tidy s z) (t' : Tidy s z') (e : z'.done s = z.done s) : worth s E ε z' ≤ worth s E ε z := by
  rw [worth, worth, if_pos t, if_pos t', left, left, e]
theorem Tidy.keeps {z z' : State P} (t : Tidy s z) (k : Tosses.Keeps z z') : Tidy s z' :=
  ⟨k.1 ▸ t.waits, k.1 ▸ k.2.1 ▸ t.opened, k.2.1 ▸ k.2.2 ▸ t.done⟩
theorem Tidy.opens {z z' : State P} (t : Tidy s z) {s' j k c r y} (h₁ : z'.vowed = update z.vowed (s', j) (some (c, some r)))
    (h₂ : z'.opened = update z.opened (s', j) (some k)) (h₃ : z'.done = if IsLast z s' j k c then update z.done s' (some y) else z.done) : Tidy s z' := by
  have more (i) (h : z.opened (s, i) ≠ none) : z'.opened (s, i) ≠ none := by
    rw [h₂]; by_cases e : (s, i) = (s', j)
    · rw [e, update_self]; nofun
    · rwa [update_of_ne e]
  refine ⟨fun i c' h => ?_, fun i h => ?_, fun h i hi => ?_⟩
  · rw [h₁] at h; by_cases e : (s, i) = (s', j)
    · rw [e, update_self] at h; cases h
    · rw [update_of_ne e] at h; exact t.waits i c' h
  · rw [h₁]; rw [h₂] at h; by_cases e : (s, i) = (s', j)
    · rw [e, update_self]; exact ⟨_, _, rfl⟩
    · rw [update_of_ne e] at h ⊢; exact t.opened i h
  · by_cases l : IsLast z s' j k c ∧ s' = s
    · obtain ⟨l, rfl⟩ := l
      by_cases e : i = j
      · rw [h₂, e, update_self]; nofun
      · have := l i hi; rw [if_neg e] at this
        exact more i (by rw [this.1]; nofun)
    · refine more i (t.done ?_ i hi)
      rw [h₃] at h; split_ifs at h with a
      · rwa [update_of_ne fun e => l ⟨a, e.symm⟩] at h
      · exact h
theorem falls (hE : ∀ k, mean (freshPair s) (fun v => ind (v ∈ E k)) ≤ ε) (x : Call P) (z : State P) : mean (fixed g (host σ false x z)) (fun r => worth s E ε r.2) ≤ worth s E ε z := by
  by_cases t : Tidy s z
  swap
  · rw [worth, if_neg t]; exact mean_le_one _ fun _ => worth_le ..
  have keep (h : ∀ r ∈ (fixed g (host σ false x z)).support, Tidy s r.2 ∧ r.2.done s = z.done s) :
      mean (fixed g (host σ false x z)) (fun r => worth s E ε r.2) ≤ worth s E ε z := mean_le _ fun r hr => worth_same t (h r hr).1 (h r hr).2
  rcases x with x | ⟨s', j⟩ | ⟨s', j, k⟩ | ⟨s', k, r⟩
  · exact keep fun r hr => have k := (AtTables.tosserAt σ g).hash hr; ⟨t.keeps k, congrFun k.2.2 s⟩
  · refine keep fun r hr => ?_
    obtain ⟨a, b, c, -, d⟩ := AtTables.commit hr
    refine ⟨⟨fun i y h => (d _ _ _ h).elim (t.waits i y) fun e => e.1 rfl, fun i h => ?_, a ▸ b ▸ t.done⟩, congrFun b s⟩
    obtain ⟨y, r', e⟩ := t.opened i (a ▸ h)
    exact ⟨y, r', c _ _ e⟩
  swap
  · exact keep fun r hr => have k := (AtTables.reading hr).1; ⟨t.keeps k, congrFun k.2.2 s⟩
  by_cases w : ∃ c, z.vowed (s', j) = some (c, none)
  swap
  · exact keep fun r hr => by rw [AtTables.reveal (fun c e => w ⟨c, e⟩) hr]; exact ⟨t, rfl⟩
  obtain ⟨c, w⟩ := w
  refine (congrArg (mean · _) ((AtTables.tosserAt σ g).late w)).trans_le ?_
  rw [mean_bind]
  by_cases l : IsLast z s' j k c ∧ s' = s
  · obtain ⟨l, rfl⟩ := l
    have free : z.done s' = none := by
      by_contra h
      obtain ⟨y, r, e⟩ := t.opened j (t.done h j (t.waits j c w))
      cases w.symm.trans e
    rw [worth, if_pos t, left, free]
    refine le_trans ?_ (le_min (hE k) (mean_le_one (freshPair s') fun v => ind_le_one (v ∈ E k)))
    rw [freshPair, mean_bind]
    refine mean_mono _ fun v _ => ?_
    rw [mean_bind, mean_map]
    refine mean_mono _ fun u _ => mean_le _ fun r hr => ?_
    obtain ⟨a, b, d⟩ := AtTables.opens hr
    rw [worth, if_pos (t.opens a b d), left, d, if_pos l, update_self]; exact le_rfl
  · refine mean_le _ fun v _ => ?_
    rw [mean_bind]
    refine mean_le _ fun u _ => mean_le _ fun r hr => ?_
    obtain ⟨a, b, d⟩ := AtTables.opens hr
    refine worth_same t (t.opens a b d) ?_
    rw [d]
    by_cases e : IsLast z s' j k c
    exacts [by rw [if_pos e, update_of_ne fun e' => l ⟨e, e'.symm⟩], by rw [if_neg e]]
theorem leaves_any {α β : Type} {T : β → Prop} {f : α → Prog Z V β} (h : ∀ a, Leaves T (f a)) (p : Prog Z V α) : Leaves T (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem mass {β : Type} {E : Set β} (μ : PMF β) : mean μ (fun v => ind (v ∈ E)) = μ.toOuterMeasure E := by
  rw [PMF.toOuterMeasure_apply]
  exact tsum_congr fun v => by by_cases h : v ∈ E <;> simp [h, ind]
end Freshly
open Common hiding box
open Common.Hop Freshly Sessions.Desks MoulinUnaided.EngineWire.Tosses
theorem fresh : Fresh := by
  refine ⟨fun P _ _ B s E ε ε0 hE => ?_, fun P Z V σ z s k r v e => ?_⟩
  · refine (Moment.chance_box ..).trans_le (ENNReal.toReal_le_of_le_ofReal ε0 ?_)
    have none : Averages (Point.law P) 0 fun _ => 0 := ⟨pure false, by simp [lazy_pure], fun _ => by simp [fixed_pure]⟩
    refine ((averages_won ..).le none fun g => ?_).trans_eq (zero_add _)
    rw [zero_add]
    refine ((simulates _ _ _ Unit _ _ (fun x _ => PMF.pure (Classical.choice ?_)) _ (fun _ _ => 0) (B ())).2.2 (worth s E (.ofReal ε)) (fun b z => ?_) 
      (fun x z => falls (fun k => (mass _).trans_le (hE k)) x z) _).trans ?_
    · exact ⟨(Classical.choice (α := x.Ans × State P) ⟨((fixed g (host (points P) false x (.init P))).support_nonempty).choose⟩).1, ()⟩
    · unfold worth; split_ifs
      · by_cases h : b = true ∧ ∃ k v, z.done s = some (k, v) ∧ v ∈ E k
        · obtain ⟨-, k, v, e, h⟩ := h
          rw [left, e]; exact (ind_le_one _).trans_eq (by simp [h, ind])
        · exact (le_of_eq (by simp only [good, ind, if_neg h])).trans zero_le
      · exact ind_le_one _
    · rw [worth, if_pos ⟨nofun, fun _ h => absurd rfl h, fun h => absurd rfl h⟩]; exact min_le_left _ _
  · simp only [host, e]
    rw [← bind_pure_comp, LawfulMonad.bind_assoc]
    refine leaves_any (fun y => ?_) _
    rcases y with _ | m
    · exact .inl rfl
    · dsimp only; rw [if_pos rfl]; exact .inr rfl
end Glaze.Game.Quantum.Tossing
