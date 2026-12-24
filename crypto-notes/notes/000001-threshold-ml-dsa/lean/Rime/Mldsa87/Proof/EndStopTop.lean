import Rime.Mldsa87.Proof.EndSpec
import Rime.Mldsa87.Proof.EndStopDoom
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Stopping
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Sess.Box (Le)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] {O : Opener ρ Cn} {α β : Type}

theorem on_split {Z I Q σ : Type} {V : Z → Type} {R : Q → Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (X : α → σ → Prog Z V β) (E E₁ E₂ : β → Bool)
    (hE : ∀ b, E b = true → E₁ b = true ∨ E₂ b = true) (A : I → Prog Q R α) :
    (Game.on ν f h fun a s => E <$> X a s).chance A ≤
      (Game.on ν f h fun a s => E₁ <$> X a s).chance A + (Game.on ν f h fun a s => E₂ <$> X a s).chance A := by
  let q := lazy ν (play f h X A) fun _ => none
  have e (E : β → Bool) : (Game.on ν f h fun a s => E <$> X a s).chance A = (avg q fun b => indB (E b)).toReal := by
    rw [chance_on, ← map_true, ← lazy_map, ← play_map]
  have fin (E : β → Bool) : (avg q fun b => indB (E b)) ≠ ⊤ := map_true q E ▸ PMF.apply_ne_top _ _
  rw [e, e, e, ← ENNReal.toReal_add (fin _) (fin _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, fin _⟩)
    ((avg_le_avg (F' := fun b => indB (E₁ b) + indB (E₂ b)) fun b _ => ?_).trans (le_of_eq ?_))
  · have := hE b; revert this; cases E b <;> cases E₁ b <;> cases E₂ b <;> simp [indB]
  · simp only [avg, mul_add, ENNReal.tsum_add]

instance (z : Cell ρ T) : Countable (Cell.Ans Cn z) := by cases z <;> infer_instance
variable (T) (O) in
def Lg (E : Bool × Seen (Cell.Ans (ρ := ρ) (T := T) Cn) → Bool) :
    Game (Key × Mat) (Call.Reply (ρ := ρ) (T := T)) (Dig × Bytes) :=
  Game.on Cell.law ((fun r => (r.1.1, r.1.2, r.2)) <$> (start (Cn := Cn) T).serve (logger watch) [])
    (fun x s => if Call.isOra x then (fun r => (r.1, r.2, s.2)) <$> (answer O .first x s.1).via (route s.1.slots)
      else (fun r => (r.1.1, r.1.2, r.2)) <$> ((answer O .first x s.1).via (route s.1.slots)).serve (logger watch) s.2)
    fun a s => E <$> ((ending O .first .given a s.1).via (route s.1.slots)).serve (logger watch) s.2
theorem logged_eq (P : Bool → Seen (Cell.Ans (ρ := ρ) (T := T) Cn) → Prop) :
    (mid T O).logged Call.isOra watch (fun b _ l => P b l) = Lg T O fun r => @decide (P r.1 r.2) (Classical.propDecidable _) := by
  simp only [Game.logged, mid, Game.on, raise_lower, Lg]
  congr
theorem doom_le (B : Caller ρ T) :
    (Lg T O fun r => @decide (r.1 = true ∧ ¬ ∃ a ∈ r.2, a.2 ∈ rare Cn a.1) (Classical.propDecidable _)).chance B ≤ (world T O true true .plain .given).chance B := by
  rw [world_eq]
  refine Sess.Box.on_le_doom Cell.law (fun s => ∃ a ∈ s.2, a.2 ∈ rare Cn a.1) (fun _ s t => s.1 = t ∧ Inv t)
    (fun g => ?_) (fun g x s hs r hr => ?_) (fun g a s hs => ?_) (fun g x s t hs ht => ?_) (fun g a s t ht => ?_) B
  · rw [fixed_map]
    exact le_logger_map _ fun r hr => ⟨rfl, rfl, fixed_leaves g (leaves_logger start_inv []) r hr⟩
  · by_cases hx : Call.isOra x = true
    · rw [if_pos hx, fixed_map] at hr
      obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact hs
    · rw [if_neg hx, fixed_map] at hr
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨c, hc, h⟩ := hs
      exact ⟨c, fixed_leaves g (log_grows watch _ s.2) r' hr' c hc, h⟩
  · rw [fixed_map]
    refine map_true_zero fun r hr => ?_
    rw [decide_eq_false_iff_not]
    intro h
    obtain ⟨c, hc, hr2⟩ := hs
    exact h.2 ⟨c, fixed_leaves g (log_grows watch _ s.2) r hr c hc, hr2⟩
  · obtain ⟨s1, l⟩ := s
    obtain ⟨rfl, hI⟩ := ht
    exact step_le g x s1 l hI hs
  · obtain ⟨s1, l⟩ := s
    obtain ⟨rfl, -⟩ := ht
    show (fixed g (_ <$> ((ending O .first .given a s1).via (route s1.slots)).serve (logger watch) l)) true ≤ _
    rw [ending_route, fixed_map]
    calc _ ≤ (PMF.map Prod.fst (fixed g ((ending O .plain .given a s1).serve (logger watch) l))) true :=
          map_true_le fun r h => by simp only [decide_eq_true_eq] at h; exact h.1
      _ = _ := by rw [logger_fst]
theorem lg_split (B : Caller ρ T) : (Lg T O fun r => @decide (r.1 = true) (Classical.propDecidable _)).chance B ≤
    (Lg T O fun r => @decide (r.1 = true ∧ ¬ ∃ a ∈ r.2, a.2 ∈ rare Cn a.1) (Classical.propDecidable _)).chance B + (Lg T O fun r => @decide (∃ a ∈ r.2, a.2 ∈ rare Cn a.1) (Classical.propDecidable _)).chance B := by
  refine on_split Cell.law _ _ _ _ _ _ (fun b hb => ?_) B
  simp only [decide_eq_true_eq] at hb ⊢
  by_cases h : ∃ a ∈ b.2, a.2 ∈ rare Cn a.1
  · exact .inr h
  · exact .inl ⟨hb, h⟩
theorem stops (G : Given) : Stops := by
  intro ρ T Cn _ _ O B _ _ _ _ v _ N hv _ _ hN
  have hs : (Lg T O fun r => @decide (∃ a ∈ r.2, a.2 ∈ rare Cn a.1) (Classical.propDecidable _)).chance B ≤ shared ρ v N :=
    (congrArg (Game.chance · B) (logged_eq (T := T) (O := O) fun _ l => ∃ a ∈ l, a.2 ∈ rare Cn a.1)).symm.trans_le
      (mid_rare (O := O) G B v N hv hN)
  have e1 : (world T O true true .first .given).chance B = (Lg T O fun r => @decide (r.1 = true) (Classical.propDecidable _)).chance B :=
    (first_mid B).trans (((G.tools.collides _ _ _ _ (mid T O) Call.isOra watch B).1.symm).trans
      (congrArg (Game.chance · B) (logged_eq fun b _ => b = true)))
  rw [e1]
  exact (lg_split B).trans (add_le_add (doom_le B) hs)
end Rime.Mldsa87.Ideal.Stopping

namespace Rime.Mldsa87.Ideal
theorem stops (G : Given) : Stops := Stopping.stops G
end Rime.Mldsa87.Ideal
