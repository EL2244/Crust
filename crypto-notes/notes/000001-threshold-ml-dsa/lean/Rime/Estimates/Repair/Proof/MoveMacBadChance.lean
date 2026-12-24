import Rime.Estimates.Repair.Proof.MoveMacBadHit
import Rime.Estimates.Repair.Proof.MoveMacWon
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Estimates.Repair.Still.Keygen (Cell Below)
variable {G : Setting} {T : Signer G} {α : Type}

def Fresh (U U' : Tab (V3 T)) (L : List Dig) : Prop :=
  ∃ i, ∃ v : Dig, U (.inl (macPt i)) = none ∧ U' (.inl (macPt i)) = some v ∧ v ∈ L
theorem fresh_congr {U U₁ U' : Tab (V3 T)} (e : SameMacs U U₁) (L : List Dig) : Fresh U U' L ↔ Fresh U₁ U' L := by
  unfold Fresh; simp only [e _]
theorem not_fresh {U U' : Tab (V3 T)} (e : SameMacs U U') (L : List Dig) : ¬ Fresh U U' L := by
  rintro ⟨i, v, a, b, -⟩; rw [e i, a] at b; cases b
theorem ind_le_ind {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p → q) : indB (@decide p dp) ≤ indB (@decide q dq) := by
  by_cases hp : p
  · simp [indB, hp, h hp]
  · simp [indB, hp]
theorem ind_false {p : Prop} {dp : Decidable p} (h : ¬ p) : indB (@decide p dp) = 0 := by simp [indB, h]
theorem hit_le (μ : PMF Dig) (hμ : ∀ a, μ a ≤ unit512) (L : List Dig) :
    avg μ (fun v => indB (decide (v ∈ L))) ≤ L.length * unit512 := by
  induction L with
  | nil => simp [avg, indB]
  | cons a L ih =>
    refine (avg_le_avg (F' := fun v => indB (decide (v ∈ L)) + if v = a then 1 else 0) fun v _ => ?_).trans ?_
    · by_cases e : v = a <;> by_cases e' : v ∈ L <;> simp_all [indB]
    · rw [avg_add, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      refine add_le_add ih ?_
      refine le_of_eq_of_le ?_ (hμ a)
      simp only [avg]; rw [tsum_eq_single a (fun b hb => by simp [hb])]; simp
theorem law3_mac (i : Input) (a : V3 T (.inl (macPt i))) : law3 (T := T) (.inl (macPt i)) a ≤ unit512 := by
  unfold law3 macPt
  simp only [laws, Spot.law, Still.Keygen.SeedUse.law, unif, unit512]
  exact (PMF.uniformOfFintype_apply (α := Dig) a).le
theorem macPath_hit {P : Option (Input × Dig) → α → Prop} {p : Mid T α} (h : MacPath P p) (t : Still.State T)
    (U : Tab (V3 T)) (L : List Dig) :
    avg (lazyT law3 (p.serve down t) U) (fun r => indB (decide (Fresh U r.2 L))) ≤ L.length * unit512 := by
  induction p generalizing t U with
  | ret a =>
    simp only [Prog.serve, lazyT_ret, avg_pure, ind_false (not_fresh (fun _ => rfl) L)]; exact zero_le
  | draw q k ih =>
    simp only [Prog.serve, lazyT_draw, avg_bind]
    exact (avg_le_avg fun b hb => ih b (h b hb) t U).trans (avg_const ..).le
  | ask y k ih =>
    rcases y with x | z
    · rw [serve_below, lazyT_bind, avg_bind]
      refine (avg_le_avg fun r₁ h₁ => ?_).trans (avg_const ..).le
      have e : SameMacs U r₁.2 := fun _ => second_spot _ U r₁ h₁ _
      simp only [fresh_congr e]
      exact ih r₁.1.1 (h _) r₁.1.2 r₁.2
    · change avg (lazyT law3 (.ask (.inl z) fun v => (k v).serve down t) U) _ ≤ _
      cases hz : isMac z with
      | false =>
        have h' := macPath_nonmac hz h
        cases e : U (.inl z) with
        | some v => rw [lazyT_ask_some _ e]; exact ih v (h' v) t U
        | none =>
          rw [lazyT_ask_none _ e, avg_bind]
          refine (avg_le_avg fun v _ => ?_).trans (avg_const ..).le
          have key : ∀ U' : Tab (V3 T), SameMacs U U' → avg (lazyT law3 ((k v).serve down t) U')
              (fun r => indB (decide (Fresh U r.2 L))) ≤ L.length * unit512 := fun U' e' => by
            simp only [fresh_congr e']; exact ih v (h' v) t U'
          exact key _ (sameMacs_update (ne_macPt hz) v)
      | true =>
        obtain ⟨i, rfl⟩ := isMac_eq hz
        have h' := macPath_mac h
        cases e : U (.inl (macPt i)) with
        | some v =>
          rw [lazyT_ask_some _ e]
          refine (avg_le_avg fun r hr => (ind_false (not_fresh (nomac_serve (h' v).1 t U r hr) L)).le).trans ?_
          rw [avg_const]; exact zero_le
        | none =>
          rw [lazyT_ask_none _ e, avg_bind]
          have key (v : Dig) (U' : Tab (V3 T)) (h₁ : U' (.inl (macPt i)) = some v)
              (h₂ : ∀ i', i' ≠ i → U' (.inl (macPt i')) = U (.inl (macPt i'))) :
              avg (lazyT law3 ((k v).serve down t) U') (fun r => indB (decide (Fresh U r.2 L))) ≤
                indB (decide (v ∈ L)) := by
            refine le_trans (avg_le_avg (F' := fun _ => indB (decide (v ∈ L))) fun r hr => ind_le_ind ?_) (avg_const _ _).le
            rintro ⟨i', v', a, b, c⟩
            have s := nomac_serve (h' v).1 t U' r hr i'
            by_cases n : i' = i
            · subst n; rw [s, h₁] at b; cases b; exact c
            · rw [s, h₂ i' n, a] at b; cases b
          refine le_trans (avg_le_avg fun v _ => ?_) (hit_le (law3 (T := T) (.inl (macPt i))) (law3_mac i) L)
          apply key
          · exact upd_self U _ _
          · exact fun i' n => upd_ne U _ fun q => n (macPt_inj (Sum.inl.inj q))
end Rime.Estimates.Repair.Moves.MacHop
