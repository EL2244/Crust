import Fips204.Proof.EmptyContext
import Fips204.Proof.UniformMatrix
import Common.Ladder.Pruned
import Common.OracleGames.Proof.AlikeLaw
/-! # The join of the steps from key-only forgery to Algorithms 2 and 3 -/
noncomputable section
namespace Fips204
open Common Common.Ladder Classical

theorem alike_via {Q Q' α : Type} {A : Q → Type} {A' : Q' → Type} {p p' : Prog Q A α} (h : Alike p p')
    (g : (x : Q) → Prog Q' A' (A x)) : Alike (p.via g) (p'.via g) := by
  induction h with
  | ret a => exact .ret a
  | ask x _ ih => exact Alike.bind_right _ ih
  | map q f _ ih => exact .map q f ih
  | sure b k => exact .sure b _
  | split q f k => exact .split q f _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
theorem law_calls {Q α : Type} {A : Q → Type} {o : Q → Bool} {p : Prog Q A α} {n : ℕ} (h : p.Calls o n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem probing_alike (pre S G b) {B B' : RomForger} (h : ∀ k, Alike (B k) (B' k)) (k) :
    Alike (probing pre S G b B k) (probing pre S G b B' k) :=
  Alike.bind_left (alike_via (alike_via (Alike.bind_right _ fun _ => h _) _) _) _
theorem outward_alike {Q : Type} {V : Q → Type} {B B' : InnerForger V} (h : ∀ k, Alike (B k) (B' k)) (k) :
    Alike (outward B k) (outward B' k) := Alike.bind_left (alike_via (h k) _) _
theorem outerChance_alike (strong full G b) {B B' : OuterForger fun _ : Bytes => Long} (h : ∀ k, Alike (B k) (B' k)) :
    outerChance strong full G b B = outerChance strong full G b B' :=
  congrArg ENNReal.toReal (MeasureTheory.lintegral_congr fun _ => congrArg _ ((Prog.Same.of_alike
    (Alike.bind_right _ fun _ => Alike.bind_left ((h _).serve_left _ _) _)).pr _))
theorem spends_result {Q α : Type} {A : Q → Type} {P : α → Prop} {p : Prog Q A α} (h : Leaves P p) :
    Law.Spends (fun _ => false) p 0 fun a _ => P a := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨le_rfl, fun r => ih r (h r)⟩
theorem leaves_map {Q α β : Type} {A : Q → Type} {P : β → Prop} {f : α → β} (h : ∀ a, P (f a)) (p : Prog Q A α) :
    Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw d k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_prune {Q α : Type} {A : Q → Type} {P : α → Prop} {p : Prog Q A α} (h : Leaves P p) : Leaves P (prune p) := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun _ => ih _ (h _)
  | ask x k ih => exact fun r => ih r (h r)
theorem fromKeyOnly : FromKeyOnly := fun τ B q c => by
  obtain ⟨e, c'⟩ := emptyContext_holds true Stock.key 55 B q c
  let B' : KeyOnly .rom := fun k => prune (emptyContext B k)
  have a (k) : Alike (LowBits.silent .rom B' k) (LowBits.silent .rom (emptyContext B) k) := alike_via (prune_alike _) _
  have a' (G k) : Alike (outward (probing [0, 0] τ.S G τ.b (LowBits.silent .rom B')) k) (τ.forger B G k) :=
    outward_alike (probing_alike _ _ _ _ a) k
  have n (k) : (LowBits.silent .rom B' k).Calls (·.isLeft) (q + 1) ∧ (LowBits.silent .rom B' k).Calls (·.isRight) 0 :=
    ⟨LowBits.calls_left (prune_calls (c' k)), LowBits.calls_up _⟩
  have f (k) : KeepsForm (LowBits.silent .rom B' k) :=
    spends_via (spends_result (P := fun r : Bytes × Sig => Formed r.1)
      (leaves_prune fun _ => leaves_map (P := fun r : Bytes × Sig => Formed r.1) (fun r : Bytes × Sig => formed_empty r.1) _)) fun _ _ => ⟨le_rfl, fun _ => trivial⟩
  obtain ⟨one, two⟩ := bothBridges τ.b (q + 1) 0 false τ.D τ.n τ.S _ τ.admitted τ.long τ.covers n
  refine ⟨e.trans ?_, fun G k => ⟨?_, ?_⟩⟩
  · have s : World.rom.nma65 true (emptyContext B) = World.rom.euf65 true τ.b.tries (LowBits.silent .rom B') :=
      (LowBits.Main.keyOnly .rom true Stock.key τ.b.tries _).trans (games_alike _ _ a).1.symm
    have t := two f
    simp only [fun G => outerChance_alike false false G τ.b (a' G), zero_add] at t
    refine (add_le_add (s.trans_le t) le_rfl).trans_eq ?_
    simp only [Target.chance, Target.loss, add_assoc]
  · refine ((a' G k).calls_iff _).1 (law_calls ?_)
    simpa only [Bool.decide_eq_true] using (external.2.2.2.2.2 _ _ true _).2 _
      (fun k => by simpa only [Bool.decide_eq_true] using ((one [0, 0]).2 G k).1) k
  · refine ((a' G k).calls_iff _).1 (law_calls ?_)
    have r {α β : Type} : (fun x : α ⊕ β => decide (x.isLeft = false)) = (·.isRight) := funext fun x => by cases x <;> rfl
    exact r ▸ (external.2.2.2.2.2 _ _ false _).2 _ (fun k => r ▸ zero_add (2 ^ 38) ▸ ((one [0, 0]).2 G k).2) k
set_option exponentiation.threshold 600 in
theorem keyOnlySize : KeyOnlySize := fun τ q => by
  have hk := Sizes.keyFails_above τ.admitted
  have hf := Sizes.ballFails_above τ.admitted
  have k0 : 0 ≤ keyFails τ.b := ENNReal.toReal_nonneg
  have b0 : 0 ≤ ballFails τ.b := ENNReal.toReal_nonneg
  have T : (τ.b.tries : ℝ) ≤ 13107 := by exact_mod_cast τ.admitted.2.2.2
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  unfold Target.loss lossOnH
  refine ⟨by positivity, ?_⟩
  push_cast
  have t : (2 ^ 38 * τ.b.tries + (q + 1 + 2 ^ 38) + 1) * ballFails τ.b ≤ (2 ^ 38 * 13107 + (q + 1 + 2 ^ 38) + 1) * (1 / 2 ^ 340) := by
    gcongr
  norm_num at hk t ⊢
  linarith
theorem targetExists : TargetExists :=
  let ⟨D, h⟩ := inputsFinite
  ⟨⟨.least, D, 894, LowBits.Main.solver.1.some, ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by decide, by decide, by decide⟩, by decide, h⟩⟩
end Fips204
