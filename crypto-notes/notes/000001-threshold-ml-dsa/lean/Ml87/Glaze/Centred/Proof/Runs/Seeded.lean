import Ml87.Glaze.Centred.Statement.SeededRun
import Ml87.Glaze.Centred.Proof.Runs.SeededMoves
import Ml87.Glaze.Centred.Proof.Runs.SignsAfter
-- A copy of `Glaze.Centred.Proof.Runs.Seeded` at the constants of ML-DSA-87.
/-! # A key from one secret signs -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Serves
open Finset hiding image
open scoped ENNReal
namespace Secret.Path
variable {Γ : Setting} {π : Coined} {α : Type} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop}

/-- The steps outside sessions. -/
def slow : Move (scheme₅ π.toPrimitives D test) → Bool | .step _ _ x => outside x | _ => false
/-- A network with few steps outside sessions that can reach a goal on its output with fresh draws can reach it from seeds. -/
theorem from_seeds {R₀ Qa Qs Qr m : ℕ} {A : Adversary (scheme₅ π.toPrimitives D test) α} (few : (A ((), fun _ => none)).Calls slow m)
    (small : 3 * m + Γ.ρ.N + 1 < Fintype.card Dig) (goal : α → Prog (Hash₅ Γ π.toPrimitives) (Hashes₅ Γ π.toPrimitives) Prop)
    (h : 0 < (modelOn D test True True _ _ _ R₀ Qa Qs Qr).adv (.random laws₅) ∅ (fun y _ => goal y) A) :
    0 < (model₀ π D test R₀ Qa Qs Qr).adv (.random laws₀) ∅ (fun y _ => onOracles (goal y)) (carried₀ A) := by
  have none' : join (π := π) (Γ := Γ) (fun _ => none) (fun _ => none) = fun _ => none := funext fun | .inl _ => rfl | .inr _ => rfl
  simp only [Model.adv, pr_val, Model.game, Model.play, LawfulMonad.bind_assoc, pure_bind, notMem_empty, if_false] at h ⊢
  replace h := (ENNReal.toReal_pos_iff.1 h).1.ne'
  rw [val_same (keys_same π.id_eq _), val_sample] at h
  obtain ⟨a, -, h⟩ := mean_ne.1 h
  rw [val_same (keys_same π.kem_eq _), val_sample] at h
  obtain ⟨b, -, h⟩ := mean_ne.1 h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (Γ.ρ.N + 1)) (β := Dig) (by rw [Fintype.card_fin]; omega)
  let s (l : Party Γ.ρ) : Dig := e l.succ - e 0
  have inj : Injective s := fun x y q => Fin.succ_injective _ (e.injective (sub_left_injective q))
  let c : Coins Γ := fun l => (a l, b l)
  have at' (l) := any_at (P := univ) inj.injOn (mem_univ l)
  have blank (z : Hash₀ π Γ) (hz : ∀ x ∈ nameOf z, x ∉ Finset.image s univ) : filled univ s c z = none := by
    rcases z with _ | (y | y | _ | _ | _ | _ | _ | _ | _ | _) <;>
      first | rfl | simp only [filled, any_none fun l m e => hz y rfl (mem_image.2 ⟨l, m, e⟩), Option.map_none]
  refine ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top ENNReal.one_ne_top (val_le_one ..))
  rw [val_sample]
  refine mean_ne.2 ⟨s, PMF.mem_support_uniformOfFintype s, (early (P := univ) inj.injOn _).trans_ne (mean_ne.2 ⟨c, PMF.mem_support_uniformOfFintype c, ?_⟩)⟩
  refine (val_each (v := keysOf c) (fun l k => ?_) _).trans_ne ?_
  · simp only [LawfulMonad.bind_assoc, pure_bind]
    rw [val_old (v := (c l).1) (by simp only [filled, at', Option.map_some]), val_old (v := (c l).2) (by simp only [filled, at', Option.map_some])]; rfl
  refine play_reach (W := 3 * m + Γ.ρ.N) (U := ∅) (sk := secretsOf c) R₀ Qa Qs Qr (fun _ => rfl) (p := (A ((), fun _ => none)).via moved₀)
    (via₀ (fun | .corrupt _ => trivial | .oracle _ | .step .. | .ideal .. => Prog.Calls.call_zero rfl _) _)
    (by simpa using Prog.Calls.via (o' := costly) (g := moved₀) (k := 1) (fun | .corrupt _ => trivial | .oracle _ | .step .. | .ideal .. => (Prog.Calls.call _).mono (one_mul _).ge) few)
    (opening ∅ (keysOf c)) ⟨nofun, fun _ _ _ => Nat.zero_le _⟩ (K := fun r => onOracles (goal r.1)) (K' := fun r => onOracles (goal r.1))
    (fun r _ _ => .of_eq (d := fun _ => onOracles (goal r) >>= pure) (fun _ => (bind_pure _).symm) (bind_pure _).symm
      (both (via₀ (fun _ => Prog.Calls.call_zero rfl _) _) fun _ => .pure _)) small ((s, fun _ => 0), Finset.image s univ, filled univ s c) (fun _ => none)
    ⟨⟨fun l => ⟨sub_ne_zero.2 (e.injective.ne (Fin.succ_ne_zero l)), by simp only [filled, at', Option.map_some, c], by simp only [filled, at', Option.map_some, c]⟩,
      nofun, nofun⟩, blank, Finset.image s univ, ?_, Subset.rfl,
      fun z q x hx => by_contra fun u => q (blank z fun y hy => Option.mem_unique hx hy ▸ u)⟩ ?_
  · have := card_image_le (s := univ) (f := s); simp at this; omega
  · have e : ((A ((), fun _ => none)).via moved₀).serve (answer₅ R₀ Qa Qs Qr) = fun g =>
        onOracles ((A ((), fun _ => none)).serve (modelOn D test True True _ _ _ R₀ Qa Qs Qr).answer g) := funext fun g => by
      rw [serve_via, onOracles, via_serve]
      refine congrArg (Prog.serve · _ g) (funext fun x => funext fun g => ?_)
      cases x <;> simp only [moved₀, serve_call, serve_pure, answer₅, onOracles, Model.answer, via_map, via_call, modelOn, Model.static, false_and, if_false, via_pure]
    rw [e, ← none', val_up]
    simp only [View.fresh, opening, log₅, List.map_map, toList_empty, List.map_nil] at h ⊢
    rw [val_bind] at h
    refine (congrArg _ (funext fun r => ?_)).trans_ne h
    rw [← bind_pure (onOracles _), val_up]
    exact congrArg _ (funext fun _ => mean_lawWith_pure ..)
variable [Inhabited π.kem.CT] [Inhabited π.sig.Sig]
theorem everyone_calls (x st) : (everyone (π := π.toPrimitives) (D := D) (test := test) (own := True) (binds := True) x st).Calls slow Γ.ρ.N := by
  have code {β : Type} (i) (p : Prog _ _ β) : (Rounds.obey (S := scheme₅ π.toPrimitives D test) i p).Calls slow 0 := by
    induction p with
    | ret a => trivial
    | draw l k ih => exact ih
    | ask x k ih =>
      cases x <;> rw [Rounds.obey]
      exacts [⟨le_rfl, ih⟩, ⟨le_rfl, fun | some y => ih y | none => trivial⟩]
  have loop {β γ : Type} {f : β → γ → Net π.toPrimitives D test True True β} (h : ∀ y i, (f y i).Calls slow 1) (l : List γ) (y) : (l.foldlM f y).Calls slow l.length := by
    induction l generalizing y with
    | nil => trivial
    | cons i l ih => exact (h y i).bind_le ih (by simp [add_comm])
  exact (loop (fun _ _ => elim₀ (Prog.Calls.call_one _).map fun _ => ((code ..).mono (Nat.zero_le _)).map) ..).mono (List.length_finRange).le
theorem relayed_calls (st k) : (relayed (π := π.toPrimitives) (D := D) (test := test) (own := True) (binds := True) st k).Calls slow ((k + 1) * Γ.ρ.N) := by
  induction k with
  | zero => exact (everyone_calls ..).map.mono (by omega)
  | succ k ih => exact ih.bind_le (fun _ => (everyone_calls ..).map) (by ring_nf; rfl)
theorem signing_calls (kept J last x) : (signingAfter (π := π.toPrimitives) (D := D) (test := test) (own := True) (binds := True) kept J last x).Calls slow (6 * Γ.ρ.N) := by
  have z (y) : (call (.oracle y) : Net π.toPrimitives D test True True _).Calls slow 0 := Prog.Calls.call_zero rfl _
  refine Prog.Calls.bind_le (a := 6 * Γ.ρ.N) (b := 0) ((relayed_calls _ 4).bind_le (b := Γ.ρ.N) (fun _ => bind₀ (bind₀ (z _) fun _ => bind₀ (z _) fun _ => bind₀ (z _) fun _ =>
    bind₀ (z _) fun _ => bind₀ (z _) fun _ => trivial) fun _ => (everyone_calls ..).bind_le (b := 0) (fun _ => trivial) le_rfl) (by omega))
    (fun _ => (via₀ (fun y => ?_) _).map) le_rfl
  rcases y with _ | ⟨_, _, (_ | _ | _ | _ | _) | _⟩ | _ | _ <;> first | trivial | exact Prog.Calls.call_zero rfl _ | exact (Prog.Calls.call_zero rfl _).map
end Secret.Path
open Secret.Path

theorem signsFromSeeds : SignsFromSeeds := by
  intro ρ row fixed L Γ D π _ _ R₀ Qa Qs Qr kept J last sure keys runs centred file fits B cap hl
  have few : ρ.N ≤ 25 := (by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 25) ρ row
  have := from_seeds (signing_calls kept J last _) (by rw [show Fintype.card Dig = 256 ^ 64 by simp [Dig]]; change 3 * (6 * ρ.N) + ρ.N + 1 < _; omega) _
    (signsAfter ρ row fixed L π.toPrimitives R₀ Qa Qs Qr ∅ kept J last sure keys runs centred file fits B cap hl (notMem_empty _))
  refine this.trans_eq (congrArg (fun k => Model.adv _ _ _ k _) (funext fun y => funext fun _ => ?_))
  rcases y with ⟨x, A, _ | σ⟩
  · rfl
  · exact via_accepts' ..

end Glaze.Game.Generated
