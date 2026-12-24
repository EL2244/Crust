import Ogive.Proof.Adaptive.ThreeSteps
import Ogive.Proof.Adaptive.NoDraw
import Common.Tools.Ring
import Common.Tools.Norm
/-! # Three signers: the adaptive state beside the static one, and the moves that both games answer alike -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Common.Hop
theorem Adaptive.image_standIn (A : Mat) (t : Vec 6 Fq) : image A (Adaptive.standIn t) = t := by
  unfold Common.image Adaptive.standIn
  simp [modq_centred, show modq (0 : Vec 5 ℤ) = 0 from funext fun _ => Int.cast_zero, app_zero]
theorem Adaptive.sum_held {ι : Type} [Fintype ι] [DecidableEq ι] (A : Mat) (s : ι → Pair) (i : ι) :
    image A (∑ v, update s i (Adaptive.standIn (image A (s i))) v) = image A (∑ v, s v) := by
  rw [image_sum, image_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases c : v = i
  · rw [c, update_self, Adaptive.image_standIn]
  · rw [update_of_ne c]
namespace Three.Adaptive
open Ogive.Adaptive
variable {Γ : Setting} {u : Γ.Party} (g : Table .three (Γ.beside u))

/-- The table that the party i reads. -/
abbrev sight (i : Γ.Party) : Table .three (Γ.beside i) := view (pull (Γ := Γ.beside i) u g)
/-- A request to the party i, in the adaptive game and in the static one. -/
theorem tw_request (a x) {m : Move Γ} (hm : Asks m) {i : Γ.Party} (hi : party m = i) {k : Keeper (Γ.beside i)} {τ : Three.State (Γ.beside u)}
    {key : Option (Γ.Party → Pair)} (hk : τ.key = key) (h : Alike (Γ := Γ.beside i) g k (τ.keepers i)) :
    Tw (sight g i) g (alone (Γ := Γ.beside i) a (key.map (held a.2 i)) k (m.recast i)) (Three.answer a x (m.recast u) τ)
      fun r r' => m.back i r.1 = m.back u r'.1 ∧ ∃ k', Alike (Γ := Γ.beside i) g r.2.1 k' ∧
        r'.2 = { τ with keepers := update τ.keepers i k', log := r.2.2.map (Entry.recast (Γ := Γ.beside i) u) ++ τ.log } := by
  have ag (i : Γ.Party) : Agree (Γ := Γ.beside i) u (sight g i) g := agree_view (Γ := Γ.beside i) u g
  have hs (i : Γ.Party) (s : Γ.Party → Pair) : ∀ v ≠ i, held a.2 i s v = s v := fun v c => update_of_ne c ..
  have hv (i : Γ.Party) (s : Γ.Party → Pair) : vector (Γ := Γ.beside i) a.2 (held a.2 i s) = vector (Γ := Γ.beside u) a.2 s := sum_held ..
  have one {α : Type} {i : Γ.Party} {key} {k : Keeper (Γ.beside i)} {p : Keeper (Γ.beside i) → Code (Γ.beside i) (α × _)} {q : Keeper (Γ.beside u) → Code (Γ.beside u) (α × _)}
      (e : Tw (sight g i) g (p k) (q (τ.keepers i)) fun y y' => y.1 = y'.1 ∧ Alike (Γ := Γ.beside i) g y.2 y'.2) :
      Tw (sight g i) g ((fun r => (r.1, r.2.keepers i, r.2.log)) <$> Three.State.at ⟨true, key, fun _ => none, 0, fun _ => k, []⟩ i p) (τ.at i q)
        fun r r' => r.1 = r'.1 ∧ ∃ k', Alike (Γ := Γ.beside i) g r.2.1 k' ∧
          r'.2 = { τ with keepers := update τ.keepers i k', log := r.2.2.map (Entry.recast (Γ := Γ.beside i) u) ++ τ.log } := by
    unfold Tw Three.State.at at *
    simp only [eval_map, update_self]
    exact ⟨e.1, _, e.2, rfl⟩
  have same {i : Γ.Party} : τ = { τ with keepers := update τ.keepers i (τ.keepers i), log := List.map (Entry.recast (Γ := Γ.beside i) u) [] ++ τ.log } := by
    rw [update_eq_self]; rfl
  obtain ⟨dealt, _, making, attempts, keepers, log⟩ := τ
  obtain rfl : _ = key := hk
  rename_i key
  cases m with
  | commit j pid b K => obtain rfl : j = i := hi; simp only [alone, Move.recast, Three.answer]; refine one ?_; exact tw_commit (ag j) a.2 pid h b K
  | «open» j pid b K cm sum => obtain rfl : j = i := hi; simp only [alone, Move.recast, Three.answer]; refine one ?_; exact tw_open (ag j) pid h b K cm sum
  | take j pid b K sd => obtain rfl : j = i := hi; simp only [alone, Move.recast, Three.answer]; refine one ?_; exact tw_takeBlock (ag j) pid h b K sd
  | reclaim j d₁ value => obtain rfl : j = i := hi; simp only [alone, Move.recast, Three.answer]; refine one ?_; exact tw_reclaim h d₁ value
  | score j d₁ r =>
    obtain rfl : j = i := hi
    cases key with
    | none => exact ⟨rfl, _, h, same⟩
    | some s =>
      simp only [alone, Move.recast, Three.answer, Option.map_some, Option.elim_some, hv]; refine one ?_
      have := tw_score (ag j) h a.2 (vector (Γ := Γ.beside u) a.2 s) (hs j s) d₁ (r.recast j)
      cases r <;> exact this
  | release j d₁ n told =>
    obtain rfl : j = i := hi
    cases key with
    | none => exact ⟨rfl, _, h, same⟩
    | some s =>
      simp only [alone, Move.recast, Three.answer, Option.map_some, Option.elim_some]; refine one ?_; exact tw_release (ag j) h a.2 (hs j s) d₁ n told
  | list j r =>
    obtain rfl : j = i := hi
    simp only [alone, Move.recast, Three.answer]
    refine Tw.left (Tw.orElse' ⟨rfl, _, h, same⟩ (TwO.bind (R := fun s s' => s = held (Γ := Γ) a.2 j s') (TwO.need ?_) ?_))
    · cases key <;> constructor; rfl
    rintro _ s rfl
    have two (pk pk' : PK) (e : pk = pk') : TwO (sight g j) g (list k pk (r.recast j)) (list (keepers j) pk' (r.recast u))
        fun y y' => y.1 = y'.1 ∧ y.2.1 = y'.2.1 ∧ Alike (Γ := Γ.beside j) g y.2.2 y'.2.2 := e ▸ tw_list (ag j) h pk (r.recast j)
    refine TwO.bind (two _ _ (congrArg (PK.of a) (hv j s))) ?_
    rintro ⟨z, d, k₁⟩ ⟨z', d', k₁'⟩ ⟨rfl, rfl, e⟩
    exact TwO.pure ⟨rfl, k₁', by simpa using e, rfl⟩
  | _ => exact hm.elim
end Three.Adaptive
end Ogive
