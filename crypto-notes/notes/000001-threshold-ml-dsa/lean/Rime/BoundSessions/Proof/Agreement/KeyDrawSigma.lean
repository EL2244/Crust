import Rime.BoundSessions.Proof.Agreement.KeyDrawKeyed
import Rime.BoundSessions.Proof.KeyGeneration.DrawSigma
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Cell Cell.draw Cell.own ask base)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.Keygen.Couple (Cp Cq DrawY KTab drawLaw tabled tabled_le val_call)
end Rime.BoundSessions.Agreement.Keygen.Couple
namespace Rime.BoundSessions.Agreement.Keygen.Couple
export Rime.BoundSessions.Keygen.Couple (Host OnSide cq_same drawRoute late lawOf look look_aside look_base look_none look_own look_side not_aside route_eval route_side through through_box through_side)
end Rime.BoundSessions.Agreement.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {S S' : Type}
theorem worth_same (c : Event) (lv : ℕ) {h : Host T S} {h' : Host T S'} {A : S → S' → Prop} {t t'} (a : A t t')
    (e : ∀ z, Cq h h' A (fun _ => A) (call z) (call z)) (B : Caller T) : worth₂ C' ld c lv h h t B ≤ worth₂ C' ld c lv h' h' t' B := by
  rw [← worth_eq, ← worth_eq]; exact cq_same e _ t t' _ _ a fun _ _ _ _ => le_rfl
variable {U : Tab (Below T)} {K : KTab G (DrawY G)}
theorem late_le (c : Event) (B : Caller T) :
    worth₂ C' ld c 2 (late (drawLaw G) drawRoute) (late (drawLaw G) drawRoute) (fun _ => none, [], fun _ => none) B ≤
    worth₂ C' ld c 2 (tabled (lawOf T)) (tabled (lawOf T)) (fun _ => none) B := by
  refine worth_same c 2 (A := fun t t' => t.2.1 = [] ∧ look false t.1 t.2.2 = t') ⟨rfl, look_none⟩ (fun z => ?_) B
  rintro ⟨U, s, K⟩ _ F F' ⟨rfl, rfl⟩ k
  rw [val_call (tabled _)]
  by_cases a : OnSide false z
  · rw [through_side _ (route_side a)]
    exact tabled_le id (PMF.map_id _) (by simp [look_aside a]) (fun v _ => k _ _ _ ⟨rfl, rfl⟩) fun _ v => k _ _ _ ⟨rfl, by exact look_side (U := U) (K := K) (v := some v) a⟩
  · rcases not_aside a with ⟨n, V, x, rfl⟩ | ⟨-, m, V, x, rfl⟩ | ⟨i, -⟩
    · rw [through_box (x := .ask n (V, x)) _ id rfl]
      refine (val_ask _ _ (Keyed.Cell.base n (V, x)) ..).le.trans (tabled_le (z := Keyed.Cell.base n (V, x)) (z' := Sum.inl (Ora.h (.draw n V x))) id (PMF.map_id _) (by simp [look]) (fun v _ => ?_) fun _ v => ?_) <;> rw [val_ret]
      exacts [k _ _ _ ⟨rfl, rfl⟩, k _ _ _ ⟨rfl, by exact look_base (U := U) (K := K) (v := some v)⟩]
    · rw [through_box (x := .eval m (V, x) trivial) _ id (route_eval m V x)]
      refine (val_ask _ _ (Keyed.Cell.own m (V, x)) ..).le.trans (tabled_le (z := Keyed.Cell.own m (V, x)) (z' := Sum.inr (Cell.draw m V x)) id (PMF.map_id _) (by simp [look]) (fun v _ => ?_) fun _ v => ?_) <;> rw [val_ret]
      exacts [k _ _ _ ⟨rfl, rfl⟩, k _ _ _ ⟨rfl, by exact look_own (U := U) (K := K) (v := some v)⟩]
    · cases i
end Rime.BoundSessions.Agreement.Keygen.Couple
