import Nunatak.ReadsOn.Statement
import Fips204.ReadsOn.Proof.Last
noncomputable section
namespace Nunatak.Whole.Signed.Late.ReadsOn
open Classical Common Nunatak.Protocol Nunatak.Engine
open _root_.ReadsOn (whole RunsOut passes accepts_pure passes_whole passes_fixed pr_never)
open Keygen.Signed (timed Scheme Said Note Adversary)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} {c : Party}
  {code : Party → Said κ → Bytes} {e : B32 ≃ F.E} {e' : B32 ≃ M.F}
  {Fw : PairKey → Sid → Wire.Record F M L} {D : Keygen.Wire.Code G L'} {nm : Keygen.Str64 → Bytes → Keygen.Str64}
  {Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag} {prf : PairKey → Keygen.Name → Bytes.Both L L' × Keygen.KRec G} {expandA : Rho → Mat}
  {dg : Keygen.Signed.Digest G κ Γ} {α β : Type}

theorem timed_map (E) (f : α → β) (B : Adversary G κ Γ (Raw L) α) :
    timed c code D nm Mac prf expandA dg E (f <$> B) = timed c code D nm Mac prf expandA dg (fun y => E (f y)) B := by
  simp only [timed, serve_map, Functor.map_map]
theorem timed_or (B : Adversary G κ Γ (Raw L) α) {E E' E''} (i : ∀ y past N, E y past N → E' y past N ∨ E'' y past N) :
    timed c code D nm Mac prf expandA dg E B ≤ timed c code D nm Mac prf expandA dg E' B + timed c code D nm Mac prf expandA dg E'' B := by
  simp only [timed, via_map, ← _root_.map_bind]
  exact Env.pr_le_add_of_imp _ _ fun _ _ => i _ _ _
theorem timed_never (B : Adversary G κ Γ (Raw L) α) {E} (i : ∀ y past N, ¬ E y past N) : timed c code D nm Mac prf expandA dg E B = 0 := by
  simp only [timed, via_map, ← _root_.map_bind]
  exact pr_never _ _ fun _ => i _ _ _
/-- The last test on how a run ends. -/
def verdict (strong : Bool) (H' : Bytes → Out) (y : End) : Prop := y.1.elim y.2 fun o =>
  (passes H' 55 o.1.1 o.1.2.1 o.1.2.2 ∧ if strong then (o.1.2.1, some o.1.2.2) ∉ o.2 else o.1.2.1 ∉ o.2.map Prod.fst) ∨ y.2
theorem verdict_whole {strong} {X : Fips204.Xof} {y : End} (h : verdict strong (whole X) y) :
    verdict strong X.out y ∨ ∃ o ∈ y.1, RunsOut X.out o.1.2.2.ct := by
  obtain ⟨_ | o, free⟩ := y <;> simp only [verdict, Option.elim] at h ⊢
  · exact .inl h
  · rcases h with ⟨h, n⟩ | h
    exacts [(passes_whole h).imp (.inl ⟨·, n⟩) (⟨o, rfl, ·⟩), .inl (.inr h)]
theorem later_or {k : ℕ} {a b d j : Prop} {past} {N : List (Note κ Γ)} (i : a → b ∨ d) (h : WinsLater c (k, a) past N ∧ j) :
    (WinsLater c (k, b) past N ∧ j) ∨ d := (i h.1.1).imp_left fun x => ⟨⟨x, h.1.2⟩, h.2⟩
theorem verdict_run [EarlyRule] (H C strong) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) :
    (fun y => (y.1, verdict strong H y.2)) <$> run c e e' Fw expandA H C B = outside c e e' Fw expandA H C strong B := by
  simp only [run, outside, after, _root_.map_bind, Functor.map_map]
  congr 1; funext y; congr 1; funext u; congr 1; funext v
  rcases u with _ | u <;> rcases v with _ | v <;>
    simp only [verdict, accepts_pure, apply_ite (Functor.map _), _root_.map_bind, map_pure, LawfulMonad.pure_bind, Option.elim, List.map_nil,
      List.not_mem_nil, not_false_eq_true, ite_self, and_true, or_false]
theorem laterAt_eq [EarlyRule] (C : Wire.Code F M L) (strong : Bool) (J : Set ℕ) (H H' : Bytes → Out)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) : laterAt c code e e' Fw D nm Mac prf expandA dg H H' C strong J B =
    timed c code D nm Mac prf expandA dg (fun y past N => WinsLater c y past N ∧ y.1 ∈ J)
      ((fun y => (y.1, verdict strong H' y.2)) <$> run c e e' Fw expandA H C B) := by
  rewrite [laterAt, ← bind_pure_comp]
  generalize run c e e' Fw expandA H C B = p
  refine congrArg _ (bind_congr ?_)
  rintro ⟨k, _ | ⟨⟨pk, m, σ⟩, log⟩, free⟩
  · rfl
  · simp only [verdict, Option.elim, accepts_pure, LawfulMonad.pure_bind, map_pure]
theorem timed_imp (B : Adversary G κ Γ (Raw L) α) {E E'} (i : ∀ y past N, E y past N → E' y past N) :
    timed c code D nm Mac prf expandA dg E B ≤ timed c code D nm Mac prf expandA dg E' B :=
  (timed_or B (E'' := fun _ _ _ => False) fun y past N h => .inl (i y past N h)).trans_eq
    (by rw [timed_never B (E := fun _ _ _ => False) fun _ _ _ => id, add_zero])
theorem verdict_passes {strong H'} {y : End} (h : verdict strong H' y) : y.2 ∨ ∃ o ∈ y.1, fixed H' (accepts call 55 o.1.1 o.1.2.1 o.1.2.2) = PMF.pure True := by
  obtain ⟨_ | o, free⟩ := y <;> simp only [verdict, Option.elim] at h
  exacts [.inl h, h.elim (fun v => .inr ⟨o, rfl, passes_fixed v.1⟩) .inl]
theorem pins : Pins := by
  intro _ expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code dg strong J X B
  constructor
  · intro H'
    rewrite [laterAt_eq, timed_map, ends]
    exact timed_imp _ fun y _ _ h => verdict_passes h.1.1
  · intro h
    rewrite [finds, ends]
    exact timed_never _ fun _ _ _ x => x.elim fun _ r => h _ r.2
theorem step : Step := by
  intro _ expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code dg strong J
  refine ⟨fun H B => by rw [laterAt_eq, verdict_run, later], fun X B => ?_⟩
  rw [laterAt_eq, later, ← verdict_run, timed_map, timed_map, finds, ends]
  exact timed_or _ fun y _ _ => later_or verdict_whole
theorem lead_of (l : Unforgeable) : Lead := by
  intro K _ X expandA G κ Γ _ F M e e' L L' C D nm Mac ι c code dg B J n₁ n d q m r N P b h1 h2 h3 h4 h5 h6 h7 h8
  have y := l K X.out expandA G κ Γ F M e e' L L' C D nm Mac ι c code dg B J n₁ n d q m r N P b h1 h2 h3 h4 h5 h6 h7 h8
  have s (strong) := (step expandA G κ Γ F M e e' L L' C D nm Mac (Labels.wireDesign e e' L K) (Bytes.joint L K (Bytes.Kmac.design L' ι K)) c code dg strong J).2 X B
  exact ⟨(s false).trans (add_le_add y.1 le_rfl), (s true).trans (add_le_add y.2 le_rfl)⟩
end Nunatak.Whole.Signed.Late.ReadsOn
