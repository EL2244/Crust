import Nunatak.Whole.Statement
import Nunatak.Whole.Proof.Tools
/-! # Facts on key generation's ideal game

The key of run 0 may be drawn before the game. -/
noncomputable section
namespace Nunatak.Whole
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## An ask of the functionality touches one run -/
section Apart
variable {Y : Type} [Fintype Y] [Nonempty Y] (expandA : Rho → Mat)
/-- The run that an ask of the functionality names. -/
def runOf : IAsk → ℕ | .key k => k | .name k .. => k | .keep k _ => k
/-- An ask of the functionality leaves the other runs as they are. -/
theorem ideal_apart {Q : Type} {R : Q → Type} (y : IAsk) (f : ℕ → IRun Y) :
    Leaves (fun r => ∀ j ≠ runOf y, r.2 j = f j) (ideal (R := R) expandA y f) := by
  cases y with
  | key k =>
    simp only [ideal]; split
    · exact fun _ _ => rfl
    · exact fun _ _ j hj => update_of_ne hj _ _
  | name k p q => intro j hj; dsimp only; split; exacts [update_of_ne hj _ _, rfl]
  | keep k i => intro j hj; dsimp only; split; exacts [update_of_ne hj _ _, rfl]
end Apart

/-! ## The key of one run, drawn before the game -/
section Early
variable {G : FieldQ} {κ : Kem} {Y : Type} [Fintype Y] [Nonempty Y] (c : Party)
  (prf : PairKey → Name → Y × KRec G) (expandA : Rho → Mat)
/-- The law of a stock key with its seed and matrix. -/
def keyLaw : PMF ((Rho × Mat) × Pair) := (unif Rho).bind fun ρ => Stock.key.map ((ρ, expandA ρ), ·)
/-- The key of run 0, or its law if it is not drawn yet. -/
def pending {Y : Type} (f : ℕ → IRun Y) : PMF ((Rho × Mat) × Pair) := (f 0).key.elim (keyLaw expandA) PMF.pure
theorem pending_congr {Y : Type} {f g : ℕ → IRun Y} (h : (f 0).key = (g 0).key) : pending expandA f = pending expandA g := by
  rw [pending, h, pending]
theorem early_ideal {Y Q : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] :
    Early (pending (Y := Y) expandA) (ideal (R := R) expandA) fun v => planted expandA (v.1, image v.1.2 v.2) v.2 := by
  intro x f β g
  have apart : runOf x ≠ 0 → Leaves (fun r => pending expandA r.2 = pending expandA f) (ideal (R := R) expandA x f) :=
    fun h => leaves_mono (ideal_apart expandA x f) fun r hr => pending_congr _ (by rw [hr 0 h.symm])
  cases x with
  | key k =>
    by_cases e : k = 0
    swap
    · simp only [planted, if_neg e]; exact early_apart (apart e) g
    subst e
    simp only [planted, if_true, pure_bind, ideal]
    rcases hk : (f 0).key with _ | ⟨a, s⟩
    · simp only [bind_assoc, pure_bind]
      rw [show pending expandA f = keyLaw expandA by rw [pending, hk]; rfl, keyLaw]
      refine Prog.Same.trans ?_ (Prog.Same.sample_bind _ _ _).symm
      refine Prog.Same.right _ fun ρ => Prog.Same.trans ?_ (Prog.Same.sample_map _ _ _).symm
      refine Prog.Same.right _ fun s => ?_
      rw [pending, update_self]
      exact Prog.Same.sample_pure _ _
    · simp only [pure_bind]
      rw [show pending expandA f = PMF.pure (a, s) by rw [pending, hk]; rfl]
      refine (Prog.Same.sample_pure _ _).trans (Prog.Same.trans ?_ (Prog.Same.sample_pure _ _).symm)
      rw [show ({ f 0 with key := some (a, s) } : IRun Y) = f 0 by rw [← hk], update_eq_self]
  | name k p q =>
    refine early_apart (p := ideal expandA (.name k p q) f) (pending_congr _ ?_) g
    dsimp only; split
    · by_cases e : 0 = k
      · subst e; simp
      · rw [update_of_ne e]
    · rfl
  | keep k i =>
    refine early_apart (p := ideal expandA (.keep k i) f) (pending_congr _ ?_) g
    dsimp only; split
    · by_cases e : 0 = k
      · subst e; simp
      · rw [update_of_ne e]
    · rfl
theorem early_host : Early (fun s : KeyState G κ Y => pending expandA s.2) (idealHost prf c expandA)
    fun v => plantedHost c prf expandA (v.1, image v.1.2 v.2) v.2 := by
  intro x s β g
  have ap := fun {α : Type} {p : Prog (Keygen.Call G κ) Keygen.Call.Reply (α × KeyState G κ Y)} =>
    early_apart (pend := fun s : KeyState G κ Y => pending expandA s.2) (s := s) (p := p) (β := β)
  rcases x with x | roles | ⟨k, i, bad, honest⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact ap (p := idealHost prf c expandA (.inl x) s) (fun _ => rfl) g
  · exact ap (p := idealHost prf c expandA (.inr (.start roles)) s)
      (leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl) g
  · simp only [idealHost, plantedHost]
    rcases s.1[k]? with _ | sr
    · exact ap (p := pure (none, s)) rfl g
    · simp only [bind_assoc, pure_bind]
      refine Early.serve (pend := pending (Y := Y) expandA) ?_ (simDeliver prf c expandA k i bad honest sr) s.2
        fun r v => g (r.1.1, s.1.set k r.1.2, r.2) v
      rintro (y | y) f β g
      · exact early_apart (pend := pending expandA) (p := (·, f) <$> call (R := Keygen.Call.Reply) y) (fun _ => rfl) g
      · exact early_ideal expandA y f β g
  · exact ap (p := idealHost prf c expandA (.inr (.share k i)) s) rfl g
  · refine ap (p := idealHost prf c expandA (.inr (.batch k i p x)) s) ?_ g
    simp only [idealHost]
    split
    · rfl
    split
    · rfl
    split
    swap; · rfl
    split
    · rfl
    refine fun v => pending_congr _ ?_
    by_cases e : 0 = k
    · subst e; simp
    · simp only [update_of_ne e]
  · exact ap (p := idealHost prf c expandA (.inr (.link k i)) s) rfl g
end Early
end Nunatak.Whole
