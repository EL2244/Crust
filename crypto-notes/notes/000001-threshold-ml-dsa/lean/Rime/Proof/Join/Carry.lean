import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Model.ExpandA
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.HashBytes.Plan
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Proof.Oracle.Lifted.Base
import Rime.Witness.Live.Base
import Rime.Witness.Live.KeyEval
import Shared.Circuit.Base1
noncomputable section
namespace Rime.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Whole
section
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
theorem proper_carry {good : Z → Prop} {rare : (z : Z) → V z → Prop} {g : (z : Z') → V' z} {τ : (z : Z) → V z}
    {r : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, good z → fixed g (r z) = .pure (τ z)) (n : ∀ z, ¬ rare z (τ z)) {p : Prog Z V α} {P}
    (u : Proper good rare p P) : ∀ a ∈ (fixed τ p).support, a ∈ (fixed g (p.via r)).support ∧ P a := by
  induction p with
  | ret b => intro a ha; obtain rfl := (PMF.mem_support_pure_iff ..).1 ha; exact ⟨ha, u⟩
  | draw q k ih =>
    intro a ha
    obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    exact ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, (ih b (u b hb) a ha).1⟩, (ih b (u b hb) a ha).2⟩
  | ask z k ih =>
    intro a ha
    have k' := ih _ ((u.2 (τ z)).resolve_left (n z)) a ha
    exact ⟨mem_bind (p := r z) (a := τ z) (by rw [h z u.1]; exact (PMF.mem_support_pure_iff ..).2 rfl) k'.1, k'.2⟩
end
variable {G : Setting} {T : Signer G} (C : Coding T) (τ : (z : Ora T) → z.Ans)
def table : (z : Wide.Spot ⊕ Hash) → Wide.With (Hash.Ans C.L) z
  | .inl _ => (0 : Wide.Stream) | .inr (.o y) => C.fill (C.sort y) (τ (C.sort y)) 0 | .inr (.a _) => (0 : Mat)
def route (z : Ora T) := (C.text z).via (Wide.bytes C)
theorem rej_zero : Wide.intt (Wide.rej 0) = 0 := by
  have : Wide.rej 0 = 0 := funext fun k => by
    have : ∀ j, Wide.triple 0 j = 0 := fun j => by simp [Wide.triple, Wide.byte]
    simp only [Wide.rej_form]; cases (Wide.taken 0)[k.val]? <;> simp [this]
  rw [this]; funext j; simp [Wide.intt_form]
variable {C τ}
theorem good_read (s : C.Sound) (hA : ∀ rho, τ (.a rho) = 0) (z : Ora T) (h : Good C z) :
    fixed (table C τ) (route C z) = .pure (τ z) := by
  have k (z : Ora T) (n : ∀ rho, z ≠ .a rho) (h : Good C z) : C.reading (stream (table C τ (.inr (.o (C.code z))))) z = τ z := by
    obtain ⟨rho, e⟩ | e := h
    · exact (n rho e).elim
    · show C.reading (stream (C.fill (C.sort (C.code z)) (τ (C.sort (C.code z))) 0)) z = τ z
      rw [e]; exact s.fill z _ _ n
  cases z with
  | a rho =>
    have one {n : ℕ} {β : Type} (f : Fin n → Prog (Wide.Spot ⊕ Hash) (Wide.With (Hash.Ans C.L)) β) (v : Fin n → β)
        (e : ∀ i, fixed (table C τ) (f i) = .pure (v i)) : fixed (table C τ) (each n f) = .pure v := by
      induction n with
      | zero => exact congrArg PMF.pure (funext fun i => i.elim0)
      | succ n ih =>
        simp only [each, Live.fixed_bind, e, ih _ _ fun i => e i.succ, PMF.pure_bind]
        exact congrArg PMF.pure (funext fun i => i.cases rfl fun _ => rfl)
    refine (Live.fixed_bind _ (Wide.expandA Wide.shake rho) _).trans ?_
    have z (p : Wide.Spot) : fixed (table C τ) ((fun x => Wide.intt (Wide.rej x)) <$> Wide.shake p) = .pure 0 := congrArg PMF.pure rej_zero
    rw [hA, Wide.expandA, one _ 0 fun r => one _ 0 fun s => z _, PMF.pure_bind]; rfl
  | h x => exact congrArg PMF.pure (k (.h x) nofun h)
  | s x => exact congrArg PMF.pure (k (.s x) nofun h)
  | f y => exact congrArg PMF.pure (k (.f y) nofun h)
end Rime.Join
