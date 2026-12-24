import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
/-! # Suites 7 and 11: plays and toy worlds -/
noncomputable section
namespace Rime.Estimates.Live
open Classical Finset Function Shared.Games Common
variable {I Q α : Type} {R : Q → Type}
/-- A list of calls with their replies. -/
abbrev Play {Q : Type} (R : Q → Type) := List ((x : Q) × R x)
/-- It sends the calls of a play and collects the replies. -/
def script : Play R → Prog Q R (Play R)
  | [] => .ret []
  | c :: l => .ask c.1 fun r => (⟨c.1, r⟩ :: ·) <$> script l
/-- The game can play l. -/
def Plays (Γ : Game I R α) (l : Play R) : Prop := l ∈ (fixed (fun _ => ())
  (aside Γ.ν (Γ.first () >>= fun y => Prod.fst <$> (script l).serve Γ.host y.2))).support
/-- The game can play l and then be in the state s. -/
def Ends (Γ : Game I R α) (l : Play R) (s : Γ.σ) : Prop := (l, s) ∈ (fixed (fun _ => ())
  (aside Γ.ν (Γ.first () >>= fun y => (script l).serve Γ.host y.2))).support
/-- A signature that verifies under a key fits one context and message. -/
def Scheme.Binds (L : Scheme) : Prop := ∀ vk c m c' m' s, L.verify vk c m s → L.verify vk c' m' s → c = c' ∧ m = m'
/-- The world has l corrupt parties, fewer than t, the party h is honest, and the identity scheme binds. -/
def Fair {n : ℕ} (W : World n) (t l : ℕ) : Prop := #W.C = l ∧ l < t ∧ W.h ∉ W.C ∧ Scheme.Binds W.identity
/-- The KEM decapsulates its own ciphertexts. -/
def Sound {n : ℕ} (W : World n) : Prop := ∀ d m, W.kem.dec (W.kem.gen d).2 (W.kem.enc (W.kem.gen d).1 m).1 = (W.kem.enc (W.kem.gen d).1 m).2
/-- The sizes (T, N, number of corrupt parties). -/
def sizes : List (ℕ × ℕ × ℕ) := [(5, 7, 4), (5, 7, 0)]
/-- Each party computes an estimate with each party, itself included. -/
def Hinted (ρ : Row) : Prop := ∀ i j : Fin ρ.n, (ρ.noise i j).isSome
instance (ρ : Row) : Decidable (Hinted ρ) := by unfold Hinted; infer_instance
end Rime.Estimates.Live
