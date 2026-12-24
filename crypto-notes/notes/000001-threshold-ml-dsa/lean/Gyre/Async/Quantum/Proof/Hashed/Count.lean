import Gyre.Async.Proof.Keys.Count
import Gyre.Async.Proof.Keys.Level
import Gyre.Async.Proof.Signing.HideBase
import Gyre.Async.Quantum.Proof.Hashed.Steps
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Hashed.Count
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out)
  (h h' : In (V L) → Ans L) (τ τ' : Place (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
variable {c : Ask → Bool} {cm cs ch cc co : ℕ}
attribute [local irreducible] steps move play attemptNo Game.origin own Setup.circuit Setup.kept mine Setup.before
theorem paid_before (hr : Rates c cm cs ch cc co) (m : Rec L) (x s pub st v) :
    Paid c (fun m => v + left p cm cs cc co m) (before p u H h τ τ' π m x s pub st) (v + left p cm cs cc co m) := by
  unfold before
  split
  · refine (Paid.fold (n := 0) (fun m y v => ?_) _ m v).mono (by simp)
    dsimp only
    split
    · rename_i k
      refine Paid.bind (w := fun _ => v + left p cm cs cc co { m with made := m.made + 1 }) (fun _ => le_rfl)
        ((Paid.call _ _ (hr.k _ _ _ _)).mono ?_)
      simp only [left, step_down _ _ _ k.2]
      omega
    · exact Nat.le_add_left ..
  · exact Game.paid_before p u τ τ' 0 π hr m ..
attribute [local irreducible] before
theorem paid_ahead (hr : Rates c cm cs ch cc co) (m : Rec L) (a way v) :
    Paid c (fun m => v + left p cm cs cc co m) (ahead p u H h h' τ τ' ς π m a way) (1792 * cs + (v + left p cm cs cc co m)) := by
  have opt (o : Option (Game.Sim (Rec L)))
      (k : ∀ z ∈ o, Paid c (fun m => v + left p cm cs cc co m) z (v + left p cm cs cc co m)) :
      Paid c (fun m => v + left p cm cs cc co m) (o.getD (pure m)) (1792 * cs + (v + left p cm cs cc co m)) := by
    cases o with
    | none => exact Nat.le_add_left ..
    | some z => exact (k z rfl).mono (Nat.le_add_left ..)
  unfold ahead
  split
  · exact Nat.le_add_left ..
  split
  · refine (Paid.fold (n := 28 * cs) (fun m r v => ?_) _ m v).mono ?_
    · split
      · exact Paid.bind (w := fun _ => v + left p cm cs cc co m) (fun _ => le_rfl) (paid_steps hr _ _ _ 28)
      · exact Nat.le_add_left ..
    · split
      · simp; omega
      · simp
  all_goals first
    | refine opt _ fun z hz => ?_
      simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hz
      obtain ⟨x, -, pub, -, rfl⟩ := hz
      exact paid_before p u H h τ τ' π hr m ..
    | exact Nat.le_add_left ..
attribute [local irreducible] ahead
variable [Fintype L] (S : Inputs L) (𝒜 : Adv L)
theorem sim_calls (hr : Rates c cm cs ch cc co) (d : Call (V L) → Bool) (K : ℕ)
    (hf : ∀ x, ch ≤ K * (d (.fips x)).toNat) (ha : ∀ a w, 1792 * cs ≤ K * (d (.act a w)).toNat) {n : ℕ}
    (hd : ∀ u, (𝒜 u).Calls d n) (u) :
    (sim p H S 𝒜 u).Calls c (K * n + ((cm + 3 * cs) * p.N + cc * p.NC + co * p.NG)) := by
  have draw {β γ : Type} [Fintype β] [Nonempty β] {f : β → Game.Sim γ} {u : ℕ} (k : ∀ b, (f b).Calls c u) :
      (Coin.unif β >>= f).Calls c u := fun _ => k _
  unfold sim
  refine draw fun τ => draw fun τ' => draw fun h => draw fun h' => draw fun ς => draw fun π => ?_
  refine Paid.calls (w := fun _ => 0) (Paid.bind (fun _ => Nat.zero_le _) ((Paid.serve (d := d) (K := K)
    (w := left p cm cs cc co) (fun x m v => ?_) _ n _ 0 (hd u)).mono (by simp [left])))
  rcases x with _ | _ | x | ⟨a, w⟩
  · exact Nat.le_add_left ..
  · exact Nat.le_add_left ..
  · exact Paid.bind (fun _ => le_rfl) (Paid.call _ _ ((hr.h x).trans (hf x)))
  · exact Paid.bind (fun _ => le_rfl) ((paid_ahead p u H _ _ _ _ _ _ hr m a w v).mono (Nat.add_le_add_right (ha a w) _))
theorem free (c : Ask → Bool) {cm cc co : ℕ} (hr : Rates c cm 0 0 cc co) (u) :
    (sim p H S 𝒜 u).Calls c (cm * p.N + cc * p.NC + co * p.NG) := by
  simpa using sim_calls p H S 𝒜 hr (fun _ => false) 0 (by simp) (by simp) (n := 0)
    (fun u => Hide.calls_none _ (fun _ => rfl) _ _) u
end Gyre.Async.Hashed.Count

namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Hashed.Count
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
theorem counts : Counts L := fun p H Ex S 𝒜 q a hb =>
  ⟨fun u => ⟨Calls.mono (free (cm := 0) (cc := 1) (co := 0) p H S 𝒜 _ (by constructor <;> simp) u) (by simp),
      Calls.mono (free (cm := 0) (cc := 0) (co := 1) p H S 𝒜 _ (by constructor <;> simp) u) (by simp)⟩,
    fun i rho A t v => (routed_calls Ex (sim p H S 𝒜) q p.N (1792 * a + 3 * p.N) i
      (fun u => Calls.mono (Count.sim_calls (cm := 0) (cs := 0) (ch := 1) (cc := 0) (co := 0) p H S 𝒜 (by constructor <;> simp)
        oracle 1 (by simp [oracle]) (by simp) (fun u => (hb u).1) u) (by simp))
      (fun u => Calls.mono (free (cm := 1) (cc := 0) (co := 0) p H S 𝒜 _ (by constructor <;> simp) u) (by simp))
      (fun u => Calls.mono (Count.sim_calls (cm := 0) (cs := 1) (ch := 0) (cc := 0) (co := 0) p H S 𝒜 (by constructor <;> simp)
        (· matches .act ..) 1792 (by simp) (by simp) (fun u => (hb u).2) u) (by simp)) rho A t v).2.1⟩
end Gyre.Async.Hashed
