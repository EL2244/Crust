import MoulinHelped.Adaptive.Proof.MoreMendBase
/-! # The patch of one round, written out -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {m : ℕ} {ρ : Table G} {h : Party G} {a : OnlineRun G} {f : Outgoing G OutputShares}

namespace Mend
/-- The state after the patch of link number m, when the pad of j takes the value v. -/
def landed (P : Finset (Party G)) (j : Party G) (z : Stand G) (m : ℕ) (d : Transcript G) (ρ : Table G) (h : Party G) (v : Vals) (n : Notes G) :
    Stand G × Notes G := let H := d.task.signers \ insert j P; let π := ρ + tug P j h (v - padAmong ρ (insert j H) j)
  ({ z with links := z.links.set m (d, π) },
    { n with sent := update n.sent d fun i => if i ∈ H ∧ (z.sender d i).isSome then n.sent d i - padAmong π {i, j} i else 0 })
section
variable (e : z.links[m]? = some (d, ρ))
include e
theorem round_skip (out : j ∉ d.task.signers) : Stand.patchRound P j z m n = pure (z, n) := by
  simp only [Stand.patchRound, e, Option.elim, if_neg out]
  rfl
variable (hj : j ∈ d.task.signers) (hh : (d.task.signers \ insert j P).min = h)
include hj hh
theorem round_sent (s : z.sender d j = some (a, f)) : Stand.patchRound P j z m n =
    pure (landed P j z m d ρ h (n.sent d j - (f.body (additiveShares d.task j a.own.2)).sum) n) := by
  simp only [Stand.patchRound, e, Option.elim, if_pos hj, hh, s]
  rfl
theorem round_close (s : z.sender d j = none) (s' : z.sender d h = some (a, f)) (no : ¬ z.s.Marked j d)
    (all : ∀ i ∈ d.task.signers \ insert j P, (z.sender d i).isSome) : Stand.patchRound P j z m n =
    (fun r => landed P j z m d ρ h (r.1 - ∑ i ∈ d.task.signers \ insert j P, r.2.sent d i) r.2) <$> @Sim.close G (Bad.of (insert j P)) a f z.s n := by
  have c : (j, d) ∉ z.s.fast.marks.map (·.1) ∧ ∀ i ∈ d.task.signers \ insert j P, (z.sender d i).isSome := ⟨no, all⟩
  simp only [Stand.patchRound, e, Option.elim, if_pos hj, hh, s, s', if_pos c]
  rw [map_eq_pure_bind]
  show ((@Sim.close G (Bad.of (insert j P)) a f z.s n >>= _ : OverIdeal _) >>= _ : OverIdeal _) = _
  rw [LawfulMonad.bind_assoc]
  rfl
theorem round_keep (s : z.sender d j = none) (no : ¬ ∀ i ∈ d.task.signers \ insert j P, (z.sender d i).isSome) : Stand.patchRound P j z m n =
    pure (landed P j z m d ρ h (padAmong ρ (insert j (d.task.signers \ insert j P)) j) n) := by
  have c : ¬ ((j, d) ∉ z.s.fast.marks.map (·.1) ∧ ∀ i ∈ d.task.signers \ insert j P, (z.sender d i).isSome) := fun c => no c.2
  rcases s' : z.sender d h with _ | ⟨a, f⟩
  · simp only [Stand.patchRound, e, Option.elim, if_pos hj, hh, s, s']
    rfl
  · simp only [Stand.patchRound, e, Option.elim, if_pos hj, hh, s, s', if_neg c]
    rfl
end
end Mend
end MoulinHelped.Adaptive.More
