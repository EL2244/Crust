import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.Box.DecideTop
import MoulinUnaided.Proof.Whole.Channels.LateWitSignLow
open Common MoulinUnaided.Box MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Late.Wit.Carry

section
open Classical Finset Function MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Box (State Many brokenAt unfitAt keyAt_eq fixed_matrices)
variable {G : MoulinUnaided.Box.Setup}

theorem no_wins (ok : G.Ok) {s : MoulinUnaided.Box.State G} {rho T κ} {O : (y : Box.Ora) → y.Ans}
    (h : ∀ x ∈ s.stored ++ s.reports, x.2.rho = rho ∧ x.2.T = T ∧ Many G x.2 ∧ s.Whole (O (.a rho)) x.2 κ) :
    fixed O (brokenAt () s) = PMF.pure false ∧ fixed O (unfitAt () s) = PMF.pure false := by
  have one {l : List (MoulinUnaided.Box.Party G × StoredShare)} (sub : l ⊆ s.stored ++ s.reports) : ∀ x ∈ l.map fun x => (x.2, O (.a x.2.rho)),
      x.1.rho = rho ∧ x.1.T = T ∧ s.keyAt x.1 = κ ∧ s.Whole x.2 x.1 κ := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, b, m, w⟩ := h y (sub hy)
    obtain ⟨tk, c⟩ := w.2.2.2.2.1
    exact ⟨a, b, keyAt_eq ok m w.2.1 c, a.symm ▸ w⟩
  have apart {l : List (MoulinUnaided.Box.Party G × StoredShare)} (sub : l ⊆ s.stored ++ s.reports) : ¬ s.Apart (l.map fun x => (x.2, O (.a x.2.rho))) :=
    fun ⟨x, hx, y, hy, q⟩ => q.2.2.2.2.2 ((one sub x hx).2.2.1.trans (one sub y hy).2.2.1.symm)
  have r1 := List.subset_append_left s.stored s.reports
  have r2 := List.subset_append_right s.stored s.reports
  constructor
  · simp only [brokenAt, fixed_bind, fixed_matrices, PMF.pure_bind, fixed_pure]
    refine congrArg _ (decide_eq_false ?_)
    rintro (⟨x, hx, -, q⟩ | q)
    · have w := one r2 x hx
      exact q.elim (fun ⟨j, hj, n⟩ => n (w.2.2.2.1 j hj)) fun q => q.2 (w.2.2.1.symm ▸ w.2.2.2)
    · exact apart r2 q
  · simp only [unfitAt, fixed_bind, fixed_matrices, PMF.pure_bind, fixed_pure]
    refine congrArg _ (decide_eq_false ?_)
    rintro (⟨x, hx, y, hy, -, n⟩ | ⟨x, hx, -, -, n⟩ | q)
    · have a := one r1 x hx; have b := one r1 y hy
      exact n (Prod.ext (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm))
    · obtain ⟨-, -, e, w⟩ := one r1 x hx
      exact n (e.symm ▸ ⟨w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1⟩)
    · exact apart r1 q
end

section
open Classical Finset Function MoulinUnaided.Join
open Shared.Games
open Moulin.Engine (Task Common Point Val Echo Piece scene)
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys)
open MoulinUnaided.Box hiding Held
open MoulinUnaided.Box.Wit (duet)
open Moulin.Proof.Late.Wit.Later
open MoulinUnaided.Whole.PadLayer (vec)
variable {G : Setup}
theorem opening_sum {P ρ no n} (x x' : First) (h : ∀ i, (x.attempts i).isSome = (x'.attempts i).isSome) :
    vec (opening (G := G) ⟨.batch P ρ no n⟩ x) + vec (opening (G := G) ⟨.batch P ρ no n⟩ x') =
      vec (opening (G := G) ⟨.batch P ρ no n⟩ ⟨x.key + x'.key, fun i => if i ∈ univ.filter fun i => (x.attempts i).isSome then
        some ((x.attempts i).elim 0 (·.1) + (x'.attempts i).elim 0 (·.1), 0) else none, 0⟩) := by
  refine Sum3.vec ((Sum3.ofFn _ _).append (Sum3.flatten fun i => ?_))
  have := h (i.divNat, i.modNat)
  simp only [mem_filter, mem_univ, true_and]
  rcases e : x.attempts (i.divNat, i.modNat) with _ | a <;> rcases e' : x'.attempts (i.divNat, i.modNat) with _ | b <;> rw [e, e'] at this
  · exact ⟨rfl, rfl⟩
  · cases this
  · cases this
  · simp only [Option.isSome_some, if_true, Option.elim_some]
    exact Sum3.ofFn a.1 b.1
theorem shared_at {u : MoulinUnaided.Box.State G} {l P key} (h : u.runs = l ++ [.batch P key]) (π) : (∃ M, shared u π = { u with place := M }) ∧
    ∀ j kr pool, u.place l.length j = ⟨[], .entered kr pool⟩ → (shared u π).place l.length j =
      ⟨[], .entered kr { pool with ks := MoulinUnaided.Box.weight Fq P j • u.sq key j + pad π P j }⟩ := by
  simp only [shared, h, List.getLast?_concat, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  exact ⟨⟨_, by rw [← h]⟩, fun j kr pool e => by simp only [update_self, e]⟩
def spot : Echo → ℕ | .one => 1 | .two => 11 | _ => 13
theorem two_piece : ∑ _i ∈ ({0, 1} : Finset (Fin 5)), (1 : Piece) ≠ 0 := fun e => by
  rw [sum_pair (by decide), one_add_one_eq_two] at e
  exact absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 _).1 (Nat.cast_ofNat.trans e))) (by decide +kernel)
end
section
open Classical Function Shared.Games Common
variable {Z β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem fixed_of_lazy (p : Prog Z V β) (T : Tab V) (r) (h : r ∈ (lazyT ν p T).support) :
    (∀ z v, T z = some v → r.2 z = some v) ∧ ∀ g : (z : Z) → V z, (∀ z v, r.2 z = some v → g z = v) → r.1 ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret b => cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨fun _ _ h => h, fun _ _ => (PMF.mem_support_pure_iff _ _).2 rfl⟩
  | draw q f ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ⟨(ih b T h).1, fun g hg => (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b T h).2 g hg⟩⟩
  | ask z f ih =>
    cases e : T z with
    | some v =>
      rw [lazyT_ask_some f e] at h
      exact ⟨(ih v T h).1, fun g hg => by rw [fixed, hg z v ((ih v T h).1 z v e)]; exact (ih v T h).2 g hg⟩
    | none =>
      rw [lazyT_ask_none f e] at h
      obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      have i := ih v _ h
      refine ⟨fun y w hy => i.1 y w ?_, fun g hg => by rw [fixed, hg z v (i.1 z v (update_self ..))]; exact i.2 g hg⟩
      rw [update_of_ne (fun d => by subst d; rw [e] at hy; cases hy)]; exact hy
end
end Moulin.Proof.Late.Wit.Carry
