import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.BatchRunGameEnd
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.KeyRunOnStep
import Refine.MoulinMajorityFull.Proof.OnlinePure
open Moulin MoulinMajority
open moulin_majority_full.batch
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S β : Type}

def ShownList (m : Prog) (ys : Ys) (shown : List Revealed) (o : MoulinMajority.Outputs Fp) : Prop :=
  (shown.map (·.number.val)).Pairwise (· < ·) ∧ (∀ k (hk : k < shown.length), ShownIs m ys shown[k] shown[k].number.val o) ∧
    ∀ τ, (o.revealed τ).isSome → ∃ k, ∃ hk : k < shown.length, shown[k].number.val = τ

theorem end_game {G : Setup} {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {R : β → MoulinMajority.Outputs Fp → Prop} {ah : Affine → Fp}
    {plain kept : Array Fp} {pts : Bool → ℕ → Fp} {K nk c5 a6 c6 c10 a11 c11 : ℕ} {live : ℕ → ℕ}
    {ee : PreCommit G (β × List OpenedRelation × ℕ)} {M : Prog} {v : List circuit.Coin} {starts : List Usize}
    {us ties : List program.Masked}
    (hA : ShowsAt t i o R ah plain kept (fun ys => endOf pts K live c5 a6 c6 c10 a11 c11 ys) ee M 11)
    (hE : Ended pts M K nk c5 a6 c6 c10 a11 c11 v starts us ties) :
    ((¬ ∀ j (hj : j < v.length), BitsAt M v[j]) → ee = .fail) ∧
    ((∀ j (hj : j < v.length), BitsAt M v[j]) → ∀ l : List Revealed,
      List.Forall₂ (fun (s : Revealed) (j : ℕ) => s.number.val = j ∧ ∃ c, (v[j]?).bind (goodOf M) = some c ∧
        starts[j]? = some s.nx ∧ (us.map some)[j]? = some (some s.u) ∧ (ties.map some)[2 * j + c]? = some (some s.coin))
        l (keptAttempts M v (us.map some) (ties.map some) v.length) →
      ∃ out seen, ee = .done (out, seen, 11) ∧ ∀ v', seen.map (evalShown ah) = M.seen (M.path v') ∧ ∃ o',
        endOf pts K live c5 a6 c6 c10 a11 c11 (M.path v') = .done o' ∧ R out o' ∧ ShownList M (M.path v') l o' ∧
        (∀ s' ∈ l, AttemptAt M (pts true) nk K live s' o') ∧ ∀ τ, K ≤ τ → o'.revealed τ = none) := by
  obtain ⟨-, -, -, hag⟩ := hA
  refine ⟨fun bad => ?_, fun bits l hl => ?_⟩
  ·
    obtain ⟨seen', h0, -⟩ := hag 0
    beta_reduce at h0
    rw [end_fails (live := live) hE 0 bad] at h0
    exact h0
  ·
    obtain ⟨o0, e0, -⟩ := end_reads (live := live) hE 0 bits hl
    obtain ⟨seen0, h0, -⟩ := hag 0
    beta_reduce at h0
    rw [e0] at h0
    obtain ⟨out, seen, hee, -, -⟩ := h0
    refine ⟨out, seen, hee, fun v' => ?_⟩
    obtain ⟨ov, ev, hsl, htry, hnone⟩ := end_reads (live := live) hE v' bits hl
    obtain ⟨seenv, hv, hsv⟩ := hag v'
    beta_reduce at hv
    rw [ev] at hv
    obtain ⟨b', seenb, hee', hR, hseen⟩ := hv
    rw [hee] at hee'
    simp only [PartySteps.done.injEq, Prod.mk.injEq] at hee'
    obtain ⟨rfl, rfl, -⟩ := hee'
    exact ⟨by rw [hseen, hsv], ov, ev, hR, hsl, htry, hnone⟩

end Refine.MoulinMajorityFull.Batch
