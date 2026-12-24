import Graupel.Proof.OffsetsJoint
import Graupel.Proof.TwoUpFresh
import Graupel.Proof.TwoWholeWidePlan
open Common.Hop Graupel.Proof.Sign.Table Graupel.Proof.Up
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Code Draws Table drawing once_le via_code)
export Graupel (Party)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide
open Classical Function Graupel.Proof.Games Common
open Common (Game Layer)
open Common.Hop (once)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Sign.Table (via_via via_call via_sample)
open Graupel.Proof.Two.Up
open Graupel.Proof.Two.Up.Held (Rosters State Disks Both handing handedWith keeping)
variable {Q Q' Y : Type} {V : Q → Type} {V' : Q' → Type} {E : Engine} {S : Up.Setup E} (R : Rosters S) (C : Caps)
  (rr : (x : Q) → Prog Q' V' (V x))

theorem via_guarded {σ : Type} (d : Disks S) (r : ℕ) (name : Graupel.Party → ℕ) (s : σ) (x : Up.Sums.Call)
    (p : Prog Q V (x.Reply E × σ)) : (Up.Held.guarded R d r name s x p).via rr = Up.Held.guarded R d r name s x (p.via rr) := by
  cases x <;> simp only [Up.Held.guarded]
  split_ifs <;> rfl
theorem via_sum (T : Table E) (s : State S Y) (c : ℕ → (Graupel.Party → S.Share) → Code V E Y) (x : Up.Sums.Call) (r : ℕ)
    (f : Graupel.Party → S.Share) : (s.sum R C T c x r f).via rr = s.sum R C T (fun r f => (c r f).via rr) x r f := by
  rw [State.sum, State.sum, Hop.via_map, Up.via_code]
  simp only [keeping, Up.Code.via, Hop.via_map]
theorem via_handing (T : Table E) (up : (z : Sign.Top) → Prog Q V (z.Ans E)) (read : Offsets.Cell 128 → Prog Q V (S.Share × Up.Held.Values))
    (draw : (c : Draws) → Prog Q V c.Ans) (x : Up.Held.Ask S) (t : State S (Vec 5 Fq) × Disks S) :
    (handing R C T up read draw x t).via rr =
      handing R C T (fun z => (up z).via rr) (fun c => (read c).via rr) (fun c => (draw c).via rr) x t := by
  obtain ⟨s, d⟩ := t
  rcases x with e | ⟨x, r, name⟩ | q | ⟨p, ρ⟩ <;> simp only [handing]
  · rfl
  · rw [via_guarded, Hop.via_map, via_sum]
    simp only [via_real]
  · split_ifs
    · rfl
    · rw [Hop.via_map, (Offsets.keeps_via rr).answer]; rfl
  · split_ifs
    · rw [Hop.via_map, (Offsets.keeps_via rr).answer]; rfl
    · rfl

theorem fresh : Fresh := fun C H E S R α β look v B => by
  refine (once_le Draws.dist (holders R C H look v) B).trans (le_of_eq ?_)
  have first : ((holders R C H look v).first ()).via (drawing Draws.dist) = (do
      let κ ← (Up.start E).via fun z => call (Sum.inl z); let a ← sample (unif _); let y := R.targets.shared (S.whole κ) a
      pure ((κ.table.toPublic, y.1), κ, State.start, y.2)) := by
    simp only [holders, Hop.via_bind, Sign.Table.via_via, Sign.Table.via_call, Sign.Table.via_sample, Hop.via_pure]; rfl
  have host (x s) : ((holders R C H look v).host x s).via (drawing Draws.dist) = (fun r => (r.1, s.1, r.2)) <$>
      handing R C s.1.table (fun z => call (Sum.inl z)) (fun c => call (Sum.inr c)) (fun c => sample c.dist) x s.2 := by
    simp only [holders, Hop.via_map, via_handing, Sign.Table.via_call]; rfl
  have last (a s) : ((holders R C H look v).last a s).via (drawing Draws.dist) =
      (· && decide (R.Short s.1 (Up.Held.added s.1.table s.2.1.e) ∧ s.2.1.lists ≤ H)) <$>
      (v (look a (fun r name i => (s.2.2.disk r name i).map (· - R.targets.ell r i • S.whole s.1)) (Up.Held.added s.1.table s.2.1.e))
        s.1.table.pk s.2.1.t.mus).via fun z => call (Sum.inl z) := by
    simp only [holders, Hop.via_map, Sign.Table.via_via, Sign.Table.via_call]; rfl
  simp only [first, host, last]
  rfl
end Graupel.Proof.Two.Whole.Wide
