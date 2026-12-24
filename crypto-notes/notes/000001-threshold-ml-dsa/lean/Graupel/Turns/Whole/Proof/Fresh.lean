import Graupel.Proof.TwoWholeWideFresh
import Graupel.Turns.Whole.Proof.WidePlan
/-! Graupel with tokens: draws that are read once are fresh draws. -/
open Common.Hop Graupel.Proof.Sign.Table
noncomputable section
namespace Graupel.Proof.Up.Tokens
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Sign (Engine Top Caps Output)
variable {Q Q' Y : Type} {R : Q → Type} {R' : Q' → Type}
variable (r : (x : Q) → Prog Q' R' (R x)) {E : Engine} (C : Caps) (S : Setup E) (T : Table E)
def Code.via (c : Code R E Y) : Code R' E Y where
  up z := (c.up z).via r
  piece x := (c.piece x).via r
  shown x a := (c.shown x a).via r
  drawn x := (c.drawn x).via r
  told h := (c.told h).via r
  closed h l' := (c.closed h l').via r
  tests τ e x := (c.tests τ e x).via r
  responds h z := (c.responds h z).via r
theorem via_code (c : Code R E Y) (x : Sums.Call) (t : Tries Y) :
    (c.serve C S T x t).via r = (c.via r).serve C S T x t := by
  rcases x with z | x | x | x | ⟨x, l'⟩ | ⟨τ, j, x⟩ | τ
  · exact Hop.via_map ..
  · simp only [Code.serve]
    split_ifs
    · simp only [streams, Hop.via_bind, Hop.via_map, Sign.Table.via_each]; rfl
    · rfl
  · simp only [Code.serve]
    split
    · split_ifs
      · refine (Hop.via_bind ..).trans (congrArg _ (funext fun y => ?_))
        refine (Hop.via_bind ..).trans (congrArg _ (funext fun tk => ?_))
        split
        · rfl
        · simp only [steer, Sign.balls, Hop.via_bind, Hop.via_map, Hop.via_pure, Sign.Table.via_each, Sign.Table.via_digest]; rfl
      · rfl
    · rfl
  · simp only [Code.serve]
    split
    · exact Hop.via_map ..
    · rfl
  · simp only [Code.serve]
    split
    · exact Hop.via_map ..
    · rfl
  · simp only [Code.serve]
    split
    · split_ifs
      exacts [Hop.via_map .., rfl, rfl]
    · rfl
  · simp only [Code.serve]
    split
    exacts [Hop.via_map .., Hop.via_map .., Hop.via_map .., rfl]
end Graupel.Proof.Up.Tokens
namespace Graupel.Proof.Two.Up.Tokens
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Two.Sign (Engine)
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
variable (r : (x : Q) → Prog Q' R' (R x)) {E : Engine} (S : Setup E) (T : Table E)
theorem via_real (s1 : Vec 5 Fq) (sh : Party → S.Share) (up : (z : Sign.Top) → Prog Q R (z.Ans E)) (draw : (c : Draws) → Prog Q R c.Ans) :
    (real S T s1 sh up draw).via r = real S T s1 sh (fun z => (up z).via r) fun c => (draw c).via r := by
  simp only [Up.Tokens.Code.via, real, total, multipliers, Hop.via_bind, Hop.via_map, Hop.via_pure, Sign.Table.via_sample,
    Sign.Table.via_each, Common.via_ite]
end Graupel.Proof.Two.Up.Tokens
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Classical Function Graupel.Proof.Games Common
open Common (Game Layer)
open Common.Hop (once)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Sign.Table (via_via via_call via_sample)
open Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Up (drawing once_le)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters State Disks Both handing handedWith keeping guarded)
variable {Q Q' Y : Type} {V : Q → Type} {V' : Q' → Type} {E : Engine} {S : Up.Setup E} (R : Rosters S) (C : Caps)
  (rr : (x : Q) → Prog Q' V' (V x))

theorem via_guarded {σ : Type} (d : Disks S) (r : ℕ) (name : Graupel.Party → ℕ) (s : σ) (x : Up.Tokens.Sums.Call)
    (p : Prog Q V (x.Reply E × σ)) : (guarded R d r name s x p).via rr = guarded R d r name s x (p.via rr) := by
  cases x <;> simp only [guarded]
  split_ifs <;> rfl
theorem via_sum (T : Table E) (s : State S Y) (c : ℕ → (Graupel.Party → S.Share) → Code V E Y) (x : Up.Tokens.Sums.Call) (r : ℕ)
    (f : Graupel.Party → S.Share) : (s.sum R C T c x r f).via rr = s.sum R C T (fun r f => (c r f).via rr) x r f := by
  rw [State.sum, State.sum, Hop.via_map, Up.Tokens.via_code]
  simp only [keeping, Up.Tokens.Code.via, Hop.via_map]
theorem via_handing (s1 : Vec 5 Fq) (T : Table E) (up : (z : Sign.Top) → Prog Q V (z.Ans E))
    (read : Offsets.Cell 128 → Prog Q V (S.Share × Held.Values))
    (draw : (c : Draws) → Prog Q V c.Ans) (x : Held.Ask S) (t : State S (Vec 5 Fq) × Disks S) :
    (handing R C s1 T up read draw x t).via rr =
      handing R C s1 T (fun z => (up z).via rr) (fun c => (read c).via rr) (fun c => (draw c).via rr) x t := by
  obtain ⟨s, d⟩ := t
  rcases x with e | ⟨x, r, name⟩ | q | ⟨p, ρ⟩ | ⟨r, i, n⟩ <;> simp only [handing]
  · rfl
  · rw [via_guarded, Hop.via_map, via_sum]
    simp only [via_real]
  · split_ifs
    · rfl
    · rw [Hop.via_map, (Offsets.keeps_via rr).answer]; rfl
  · split_ifs
    · rw [Hop.via_map, (Offsets.keeps_via rr).answer]; rfl
    · rfl
  · exact Hop.via_map ..

theorem fresh : Fresh := fun C H E S R α β look v B => by
  refine (once_le Up.Tokens.Draws.dist (holders R C H look v) B).trans (le_of_eq ?_)
  have first : ((holders R C H look v).first ()).via (drawing Up.Tokens.Draws.dist) = (do
      let κ ← (Up.start E).via fun z => call (Sum.inl z); let a ← sample (unif _); let y := R.targets.shared (S.whole κ) a
      pure ((κ.table.toPublic, y.1), κ, State.start, y.2)) := by
    simp only [holders, Hop.via_bind, Sign.Table.via_via, Sign.Table.via_call, Sign.Table.via_sample, Hop.via_pure]; rfl
  have host (x s) : ((holders R C H look v).host x s).via (drawing Up.Tokens.Draws.dist) = (fun r => (r.1, s.1, r.2)) <$>
      handing R C (modq s.1.k.s.1) s.1.table (fun z => call (Sum.inl z)) (fun c => call (Sum.inr c)) (fun c => sample c.dist) x s.2 := by
    simp only [holders, Hop.via_map, via_handing, Sign.Table.via_call]; rfl
  have last (a s) : ((holders R C H look v).last a s).via (drawing Up.Tokens.Draws.dist) =
      (· && decide (R.Short s.1 (Held.added s.1.table s.2.1.e) ∧ s.2.1.lists ≤ H)) <$>
      (v (look a (fun r name i => (s.2.2.disk r name i).map (· - R.targets.ell r i • S.whole s.1)) (Held.added s.1.table s.2.1.e))
        s.1.table.pk s.2.1.t.mus).via fun z => call (Sum.inl z) := by
    simp only [holders, Hop.via_map, Sign.Table.via_via, Sign.Table.via_call]; rfl
  simp only [first, host, last]
  rfl
end Graupel.Proof.Two.Whole.Wide.Tokens
