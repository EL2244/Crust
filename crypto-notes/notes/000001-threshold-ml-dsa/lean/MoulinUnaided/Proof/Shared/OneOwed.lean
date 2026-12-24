import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Link.FirmWide
import MoulinUnaided.Proof.Whole.Committees.ToldWideLines
import MoulinUnaided.Whole.Digest.OnKeys
open _root_.Common Moulin.Engine MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.OnKeys
open _root_.Common (Two)
open MoulinUnaided.Whole.DigestLayer.Lines (Many)
open _root_.Common (Nothing)
open Shared.Gauss.Top (Credit Owed)
variable {G : Setup} {It Pad Share Long P σ₀ Q α T : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Seeded.Says G It} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α} {p₀ : P}
  {last : P → α → All G It Λ → Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool}

theorem owed_atop {data : All G It Λ → T} {fits : T → Prop} {Inv : All G It Λ → Prop} {φ : All G It Λ → ℕ} {ans c w e}
    (r : (Handed.atop B A Y nb route Λ last).Reads (Handed.Call.isOra B Λ) (fun _ => false) (data ·.2) ans c)
    (u : Credit (Handed.atop B A Y nb route Λ last) (Handed.Call.isOra B Λ) (Sum.elim (fun _ => false) fun _ => true) (Inv ·.2) (φ ·.2) w e)
    (f : ∀ s, Inv s → fits (data s)) : Owed (atop B A Y nb route Λ p₀ last) (isOra B Λ) (fun _ => false) (data ·.2) fits c w e := by
  refine ⟨fun t => fun | .inl y => ans t y | .inr _ => pure (), (Inv ·.2), (φ ·.2), ⟨?_, ?_⟩,
    ⟨fun _ => u.first p₀, ?_, fun a s hs => u.last a (s.1.getD p₀, s.2) hs⟩, fun s => f s.2⟩
  · rintro s (y | p) hy
    swap; · cases hy
    have e := congrArg (Functor.map fun r : y.Reply × P × All G It Λ => (r.1, s.1, r.2.2)) (r.host (s.1.getD p₀, s.2) y hy)
    exact (if_pos (.inr hy)).trans ((Functor.map_map ..).symm.trans (e.trans (Functor.map_map ..)))
  · rintro t (y | p) k hy
    exacts [r.weigh t y k hy, nomatch hy]
  · rintro (y | p) s hy hs
    swap; · exact ⟨hs, Nat.le_add_right ..⟩
    simp only [host]
    split_ifs
    swap; · exact ⟨hs, Nat.le_add_right ..⟩
    exact Law.spends_map.2 (Law.spends_map.1 (u.host y (s.1.getD p₀, s.2) hy hs))
end MoulinUnaided.Whole.DigestLayer.OnKeys

namespace MoulinUnaided.Whole.DigestLayer.Handed.Rows
open Classical Finset MoulinUnaided.Whole.Pairwise
open _root_.Common (ofCoins Two)
open Common.Law (Calls Spends)
open _root_.Common (Game Layer Nothing)
open Shared.Gauss.Top (Credit)
open MoulinUnaided.Whole.DigestLayer.Lines (Many)
open MoulinUnaided.Whole.DigestLayer.Lines.Ends.Rows (serve_sends)
open Moulin.Proof.Real.Firm.Wide (mute)
variable {G : Setup} {It Pad Share Long P σ₀ Q α β κ T : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Seeded.Says G It} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α} {m w e : ℕ}

variable {Inv : ∀ x, Λ.σ x → Prop} {φ : ∀ x, Λ.σ x → ℕ}
  {last : P → α → All G It Λ → Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool}
theorem credit_mute (ha : ∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) m) (h1 : B.look.Calls B.free 0)
    (h2 : B.look.Calls (!B.free ·) m) {d} (st : ∀ x, Credit (mute (Λ.at x)) B.free d (Inv x) (φ x) w e) (zero : ∀ x, φ x (Λ.init x) = 0)
    {W : ℕ} (hw : 3 * m * w ≤ W) (hl : ∀ p a s, Calls d (last p a s) (W + sum φ s.lines)) :
    Credit (atop B A Y nb route Λ last) (Call.isOra B Λ) d (fun s => Steady Inv s.2.lines) (fun s => sum φ s.2.lines) W
      ((3 * m + 1) * e) := by
  have line (p x) (y : Seeded.Call B) (hy : ¬ y.isOra) (s : All G It Λ) (hs : Steady Inv s.lines) : Law.Spends d
      ((fun r => (r.1.1, { s with lines := Function.update s.lines x (r.1.2, r.2) })) <$>
        (ofCoins (Seeded.layer (A p) B Y nb y (s.lines x).1)).serve (Λ.host x) (s.lines x).2) W
        fun r _ => Steady Inv r.2.lines ∧ sum φ r.2.lines ≤ sum φ s.lines + (3 * m + 1) * e :=
    Law.spends_map.2 ((serve_sends (st x) (line_calls (k := 0) (fun y => (ha y).1) h1 hy _) (line_calls (fun y => (ha y).2) h2 hy _)
      (hs x) hw).imp fun r _ h => update_keeps hs ⟨h.1, h.2.trans (by rw [Nat.add_mul]; omega)⟩)
  refine ⟨fun p => ⟨fun x => (st x).first () |>.1, (sum_eq_zero fun x _ => zero x).trans_le (Nat.zero_le _)⟩, fun y s hy hs => ?_,
    fun a s _ => hl _ _ _⟩
  refine Law.spends_map.2 ?_
  cases y with
  | pass x y off =>
    simp only [host]
    split_ifs
    exacts [Law.spends_map.2 (line _ x (.pass y off) nofun _ hs), ⟨hs, Nat.le_add_right ..⟩]
  | book x =>
    simp only [host]
    split_ifs
    exacts [⟨hs, Nat.le_add_right ..⟩, line _ x .book nofun _ hs]
  | free y => exact line _ 0 (.free y) hy _ hs
  | drop x => exact ⟨hs, Nat.le_add_right ..⟩
end MoulinUnaided.Whole.DigestLayer.Handed.Rows
