import MoulinUnaided.Proof.Whole.Channels.KeyCount
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset Function
open scoped ENNReal
open Common (ofCoins Tab)
open Common (Game onBelow Nothing)
open Common.Hop (Weigh)
open Common.Hop (spends_mono)
open Common.Hop.Made (spends_up)
variable {α β ι Q' D : Type}
  {a m n : ℕ}

theorem wt_of_calls {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Coin.Prog Q R β} (h : p.Calls o n) : Wt (fun x => (o x).toNat) p n := by
  induction p generalizing n with
  | ret => trivial
  | coin j k ih => exact fun i => ih i (h i)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem calls_one {Q : Type} {R : Q → Type} {c : Q → Bool} (x : Q) : Law.Calls c (call x : Prog Q R _) 1 :=
  ⟨Bool.toNat_le _, fun _ => trivial⟩
end MoulinUnaided.Whole.Pairwise
