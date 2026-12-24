import Rime.Estimates.Proof.Costs.Plan
import Rime.Estimates.Repair.Proof.Costs.Spec
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
def weight (k : ℕ) {G : Setting} {T : Signer G} : Still.Keygen.Op T → ℕ
  | .pub (.s _) | .pub (.f _) | .own .. => 1 | .pub _ => k | .request .. | .name .. | .quit => 0 | _ => 8 * G.width + 80
structure Weighed (p : Route) : Prop where
  width : ∀ G, 1 ≤ p.width G ∧ p.width G ≤ G.width + 2
  first : ∀ G (T : Signer G) C' ld i, Law.Calls (every Dealt.Call.isOra) ((p.S.bottom T C' ld).first i) 0
  host : ∀ G (T : Signer G) C' ld y t, Law.Calls (every Dealt.Call.isOra) ((p.S.bottom T C' ld).host y t) (weight (p.width G) y)
  last : ∀ G (T : Signer G) C' ld o t, Law.Calls (every Dealt.Call.isOra) ((p.S.bottom T C' ld).last o t) 0
def KeyOwn (p : Route) : Prop := ∀ G (T : Signer G) C' ld r (cost : T.Req → ℕ),
  (∀ g a room x l, Law.Calls (fun _ => true) (T.step g a room x l) (cost x)) → ∀ A n, Costs (p.width G) C' ld r cost A n →
  (p.S.toDealt T C' ld r).Own Call.isOra (every Dealt.Call.isOra) A (n + 2 * keyed G)
export Rime.Estimates.Costs (signed SumsRich)
def ShownAided : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)), ∃ Inv Φ,
  Aided (Shown.toShown C') Dealt.Call.isOra (every Rest.Dealt.Call.isOra) signed Inv Φ 1
export Rime.Estimates.Costs (owes)
def MaskedSettles : Prop := ∀ (ρ : Row) (W : World ρ.n) g a room c (b m r s z : ℕ), Law.Calls c (Masked.offer (ρ := ρ) (W := W)) b →
  (∀ x l, Law.Calls c (Masked.step g a room x l) (match x with
    | .offer => b | .commit .. => m | .reveal .. => r | .sign .. => s | .answer .. => z)) → ∀ x l,
  Settles c room b (m + r + s + z) (owes r s z l) (Masked.step g a room x l) (owes r s z ·.2.1) (·.2.2)
def MsisFree : Prop := ∀ G (T : Signer G) C' b w (rank : T.Link → ℕ), rank T.empty = 0 →
  (∀ g a room x l, Settles (fun _ => true) room b w (rank l) (T.step g a room x l) (rank ·.2.1) (·.2.2)) →
  Free (Sess.toMsis T C') Dealt.Call.isOra (every fun _ => true) (b * G.W.qOff + w * G.W.qC + G.n * (G.n + 1))
export Rime.Estimates.Costs (BoxFree)
end Rime.Estimates.Repair.Costs
