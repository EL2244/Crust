import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinUnaided.Proof.Whole.Channels.LateMark
import MoulinUnaided.Proof.Whole.Channels.MarkCountMove
open Moulin.Engine
noncomputable section
namespace Moulin.Proof.Mark
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Top Move World advance)
open Moulin.Engine.Pace
open _root_.Common (onBelow)
open Common.Hop (calls_add calls_le)
open Moulin.Proof.Box (Ora X)
variable {α β γ ι σ Z Q Q' : Type} {V : Z → Type} {R : Q → Type} {R' : Q' → Type} {n m : ℕ}

section
variable {c : Q → Bool} {c' : Q' → Bool}
theorem spends_then {p : Prog Q R β} {f : β → Prog Q R γ} {P : β → Prop} {P' : γ → Prop} {w j : ℕ}
    (h : Law.Spends c p w fun b _ => P b) (hf : ∀ b, P b → Law.Spends c (f b) m fun b _ => P' b) (l : w + m ≤ j) :
    Law.Spends c (p >>= f) j fun b _ => P' b := by
  induction p generalizing w j with
  | ret b =>
    have := (hf b h).add (j - m)
    rw [Nat.add_sub_cancel' (by omega)] at this
    exact this.imp fun _ _ ⟨_, e, _⟩ => e
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans (by omega), fun r => ih r (h.2 r) (by have := h.1; omega)⟩
theorem spends_le {p : Prog Q R β} {P : β → Prop} (h : Law.Spends c p n fun b _ => P b) (l : n ≤ m) :
    Law.Spends c p m fun b _ => P b :=
  bind_pure p ▸ spends_then (f := pure) (m := 0) h (fun _ e => e) l
theorem spends_via {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, Law.Calls c' (r x) (c x).toNat) {p : Prog Q R β} {P : β → Prop}
    (h : Law.Spends c p n fun b _ => P b) : Law.Spends c' (p.via r) n fun b _ => P b := by
  induction p generalizing n with
  | ret b => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact spends_then (Law.calls_iff.1 (hr x)) (fun y _ => ih y (h.2 y)) (by have := h.1; omega)
theorem spends_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} {M : ℕ}
    (hh : ∀ x s, I s → Law.Spends c' (h x s) ((c x).toNat * M) fun r _ => I r.2) {p : Prog Q R β} (hp : Law.Calls c p n) {s}
    (hs : I s) : Law.Spends c' (p.serve h s) (n * M) fun r _ => I r.2 := by
  induction p generalizing n s with
  | ret b => exact hs
  | draw q k ih => exact fun b hb => ih b (hp b hb) hs
  | ask x k ih =>
    exact spends_then (hh x s hs) (fun r hr => ih r.1 (hp.2 r.1) hr) (by rw [← Nat.add_mul, Nat.add_sub_cancel' hp.1])
end

abbrev keyedCall : Draw ι Unit ⊕ Z → Bool := onBelow fun _ => true
theorem plain_spends {p : Prog Z V β} {P : β → Prop} (h : Law.Spends (fun _ => false) p n fun b _ => P b) :
    Law.Spends keyedCall (plain p : Keyed ι Unit V β) n fun b _ => P b :=
  spends_via (c := fun _ => false) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) h
theorem plain_none (p : Prog Z V β) : Law.Calls keyedCall (plain p : Keyed ι Unit V β) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem under_one (c : Option ι) (p : PMF β) : Law.Calls keyedCall (under (V := V) c p) 1 := by
  cases c
  exacts [fun _ _ => trivial, ⟨le_rfl, fun _ => trivial⟩]
theorem coined_spends (c : Option ι) {h : (x : Q) → σ → Keyed ι Unit V (R x × σ)} {w : Q → ℕ}
    (hh : ∀ x s, Law.Calls keyedCall (h x s) (w x)) {p : Coin.Prog Q R β} {P : β → Prop} (hp : Cost w p n P) (s : σ) :
    Law.Spends keyedCall (coined c h p s) n fun r _ => P r.1 := by
  induction p generalizing n s with
  | ret a => exact hp
  | coin j f ih => exact spends_then (Law.calls_iff.1 (under_one ..)) (fun i _ => ih i (hp.2 i) s) (by have := hp.1; omega)
  | ask x f ih => exact spends_then (Law.calls_iff.1 (hh x s)) (fun r _ => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)

def tosses (E : Engine.Setup) : ℕ → PartyProg E (Option β) | 0 => .ret none | n + 1 => .coin 0 fun _ => tosses E n
theorem draws_tosses (E : Engine.Setup) : ∀ n, Pace.Draws (tosses (β := β) E n) n
  | 0 => rfl
  | n + 1 => ⟨n.succ_pos, fun _ => draws_tosses E n⟩
end Moulin.Proof.Mark
