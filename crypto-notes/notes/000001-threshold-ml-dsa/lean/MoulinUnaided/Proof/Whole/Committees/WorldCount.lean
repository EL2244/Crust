import Moulin.Proof.Engine.WholeCalls
import MoulinUnaided.Proof.Shared.FullHost
import MoulinUnaided.Proof.Shared.RowBase
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.ProtocolView
open Classical Finset
open _root_.Common (ofCoins Two Leaves)
open Common.Law (Calls)
open _root_.Common (Nothing)
open Common.Hop (calls_le leaves_bind leaves_map)
open MoulinUnaided.Whole.BaseView (left)
open MoulinUnaided.Whole.SeedLayer (lower Taking)
open MoulinUnaided.Whole.CrsLayer (upper marks Tell entire)
open MoulinUnaided.Whole.CrsLayer.Rows (layer_costs)
open MoulinUnaided.Whole.Parts.Layouts (Cnt asks serve_calls)
open Moulin.Engine.Toss (calls_mono calls_bind calls_map)
section
variable {Q Q' Z σ β : Type} {R : Q → Type} {R' : Q' → Type} {W : Z → Type}
theorem serve_both {c c' : Q → Bool} {d : Q' → Bool} {k k' n n' : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Calls d (h x s) (k * (c x).toNat + k' * (c' x).toNat)) {p : Prog Q R β} (hp : Calls c p n)
    (hp' : Calls c' p n') (s : σ) : Calls d (p.serve h s) (k * n + k' * n') := by
  induction p generalizing n n' s with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb) (hp' b hb) s
  | ask x f ih =>
    refine calls_le (hh x s) (fun r => ih r.1 (hp.2 r.1) (hp'.2 r.1) r.2) ?_
    rw [add_add_add_comm, ← mul_add, ← mul_add, Nat.add_sub_cancel' hp.1, Nat.add_sub_cancel' hp'.1]
theorem calls_of_raise {p : Prog (Empty ⊕ Z) (Two Nothing W) β} {n : ℕ} (h : Calls (fun _ => true) (raise p) n) :
    Calls (fun _ => true) p n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with e | z
    exacts [e.elim, ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem calls_left {Z' : Type} {W' : Z' → Type} {p : Prog Z W β} {n : ℕ} (h : Calls (fun _ => true) p n) :
    Calls (fun _ => true) (left (V' := W') p) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem leaves_of_raise {p : Prog (Empty ⊕ Z) (Two Nothing W) β} {P : β → Prop} (h : Leaves P (raise p)) : Leaves P p := by
  induction p with
  | ret b => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih =>
    rcases x with e | z
    exacts [e.elim, fun r => ih r (h r)]
theorem serve_keeps {τ : Type} (φ : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Leaves (fun r => φ r.2 = φ s) (h x s)) (p : Prog Q R β) (s : σ) :
    Leaves (fun r => φ r.2 = φ s) (p.serve h s) := by
  induction p generalizing s with
  | ret b => exact rfl
  | draw q f ih => exact fun b => ih b s
  | ask x f ih => exact leaves_bind (hh x s) fun r e => e ▸ ih r.1 r.2
theorem leaves_any (p : Prog Q R β) : Leaves (fun _ => True) p := by
  induction p with
  | ret b => trivial
  | draw q f ih => exact ih
  | ask x f ih => exact ih
end
variable {G : Setup} {F : Face G} {α ι X : Type} {D : Finset (Fin 256)} {V : Taking F α} {name : Digest G → Piece} {gate : ℕ → ℕ}
  {ρ : Rules G} {o : F.Q → Bool} {w : ℕ}
def stirs : Tell F ι X → Bool | .move .look => false | .move _ | .start .. => true | _ => false
def looksUp : Tell F ι X → Bool | .ask _ | .block _ | .ring _ => true | _ => false
theorem read_calls (s T) : Calls (fun _ => true) (read V s T) 1 := by
  unfold read
  cases T.1 s
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
section
variable (hK : ∀ x s, Calls (fun _ => true) (V.around x s) (w * (asks x).toNat))
  (hs : ∀ s (y : Move (Low F)) v, Cnt asks (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y v) 1)
include hK hs
theorem step_calls (s y) (v : Ground D V) : Calls (fun _ => true) (step D V ρ s y v) w :=
  Toss.calls_map _ (calls_left (Toss.calls_map _ (Toss.calls_mono (serve_calls hK (hs s y v.1) v.2.1) (mul_one w).le)))
theorem server_calls (y) (s : Ground D V) :
    Calls (fun _ => true) (server D V ρ y s) ((w + 2) * (stirs y).toNat + 1 * (looksUp y).toNat) := by
  rcases y with y | ⟨j, t, _ | _⟩ | p | _ | _ | _ | (_ | _) | m
  · by_cases hy : y = .look
    · subst hy; rw [server_look]; trivial
    rw [show stirs (Tell.move y) = true by cases y <;> first | rfl | exact absurd rfl hy]
    exact Toss.calls_mono (step_calls hK hs ..) (by simp; omega)
  · exact Toss.calls_mono (Toss.calls_bind (read_calls ..) fun _ => step_calls hK hs ..) (by simp [stirs]; omega)
  · exact Toss.calls_mono (Toss.calls_bind (read_calls ..) fun _ => Toss.calls_bind (read_calls ..) fun _ => step_calls hK hs ..)
      (by simp [stirs]; omega)
  · exact ⟨Nat.le_add_left _ _, fun _ => trivial⟩
  · trivial
  · trivial
  iterate 3 exact Toss.calls_map _ (Toss.calls_mono (read_calls ..) (Nat.le_add_left _ _))
  trivial
attribute [local irreducible] CrsLayer.layer in
theorem host_calls {x} (hx : ¬ marks o x) (z : St D V) :
    Calls (fun _ => true) ((entire D name gate V ρ).host x z) ((w + 2) * 1 + 1 * 2) := by
  refine calls_of_raise ?_
  rw [host_eq]
  exact Toss.calls_map _ (serve_both (server_calls hK hs)
    (layer_costs (a := false) (l := false) (b := true) (z := false) (g := false) (fun _ => rfl) rfl
      (fun y _ h => by cases y <;> first | rfl | exact absurd rfl h) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ => rfl) (fun _ => rfl) hx _)
    (layer_costs (a := true) (l := false) (b := false) (z := false) (g := true) (fun _ => rfl) rfl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hx _) _)
end
end MoulinUnaided.Whole.ProtocolView
