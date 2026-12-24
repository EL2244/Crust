import MoulinMajority.Model.Bytes.Further
import MoulinMajority.Proof.LinkCountAll
import MoulinMajority.Proof.RealYCountRecsBase
noncomputable section
namespace MoulinMajority.ByteMove.YCount
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Byte MoulinMajority.Linking MoulinMajority.Linking.Count Common
open Common (Layer Gains Sends onBelow)
open Common.Hop (calls_add calls_le calls_one)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

theorem fresh_calls {Q : Type} {R : Q → Type} (c : Q → Bool) (n : ℕ) : Law.Calls c (fresh n : Prog Q R Bytes) 0 := by
  unfold fresh
  exact Law.calls_map.2 (fun _ _ => trivial)
theorem probe_calls0 (c : Vault G ⊕ Empty → Bool) (ht : ∀ n y h, c (.inl (.sec (.tag n y) h)) = false)
    (hc : ∀ n y τ h, c (.inl (.sec (.check n y τ) h)) = false) (w : Wires G) : Law.Calls c (probe w) 0 := by
  unfold probe
  refine calls0_bind (fresh_calls _ _) fun u => calls0_map _ (calls0_mapM _ (fun p => ?_) _)
  exact calls0_bind (calls0_ask (ht _ _ _)) fun τ => calls0_map _ (calls0_ask (hc _ _ _ _))
theorem ends_all {Q : Type} {R : Q → Type} {β : Type} {P : β → Prop} (h : ∀ b, P b) (p : Prog Q R β) : Ends P p := by
  induction p with
  | ret a => exact h a
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact fun r => ih r
theorem ends_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {β : Type} {P : β → Prop} (r : (x : Q) → Prog Q' R' (R x))
    {p : Prog Q R β} (h : Ends P p) : Ends P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ends_bind (ends_all (fun y => ih y (h y)) (r x))
theorem wspends_ends {Q : Type} {R : Q → Type} {β : Type} {w : Q → ℕ} {p : Prog Q R β} {n : ℕ} {P : β → ℕ → Prop}
    {P' : β → Prop} (h : WSpends w p n P) (e : Ends P' p) : WSpends w p n fun r m => P r m ∧ P' r := by
  induction p generalizing n with
  | ret a => exact ⟨h, e⟩
  | draw q f ih => exact fun b hb => ih b (h b hb) (e b hb)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r) (e r)⟩
theorem wspends_add {Q : Type} {R : Q → Type} {β : Type} {w : Q → ℕ} {p : Prog Q R β} {n c : ℕ}
    (h : WSpends w p n fun _ _ => True) : WSpends w p (n + c) fun _ m => c ≤ m := by
  induction p generalizing n with
  | ret a => exact Nat.le_add_left c n
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1.trans (Nat.le_add_right _ _), fun r => by rw [Nat.sub_add_comm h.1]; exact ih r (h.2 r)⟩
theorem wspends_up {Q : Type} {R : Q → Type} {β : Type} {w : Q → ℕ} {p : Prog Q R β} {n n' : ℕ}
    (h : WSpends w p n fun _ _ => True) (l : n ≤ n') : WSpends w p n' fun _ _ => True := by
  induction p generalizing n n' with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) l
  | ask x f ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
theorem wspends_mapM {Q ι γ : Type} {R : Q → Type} {w : Q → ℕ} {f : ι → Prog Q R γ} {n : ℕ}
    (h : ∀ i, WSpends w (f i) n fun _ _ => True) (L : List ι) : WSpends w (L.mapM f) (L.length * n) fun _ _ => True := by
  induction L with
  | nil => trivial
  | cons i L ih =>
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine wspends_bind.2 ((wspends_add (c := L.length * n) (h i)).imp fun b m hm => ?_)
    exact wspends_bind.2 ((wspends_up ih hm).imp fun _ _ _ => trivial)
theorem wspends_map' {Q : Type} {R : Q → Type} {β γ : Type} {w : Q → ℕ} {p : Prog Q R β} {f : β → γ} {n : ℕ} {P : γ → ℕ → Prop} :
    WSpends w (f <$> p) n P ↔ WSpends w p n fun a m => P (f a) m := wspends_bind
theorem calls_mapM' {Q ι γ : Type} {R : Q → Type} {c : Q → Bool} {f : ι → Prog Q R γ} {n : ℕ}
    (h : ∀ i, Law.Calls c (f i) n) (L : List ι) : Law.Calls c (L.mapM f) (L.length * n) := by
  induction L with
  | nil => trivial
  | cons i L ih =>
    rw [List.mapM_cons]
    exact calls_le (h i) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp [Nat.succ_mul]; omega)
theorem pairs_le (w : Wires G) :
    ((w.stored ×ˢ w.stored).filter fun p => decide (SameKey p.1 p.2)).length ≤ w.stored.length ^ 2 := by
  have := List.length_filter_le (fun p => decide (SameKey p.1 p.2)) (w.stored ×ˢ w.stored)
  rw [List.length_product] at this
  nlinarith
theorem probe_calls2 (w : Wires G) : Law.Calls (onBelow (!Vault.isOra ·)) (probe w) (2 * w.stored.length ^ 2) := by
  unfold probe
  refine calls_le (n := 0) (m := 2 * w.stored.length ^ 2) (fresh_calls _ _) (fun u => Law.calls_map.2 ?_) (by omega)
  refine Law.calls_mono (calls_mapM' (n := 2) (fun p => ?_) _) ?_
  · exact calls_le (n := 1) (m := 1) (calls_one _) (fun τ => Law.calls_map.2 (calls_one _)) le_rfl
  · have := pairs_le w
    omega
theorem probe_wspends (w : Wires G) :
    WSpends (Sum.elim Count.weight fun _ => 0) (probe w) (2 * w.stored.length ^ 2) fun _ _ => True := by
  unfold probe fresh
  refine fun b _ => wspends_map'.2 (wspends_up (wspends_mapM (n := 2) (fun p => ?_) _) ?_)
  · exact ⟨by simp [Count.weight], fun τ => ⟨by simp [Count.weight], fun r => trivial⟩⟩
  · have := pairs_le w
    omega
end MoulinMajority.ByteMove.YCount
namespace MoulinMajority.ByteMove
open Classical Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Byte MoulinMajority.Linking MoulinMajority.Linking.Count MoulinMajority.ByteMove.YCount Common
open Common (Layer Gains Sends onBelow)
open Moulin.Proof.Box (Ora X)
abbrev lastB {G} : Bool → State G → X Bool := fun b _ => pure b
theorem aboveKeyed_eq {G} (k : Kit G) (α : Type) :
    aboveKeyed k α = (wireKeyed k α).comp ((vault false (Party G → Bytes) Bool).comp (core lastB)) := rfl
end MoulinMajority.ByteMove
