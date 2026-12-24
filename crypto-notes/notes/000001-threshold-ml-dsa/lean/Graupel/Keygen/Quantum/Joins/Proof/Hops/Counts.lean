import Graupel.Keygen.Quantum.Joins.Proof.Hops.Quiet
import Graupel.Keygen.Joins.Proof.Wire.Tidy
/-! # The run with its log: fresh calls, few tests and commitments, and a short log -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Hush
open Classical Finset Function Common Whole Links Links.Counts _root_.Graupel.Keygen.Joins
open Common.Hop (leaves_true)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_then costs_ite costs_serve costs_of_calls)
open Late (Log Clash watch weighs_watch)
open Links.Joins (weighs_free)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type} {F : After Λ.Hist α}

/-- The weight b for calls of G and n for orders. -/
def rate (b n : ℕ) : Links.Joins.Call Λ F ⊕ Names → ℕ | .inl (.inr (.inr (.inl _))) => b | .inl (.inr (.inr (.inr _))) => n | _ => 0
theorem weighs_upper (W : Rates) {k n : ℕ} (f : W.Fits k n) (l : W.ora = 0) (x) (u : Bool × Links.Joins.Floor Λ F) :
    Weighs W.weight (Links.Joins.upper Λ T N C loads F x u) (rate W.G n x) := by
  obtain ⟨b, s, g, e⟩ := u
  rcases x with (x | z | x | ⟨i, o⟩) | σ
  · exact costs_map (costs_map (weighs_oracles (fun _ => l.le) (weighs_free _)))
  · exact ⟨l.le, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact costs_map (costs_ite (fun _ => trivial) (costs_map ((W.rated ..).step f o)))
  · exact costs_ite (fun _ => trivial) fun _ _ => trivial
theorem weighs_logging (W : Rates) {k n : ℕ} (f : W.Fits k n) (l : W.ora = 0) (x) (u : (Bool × Links.Joins.Floor Λ F) × Log) :
    Weighs W.weight (logging T N C loads F x u) (rate W.G (128 * W.G + n) x) := by
  unfold logging; split
  · exact costs_add (weighs_watch (fun _ => le_rfl) ..) fun _ => costs_map (weighs_upper W f l ..)
  · refine costs_then (weighs_upper W f l ..) ?_
    unfold rate; split <;> omega
variable {A : Links.Joins.Adversary Λ T N C loads F} {M : ℕ}
theorem weighs_logged (W : Rates) {k n : ℕ} (f : W.Fits k n) (l : W.ora = 0) (l' : W.G = 0) (s : Law.Calls orders (A ()) M) :
    Weighs W.weight (logged A) (n * M) := by
  refine costs_le (m := 0) (costs_serve (weighs_logging (C := C) (loads := loads) W f l) (costs_of_calls (d := n) s fun x => ?_) _)
    (fun _ => costs_map (costs_map (weighs_oracles (fun _ => l.le) (weighs_free _)))) le_rfl
  rcases x with (x | z | x | y) | σ <;> simp [rate, orders, l']
theorem few_tests (s : Law.Calls orders (A ()) M) : Law.Calls (isTest Λ) (watched A) (128 * M) := by
  refine Law.calls_map.2 ((weighs_logged ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ (k := 0) (n := 128) (by simp [Rates.Fits]) rfl rfl s).calls ?_)
  rintro (x | x); · exact le_rfl
  cases x <;> exact le_rfl
def vowing : (Oracle ⊕ Stream) ⊕ Prim Λ → Bool | .inr (.vow ..) => true | _ => false
theorem few_vows (s : Law.Calls orders (A ()) M) : Law.Calls vowing (logged A) M := by
  refine Law.calls_mono ((weighs_logged ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩ (k := 1) (n := 1) (by simp [Rates.Fits]) rfl rfl s).calls ?_) (one_mul M).le
  rintro (x | x); · exact le_rfl
  cases x <;> exact le_rfl
theorem fresh_watched (l : T ≤ N) : Fresh Λ N C (watched A) ∅ := by
  have all {β : Type} (p : Prog (Links.Joins.Call Λ F ⊕ Names) (Tamper.Named (Links.Joins.Call.Ans Λ F) Names) α) {u S}
      (h : Links.Joins.Passed u.1 S) {f : _ → Steps Λ β} (hf : ∀ r S', Fresh Λ N C (f r) S') :
      Fresh Λ N C (p.serve (logging T N C loads F) u >>= f) S := by
    induction p generalizing u S with
    | ret a => exact hf ..
    | draw q k ih => exact fun b _ => ih b h
    | ask x k ih =>
      rw [Prog.ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc]
      unfold logging; split
      · rw [LawfulMonad.bind_assoc]
        refine fresh_bind (z := default) (n := 128 * 0) (weighs_watch (fun _ => by simp [rough, Prim.Fair]) ..) (leaves_true _)
          (Nat.zero_le _) (by simp) subset_rfl fun y _ S' m => ?_
        rw [bind_map_left]
        exact Links.Joins.fresh_upper l _ ⟨h.1, h.2.1, fun z c => h.2.2 z (m c)⟩ fun r _ v => ih r.1 v
      · rw [bind_map_left]; exact Links.Joins.fresh_upper l _ h fun r _ v => ih r.1 v
  rw [watched, logged, _root_.map_bind]
  refine all _ ⟨fun _ => rfl, fun _ _ => rfl, fun _ => False.elim⟩ fun r S => ?_
  rw [Links.Joins.closing, Functor.map_map, Functor.map_map]
  exact fresh_bind (z := default) (weighs_oracles (fun _ => le_rfl) (weighs_free _)) (leaves_true _) (Nat.zero_le _) (by simp)
    subset_rfl fun _ _ _ _ => trivial

/-! ## The length of the log -/
section
variable {Q β γ : Type} {R : Q → Type}
theorem spends_leaves {P : β → Prop} {p : Prog Q R β} (u : Leaves P p) : Law.Spends (fun _ => false) p 0 fun a _ => P a := by
  induction p with
  | ret a => exact u
  | draw l k ih => exact fun b _ => ih b (u b)
  | ask x k ih => exact ⟨le_rfl, fun r => ih r (u r)⟩
theorem spends_seq {P : β → Prop} {P' : γ → Prop} {p : Prog Q R β} {f : β → Prog Q R γ} (u : Law.Spends (fun _ => false) p 0 fun a _ => P a)
    (v : ∀ a, P a → Law.Spends (fun _ => false) (f a) 0 fun a _ => P' a) : Law.Spends (fun _ => false) (p >>= f) 0 fun a _ => P' a := by
  induction p with
  | ret a => exact v a u
  | draw l k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih => exact ⟨le_rfl, fun r => ih r (u.2 r)⟩
/-- Two ends that agree on the results that can occur. -/
theorem same_on {P : β → Prop} {p : Prog Q R β} {f f' : β → Prog Q R γ} (u : Law.Spends (fun _ => false) p 0 fun a _ => P a)
    (e : ∀ a, P a → f a = f' a) : (p >>= f).Same (p >>= f') := by
  induction p with
  | ret a => exact .of_eq (e a u)
  | draw l k ih =>
    refine fun σ h s => ext_mean fun φ => (mean_bind ..).trans (.trans ?_ (mean_bind ..).symm)
    exact mean_congr _ fun b hb => congrArg (mean · φ) (ih b (u b hb) σ h s)
  | ask x k ih => exact Prog.Same.call_right x fun r => ih r (u.2 r)
end
theorem short_step (x) (u : (Bool × Links.Joins.Floor Λ F) × Log) :
    Leaves (fun r => r.2.2.length ≤ u.2.length + 128 * (orders x).toNat) (logging T N C loads F x u) := by
  unfold logging; split
  · rename_i i p _ _
    have : Leaves (·.length ≤ 128) (watch (Λ := Λ) N C (Λ.sid (u.1.2.1 i).hist.1) (p.cut N)) := by
      cases p.cut N <;> first | exact Nat.zero_le _ | skip
      exact Hop.leaves_map _ fun _ => by
        rw [List.length_map, length_toList]; exact (card_le_univ _).trans_eq (Fintype.card_fin 128)
    exact Hop.leaves_bind this fun l hl => Hop.leaves_map _ fun _ => by
      simp only [List.length_append, orders, Bool.toNat_true]; omega
  · exact Hop.leaves_map _ fun _ => Nat.le_add_right ..
theorem short_log (s : Law.Calls orders (A ()) M) : Law.Spends (fun _ => false) (logged A) 0 fun a _ => a.2.length ≤ 128 * M := by
  have all (p : Prog (Links.Joins.Call Λ F ⊕ Names) (Tamper.Named (Links.Joins.Call.Ans Λ F) Names) α) {m} (c : Law.Calls orders p m) (u) :
      Law.Spends (fun _ => false) (p.serve (logging T N C loads F) u) 0 fun r _ => r.2.2.length ≤ u.2.length + 128 * m := by
    induction p generalizing u m with
    | ret a => exact Nat.le_add_right ..
    | draw q k ih => exact fun b hb => ih b (c b hb) u
    | ask x k ih =>
      rw [Prog.ask_eq, serve_seq, serve_call]
      refine spends_seq (spends_leaves (short_step x u)) fun r hr => (ih r.1 (c.2 r.1) r.2).imp fun _ _ e => ?_
      have := c.1; omega
  exact spends_seq (all _ s _) fun r hr => spends_leaves (Hop.leaves_map _ fun _ => by simpa using hr)
end Graupel.Keygen.Quantum.Joins.Hush
