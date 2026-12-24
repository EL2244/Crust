import Common.Hops.Proof.Eval
import Rime.Estimates.Proof.KeyGeneration.Plan
import Rime.Estimates.Proof.Sessions.Count
open Common.Hop
noncomputable section
namespace Rime.Estimates.Masked
open Classical Finset Function Shared.Games Common
open Rime.Estimates.Rest.Share (calls_then calls_elim work)
variable {ρ : Row} {W : World ρ.n}

section All
local notation "every" => fun _ : Ask (setting ρ W) (Point ρ W) => true
theorem all_values (g a u salt) : Law.Calls every (values g a u salt) (1 + (ρ.K * 2 + 2)) :=
  calls_add (calls_one _) fun _ => calls_add (calls_each fun _ => calls_add (n := 1) (m := 1) (calls_one _) fun _ =>
    Law.calls_map.2 (calls_one _)) fun _ => calls_add (n := 1) (m := 1) (calls_one _) fun _ =>
      calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _
theorem all_offer : Law.Calls every offer 1 := by
  unfold offer; exact calls_then (k := 0) (calls_sample _) (by omega) fun _ => calls_one _
theorem all_share (a S v X k ch) : Law.Calls every (share a S v X k ch) (1 + ρ.n * 1) :=
  calls_add (calls_one _) fun _ => calls_add (m := 0) (calls_add (m := 0)
    (calls_each fun _ => calls_ite (Law.calls_map.2 (calls_one _)) (calls_pure _)) fun _ => calls_pure _) fun _ => calls_pure _
theorem all_flag (R v X k ch) : Law.Calls every (flag (W := W) R v X k ch) 2 :=
  calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (n := 1) (m := 0) (calls_one _) fun _ => calls_pure _
end All

structure Spares (c : Ask (setting ρ W) (Point ρ W) → Bool) (i : Fin ρ.n) : Prop where
  h : ∀ x, c (.h x) = false
  own : ∀ u, ¬ (u matches .id ..) → c (.own u) = false
  pair : ∀ j u, j ≠ i → ¬ (u matches .id ..) → c (.pair j u) = false
section Spared
variable {c : Ask (setting ρ W) (Point ρ W) → Bool} {a : Share (setting ρ W)} (h : Spares c a.i)
theorem no_then {Q α β : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {k : ℕ}
    (h : Law.Calls c p 0) (h' : ∀ a, Law.Calls c (f a) k) : Law.Calls c (p >>= f) k := calls_le h h' (by omega)
theorem no_each {Q α : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Law.Calls c (f i) 0) :
    Law.Calls c (each n f) 0 := calls_each (n := 0) h
include h
theorem no_H (x : Point ρ W) : Law.Calls c (H x) 0 := calls_call _ (by simp [h.h])
theorem no_own (u : Use) (n : ¬ (u matches .id ..)) : Law.Calls c (own (ρ := ρ) (W := W) u) 0 := calls_call _ (by simp [h.own u n])
theorem no_offer : Law.Calls c offer 0 := no_then (calls_sample _) fun _ => no_H h _
theorem no_values (g u salt) : Law.Calls c (values g a u salt) 0 :=
  no_then (no_H h _) fun _ => no_then (no_each fun _ => no_then (no_H h _) fun _ => Law.calls_map.2 (no_own h _ nofun)) fun _ =>
    no_then (no_own h _ nofun) fun _ => no_then (no_H h _) fun _ => calls_pure _
theorem no_share (S v X k ch) : Law.Calls c (share a S v X k ch) 0 := by
  refine no_then (no_H h _) fun _ => no_then (no_then (no_each fun j => ?_) fun _ => calls_pure _) fun _ => calls_pure _
  split_ifs with e
  · exact Law.calls_map.2 (calls_call _ (by rw [h.pair j (.mask ..) (mem_erase.1 e).1 nofun]; rfl))
  · exact calls_pure _
theorem no_flag (R v X k ch) : Law.Calls c (flag (W := W) R v X k ch) 0 :=
  no_then (no_H h _) fun _ => no_then (no_own h _ nofun) fun _ => calls_pure _
end Spared
theorem spares_barred (i : Fin ρ.n) : Spares (Keygen.Barred (G := setting ρ W) i) i :=
  ⟨fun _ => rfl, fun u n => by cases u <;> first | rfl | exact absurd rfl n,
    fun j u e n => by cases u <;> first | exact absurd rfl n | simp [Keygen.Barred, e]⟩
end Rime.Estimates.Masked
