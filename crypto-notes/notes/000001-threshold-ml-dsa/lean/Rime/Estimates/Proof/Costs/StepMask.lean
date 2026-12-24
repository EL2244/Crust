import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Model.Entries
import Rime.Estimates.Model.Signing
import Rime.Estimates.Proof.Costs.AskSpec
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Shared.Circuit.Base1
open Common.Hop Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Costs
open Classical Finset Function Shared.Games Common Rime.Estimates.Masked
variable {ρ : Row} {W : World ρ.n}
structure Marks (c : Ask (setting ρ W) (Masked.Point ρ W) → Bool) (h : ℕ) (a : ℕ → ℕ) : Prop where
  tag : ∀ x, (c (.h x)).toNat ≤ h
  hash : ∀ y, (c (.f y)).toNat ≤ h
  own : ∀ u, (c (.own u)).toNat ≤ a (purpose u)
  pair : ∀ j u, (c (.pair j u)).toNat ≤ a (purpose u)
theorem noise_marked {G : Setting} {P : Type} {A : P → Type} (x : P) (label : A x → Dig) (i : Party G) {c : Ask G P → Bool} {h d : ℕ}
    (e : (c (.h x)).toNat ≤ h) (own : ∀ l, (c (.own (.dither l))).toNat ≤ d) (pair : ∀ j l, (c (.pair j (.dither l))).toNat ≤ d) :
    Law.Calls c (noise x label i) (h + G.n * d) :=
  calls_add (calls_call _ e) fun _ => calls_each fun _ => calls_ite (calls_call _ (own _)) (calls_ite (calls_call _ (pair ..)) trivial)
section
variable {c : Ask (setting ρ W) (Masked.Point ρ W) → Bool} {h : ℕ} {a : ℕ → ℕ} (m : Marks c h a)
include m
theorem mark_H (x) : Law.Calls c (Masked.H x) h := calls_call _ (m.tag x)
theorem mark_f (y) : Law.Calls c (fips (ρ := ρ) (W := W) y) h := calls_call _ (m.hash y)
theorem mark_own (u) : Law.Calls c (Masked.own (ρ := ρ) (W := W) u) (a (purpose u)) := calls_call _ (m.own u)
theorem mark_offer : Law.Calls c offer h := calls_le (n := 0) (calls_sample _) (fun _ => mark_H m _) (by omega)
theorem mark_values (g s u salt) : Law.Calls c (values g s u salt) (h + (ρ.K * (h + a 2) + (a 4 + (h + 0)))) :=
  calls_add (mark_H m _) fun _ => calls_add (calls_each fun _ => calls_add (mark_H m _) fun _ => Law.calls_map.2 (mark_own m _)) fun _ =>
    calls_add (mark_own m _) fun _ => calls_add (mark_H m _) fun _ => calls_pure _
theorem mark_share (s S v X k ch) : Law.Calls c (share s S v X k ch) (h + ρ.n * a 3) :=
  calls_add (mark_H m _) fun _ => calls_add (m := 0) (calls_add (m := 0)
    (calls_each fun _ => calls_ite (Law.calls_map.2 (calls_call _ (m.pair ..))) (calls_pure _)) fun _ => calls_pure _) fun _ => calls_pure _
theorem mark_flag (R v X k ch) : Law.Calls c (flag (W := W) R v X k ch) (h + a 5) :=
  calls_add (mark_H m _) fun _ => calls_add (m := 0) (mark_own m _) fun _ => calls_pure _
end
theorem marks_all : Marks (ρ := ρ) (W := W) (fun _ => true) 1 fun _ => 1 := ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl⟩
end Rime.Estimates.Costs
