import Ml87.Glaze.Centred.Proof.Service.Code
import Ml87.Glaze.Centred.Proof.Service.Late
-- A copy of `Glaze.Centred.Proof.Service.Step` at the constants of ML-DSA-87.
/-! # One step over the real service is the step on the party's own keys -/
noncomputable section
namespace Glaze.Game.Generated.Serves
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (closed_self via_closed)
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α : Type} {D : Draws Γ.Δ Γ.R} {own binds : Prop} (test : ℕ → Pair → Prop)

theorem via_register {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (bad c) (x : Ask₅ Γ π) (z) :
    (register bad c x z).via g = register bad c x z := by
  cases x with
  | coins x y => simp only [register, via_map, via_sample]
  | _ => rfl
/-- Calls in the name of corrupt parties keep the keys at honest places. -/
theorem honest_keys_stay {Q : Type} {R : Q → Type} {C : Finset (Party Γ.ρ)} {bad c} (x : Ask₅ Γ π) (z : Register Γ π)
    (h : (∃ vk ek, x = .enrol vk ek) → ∀ l ∈ c, l ∈ C) : Leaves (fun r => ∀ l ∉ C, r.2.keys l = z.keys l) (register (Q := Q) (R := R) bad c x z) := by
  cases x with
  | enrol vk ek =>
    intro l hl
    show Register.keys (ite _ _ _) l = _
    split; · rfl
    cases c with
    | none => rfl
    | some i => exact update_of_ne (fun e => hl (h ⟨_, _, rfl⟩ l (by rw [e]; rfl))) _ _
  | describe => exact fun _ _ => rfl
  | coins x y => exact leaves_map (leaves_all _ fun _ _ _ => rfl)
section Host
variable {O : Type} {RO : O → Type} (ora : (z : Hash₅ Γ π) → Prog O RO (Hashes₅ Γ π z))
/-- How the calls in the code of party `i` are answered. -/
def host (use : (x : Crypt Γ π) → Prog O RO x.Ans) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) :
    (y : (Hash₅ Γ π ⊕ Ask₅ Γ π) ⊕ Crypt Γ π) → Register Γ π → Prog O RO (Two (Two (Hashes₅ Γ π) Ask₅.Ans) Crypt.Ans y × Register Γ π)
  | .inl (.inl h), z => (·, z) <$> ora h
  | .inl (.inr y), z => register bad (some i) y z
  | .inr c, z => (·, z) <$> use c
theorem via_host {O' : Type} {RO' : O' → Type} (g : (y : O) → Prog O' RO' (RO y)) (use bad i y z) :
    (host ora use bad i y z).via g = host (fun h => (ora h).via g) (fun c => (use c).via g) bad i y z := by
  rcases y with (h | y) | c <;> simp only [host, via_map, via_register]
theorem link_onOracles {τ : Types} (S : Scheme τ O RO) (bad i) (p : Prog O RO α) (z : S.Shared) :
    (onOracles p).serve (S.link bad i) z = (·, z) <$> p := by
  simp only [onOracles, serve_via, serve_call, Scheme.link, serve_still, via_self]
theorem step_host {use list} (bad i run x u s z) :
    ((schemeOn (π := π) D test own binds ora use list).step i run x u s).serve ((schemeOn D test own binds ora use list).link bad i) z =
      (fun r => ((r.1.1, s.1, r.1.2), r.2)) <$> (wired own binds i test run x s.2).serve (host ora (use i s.1) bad i) z := by
  simp only [wired, serve_map, serve_via, Functor.map_map]
  congr 2
  funext y z
  rcases y with (h | y) | c
  · exact link_onOracles (schemeOn D test own binds ora use list) ..
  · simp only [serve_call, Scheme.link, host]
  · exact link_onOracles (schemeOn D test own binds ora use list) ..
end Host

variable (R₀) in
abbrev passed (z : Hash₅ Γ π) : OnService Γ π R₀ (Hashes₅ Γ π z) := call (R := Two Service.Reply (Hashes₅ Γ π)) (.inr z)
abbrev asked (x : Service Γ π R₀) : OnService Γ π R₀ x.Reply := call (R := Two Service.Reply (Hashes₅ Γ π)) (.inl x)
variable (C : Finset (Party Γ.ρ)) (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK)
/-- The honest places list the keys of the service. -/
def Lists (z : Register Γ π) : Prop := ∀ l ∉ C, z.keys l = ((id l).1, (kem l).1)
theorem via_checkBy {l vk} (h : l ∉ C → vk = (id l).1) (m s) :
    (checkBy (R₀ := R₀) C asked l vk m s).via (down (late C id kem)) = pure (π.checks vk m s) := by
  unfold checkBy; split
  · rfl
  next c => simp only [via_call, down, late, plain, h c, c, not_false_eq_true, true_and]; rfl
/-- Marks a use that names another key than the listed one. -/
def misfit (keys : Listed Γ π) : Crypt Γ π → Bool | .verify l vk .. => vk ≠ (keys l).1 | .encaps _ l ek => ek ≠ (keys l).2 | _ => false
theorem wired_late {i} (hi : i ∉ C) (bad run x) (s : Kept π D) {z} (hz : Lists C id kem z) :
    (wired own binds i test run x s).serve (host call (fun c => (byService (R₀ := R₀) C asked i c).via (down (late C id kem))) bad i) z =
      (wired own binds i test run x s).serve (host call (byKeys i ((id i).2, (kem i).2)) bad i) z ∧
    Leaves (fun r => Lists C id kem r.2) ((wired own binds i test run x s).serve (host call (byKeys i ((id i).2, (kem i).2)) bad i) z) := by
  obtain ⟨body, e, fits⟩ := wired_owes (own := own) (binds := binds) i test run x s
  have fits := (fits z.keys (misfit z.keys) ⟨0, 0, 0, fun _ => 0, 0⟩ ⟨by simp [misfit], by simp [misfit], by simp [misfit], by simp [misfit]⟩).calls.mono
    (b := 0) (by have := run_le (F := ⟨0, 0, 0, fun _ => 0, 0⟩) (s.1 run).1; simp only [Fee.start] at this ⊢; split <;> omega)
  simp only [e, serve_seq, ask₅, serve_call, host, register, pure_bind]
  refine serve_eq (I := Lists C id kem) (fun y z' hy hz' => ?_) fits hz
  rcases y with (h | y) | c
  · exact ⟨rfl, leaves_map (leaves_all _ fun _ => hz')⟩
  · refine ⟨rfl, ?_⟩
    cases y with
    | enrol => cases hy
    | describe => exact hz'
    | coins x y => exact leaves_map (leaves_all _ fun _ => hz')
  · refine ⟨congrArg (Functor.map _) ?_, leaves_map (leaves_all _ fun _ => hz')⟩
    cases c with
    | sign m => simp only [byService, via_call, down, late, plain, if_neg hi, byKeys]
    | verify l vk m s => exact via_checkBy C id kem (fun c => (by simpa [uses, misfit] using hy : vk = (z.keys l).1).trans (congrArg Prod.fst (hz l c))) m s
    | encaps k l ek =>
      simp only [byService, byKeys]; split
      next c =>
        simp only [via_call, down, late, plain]
        rw [show ek = (kem l).1 from (by simpa [uses, misfit] using hy : ek = (z.keys l).2).trans (congrArg Prod.snd (hz l c.1))]
      next => exact via_closed _ _
    | decaps c => simp only [byService, via_call, down, late, plain, if_neg hi, byKeys]; rfl

end Glaze.Game.Generated.Serves
