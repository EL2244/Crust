import Glaze.Finer.Game.Proof.Generated.WireServiceCode
import Glaze.Finer.Game.Proof.Generated.WireServiceLate
-- A copy of `Glaze.Game.Proof.Generated.WireServiceStep` for cells of 11 bits and more signers.
/-! # One step over the real service is the step on the party's own keys -/
noncomputable section
namespace Glaze.Game.Generated.WireService
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (closed_self via_closed)
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {α : Type} (test : Pair → Prop)

theorem via_register {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (bad c) (x : Ask₆ π) (z) :
    (register bad c x z).via g = register bad c x z := by
  cases x with
  | coins x y => simp only [register]; split <;> simp
  | _ => rfl
/-- Calls in the name of corrupt parties keep the keys at honest places. -/
theorem honest_keys_stay {Q : Type} {R : Q → Type} {C : Finset (Party Γ.ρ)} {bad c} (x : Ask₆ π) (z : Register π) (h : (∃ vk ek, x = .enrol vk ek) → ∀ l ∈ c, l ∈ C) :
    Leaves (fun r => ∀ l ∉ C, r.2.keys l = z.keys l) (register (Q := Q) (R := R) bad c x z) := by
  cases x with
  | enrol vk ek =>
    intro l hl
    show Register.keys (ite _ _ _) l = _
    split; · rfl
    cases c with
    | none => rfl
    | some i => exact update_of_ne (fun e => hl (h ⟨_, _, rfl⟩ l (by rw [e]; rfl))) _ _
  | describe => exact fun _ _ => rfl
  | live x => intro l _; show Register.keys (ite _ _ _) l = _; split <;> rfl
  | coins x y => simp only [register]; split <;> exact leaves_map (leaves_all _ fun _ _ _ => rfl)
/-- How the calls in the code of party `i` are answered, where `use` answers the primitives. -/
def host (use : (x : Crypt π) → Prog (Hash₆ Γ) (Hashes₆ Γ) x.Ans) (bad : Party Γ.ρ → Prop) (i : Party Γ.ρ) :
    (y : (Hash₆ Γ ⊕ Ask₆ π) ⊕ Crypt π) → Register π → Prog (Hash₆ Γ) (Hashes₆ Γ) (Two (Two (Hashes₆ Γ) Ask₆.Ans) Crypt.Ans y × Register π)
  | .inl (.inl h), z => (·, z) <$> call h
  | .inl (.inr y), z => register bad (some i) y z
  | .inr c, z => (·, z) <$> use c
theorem link_onOracles {τ : Types} {O : Type} {RO : O → Type} (S : Scheme τ O RO) (bad i) (p : Prog O RO α) (z : S.Shared) :
    (onOracles p).serve (S.link bad i) z = (·, z) <$> p := by
  simp only [onOracles, serve_via, serve_call, Scheme.link, serve_still, via_self]
theorem step_host {O : Type} {RO : O → Type} {ora : (z : Hash₆ Γ) → Prog O RO (Hashes₆ Γ z)} {use list}
    (g : (y : O) → Prog (Hash₆ Γ) (Hashes₆ Γ) (RO y)) (hg : ∀ h, (ora h).via g = call h) (bad i run x s z) :
    (((schemeOn (π := π) test ora use list).step i run x () s).serve ((schemeOn test ora use list).link bad i) z).via g =
      (fun r => ((r.1.1, s.1, r.1.2), r.2)) <$> (wired test i run x s.2).serve (host (fun c => (use i s.1 c).via g) bad i) z := by
  simp only [serve_map, via_map, serve_via, via_serve]
  congr 2
  funext y z
  rcases y with (h | y) | c
  · simp only [← via_serve, host]; erw [link_onOracles]; rw [via_map, hg]
  · simp only [serve_call, Scheme.link, via_register, host]
  · simp only [← via_serve, host]; erw [link_onOracles]; rw [via_map]

variable (C : Finset (Party Γ.ρ)) (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK)
/-- The honest places list the keys of the service. -/
def Lists (z : Register π) : Prop := ∀ l ∉ C, z.keys l = ((id l).1, (kem l).1)
theorem via_checkBy {l vk} (h : l ∉ C → vk = (id l).1) (m s) :
    (checkBy (R₀ := R₀) C l vk m s).via (down (late C id kem)) = pure (π.checks vk m s) := by
  unfold checkBy; split
  · rfl
  next c => simp only [service, via_call, down, late, plain, h c, c, not_false_eq_true, true_and]; rfl
theorem wired_late {i} (hi : i ∉ C) (bad run x s) {z} (hz : Lists C id kem z) (k) :
    (wired test i run x s).serve (host (fun c => (byService (R₀ := R₀) C i k c).via (down (late C id kem))) bad i) z =
      (wired test i run x s).serve (host (byKeys i ((id i).2, (kem i).2)) bad i) z ∧
    Leaves (fun r => Lists C id kem r.2) ((wired test i run x s).serve (host (byKeys i ((id i).2, (kem i).2)) bad i) z) := by
  obtain ⟨body, e, fits⟩ := wired_fits test i run x s
  simp only [e, serve_seq, ask₆, serve_call, host, register, pure_bind]
  refine Only.serve_eq (I := Lists C id kem) (fun y z' hy hz' => ?_) (fits z.keys) hz
  rcases y with (h | y) | c
  · exact ⟨rfl, leaves_map (leaves_all _ fun _ => hz')⟩
  · refine ⟨rfl, ?_⟩
    cases y with
    | enrol => exact hy.elim
    | describe => exact hz'
    | live x => show Lists C id kem (ite _ _ _); split <;> exact hz'
    | coins x y => simp only [host, register]; split <;> exact leaves_map (leaves_all _ fun _ => hz')
  · refine ⟨congrArg (Functor.map _) ?_, leaves_map (leaves_all _ fun _ => hz')⟩
    cases c with
    | sign m => simp only [byService, service, via_call, down, late, plain, if_neg hi, byKeys]
    | verify l vk m s => exact via_checkBy C id kem (fun c => hy.trans (congrArg Prod.fst (hz l c))) m s
    | encaps k l ek =>
      simp only [byService, byKeys]; split
      next c => simp only [service, via_call, down, late, plain]; rw [show ek = (kem l).1 from hy.trans (congrArg Prod.snd (hz l c.1))]
      next => exact via_closed _ _
    | decaps c => simp only [byService, service, via_call, down, late, plain, if_neg hi, byKeys]; rfl

end Glaze.Game.Generated.WireService
