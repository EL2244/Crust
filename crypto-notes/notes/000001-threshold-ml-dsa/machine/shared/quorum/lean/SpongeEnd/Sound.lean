import Sponge.FullMarks
import Sponge.FullLowA
import MoulinBinary.Facts
/-! The static check on calls of kem_sha and SHAKE128, procedure by procedure. -/
namespace Small
open Threshold Threshold.Processor
open Lang

section
variable (hot : List Nat)
/-- No SHAKE128, and no call of a procedure in hot. -/
def cold : Stmt → Bool
  | .seq a b | .ite _ a b => cold a && cold b
  | .for _ _ _ b => cold b
  | .call h .. => !hot.contains (key h.name)
  | .xof d .. => d != .shake128
  | _ => true
/-- As sound5, on the procedures in hot only. -/
def warm : Sizes → Stmt → Bool
  | Γ, .seq a b | Γ, .ite _ a b => warm Γ a && warm Γ b
  | Γ, .for _ _ _ b => warm Γ b
  | Γ, .call h b _ _ args arrs => !hot.contains (key h.name) ||
      if h.name = "kem_sha" then shaOk Γ args arrs else warm (h.sizes (arrs.map (·.bound Γ))) b
  | Γ, .xof d _ parts => d != .shake128 || short (parts.map (·.bound Γ))
  | _, _ => true
end
variable {hot : List Nat}
theorem warm_of {c : Stmt} (h : cold hot c = true) (Γ) : warm hot Γ c = true := by
  induction c with
  | seq a b iha ihb => rw [cold, Bool.and_eq_true] at h; rw [warm, iha h.1, ihb h.2]; rfl
  | ite c a b iha ihb => rw [cold, Bool.and_eq_true] at h; rw [warm, iha h.1, ihb h.2]; rfl
  | «for» i lo hi b ih => exact ih h
  | call g b res x args arrs => rw [cold] at h; rw [warm, h]; rfl
  | xof d dst parts => rw [cold] at h; rw [warm, h]; rfl
  | _ => rfl
theorem sound_of {S : Source} (hS : S.Ok) (hk : hot.contains ks = true) (hc : S.L.all (fun x => hot.contains x.1 || cold hot x.2.body) = true)
    {c : Stmt} (h : ∀ q ∈ c.direct, S.L.lookup (key q.head.name) = some q) : ∀ {Γ}, warm hot Γ c = true → sound5 Γ c = true := by
  induction c with
  | seq a b iha ihb =>
    intro Γ w; rw [warm, Bool.and_eq_true] at w
    rw [sound5, iha (fun q m => h q (List.mem_append_left _ m)) w.1, ihb (fun q m => h q (List.mem_append_right _ m)) w.2]; rfl
  | ite c a b iha ihb =>
    intro Γ w; rw [warm, Bool.and_eq_true] at w
    rw [sound5, iha (fun q m => h q (List.mem_append_left _ m)) w.1, ihb (fun q m => h q (List.mem_append_right _ m)) w.2]; rfl
  | «for» i lo hi b ih => exact ih h
  | call g b res x args arrs ih =>
    intro Γ w
    have m := mem_of_lookup (h ⟨g, b, res⟩ List.mem_cons_self)
    have ih := @ih fun q z => (hS.calls _ (List.mem_append_right _ m) q z).2
    rw [warm] at w
    rw [sound5]
    cases e : hot.contains (key g.name) with
    | true =>
      rw [e] at w
      split
      · rwa [if_pos ‹_›] at w
      · rw [if_neg ‹_›] at w; exact ih w
    | false =>
      have z := List.all_eq_true.1 hc _ m
      rw [show hot.contains (key g.name, (⟨g, b, res⟩ : Proc)).1 = false from e] at z
      rw [if_neg fun n => by rw [n] at e; exact nomatch hk.symm.trans e]
      exact ih (warm_of z _)
  | xof d dst parts => exact id
  | _ => exact fun _ => rfl
theorem released_of {c : Stmt} (h : c.Shas) : released c = c := by
  induction c with
  | seq a b iha ihb => rw [released, iha h.1, ihb h.2]
  | ite c a b iha ihb => rw [released, iha h.1, ihb h.2]
  | «for» i lo hi b ih => rw [released, ih h]
  | call g b res x args arrs ih =>
    rw [released]
    split
    · rw [← h.1 ‹_›]
    · rw [ih h.2]
  | _ => rfl

namespace MoulinSrc
/-- The procedures that reach kem_sha or SHAKE128. -/
def reach : List Nat := ["j_picks", "j_reply", "j_movet", "j_k25", "j_tz", "j_k23", "j_post", "expandA", "j_formw", "j_pass", "j_run", "j_judge",
  "kem_dec", "j_pairs", "j_rekey", "kem_encrypt", "kem_enc", "j_caps", "j_open", "kem_sample", "kem_noise", "kem_secret", "kem_gen",
  "kem_sha"].map key
theorem sha : srcMoulin.L.lookup ks = some KCode.kem_sha := by kernel_rfl
theorem colds : srcMoulin.L.all (fun x => reach.contains x.1 || cold reach x.2.body) = true := by decide +kernel
theorem warms : srcMoulin.E.all (fun x => x.2.head.name != "kem_sha" &&
    warm reach (x.2.head.sizes (x.2.head.params.map fun _ => none)) x.2.body) = true := by decide +kernel
theorem sound {p : Proc} (h : p ∈ srcMoulin.E.map (·.2)) : p.Sound5 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  have d := fun q m => (ok.calls x (List.mem_append_left _ hx) q m).2
  have w := Bool.and_eq_true_iff.1 (List.all_eq_true.1 warms x hx)
  exact ⟨Bool.and_eq_true_iff.2 ⟨w.1, sound_of ok (by decide +kernel) colds d w.2⟩, released_of (shas_of ok sha d)⟩
end MoulinSrc
end Small
