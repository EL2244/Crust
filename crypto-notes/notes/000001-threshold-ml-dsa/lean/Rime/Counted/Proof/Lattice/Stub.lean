import Rime.Counted.Proof.Lattice.Ends
open Cost Rime.Core Rime.Counted.Library.Programs
noncomputable section
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace Rime.Counted
open Rime.Counted.Lattice Cost.Val
open Rime.Core (Write State)
open Common (Mat Vec Fq)
open Rime.Counted.Library.Tables (Since)
open Cost.Data (code)
variable (x : Caps)
namespace Lattice
def state (how : Write) (A : ℕ) (a : Val) (_ k : ℕ) : _root_.Cost.Rep Core.State := fun s t => outer (inner x how a) s t ∧ need x A s ≤ k
theorem state_since (how A a) : (fun j k s t => state x how A (num 0) j k s t ∧ Since (2 ^ 13) a t.fst) = state x how A a := by
  funext j k s t
  exact propext ⟨fun ⟨⟨⟨⟨h1, ⟨h2, h3, _, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ => ⟨⟨⟨h1, ⟨h2, h3, h6 ▸ h8, h4⟩, h5⟩, h6⟩, h7⟩,
    fun ⟨⟨⟨h1, ⟨h2, h3, h8, h4⟩, h5⟩, h6⟩, h7⟩ => ⟨⟨⟨⟨h1, ⟨h2, h3, h3.1.2.2.2, h4⟩, h5⟩, h6⟩, h7⟩, h6 ▸ h8⟩⟩
theorem state_set {how A a j k s t} (h : state x how A a j k s t) : s.g = none ∧ setAt x (writes how * (x.W.qS * x.ρ.K)) s.set t.fst :=
  ⟨h.1.1.1.1, h.1.2 ▸ (cover_le h.1.1.2.1 (Nat.mul_le_mul_left _ h.1.1.1.2.2)).2.1⟩
theorem need_start {A} {s : Core.State} (h : s.lost = false) (h' : s.atts = []) : need x (A * (x.tries + 1)) s ≤ 2000300 + attempts x * A := by
  simp only [need, dealing', h, h', attempts, na, List.length_nil, Nat.sub_zero, Bool.false_eq_true, if_false]
  exact Nat.add_le_add (by split_ifs <;> omega) (by ring_nf; rfl)
theorem asked_called (f g) : asked .called f g = 8 * f + 53264 * g := rfl
theorem steps_eq : trySteps ≤ 629012050 := by decide +kernel
theorem output_of {φ o w} (h : claimed φ o w) : output (φ.β + 2 ^ 12) (2 * φ.β + 2 ^ 12) o w := by
  obtain ⟨⟨rfl, l⟩, l'⟩ := h
  exact ⟨⟨rfl, l'⟩, rfl, (le_pair l).2⟩
theorem wd_le {E φ} (L : Lends E x φ) : wd (2 * φ.β + 2 ^ 12) ≤ 260 := by
  have := L.long.2; rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 (by omega))
end Lattice
theorem keyCert : KeyCert x 1237000 { op := { a := 18810 }, call := { a := 50, call := 1 }, bit₀ := 4, bit₁ := 1 }
    { a := 971625000, β := 76, call := 7, bit := 47886, long := 2 } { a := 629016000, γ := 2816, call := 9, bit := 3474 } := by
  let d : Code := .comp .ask (.pair (.num 1) .snd)
  refine ⟨⟨first_made.code, viaCode (.comp readCode (.pair coverOf (.comp .snd .fst))) (.num 0) d, viaCode (host_made x .kept).code (.num 0) d,
    viaCode (ending_made x.weak).code (.num 0) d⟩, ?_, fun E φ L δ g N u hN =>
      ⟨state x .kept (Price.at { a := 629016000, γ := 2816, call := 9, bit := 3474 } φ * (x.tries + 1)) (num 0), ?_⟩⟩
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have := g rfl; have := steps_eq; have := wd_le x L; have := L.long.1
  have e : φ.β + 8380424 + 2 ^ 13 ≤ φ.β + 2 ^ 23 + 8 := by omega
  intro C
  suffices H : ∀ a, C (state x .kept _ a) never never by
    refine ⟨⟨fun i w e => ?_, (H _).ans, (H _).host, (H _).last⟩, fun _ _ _ _ => state_set x, fun a => state_since x _ _ a ▸ H a⟩
    exact e ▸ (first_made.spec E δ _ _ _ x .kept i).out.mono fun y z g ⟨h, l⟩ => ⟨h.1, _, ⟨h.2.1, need_start x h.2.2.1 h.2.2.2⟩, by
      simp only [Price.at]; omega⟩
  refine fun a => ⟨fun _ _ h => h.elim, fun j _ z v s t _ hx hc hs => ?_, fun j _ z v s t k hx hc hs => ?_, fun j _ o w s t _ ha hs => ?_⟩
  · obtain ⟨_, ⟨⟩, ⟨⟨rfl, l⟩, -⟩, -⟩ := hc
    cases z with
    | f y => exact (through (hands_key (φ := φ) le_rfl) (ans_made (p := code (Rime.Core.Call.f y : Rime.Core.Call (.cells x.ρ.t))) ⟨rfl, (le_pair l).2⟩ hs.1)).out.mono fun y z g ⟨h, l⟩ =>
        ⟨h.1, h.2, by simp only [corePort, port, Rates.at, Price.at, Nat.add_mul, one_mul] at *; omega⟩
    | _ => cases hx
  · obtain ⟨k', H⟩ := (host_made x .kept).spec inferInstance E φ δ (φ.β + 8380424) (φ.call + 8 + 7) (φ.bit + 1) a
      (Price.at { a := 629016000, γ := 2816, call := 9, bit := 3474 } φ * (x.tries + 1)) _ z s v t
      (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by simp only [Price.at, asked]; omega)) hx hc hs.1
    refine (through (hands_key e) H).out.mono fun y z' g ⟨h, l⟩ => ⟨h.1, _, ⟨⟨h.2.1.1, h.2.2⟩, le_rfl⟩, ?_⟩
    have := h.2.1.2; have := hs.2
    cases z <;> first | exact absurd rfl hx | (simp only [corePort, port, Rates.at, Price.at] at *; omega)
  · exact (through (hands_key (φ := φ) le_rfl) ((ending_made x.weak).spec E δ _ _ _ _ _ x .kept a o s w t (by omega) (by omega) (output_of ha) hs.1)).out.mono
      fun y z g ⟨h, l⟩ => ⟨h, by simp only [Price.at] at *; nlinarith⟩
theorem sisCert : SisCert x 1219000 { op := { a := 18810 }, call := { a := 114, call := 1 }, bit₀ := 4, bit₁ := 1 }
    { a := 810909000, β := 69, call := 3, bit := 20614, long := 1 } { a := 629071000, γ := 2816, call := 17, bit := 56738 } := by
  let d : Code := .comp .ask .snd
  refine ⟨⟨first_made.code, viaCode (.comp readCode (.pair coverOf (.comp .snd .fst))) (.num 0) d, viaCode (host_made x .called).code (.num 0) d,
    viaCode solution_made.code (.num 0) d⟩, ?_, fun E φ L δ g N u hN =>
      ⟨state x .called (Price.at { a := 629071000, γ := 2816, call := 17, bit := 56738 } φ * (x.tries + 1)) (num 0), ?_⟩⟩
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have := g rfl; have := steps_eq; have := wd_le x L; have := L.long.1
  have e : φ.β + 8380424 + 2 ^ 13 ≤ φ.β + 2 ^ 23 + 8 := by omega
  intro C
  suffices H : ∀ a, C (state x .called _ a) never never by
    refine ⟨⟨fun i w e => ?_, (H _).ans, (H _).host, (H _).last⟩, fun _ _ _ _ => state_set x, fun a => state_since x _ _ a ▸ H a⟩
    exact e ▸ (first_made.spec E δ _ _ _ x .called i).out.mono fun y z g ⟨h, l⟩ => ⟨h.1, _, ⟨h.2.1, need_start x h.2.2.1 h.2.2.2⟩, by
      simp only [Price.at]; omega⟩
  refine fun a => ⟨fun _ _ h => h.elim, fun j _ z v s t _ hx hc hs => ?_, fun j _ z v s t k hx hc hs => ?_, fun j _ o w s t _ ha hs => ?_⟩
  · obtain ⟨_, ⟨⟩, ⟨⟨rfl, l⟩, -⟩, -⟩ := hc
    cases z with
    | f y => exact (through (hands_sis (φ := φ) le_rfl) (ans_made (p := code (Rime.Core.Call.f y : Rime.Core.Call (.cells x.ρ.t))) ⟨rfl, (le_pair l).2⟩ hs.1)).out.mono fun y z g ⟨h, l⟩ =>
        ⟨h.1, h.2, by simp only [corePort, port, Rates.at, Price.at, Nat.add_mul, one_mul] at *; omega⟩
    | _ => cases hx
  · obtain ⟨k', H⟩ := (host_made x .called).spec inferInstance E φ δ (φ.β + 8380424) (φ.call + 72 + 7) (φ.bit + 1) a
      (Price.at { a := 629071000, γ := 2816, call := 17, bit := 56738 } φ * (x.tries + 1)) _ z s v t
      (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by rw [asked_called]; simp only [Price.at]; linarith)) hx hc hs.1
    refine (through (hands_sis e) H).out.mono fun y z' g ⟨h, l⟩ => ⟨h.1, _, ⟨⟨h.2.1.1, h.2.2⟩, le_rfl⟩, ?_⟩
    have := h.2.1.2; have := hs.2
    cases z <;> first | exact absurd rfl hx | (simp only [corePort, port, Rates.at, Price.at] at *; omega)
  · rw [last_sis]
    exact (through (hands_sis (φ := φ) le_rfl) (solution_made.spec E δ _ _ _ _ _ x .called a o s w t (by omega) (by omega) (output_of ha) hs.1)).out.mono
      fun y z g ⟨h, l⟩ => ⟨h, by simp only [Price.at] at *; nlinarith⟩
end Rime.Counted
