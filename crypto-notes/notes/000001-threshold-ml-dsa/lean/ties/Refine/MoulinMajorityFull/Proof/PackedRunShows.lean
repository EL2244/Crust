import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedProgIs
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
open Refine.MoulinMajorityFull.Packed MoulinMajority.Packed
open moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
variable {G : Setup} {t : MoulinMajority.Task G}

theorem placed_snd (p : ℕ) (l : List Reveal) : (Packed.placed p l).map (·.2) = l := by
  induction l generalizing p with
  | nil => rfl
  | cons s l ih => simp [Packed.placed, ih]
theorem placed_of_mem {p : ℕ} {l : List Reveal} {s} (h : s ∈ l) : ∃ a, (a, s) ∈ Packed.placed p l := by
  rw [← placed_snd p l] at h
  obtain ⟨⟨a, s'⟩, m, rfl⟩ := List.mem_map.1 h
  exact ⟨a, m⟩
theorem flat_cons (s : Reveal) (l) : Packed.flat (s :: l) = s.covers.val.map (fun x => (s.kind, x.val)) ++ Packed.flat l := rfl
theorem placed_lt {p : ℕ} {l : List Reveal} (h : ∀ s ∈ l, 0 < s.covers.val.length) :
    ∀ e ∈ Packed.placed p l, e.1 < p + (Packed.flat l).length := by
  induction l generalizing p with
  | nil => nofun
  | cons s l ih =>
    intro e he
    have := h s (by simp)
    rw [flat_cons, List.length_append, List.length_map]
    rcases List.mem_cons.1 he with rfl | he
    · dsimp only; omega
    · have := ih (fun s m => h s (by simp [m])) e he; omega
theorem nx_first {L : ℕ} (hL : 0 < L) : ∀ (m p : ℕ) (l : List Reveal), (∀ s ∈ l, 0 < s.covers.val.length) →
    (∀ e ∈ Packed.placed p l, e.2.kind = .Nx → e.2.covers.val.length = L) →
    (∀ j < m * L, ((Packed.flat l)[j]?).map (·.1) = some .Nx) →
    ∀ b < m, ∃ s, (Packed.placed p l)[b]? = some (p + L * b, s) ∧ s.covers.val.length = L
  | 0, _, _, _, _, _ => nofun
  | m + 1, p, [], _, _, h => by have := h 0 (by positivity); simp [Packed.flat] at this
  | m + 1, p, s :: l, h0, h1, h => by
    have k : s.kind = .Nx := by
      have := h 0 (by positivity)
      rw [flat_cons, List.getElem?_append_left (by simpa using h0 s (by simp))] at this
      simpa [List.getElem?_eq_getElem (h0 s (by simp))] using this
    have len := h1 (p, s) (by simp [Packed.placed]) k
    intro b hb
    rcases b with _ | b
    · exact ⟨s, rfl, len⟩
    · obtain ⟨s', e, e'⟩ := nx_first hL m (p + L) l (fun s m => h0 s (by simp [m]))
        (fun e m => h1 e (by rw [Packed.placed, show s.covers.val.length = L from len]; simp [m])) (fun j hj => by
          have := h (L + j) (by rw [Nat.add_mul]; omega)
          rwa [flat_cons, List.getElem?_append_right (by simp [show s.covers.val.length = L from len]),
            List.length_map, show s.covers.val.length = L from len, Nat.add_sub_cancel_left] at this) b (by omega)
      refine ⟨s', ?_, e'⟩
      rw [Packed.placed, List.getElem?_cons_succ, show s.covers.val.length = L from len, e, Nat.mul_succ]
      congr 2; omega
theorem blocks_B (ht : Ok t) : t.attempts / 4 * (44 * polysPerUnit t) = polysPerVector t := by
  have : t.attempts % 4 = 0 := by
    have := ht.task; have k := ht.packed
    cases t with
    | batch S key K => exact Nat.mod_eq_zero_of_dvd (by have := this; simp only [Task.Ok] at this; simp only [Task.attempts]; tauto)
    | _ => exact absurd rfl k
  have e : t.attempts = 4 * (t.attempts / 4) := by omega
  rw [polysPerVector]; conv_rhs => rw [e]
  ring
theorem six_kind (r : Broadcast G) {j : ℕ} (hj : j < polysPerVector t) : ((Packed.opensIn t r 6)[j]?).map (·.1) = some .Nx := by
  rw [Packed.opensIn, List.getElem?_map, List.getElem?_range (by rw [shown_6]; omega)]
  simp [kindAt, hj]
theorem find_at {α : Type} {old : List (ℕ × α)} {ps : List ℕ} {xs : List α} {p L b : ℕ} {x : α} (hL : 0 < L)
    (ho : ∀ e ∈ old, e.1 < p) (hp : ∀ a ≤ b, ps[a]? = some (p + L * a)) (hx : xs[b]? = some x) :
    (old ++ ps.zip xs).find? (·.1 = p + L * b) = some (p + L * b, x) := by
  rw [List.find?_append, List.find?_eq_none.2 fun e m => by have := ho e m; simp; omega, Option.none_or,
    List.find?_eq_some_iff_getElem]
  obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 (hp b le_rfl)
  obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 hx
  refine ⟨by simp, b, by simp; omega, by simp [e1, e2], fun a ha => ?_⟩
  obtain ⟨h3, e3⟩ := List.getElem?_eq_some_iff.1 (hp a ha.le)
  have := Nat.mul_lt_mul_of_pos_left ha hL
  simp [e3]; omega
end Refine.MoulinMajorityFull.PackedRun
