import Refine.GyreHelped.Proof.Hides
import Refine.GyreHelped.Witness
import Refine.GyreHelped.Witness.Encodings
/-! # The hand-off on the code: the premises hold, and the hidden streams, the drawn MACs and the bound on helpers are needed -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Hand
attribute [-simp] List.ofFn_succ

variable (O : Oracles) {P : Setting} (B : Batch P) (C : Code P) (Hc : Finset (Fin P.m)) (Sc : Finset (Fin (B.r.S P).length))
/-- The law of the view with zero in place of the streams that no corrupt party knows. -/
def noStreams : PMF (Option (List Bytes × B.Values B.Stream)) := (unif (B.Values B.Stream)).bind fun ρ => (unif B.Macs).map fun μ =>
  B.view (C.seen O B Hc Sc (fun g c a j => if a ∈ Hc ∨ j ∈ Sc then ρ g c a j else 0) μ)
/-- The law of the view with zero in place of the MACs. -/
def noMacs : PMF (Option (List Bytes × B.Values B.Stream)) := (unif (B.Values B.Stream)).map fun ρ => B.view (C.seen O B Hc Sc ρ 0)
variable {B C Hc Sc}

theorem seen_mem (ρ μ) : B.view (C.seen O B Hc Sc ρ μ) ∈ ((C.law O B Hc Sc).map B.view).support :=
  (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨ρ, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨μ, PMF.mem_support_uniformOfFintype _, rfl⟩⟩, rfl⟩
theorem small_values (hB : B.Honest) (f : B.Values Fq) : Small (ofFn fun g => ofFn (f g)).flatten := by
  have big : B.r.groups.length * P.width ≤ 1024 * 20000 :=
    Nat.mul_le_mul hB.fits.1 (by have := P.signers; unfold Setting.width; omega)
  rw [Small, ← List.flatMap_id', ← Function.comp_def ofFn f, ← List.map_ofFn, List.flatMap_map,
    flatMap_length (w := P.width) _ _ fun _ _ => List.length_ofFn, List.length_ofFn, mul_comm]
  omega
theorem rows_inj {α : Type} {m n : ℕ} {f f' : Fin m → Fin n → α}
    (h : (ofFn fun g => ofFn (f g)).flatten = (ofFn fun g => ofFn (f' g)).flatten) : f = f' := by
  have := List.eq_iff_flatten_eq.2 ⟨h, by simp [List.map_ofFn, Function.comp_def]⟩
  exact funext fun g => List.ofFn_injective (congrFun (List.ofFn_injective this) g)

/-- With MACs that are not drawn, the view has another law. -/
theorem zero_macs_fail [Wide] (hB : B.Honest) (hC : C.Holds B) {a} (ha : a ∈ B.r.A P) (j : Fin (B.r.S P).length) :
    noMacs O B C Hc Sc ≠ (C.law O B Hc Sc).map B.view := by
  intro e
  have := seen_mem O (C := C) (Hc := Hc) (Sc := Sc) 0 fun _ _ _ => 1
  rw [← e, noMacs, PMF.mem_support_map_iff] at this
  obtain ⟨ρ, -, t⟩ := this
  simp only [Batch.view, seen_eq hB hC, Option.map_some, Option.some.injEq, Prod.mk.injEq, Batch.written] at t
  have := rows_inj (wire_append_inj (small_values hB _) (small_values hB _) (List.map_inj_left.1 t.1 a ha)).2
  exact absurd (congrFun (congrFun this j) 0) (by decide : (0 : Fin 256) ≠ 1)

/-- With zero in place of the streams that no corrupt party knows, the view has another law. -/
theorem zero_fails [Wide] (hB : B.Honest) (hC : C.Holds B) {a j} (ha : a ∈ B.r.A P) (ha' : a ∉ Hc) (hj : j ∉ Sc) :
    noStreams O B C Hc Sc ≠ (C.law O B Hc Sc).map B.view := by
  intro e
  let one : B.Values B.Stream := fun _ _ => Pi.single a (Pi.single j 1)
  have := seen_mem O (C := C) (Hc := Hc) (Sc := Sc) one 0
  rw [← e, noStreams, PMF.mem_support_bind_iff] at this
  obtain ⟨ρ, -, this⟩ := this
  obtain ⟨μ, -, t⟩ := (PMF.mem_support_map_iff ..).1 this
  simp only [Batch.view, seen_eq hB hC, Option.map_some, Option.some.injEq, Prod.mk.injEq, Batch.written, realOf] at t
  obtain ⟨t1, t2⟩ := t
  let g : Fin B.r.groups.length := ⟨0, List.length_pos_iff.2 hB.rules.1⟩
  let c : Fin P.width := ⟨0, by unfold Setting.width; omega⟩
  have m := congrFun (congrFun (rows_inj (wire_append_inj (small_values hB _) (small_values hB _) (List.map_inj_left.1 t1 a ha)).1) g) c
  have mem : a ∈ B.r.H' P := List.mem_toFinset.2 ha
  have zero (i) : (if a ∈ Hc ∨ i ∈ Sc then ρ g c a i else 0) = 0 := by
    have := congrFun (congrFun (congrFun (congrFun t2 g) c) a) i
    split_ifs with s
    · have ne : i ≠ j := fun t => s.elim ha' (t ▸ hj)
      simpa [s, one, ne] using this
    · rfl
  simp [mem, Handoff.message, zero, one] at m
  exact one_ne_zero (sub_eq_self.1 m.symm)

/-- Past the bound: at one lane and `h = 1`, the points of two helpers fix the values of `(ξ, x, E)` in the lane. -/
theorem two_fix {M : Type} [AddCommGroup M] [Module Fq M] (a₀ : Rho × Mat) (c c' : Fin 2 → M)
    (h : ∀ a ∈ ({0, 1} : Finset (Fin 3)), evalAt c' ((least a₀).points.helper a) = evalAt c ((least a₀).points.helper a)) (s) :
    evalAt c' ((least a₀).points.lane s) = evalAt c ((least a₀).points.lane s) := by
  have h0 : c' 0 + c' 1 = c 0 + c 1 := by simpa [evalAt, Setting.points, points] using h 0 (by simp)
  have h1 : c' 0 + (1 + 1 : Fq) • c' 1 = c 0 + (1 + 1 : Fq) • c 1 := by
    simpa [evalAt, Setting.points, points] using h 1 (by simp)
  rw [add_smul, add_smul, one_smul, one_smul, ← add_assoc, ← add_assoc, h0, add_right_inj] at h1
  rw [h1, add_left_inj] at h0
  simp only [evalAt, Fin.sum_univ_two, h0, h1]

/-- The premises of `Hides` hold at two signers and three senders with distinct pair keys, with one of each corrupt. There the hidden
streams and the drawn MACs are needed. -/
theorem hides_met [Wide] : ∃ (P : Setting) (B : Batch P) (C : Code P) (Hc : Finset (Fin P.m))
    (Sc : Finset (Fin (B.r.S P).length)), B.Honest ∧ C.Holds B ∧ Hc.card = P.h ∧ Hc.Nonempty ∧ Sc.Nonempty ∧ (∃ j, j ∉ Sc) ∧
    (Function.Injective fun x : Fin P.m × Fin P.N => (B.signer x.2).key.helper x.1) ∧
    noStreams O B C Hc Sc ≠ (C.law O B Hc Sc).map B.view ∧ noMacs O B C Hc Sc ≠ (C.law O B Hc Sc).map B.view := by
  obtain ⟨rho, A, hA⟩ := expands
  let P := least (rho, Fips204.toMat A)
  obtain ⟨p, hp⟩ := exists_public P rfl ⟨A, hA, rfl⟩
  let z : Bytes := List.replicate 32 0
  let k (a : Fin 3) (j : Fin 2) : Bytes := List.replicate 32 (.ofNat 256 (1 + 2 * a + j))
  let G : Ready P.k := ⟨0, 0, 0, 0, fun _ => (false, 0)⟩
  let B : Batch P := ⟨asked, List.replicate 64 0, fun a => ⟨⟨a, 0, k a, fun _ => z⟩, List.replicate 64 0, [(G, false)], P.kid⟩,
    fun j => ⟨⟨j, 0, 0, 0, fun _ => z, fun a => k a j⟩, asked.nonces, [], 0⟩, 0, 0, 0, 0, fun _ => G.lane⟩
  have group (n x) : B.group n x = G := by simp [Batch.group, B, evalAt, G]
  have eS : B.r.S P = List.finRange 2 := rfl
  have hB : B.Honest := ⟨asked_fits, asked_rules _, rfl, fun _ _ => by simp [B, evalAt],
    fun a _ => ⟨rfl, rfl, fun _ => by simp [B, evalAt], fun n hn => by rw [group, List.mem_singleton.1 hn]; rfl, fun _ _ => rfl⟩,
    fun j _ => ⟨rfl, by
      rw [eS]; exact (by decide : ∀ j : Fin 2, asked.nonces.getD ((List.finRange 2).idxOf j) [] ∈ asked.nonces) j⟩, fun _ _ => rfl⟩
  obtain ⟨b, hb⟩ := exists_slice (b := asked.bytes) ((Request.bytes_length asked_fits).trans (by norm_num))
  obtain ⟨shown, hsh⟩ := exists_slice (b := B.shown) (by
    rw [shown_eq, Small, shownBytes_length]; exact (by norm_num : 1 * 1 * 3073 < 2 ^ 32))
  obtain ⟨rid, hr⟩ := exists_array 64#usize (b := B.rid) rfl
  choose sender hsender using fun a => exists_sender (B.sender a) (fun _ => rfl) (fun _ => rfl) rfl (by simp [B, Small]) rfl
  choose signer hsigner using fun j => exists_signer O (B.signer j) (fun _ => rfl) (fun _ => rfl) (by simp [B, asked, Small])
    (by simp [B, Small]) (by simp [B])
  have hC : Code.Holds B ⟨p, sender, fun j => (signer j).key, fun j => (signer j).nonces, b, shown, rid⟩ :=
    ⟨hp, fun a _ => hsender a, fun j _ => ⟨(hsigner j).key, (hsigner j).nonces⟩, hb, hsh, hr⟩
  have one : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  exact ⟨P, B, _, ({0} : Finset (Fin 3)), ({0} : Finset (Fin 2)), hB, hC, rfl, singleton_nonempty _, singleton_nonempty _, ⟨_, one⟩,
    (by decide : Function.Injective fun x : Fin 3 × Fin 2 => List.replicate 32 (Fin.ofNat 256 (1 + 2 * x.1 + x.2))),
    zero_fails O hB hC (a := (1 : Fin 3)) (List.mem_finRange (1 : Fin 3)) (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))) one,
    zero_macs_fail O hB hC (a := (1 : Fin 3)) (List.mem_finRange (1 : Fin 3)) (1 : Fin 2)⟩
end Refine.GyreHelped.Witness
