import Refine.GyreHelped.Witness.Hides
/-! # Both bounds of Hides are needed -/
noncomputable section
namespace Refine.GyreHelped.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Hand
attribute [-simp] List.ofFn_succ

/-- The view fixes the point of each sender all of whose streams are known. -/
theorem view_fixes [Wide] {O O' : Oracles} {P : Setting} {B D : Batch P} {C C' : Code P} {Hc Sc} (hB : B.Honest) (hC : C.Holds B)
    (hD : (B.twin D).Honest) (hC' : C'.Holds (B.twin D))
    (e : (C'.law O' (B.twin D) Hc Sc).map B.view = (C.law O B Hc Sc).map B.view) {a} (ha : a ∈ B.r.A P)
    (known : ∀ j, a ∈ Hc ∨ j ∈ Sc) (g c) : (B.twin D).point g c a = B.point g c a := by
  have t : B.view (C'.seen O' (B.twin D) Hc Sc 0 0) ∈ ((C'.law O' (B.twin D) Hc Sc).map B.view).support :=
    seen_mem O' (B := B.twin D) (C := C') (Hc := Hc) (Sc := Sc) 0 0
  rw [e, PMF.mem_support_map_iff] at t
  obtain ⟨x, hx, t⟩ := t
  rw [Code.law, PMF.mem_support_bind_iff] at hx
  obtain ⟨ρ, -, hx⟩ := hx
  obtain ⟨μ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  rw [seen_eq hB hC, seen_eq hD hC'] at t
  simp only [Batch.view, Option.map_some, Option.some.injEq, Prod.mk.injEq, Batch.written, realOf] at t
  obtain ⟨t1, t2⟩ := t
  have m := congrFun (congrFun (rows_inj (wire_append_inj (small_values hB _) (small_values hB _) (List.map_inj_left.1 t1 a ha)).1) g) c
  have mem : a ∈ B.r.H' P := List.mem_toFinset.2 ha
  have zero (i) : ρ g c a i = 0 := by
    have := congrFun (congrFun (congrFun (congrFun t2 g) c) a) i
    simpa [known i] using this
  simp only [mem, if_true, Handoff.message, zero, Pi.zero_apply, sum_const_zero, sub_zero] at m
  exact m.symm

theorem point_zero {P : Setting} (B : Batch P) (g) (a) :
    B.point g ⟨0, by unfold Setting.width; omega⟩ a = (evalAt (B.c B.r.groups[g]) (P.points.helper a)).1 0 := by
  simp only [Batch.point, Share.flat, Ready.outputs, Batch.group, List.append_assoc]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp), List.getElem?_ofFn]
  rfl
theorem eval_coord {n : ℕ} (c : Fin n → Vec 5 Fq × Vec 6 Fq × Vec 6 Fq) (x : Fq) :
    (evalAt c x).1 0 = evalAt (fun i => (c i).1 0) x := by
  simp [evalAt, Prod.fst_sum, Finset.sum_apply]

/-- In the least setting, equal laws of the view with the streams of senders 0 and 1 known fix a value of xi in the lane. -/
theorem lane_fixed [Wide] {O O' : Oracles} {a₀} {B D : Batch (least a₀)} {C C' : Code (least a₀)} {Hc Sc} (hB : B.Honest) (hC : C.Holds B)
    (hD : (B.twin D).Honest) (hC' : C'.Holds (B.twin D))
    (e : (C'.law O' (B.twin D) Hc Sc).map B.view = (C.law O B Hc Sc).map B.view)
    (in01 : ∀ a ∈ ({0, 1} : Finset (Fin 3)), a ∈ B.r.A (least a₀)) (known : ∀ a ∈ ({0, 1} : Finset (Fin 3)), ∀ j, a ∈ Hc ∨ j ∈ Sc)
    (g : Fin B.r.groups.length) (s) :
    (evalAt (D.c B.r.groups[g]) ((least a₀).points.lane s)).1 0 = (evalAt (B.c B.r.groups[g]) ((least a₀).points.lane s)).1 0 := by
  rw [eval_coord, eval_coord]
  refine two_fix a₀ (fun i => (B.c B.r.groups[g] i).1 0) (fun i => (D.c B.r.groups[g] i).1 0) (fun a ha => ?_) s
  have := view_fixes hB hC hD hC' e (in01 a ha) (known a ha) g ⟨0, by unfold Setting.width; omega⟩
  rw [point_zero, point_zero, eval_coord, eval_coord] at this
  exact this

/-- Values of the lanes that differ from those of B in the first value of xi. -/
def other {P : Setting} (B : Batch P) : Fq → Fin P.k → (Vec 5 Fq × Vec 6 Fq × Vec 6 Fq) × Vec 5 Fq := fun n s =>
  (evalAt (B.c n) (P.points.lane s) + (1, 0, 0), 0)

/-- With `h + 1` corrupt helpers the third clause is false, by the view alone. -/
theorem needs_few_helpers [Wide] (O : Oracles) {a₀} {B : Batch (least a₀)} {C : Code (least a₀)} (Sc) (hB : B.Honest) (hC : C.Holds B)
    (in01 : ∀ a ∈ ({0, 1} : Finset (Fin 3)), a ∈ B.r.A (least a₀)) :
    ¬ ∃ (D : Batch (least a₀)) (C' : Code (least a₀)), (B.twin D).Honest ∧ Code.Holds (B.twin D) C' ∧
      (∀ n s, (evalAt (D.c n) ((least a₀).points.lane s), evalAt (D.cm n) ((least a₀).points.lane s)) = other B n s) ∧
      (Code.law O (B.twin D) ({0, 1} : Finset (Fin 3)) Sc C').map B.view = (C.law O B ({0, 1} : Finset (Fin 3)) Sc).map B.view := by
  rintro ⟨D, C', hD, hC', hV, e⟩
  let g : Fin B.r.groups.length := ⟨0, List.length_pos_iff.2 hB.rules.1⟩
  have := lane_fixed hB hC hD hC' e in01 (fun a ha j => .inl ha) g (0 : Fin 1)
  rw [show evalAt (D.c B.r.groups[g]) _ = _ from congrArg Prod.fst (hV B.r.groups[g] (0 : Fin 1))] at this
  simp [other] at this

/-- With at most `h` corrupt helpers and all signers corrupt the second clause is false. -/
theorem needs_honest_signer [Wide] (O : Oracles) {a₀} {B : Batch (least a₀)} {C : Code (least a₀)} (hB : B.Honest) (hC : C.Holds B)
    (in01 : ∀ a ∈ ({0, 1} : Finset (Fin 3)), a ∈ B.r.A (least a₀)) (Hc : Finset (Fin 3)) (hh : Hc.card ≤ 1) :
    ¬ ∀ (O' : Oracles) (D : Batch (least a₀)) (C' : Code (least a₀)), (B.twin D).Honest → C'.Holds (B.twin D) →
      (∀ g c, ∀ a ∈ Hc, (B.twin D).point g c a = B.point g c a) →
      (C'.law O' (B.twin D) Hc univ).map B.view = (C.law O B Hc univ).map B.view := by
  intro h
  obtain ⟨D, s, hD, hs, -, -, -, hV, e⟩ := exists_twin (Hc := Hc) hB hC hh B.K (other B)
  let g : Fin B.r.groups.length := ⟨0, List.length_pos_iff.2 hB.rules.1⟩
  have := lane_fixed hB hC hD hs (h O D _ hD hs e) in01 (fun a ha j => .inr (mem_univ _)) g (0 : Fin 1)
  rw [show evalAt (D.c B.r.groups[g]) _ = _ from congrArg Prod.fst (hV B.r.groups[g] (0 : Fin 1))] at this
  simp [other] at this

/-- The premises of both can be met. -/
theorem fails_met [Wide] (O : Oracles) : ∃ a₀, ∃ (B : Batch (least a₀)) (C : Code (least a₀)), B.Honest ∧ C.Holds B ∧
    (∀ a ∈ ({0, 1} : Finset (Fin 3)), a ∈ B.r.A (least a₀)) ∧ ∀ j, (B.signer j).key.K = B.K j := by
  obtain ⟨rho, A, hA⟩ := expands
  let P := least (rho, Fips204.toMat A)
  obtain ⟨p, hp⟩ := exists_public P rfl ⟨A, hA, rfl⟩
  let z : Bytes := List.replicate 32 0
  let G : Ready P.k := ⟨0, 0, 0, 0, fun _ => (false, 0)⟩
  let B : Batch P := ⟨asked, List.replicate 64 0, fun a => ⟨⟨a, 0, fun _ => z, fun _ => z⟩, List.replicate 64 0, [(G, false)], P.kid⟩,
    fun j => ⟨⟨j, 0, 0, 0, fun _ => z, fun _ => z⟩, asked.nonces, [], 0⟩, 0, 0, 0, 0, fun _ => G.lane⟩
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
  exact ⟨_, B, ⟨p, sender, fun j => (signer j).key, fun j => (signer j).nonces, b, shown, rid⟩, hB,
    ⟨hp, fun a _ => hsender a, fun j _ => ⟨(hsigner j).key, (hsigner j).nonces⟩, hb, hsh, hr⟩,
    fun a _ => List.mem_finRange a, fun _ => rfl⟩

end Refine.GyreHelped.Witness
