import LedgerRules.ChildInnerRows
import LedgerRules.QuadSlotDuties
import LedgerRules.QuadCallCollisions
/-! child_chk', end_bytes: the rows as a function of the table, and the end-to-end statement on bytes. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildWeights
open Safe PrunedWindows
variable {o : Ops W4} {P : Par} {L : Tab}
/-- the read rows, a function of the table -/
def Tab.xr (L : Tab) (o : Ops W4) (hr : W4) : Rows W4 := if w4 L.X 0 = hr then L.rows else .replicate L.R (idleQuad o 13 8)
theorem child_chk' (hP : P.Ok) (w : WiredQuad o L.pk L.Kp finB) (H : L.Holds) (two : Bool) {hr x} (hx : x < 2^62)
    (ys : List ((Bool × W4 × U) × Option Nat)) (l : ys.length = P.C) (D : ∀ y ∈ ys, Duty L o hr (x - two.toNat) y) :
    ∃ rows : Rows W4, rows.drop (8 + P.C) = L.xr o hr ∧ rows.map Row.shape = (hQuad P two true 13 8 L.R).shape ∧
      P.ok ((hQuad P two true 13 8 L.R).chk (val o) hr (.ofNat x) (ys.map (·.1)) rows) = true := by
  let pt : Nat → Row W4 U Bool := fun j => ⟨[w4 L.X (6+6*j)], [L.X (10+6*j)], [L.be j && w4 L.X 0 == hr], []⟩
  let pk : (Bool × W4 × U) × Option Nat → Row W4 U Bool := fun y => ⟨[], [], (List.range 8).map fun j => y.1.1 && y.2 == some j, []⟩
  have pz : ∀ y, y ∈ ((List.range 8).map pt).zipIdx ↔ y.2 < 8 ∧ pt y.2 = y.1 := fun y => by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_map]; by_cases h : y.2 < 8
    · rw [List.getElem?_range h]; simp [h]
    · rw [List.getElem?_eq_none (by simpa using h)]; simp [h]
  obtain ⟨rs, er, s, ok⟩ : ∃ rs : Rows W4, rs = L.xr o hr ∧ rs.map Row.shape = .replicate L.R (shapeQuad 13 8) ∧
      P.ok (innerQuad (val o) P true 13 hr ((List.range 8).map pt) rs) = true := by
    by_cases e : w4 L.X 0 = hr
    · refine ⟨_, by simp [Tab.xr, e], rows_shape, e ▸ child_inner hP w H fun y m => ?_⟩
      obtain ⟨a, b⟩ := (pz y).1 m
      rw [← b]; exact ⟨a, rfl, rfl, fun t => (Bool.and_eq_true_iff.1 t).1⟩
    · refine ⟨_, by simp only [Tab.xr, e, ite_false], by simp [idleQuad, Row.shape], null_inner o hP true 13 8 L.R hr fun y m => ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 m
      simp [pt, Row.b, e]
  have l1 : ((List.range 8).map pt).length = 8 := by simp
  refine ⟨(List.range 8).map pt ++ (ys.map pk ++ rs), ?_, ?_, ?_⟩
  · rw [← List.drop_drop, List.drop_left' l1, List.drop_left' (by simp [l]), er]
  · simp only [hQuad, List.map_append, s, List.map_map]
    congr 2
    exact List.eq_replicate_iff.2 ⟨by simp [l], fun s ms => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 ms; rfl⟩
  simp only [hQuad]
  rw [chkQuad, ok_appQ, Bool.and_eq_true, outerQuad_iff o two true hP hx, List.take_left' l1, ← List.drop_drop,
    List.drop_left' l1, List.drop_left' (by simp [l]), ← List.append_nil (ys.map (·.1)), List.zip_append (by simp),
    List.zip_nil_left, List.append_nil, List.zip_map']
  refine ⟨fun p mp => ?_, ok⟩
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 mp
  have d := D y my
  have pb : ∀ j, j < 8 → (pk y).b (val o) j = (y.1.1 && y.2 == some j) := fun j h => getD_range _ _ h
  unfold Duty at d
  refine ⟨fun z => ?_, fun u mu t => ?_⟩
  · simp only [owesQuad, Bool.and_eq_true, decide_eq_true_eq] at z
    split at d
    · have := d z.1; omega
    · next j e => exact ⟨(pt j, j), (pz _).2 ⟨d.1, rfl⟩, by simp [pb j d.1, z.1, e]⟩
  · obtain ⟨a, b⟩ := (pz u).1 mu
    rw [pb _ a, Bool.and_eq_true, beq_iff_eq] at t
    rw [t.2] at d; rw [← b]
    exact ⟨by simp [pt, Row.b, d.2.1, d.2.2.1], d.2.2.2.1, d.2.2.2.2 t.1⟩

/-- End to end on bytes: a second spend with a table that Holds and V's Duty gives two different 21-lane inputs with
one output, or an input with output 0, among the circuits' calls and the table's. -/
theorem end_bytes (net chid) (hP : P.Ok) (two : Bool) (st : (hQuad P two true 13 8 L.R).start = true) (H : L.Holds) {vs s}
    (r : Run (opsQuadK net chid L.pk L.Kp) P (hQuad P two true 13 8 L.R) vs s) :
    let o := opsQuadK net chid L.pk L.Kp; let Hs := hQuad P two true 13 8 L.R
    (actsT vs).Pairwise fun g g' => ∀ mk (b : U) n sn (ys : List ((Bool × W4 × U) × Option Nat)), Shows o Hs mk g.2 → Shows o Hs mk g'.2 →
      (∃ n1 ≤ g.1, P.x n1 = g.2.1 ∧ b.toNat ≤ (n1 - 1) / P.E) → n ≤ vs.length → P.x n = g'.2.1 → Run o P Hs (vs.take n) sn →
      (true, mk, b) ∈ ys.map (·.1) → ys.length = P.C → (∀ y ∈ ys, Duty L o (Hs.root o sn) (g'.2.1 - two.toNat) y) →
      let D := (filesCQuad o two (setOf P two vs) (P.x vs.length) ++ rowsC o 13 (L.xr o (Hs.root o sn))).map fun c => lanesQuad L.pk c.1 c.2
      ¬ ((∀ a ∈ D, ∀ b ∈ D, L.Kp a = L.Kp b → a = b) ∧ ∀ a ∈ D, L.Kp a ≠ .z) := by
  intro o Hs
  obtain ⟨hl, _, hw, _⟩ := hQuad_start st
  obtain ⟨w, r', _, _⟩ := runQuad_hist o hP hl r
  have xl : P.x vs.length ≤ 2^24 := Nat.le_trans (Nat.le_of_lt (x_lt hP (run_inv o two hP r').len)) (Nat.pow_le_pow_right (by omega) hw)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj ij mk b n sn ys s1 s2 hb hn hx rn hm l du D ⟨inj, nz⟩
  have xn : P.x n ≤ P.x vs.length := Nat.div_le_div_right (by omega)
  obtain ⟨rows, e, sh, ok⟩ := child_chk' hP (opsQuad_wired net chid L.pk L.Kp) H two (x := (actsT vs)[j].2.1) (by omega) ys l du
  have ok2 : P.ok (innerQuad (val o) P true 13 (Hs.root o sn) (rows.take 8) (rows.drop (8 + P.C))) = true := by
    have := ok; simp only [hQuad] at this; rw [chkQuad, ok_appQ, Bool.and_eq_true] at this; exact this.2
  rw [e] at ok2
  have nc := nc_of_lanes net chid L.pk L.Kp (calls_wf net chid L.pk L.Kp (two := two) (files := setOf P two vs) hP xl ok2)
    (fun a ma b mb => inj _ (List.mem_map_of_mem ma) _ (List.mem_map_of_mem mb)) (fun a ma => nz _ (List.mem_map_of_mem ma))
  have := hQuad_once o hP hl (opsQuad_ord net chid L.pk L.Kp) (opsQuad_num net chid L.pk L.Kp) (opsQuad_split net chid L.pk L.Kp hP) r nc (List.subset_append_left _ _)
  exact List.pairwise_iff_getElem.1 this i j hi hj ij mk b n sn (ys.map (·.1)) rows s1 s2 hb hn hx rn hm (by simp [l])
    (by rw [e]; exact List.subset_append_right _ _) ⟨sh, ok⟩
/-- the verifier's constant at place (15, 2); it is beW when V's rows make all eight be words bits -/
def Tab.beK (L : Tab) : Nat → U | 0 => 0 | n+1 => km (eb n) (L.X (11+6*n)) ^^^ L.beK n
theorem beK_eq (h : ∀ j, j < 8 → L.X (11+6*j) = 0 ∨ L.X (11+6*j) = 1) : ∀ n, n ≤ 8 → L.beK n = L.beW n
  | 0, _ => rfl
  | n+1, l => by
    have z : km (eb n) 0 = 0 := by simpa using km_lin (eb n) 0 0
    rw [Tab.beK, Tab.beW, beK_eq h n (by omega), Tab.be]
    rcases h n l with e | e <;> simp [e, z, km_c]
example : Par.Ok { dI := 25, lag := 512, L := 0 } := ⟨fun _ => rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
end LedgerRules.ChainCircuits.ChildWeights
#print axioms LedgerRules.ChainCircuits.ChildWeights.end_bytes
