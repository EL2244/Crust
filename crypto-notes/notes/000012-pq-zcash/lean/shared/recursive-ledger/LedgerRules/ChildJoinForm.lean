import LedgerRules.QuadLagLimits
/-! The child in the form of the join: the verifier's constant beK, port rows (ka, lo, bit be), hr tied with no gate; capacity R - 1. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildWeights
open Safe PrunedWindows
variable {o : Ops W4} {P : Par} {L : Tab}
/-- what the child's proof system gives -/
structure Tab.HoldsK (L : Tab) : Prop where
  eqn : ∀ i, i < L.R → ∀ lam, lam < 16 → ∀ q, q < 8 → ∀ ka, ka < 8 → L.Eqn i lam q ka (pl 0 lam q 0) (pl 1 lam q ka) (pl 2 lam q ka)
  sum : L.stSum L.R = L.beK 8
  add : ∀ i, i < L.R → Adds (L.T i)
  bor : ∀ i, i < L.R → ∀ s, s < 2 → ∀ h, h < 4 →
    Bor (L.T i (244-4*s+h)) (L.T i (240+8*s+h)) (L.T i (408+4*s+h)) (if h = 0 then 0 else L.T i (407+4*s+h))
theorem holds_of_bits (H : L.HoldsK) (b : ∀ j, j < 8 → L.X (11+6*j) = 0 ∨ L.X (11+6*j) = 1) : L.Holds :=
  ⟨H.eqn, H.sum.trans (beK_eq b 8 (Nat.le_refl _)), H.add, H.bor⟩
/-- V's tie: the statement words are hr and, for each of eight port rows, (ka, lo, be) -/
def Tie (L : Tab) (o : Ops W4) (hr : W4) (ports : Rows W4) : Prop := ports.length = 8 ∧ w4 L.X 0 = hr ∧ ∀ y ∈ ports.zipIdx,
  w4 L.X (6+6*y.2) = y.1.w (val o) 0 ∧ L.X (10+6*y.2) = y.1.n (val o) 0 ∧ L.X (11+6*y.2) = (val o).bits [y.1.b (val o) 0]
theorem join_inner (hP : P.Ok) (w : WiredQuad o L.pk L.Kp finB) (H : L.HoldsK) {hr ports} (t : Tie L o hr ports) :
    P.ok (innerQuad (val o) P true 13 hr ports L.rows) = true := by
  obtain ⟨l, rfl, t⟩ := t
  refine child_inner hP w (holds_of_bits H fun j q => ?_) fun y m => ⟨?_, (t y m).1.symm, (t y m).2.1.symm, fun b => ?_⟩
  · rw [(t (ports[j], j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _))).2.2]
    cases Row.b (val o) ports[j] 0
    · exact .inl rfl
    · exact .inr rfl
  · exact l ▸ (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)).1
  · rw [Tab.be, (t y m).2.2, b]; rfl
/-- hist = V's rows (ports and picks); the slot's rows are hist ++ L.rows -/
theorem join_chk (hP : P.Ok) (w : WiredQuad o L.pk L.Kp finB) (H : L.HoldsK) (two : Bool) {hr x} {ps : Ps W4} {hist : Rows W4}
    (l : ps.length = P.C) (s : hist.map Row.shape = (hQuad P two true 13 8 0).shape) (t : Tie L o hr (hist.take 8))
    (v : P.ok (outerQuad (val o) two true x (hist.take 8) (ps.zip (hist.drop 8))) = true) :
    (hist ++ L.rows).drop (8 + P.C) = L.rows ∧ (hist ++ L.rows).map Row.shape = (hQuad P two true 13 8 L.R).shape ∧
      P.ok ((hQuad P two true 13 8 L.R).chk (val o) hr x ps (hist ++ L.rows)) = true := by
  have n : hist.length = 8 + P.C := by have := congrArg List.length s; simp [hQuad] at this; omega
  refine ⟨List.drop_left' n, by rw [List.map_append, s, rows_shape]; simp only [hQuad, List.replicate_zero, List.append_nil, List.append_assoc], ?_⟩
  simp only [hQuad]
  rw [chkQuad, ok_appQ, List.drop_left' n, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    ← List.append_nil ps, List.zip_append (by simp; omega), List.zip_nil_left, List.append_nil, v, join_inner hP w H t]; rfl
/-- End to end, join form: a second spend gives two 21-lane inputs with one output, or output 0, among the circuits' and the table's calls. -/
theorem join_bytes (net chid) (hP : P.Ok) (two : Bool) (st : (hQuad P two true 13 8 L.R).start = true) (H : L.HoldsK) {vs s}
    (r : Run (opsQuadK net chid L.pk L.Kp) P (hQuad P two true 13 8 L.R) vs s) :
    let o := opsQuadK net chid L.pk L.Kp; let Hs := hQuad P two true 13 8 L.R
    let D := (filesCQuad o two (setOf P two vs) (P.x vs.length) ++ rowsC o 13 L.rows).map fun c => lanesQuad L.pk c.1 c.2
    (∀ a ∈ D, ∀ b ∈ D, L.Kp a = L.Kp b → a = b) → (∀ a ∈ D, L.Kp a ≠ .z) →
    (actsT vs).Pairwise fun g g' => ∀ mk (b : U) n sn (ps : Ps W4) (hist : Rows W4), Shows o Hs mk g.2 → Shows o Hs mk g'.2 →
      (∃ n1 ≤ g.1, P.x n1 = g.2.1 ∧ b.toNat ≤ (n1 - 1) / P.E) → n ≤ vs.length → P.x n = g'.2.1 → Run o P Hs (vs.take n) sn →
      (true, mk, b) ∈ ps → ps.length = P.C → hist.map Row.shape = (hQuad P two true 13 8 0).shape → Tie L o (Hs.root o sn) (hist.take 8) →
      ¬ P.ok (outerQuad (val o) two true (.ofNat g'.2.1) (hist.take 8) (ps.zip (hist.drop 8))) = true := by
  intro o Hs D inj nz
  obtain ⟨hl, _, hw, _⟩ := hQuad_start st
  obtain ⟨w, r', _, _⟩ := runQuad_hist o hP hl r
  have xl : P.x vs.length ≤ 2^24 := Nat.le_trans (Nat.le_of_lt (x_lt hP (PrunedWindows.run_inv o two hP r').len)) (Nat.pow_le_pow_right (by omega) hw)
  have nc := nc_of_lanes net chid L.pk L.Kp (calls_wf' net chid L.pk L.Kp (two := two) (d := 13) (rs := L.rows) (files := setOf P two vs) xl
      fun r mr => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 mr
        exact ⟨low_lt _, low_lt _, Nat.lt_of_le_of_lt (by show (_ &&& (0xff : U)).toNat ≤ _; rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)⟩)
    (fun a ma b mb => inj _ (List.mem_map_of_mem ma) _ (List.mem_map_of_mem mb)) (fun a ma => nz _ (List.mem_map_of_mem ma))
  refine (hQuad_once o hP hl (opsQuad_ord ..) (opsQuad_num _ _ _ _) (opsQuad_split _ _ _ _ hP) r nc (List.subset_append_left _ _)).imp
    fun k mk b n sn ps hist a1 a2 a3 a4 a5 a6 a7 a8 sh t v => ?_
  obtain ⟨e, q⟩ := join_chk hP (opsQuad_wired net chid L.pk L.Kp) H two a8 sh t v
  exact k mk b n sn ps _ a1 a2 a3 a4 a5 a6 a7 a8 (by rw [e]; exact List.subset_append_right _ _) q
/-- CAPACITY: up to the index cap of R reads, unspent keys fill a table of R + 1 rows -/
theorem cap_table (net chid pk Kp nonce R) (hP : P.Ok) (two) (st : (hQuad P two true 13 8 (R+1)).start = true) {vs s} {ps : Ps W4}
    (r : Run (opsQuadK net chid pk Kp) P (hQuad P two true 13 8 (R+1)) vs s) (h : ∀ v ∈ vs, v.pairs.length ≤ P.room) (l : ps.length = P.C)
    (c : P.x vs.length ≤ if two then 2 * (R / P.C) + 1 else R / P.C) : let o := opsQuadK net chid pk Kp
    (∀ p ∈ ps, p.1 = true → ∀ w, w < P.x vs.length → (w, nfAt o P p.2.1 w) ∉ shown (acts vs) ∧ nfAt o P p.2.1 w ≠ zero o ∧
      nfAt o P p.2.1 w ≠ oneQuad (val o)) →
    let n := P.x vs.length - two.toNat; let L := mkTab o two (setOf P two vs) pk Kp nonce (R+1) n ps
    L.R = R + 1 ∧ L.HoldsK ∧ w4 L.X 0 = (hQuad P two true 13 8 (R+1)).root o s ∧
      ∀ y ∈ ps.zipIdx, Duty L o ((hQuad P two true 13 8 (R+1)).root o s) n (y.1, if owesQuad n y.1 then some y.2 else none) := by
  intro o f n L
  obtain ⟨rs, e, q⟩ := poolQuad_some (P := P) o two true 13 8 (opsQuad_ord ..) (files := setOf P two vs) (x := P.x vs.length) ps 0 fun p mp t w u => by
    rw [opsQuad_split _ _ _ _ hP]
    have := f p mp t w (by omega)
    exact ⟨fun z => this.1 (setOf_shown P two z), (opsQuad_ends _ _ _ _ _).1 this.2.1, (opsQuad_ends _ _ _ _ _).2 this.2.2⟩
  have b : ((hQuad P two true 13 8 R).build o vs ps).isSome = true := by
    simp [hQuad, buildQuad, e, q, hGap_cap (K := R) two (Nat.le_of_eq l) c]
  obtain ⟨rows, b⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨a1, a2, a3⟩ := run_complete net chid pk Kp nonce R (R+1) hP two st r h l b
  exact ⟨rfl, ⟨a1.eqn, a2, a1.add, a1.bor⟩, a3⟩
-- In this form 4,096 rows hold 4,095 reads: index cap 1,365 at C = 3, 1,023 at C = 4. A full table (ChildFullTable) holds 4,096 reads and reaches 1,024.
example : 4095 / 3 = 1365 ∧ 4096 / 3 = 1365 ∧ 4095 / 4 = 1023 ∧ 4096 / 4 = 1024 := by decide
end LedgerRules.ChainCircuits.ChildWeights
#print axioms LedgerRules.ChainCircuits.ChildWeights.join_bytes
#print axioms LedgerRules.ChainCircuits.ChildWeights.cap_table
