import Refine.Ogive.Proof.Circuit.Masked
/-! # The verdict bits of Kit -/
noncomputable section
namespace Refine.Ogive.Circ
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program
variable {x : circuit.Program} {c : Program}

/-- The verdict bit v. -/
def verdictOf (h wrap : ℕ) (fb tb fe te fw tw : List ℕ) (v : ℕ) : Make PUnit := do
  let b ← Make.sum [fb[v / 2 ^ h]!, tb[v / 2 ^ h]!, wrap, ← Make.dot [(fe[v / 2 ^ h]!, fw[v % 2 ^ h]!), (te[v / 2 ^ h]!, tw[v % 2 ^ h]!)]]
  modify fun c => { c with verdicts := c.verdicts ++ [b] }
theorem verdicts_spec (h : IsBuilt x c) (hs : c.ops.length + 256 ≤ 2048) (hv : c.verdicts = []) (n cut wrap : Usize) {k w : ℕ}
    (hc : cut.val ≤ 4 ∧ k ≤ 3) (en : n.val = 2 ^ (cut.val + k)) (hw : IsWire wrap w c) {u0 u1 a0 a1 p0 p1 : alloc.vec.Vec Usize}
    {fb tb fe te fw tw : List ℕ} (k1 : AreWires (2 ^ k) u0 fb c) (k2 : AreWires (2 ^ k) u1 tb c) (k3 : AreWires (2 ^ k) a0 fe c)
    (k4 : AreWires (2 ^ k) a1 te c) (k5 : AreWires (2 ^ cut.val) p0 fw c) (k6 : AreWires (2 ^ cut.val) p1 tw c) :
    circuit.Program.new_loop ⟨0#usize, n⟩ x wrap cut (Array.make 2#usize [u0, u1]) (Array.make 2#usize [a0, a1])
      (Array.make 2#usize [p0, p1]) ⦃ y => ∃ t c', Make.each 0 n.val (verdictOf cut.val w fb tb fe te fw tw) c = (t, c') ∧ IsBuilt y c' ∧
        c'.ops.length ≤ c.ops.length + 256 ∧ c'.masks = c.masks ∧ c'.verdicts.length ≤ 128 ∧ c.layers ≤ c'.layers ⦄ := by
  have n128 : n.val ≤ 128 := en ▸ Nat.pow_le_pow_right (by decide) (show _ ≤ 7 by omega)
  have pos : 0 < 2 ^ cut.val := Nat.two_pow_pos _
  unfold circuit.Program.new_loop
  refine each_loop _ (verdictOf cut.val w fb tb fe te fw tw) c (fun j (s : circuit.Program) _ c' => IsBuilt s c' ∧
    (c.ops.length ≤ c'.ops.length ∧ c'.ops.length ≤ c.ops.length + 2 * j) ∧ c'.masks = c.masks ∧ c'.verdicts.length = j ∧
    c.layers ≤ c'.layers) _ _ rfl _ ⟨h, by omega, rfl, by rw [hv]; rfl, le_rfl⟩ ?_ ?_
  · rintro i it it' y t c0 hi e ⟨h0, s0, m0, v0, l0⟩
    have hi1 : i.val / 2 ^ cut.val < 2 ^ k := by rw [Nat.div_lt_iff_lt_mul pos, ← pow_add, Nat.add_comm, ← en]; exact hi
    have hi2 : i.val % 2 ^ cut.val < 2 ^ cut.val := Nat.mod_lt _ pos
    have get {m v l} (q : AreWires m v l c) {j} (hj : j < m) : l[j]! < c0.ops.length := (has_up q.2.2 s0.1).get (q.2.1 ▸ hj)
    simp only [circuit.Program.new_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (ushr _ _ (by omega)) fun hi' e1 => spec_bind (upow _ (by omega)) fun pw e2 => spec_bind (urem _ _ (by omega)) fun lo e3 =>
      spec_bind (array_read _ 0#usize (by simp)) fun v1 (q1 : v1 = a0) => spec_bind (word_read v1 (q1 ▸ k3.1) hi' e1 (k3.2.1 ▸ hi1)) fun i1 r1 =>
      spec_bind (array_read _ 0#usize (by simp)) fun v2 (q2 : v2 = p0) =>
      spec_bind (word_read v2 (q2 ▸ k5.1) lo (e2 ▸ e3) (k5.2.1 ▸ hi2)) fun i2 r2 =>
      spec_bind (array_read _ 1#usize (by simp)) fun v3 (q3 : v3 = a1) => spec_bind (word_read v3 (q3 ▸ k4.1) hi' e1 (k4.2.1 ▸ hi1)) fun i3 r3 =>
      spec_bind (array_read _ 1#usize (by simp)) fun v4 (q4 : v4 = p1) =>
      spec_bind (word_read v4 (q4 ▸ k6.1) lo (e2 ▸ e3) (k6.2.1 ▸ hi2)) fun i4 r4 => ?_
    have b1 := get k3 hi1; have b2 := get k5 hi2; have b3 := get k4 hi1; have b4 := get k6 hi2
    have b5 := get k1 hi1; have b6 := get k2 hi1; have b7 := hw.2
    refine ran_bind (dot_spec h0 (by omega) _ (l := [(fe[i.val / 2 ^ cut.val]!, fw[i.val % 2 ^ cut.val]!),
      (te[i.val / 2 ^ cut.val]!, tw[i.val % 2 ^ cut.val]!)]) (by rw [← r1, ← r2, ← r3, ← r4]; rfl)
      (by intro z hz; simp only [flat, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hz; omega) (by simp)) fun d y1 d' c1 f1 h1 g1 ⟨⟨p1, t1⟩, _⟩ => ?_
    have s1 := g1.size
    refine spec_bind (array_read _ 0#usize (by simp)) fun v5 (q5 : v5 = u0) => spec_bind (word_read v5 (q5 ▸ k1.1) hi' e1 (k1.2.1 ▸ hi1)) fun i5 r5 =>
      spec_bind (array_read _ 1#usize (by simp)) fun v6 (q6 : v6 = u1) => spec_bind (word_read v6 (q6 ▸ k2.1) hi' e1 (k2.2.1 ▸ hi1)) fun i6 r6 => ?_
    refine ran_bind (sum_spec h1 (by omega) _ (l := [fb[i.val / 2 ^ cut.val]!, tb[i.val / 2 ^ cut.val]!, w, d'])
      (by rw [← r5, ← r6, ← hw.1, ← p1]; rfl)
      (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; omega)) fun b y2 b' c2 f2 h2 g2 ⟨p2, t2⟩ => ?_
    have s2 := g2.size
    have g := g1.trans g2
    have lv : c2.verdicts.length = i.val := by rw [g.verdicts, v0]
    refine spec_bind (word_push y2.verdicts h2.1.verdicts b p2 (by omega)) fun o ho => (spec_ok _).2
      ⟨_, ⟨⟩, { c2 with verdicts := c2.verdicts ++ [b'] }, rfl, by rw [verdictOf, Make.bind_eq f1, Make.bind_eq f2]; rfl,
        h2.ends y2.masks o h2.1.masks ho h2.hasMasks (h2.hasVerdicts.snoc t2), by dsimp only; omega, g.masks.trans m0,
        by simp [lv], l0.trans g.layers⟩
  · rintro it it' y t c1 e e1 ⟨h1, s1, m1, v1, l1⟩
    simp only [circuit.Program.new_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, t, c1, e1, h1, by omega, m1, by omega, l1⟩

end Refine.Ogive.Circ
