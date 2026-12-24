import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.Program
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem sum_list (h : Is c m) (l : List (U32 × U64)) (s : Slice program.Term) (e : s.val = l) (n : l.length < 2 ^ 32) {t : List (ℕ × Fp)}
    (tv : l.map (fun z => (z.1.val, fpOf z.2)) = t) (ok : ∀ z ∈ l, FpOk z.2) (pre : m.PreSum t) :
    c.sum s ⦃ r => Is r.2 (m.sum t).2 ∧ r.1.val = (m.sum t).1 ∧ Ext c r.2 ⦄ := by
  subst e tv; exact sum_spec h s n ok pre
theorem form_spec (h : Is c m) (f : m.Fine pts) (w0 w1 w2 w3 : U32) (a : Array I64 4#usize) {hi lo pr : Ys → Fp}
    (e0 : w0.val = m.one) (v1 : m.Val w1.val hi ∧ m.wait w1.val = false) (v2 : m.Val w2.val lo ∧ m.wait w2.val = false)
    (v3 : m.Val w3.val pr ∧ m.wait w3.val = false) (fit : m.Fits 1) :
    circuit.form c (Array.make 4#usize [w0, w1, w2, w3]) a ⦃ r c' => ∃ m', Added pts c m c' m' 1 ∧
      m'.Val r.val (fun ys => onForm a (hi ys) (lo ys) (pr ys)) ∧ m'.wait r.val = false ∧ m'.kept = m.kept ⦄ := by
  have la : a.val.length = 4 := a.property
  unfold circuit.form
  step as ⟨x0, hx0⟩; step as ⟨i0, hi0⟩; step with from_i64_spec as ⟨f0, hf0⟩
  step as ⟨x1, hx1⟩; step as ⟨i1, hi1⟩; step with from_i64_spec as ⟨f1, hf1⟩
  step as ⟨x2, hx2⟩; step as ⟨i2, hi2⟩; step with from_i64_spec as ⟨f2, hf2⟩
  step as ⟨x3, hx3⟩; step as ⟨i3, hi3⟩; step with from_i64_spec as ⟨f3, hf3⟩
  obtain rfl : x0 = w0 := hx0
  obtain rfl : x1 = w1 := hx1
  obtain rfl : x2 = w2 := hx2
  obtain rfl : x3 = w3 := hx3
  simp only [lift]
  erw [bind_tc_ok]
  refine spec_mono (sum_list h [(x0, f0), (x1, f1), (x2, f2), (x3, f3)] _ rfl (by simp)
    (t := [(m.one, (i0.val : Fp)), (x1.val, (i1.val : Fp)), (x2.val, (i2.val : Fp)), (x3.val, (i3.val : Fp))])
    (by rw [← e0, ← hf0.2, ← hf1.2, ← hf2.2, ← hf3.2]; rfl) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl); exacts [hf0.1, hf1.1, hf2.1, hf3.1])
    ⟨fit.1, by simp [f.one, v1.1.1, v2.1.1, v3.1.1]⟩) ?_
  rintro ⟨r, c'⟩ ⟨a1, a2, a3⟩
  refine ⟨_, ⟨a1, a3, sum_adds f _⟩, a2 ▸ (sum_val m _).congr fun ys => ?_, a2 ▸ sum_ready (by simp [(f.dealt _ le_rfl).1, v1.2, v2.2, v3.2]), rfl⟩
  simp only [onForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, f.val_one.2, v1.1.2, v2.1.2, v3.1.2, hi0, hi1, hi2, hi3]
  simp [getElem!_pos, la, add_assoc]
theorem has_free {v : Wv} {n i : ℕ} {b : Ys → ℕ → Fp} (h : m.Has v n b) (r : ¬ m.Waits v) (hi : i < n) :
    m.Val (v.get m.lists i) (b · i) ∧ m.wait (v.get m.lists i) = false :=
  ⟨h.val i hi, by by_contra e; exact r ⟨i, h.len ▸ hi, by simpa using e⟩⟩
theorem push_loop_spec (h : Is c m) (f : m.Fine pts) {bits pairs : program.Wires} {vb vp : Wv} (g : Usize)
    {b p : Ys → ℕ → Fp} (k : U64) (one : U32) (l0 : alloc.vec.Vec (U32 × U32)) (e0 : l0.val = []) (eo : one.val = m.one)
    (hb : IsW c bits vb) (hp : IsW c pairs vp) (b1 : m.Has vb (2 * g.val) b) (b2 : ¬ m.Waits vb)
    (p1 : m.Has vp g.val p) (p2 : ¬ m.Waits vp) (hg : g.val < 32) (fit : m.Fits (2 * g.val)) :
    circuit.Comparisons.push_loop ⟨0#usize, g⟩ c bits pairs k g one l0 ⦃ c' l => ∃ m', Added pts c m c' m' (2 * g.val) ∧
      (twos l.val).length = g.val ∧ m'.kept = m.kept ∧
      m'.SegAll (twos l.val) fun ys n => (⟨g.val, b ys, p ys⟩ : MoulinMajority.Num Fp).segment k.val (g.val - 1 - n) ⦄ := by
  unfold circuit.Comparisons.push_loop
  refine span_loop _ (fun j (s : program.Program × alloc.vec.Vec (U32 × U32)) => ∃ m', Added pts c m s.1 m' (2 * j) ∧ (twos s.2.val).length = j ∧ m'.kept = m.kept ∧
    m'.SegAll (twos s.2.val) fun ys n => (⟨g.val, b ys, p ys⟩ : MoulinMajority.Num Fp).segment k.val (g.val - 1 - n)) _ _ _ _ (by simp)
    ⟨m, .refl h f _, by simp [twos, e0], rfl, fun i hi => by simp [twos, e0] at hi⟩ ?_ ?_
  · rintro j it it' ⟨c1, l⟩ _ hj e ⟨m1, a, ln, kp, sa⟩
    dsimp only at a ln sa
    have g1 := a.adds.grows
    have fit1 : m1.Fits 2 := (fit.mono (k := 2 * j.val + 2) (by omega)).after g1
    have B := b1.grows g1
    have P := p1.grows g1
    have RB := b1.ready g1 b2
    have RP := p1.ready g1 p2
    unfold circuit.Comparisons.push_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩
    step with at_spec a.is (hb.ext a.ext) B.made i3 (by rw [B.len]; omega) as ⟨w, hw⟩
    step as ⟨i4, hi4⟩
    step with at_spec a.is (hb.ext a.ext) B.made i4 (by rw [B.len]; omega) as ⟨w1, hw1⟩
    step with at_spec a.is (hp.ext a.ext) P.made i1 (by rw [P.len]; omega) as ⟨w2, hw2⟩
    step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩; step as ⟨d, hd⟩
    have n1 : i1.val = g.val - 1 - j.val := by omega
    have dv : d.val = k.val / 4 ^ i1.val % 4 := by
      rw [hd, UScalar.val_and, hi6, hi5, Nat.shiftRight_eq_div_pow, pow_mul]
      exact Nat.and_two_pow_sub_one_eq_mod _ 2
    have d4 : d.val < 4 := dv ▸ Nat.mod_lt _ (by omega)
    have vh := has_free B RB (show i3.val < _ by omega)
    have vl := has_free B RB (show i4.val < _ by omega)
    have vp := has_free P RP (show i1.val < _ by omega)
    rw [← hw] at vh; rw [← hw1] at vl; rw [← hw2] at vp
    step with below_spec as ⟨q, hq⟩
    step with form_spec a.is a.adds.fine one w w1 w2 q (eo.trans g1.one.symm) vh vl vp (fit1.mono (by omega)) as ⟨lt, c2, m2, a2, vt, rt, k2⟩
    step with digit_spec as ⟨q', hq'⟩
    have g2 := a2.adds.grows
    have up {x : ℕ} {u : Ys → Fp} (z : m1.Val x u ∧ m1.wait x = false) : m2.Val x u ∧ m2.wait x = false :=
      ⟨z.1.grows g2, (g2.old _ z.1.1).1.trans z.2⟩
    step with form_spec a2.is a2.adds.fine one w w1 w2 q' (eo.trans (g1.trans g2).one.symm) (up vh) (up vl) (up vp)
      (Fits.after (n := 1) fit1 g2) as ⟨eq, c3, m3, a3, ve, re, k3⟩
    have g3 := a3.adds.grows
    have : l.val.length < Usize.max := by have := big; simp only [twos, List.length_map] at ln; omega
    step as ⟨l1, hl1⟩
    have tw : twos l1.val = twos l.val ++ [(lt.val, eq.val)] := by simp [twos, hl1]
    refine ⟨_, rfl, m3, ((a.trans a2).trans a3).mono (by omega), by simp only [tw, List.length_append, ln]; rfl, k3.trans (k2.trans kp), ?_⟩
    simp only [tw]
    refine (sa.grows (g2.trans g3)).push ⟨(vt.grows g3).congr fun ys => ?_, (g3.old _ vt.1).1.trans rt⟩ ⟨ve.congr fun ys => ?_, re⟩
    · rw [hq, ln, ← n1, dv, hi3, hi2, hi4]; rfl
    · rw [hq', ln, ← n1, dv, hi3, hi2, hi4]; rfl
  · rintro it it' ⟨c1, l⟩ e hs
    unfold circuit.Comparisons.push_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
end Refine.MoulinMajorityFull.Circ
