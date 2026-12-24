import MoulinProg.PLogA1
/-! The packed batch: the factors and linear terms of rounds 4 to 6. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] fX fY fL

open MM.Packed (RelSpec Atom)
open MM.Packed.Real (spec at' one part)
section
variable {T : Task} {a : Nat → FP}
theorem lane_at {u r : Nat} (hu : u < 480) (hr : r < T.c) : T.c * u + r < T.b ∧ (T.c * u + r) / T.c = u ∧ (T.c * u + r) % T.c = r :=
  ⟨by rw [T.b_eq, Nat.mul_comm 480]; exact Index.divmod_lt hr hu, Index.divmod_div _ hr, Index.divmod_mod _ hr⟩
theorem src_at {u r : Nat} (hr : r < T.c) (e : Nat) : T.src e (T.c * u + r) = srcU T.c u r + T.c * e := by
  unfold Index.Task.src srcU
  rw [Index.divmod_div _ hr, Index.divmod_mod _ hr, Nat.add_right_comm _ r, ← Nat.mul_add]
  congr 2
  split <;> omega
theorem first_at {u r : Nat} (hr : r < T.c) : T.first (T.c * u + r) ↔ u % 15 < 7 := by
  unfold Index.Task.first; rw [Index.divmod_div _ hr]
theorem nrun_at {u r : Nat} (hr : r < T.c) : T.nrun (T.c * u + r) = nsg u + 5 := by
  unfold Index.Task.nrun nsg; simp only [first_at hr]; split <;> rfl
theorem wts : ∀ k, k < 9 → (Lighter.row87p.p1.rows.getD 0 []).getD k 0 = wI (0 + k) ∧ (Lighter.row87p.p2.rows.getD 0 []).getD k 0 = wI (0 + (9 + k)) ∧
    Lighter.row87p.p1.a.getD k 0 = wI (18 + k) ∧ Lighter.row87p.p2.a.getD k 0 = wI (18 + (9 + k)) := by decide
/-- Entry k of the nine signs of lane r of unit u. -/
theorem wsg_at {u r k : Nat} (hr : r < T.c) (hk : k < 9) :
    (Packed.Real.wsg T ((part T (T.c * u + r)).rows.getD 0 []) (T.c * u + r) : List (FP × Nat))[k]? =
      some ((wI (0 + if nsg u = 4 then k else 9 + k) : FP) * 4⁻¹, srcU T.c u r + T.c * if k < nsg u then k else 0) ∧
    (Packed.Real.wsg T (part T (T.c * u + r)).a (T.c * u + r) : List (FP × Nat))[k]? =
      some ((wI (18 + if nsg u = 4 then k else 9 + k) : FP) * 4⁻¹, srcU T.c u r + T.c * if k < nsg u then k else 0) := by
  have w := wts k hk
  unfold Packed.Real.wsg part nsg
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, src_at hr, first_at hr]
  by_cases c : u % 15 < 7
  · simp only [c, if_true, w.1, w.2.2.1]; exact ⟨rfl, rfl⟩
  · simp only [c, if_false, w.2.1, w.2.2.2, show ¬ (9 = 4) by omega]; exact ⟨rfl, rfl⟩
theorem sg_get (s : RelSpec FP) {t : Nat} {x : FP × Nat} (h : s.sg[t]? = some x) :
    ((Packed.Layout.prodsOf T s).map fun x => (evA a x.1, evA a x.2)).getD t (0, 0) = (x.1 * a (isrc T x.2), a (iρb T x.2)) := by
  have l : t < s.sg.length := (List.getElem?_eq_some_iff.1 h).1
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Packed.Layout.prodsOf, List.getElem?_append_left (by simpa using l), List.getElem?_map, h]
  simp only [Option.map_some, Option.getD_some, evA, Packed.Aff.fn, lsum_cons, lsum_nil]
  congr 1 <;> grind
theorem pr_get (s : RelSpec FP) {t : Nat} {x : Packed.Form FP × Packed.Form FP} (h : s.pr = [x]) (ht : t = s.sg.length) :
    ((Packed.Layout.prodsOf T s).map fun x => (evA a x.1, evA a x.2)).getD t (0, 0) =
      (evA a (Packed.Layout.form T x.1), evA a (Packed.Layout.form T x.2)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Packed.Layout.prodsOf, List.getElem?_append_right (by simp [ht]), h]
  simp [ht]
theorem ev_nil (c : FP) : evA a (Packed.Layout.form T ([], c)) = c := by
  simp only [evA, Packed.Aff.fn, Packed.Layout.form, List.flatMap_nil, lsum_nil]; grind
theorem ev_res (i : Nat) : evA a (Packed.Layout.form T (one (.res i))) = res T a i := by
  simp only [evA, Packed.Aff.fn, Packed.Layout.form, one, List.flatMap_cons, List.flatMap_nil, Packed.Layout.atom, List.append_nil,
    lsum_cons, lsum_nil, res]; grind
theorem ev_mix (c : Nat → FP) (n : Nat) (g : Nat → Nat) : evA a (Packed.Layout.form T ((List.range n).map fun x => (c x, .mres (g x)), 0)) =
    lsum (List.range n) fun x => c x * evA a (Packed.Layout.mxA T (g x)) := by
  simp only [evA, Packed.Aff.fn, Packed.Layout.form, lsum_flatMap, lsum_map, Packed.Layout.mxA, Packed.Layout.atom, lsum_cons, lsum_nil]
  rw [Lean.Grind.Semiring.add_zero]
  exact lsum_congr fun x _ => by grind
end
variable {R : Par} (hp : R.pk) (hR : R.Ok) (cs : List Common) (a : Nat → FP)
include hp hR
omit hp hR in
theorem at_is (r : Index.Task.Rel) (h : r.ok R.task) (n j : Nat) (h1 : n = r.round) (h2 : j = r.num R.task) :
    (at' R.task n j : RelSpec FP) = spec R.task r := by subst h1 h2; exact Packed.Real.at_eq r h
omit hp hR in
theorem masked4 {j : Nat} (h : j < 3 * R.task.b + 356 * R.task.G) : R.task.IsMasked 4 j ∧ R.task.pmNo 4 j = j :=
  ⟨⟨by omega, by omega, h, by simp [Index.Task.IsZero]⟩, by simp [Index.Task.pmNo, Index.Task.zj, R.task.st_vals.1]⟩
theorem lin4 (h0 : ∀ x, base R.task + rb R.task 4 ≤ x → x < nS R.task → a x = 0) {j : Nat} (h : j < 3 * R.task.b + 356 * R.task.G) :
    fL R.task (R.lay cs) a j = evA a (Packed.Layout.form R.task (at' R.task 4 j).lin) - a (imask R.task j) := by
  have m := masked4 h
  have t := rel_lin hp hR cs (a := a) (n := 4) (by omega) (show j < R.task.cnt 4 from h)
  have i := iret_at hp hR m.1
  rw [if_pos m.1, m.2, show lb R.task 4 + j = j from Nat.zero_add j, res] at t
  rw [m.2, if_neg (by omega)] at i
  have z := h0 (iret R.task j) (by omega) (by simp only [iret, nS, PM, Index.Task.zr]; split <;> omega)
  rw [t, z]; grind
/-- Product k of relation b t + p of round 4. -/
theorem prod4 {p t k : Nat} {x : FP × Nat} (hb : p < R.task.b) (ht : t < 3) (hw : (Packed.Real.sms R.task t p : List (FP × Nat))[k]? = some x) :
    (fX R.task (R.lay cs) a (pre R.task 4 (R.task.b * t + p) + k), fY R.task (R.lay cs) a (pre R.task 4 (R.task.b * t + p) + k))
      = (x.1 * a (isrc R.task x.2), a (iρb R.task x.2)) := by
  have b := R.task.sm_lt ht hb
  have c : R.task.b * t + p < R.task.cnt 4 := show _ < 3 * R.task.b + 356 * R.task.G by omega
  have s := at_is (.sm t p) ⟨ht, hb⟩ 4 (R.task.b * t + p) rfl rfl
  have q := rel_prod hp hR cs (a := a) (n := 4) (e := k) (by omega) c (by
    rw [← np_eq _ (by omega) c, s]; exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hw).1 (Nat.le_add_right _ _))
  rw [s, show xb R.task 4 = 0 from rfl, Nat.zero_add, sg_get _ hw] at q
  exact q
theorem lin4a (h0 : ∀ x, base R.task + rb R.task 4 ≤ x → x < nS R.task → a x = 0) {j : Nat} (h : j < 3 * R.task.b) :
    fL R.task (R.lay cs) a j = 0 - a (R.task.wd * R.task.nmx + R.task.R + j) := by
  have b0 : 0 < R.task.b := by omega
  rw [lin4 hp hR cs a h0 (by omega), at_is (.sm (j / R.task.b) (j % R.task.b)) ⟨Index.div_lt_of_lt_mul' (by omega), Nat.mod_lt _ b0⟩ 4 j rfl
    (Nat.div_add_mod _ _).symm]
  exact congrArg (· - _) (ev_nil 0)
theorem bits4 (h0 : ∀ x, base R.task + rb R.task 4 ≤ x → x < nS R.task → a x = 0) {n : Nat} (hn : n < 356 * R.task.G) :
    (fX R.task (R.lay cs) a (14 * R.task.b + n), fY R.task (R.lay cs) a (14 * R.task.b + n))
      = (2⁻¹ * a (isrc R.task (5600 * R.task.c + n)), a (iρb R.task (5600 * R.task.c + n))) ∧
    fL R.task (R.lay cs) a (3 * R.task.b + n) = 2⁻¹ - a (R.task.wd * R.task.nmx + R.task.R + 3 * R.task.b + n) := by
  have s := at_is (.bits n) hn 4 (3 * R.task.b + n) rfl rfl
  have q := rel_prod hp hR cs (a := a) (n := 4) (j := 3 * R.task.b + n) (e := 0) (by omega)
    (show _ < 3 * R.task.b + 356 * R.task.G by omega) (by simp only [np, if_true]; rw [if_neg (by omega), if_neg (by omega)]; omega)
  have e := (pre_vals hp hR).2.1 (R.task.b + n)
  rw [show 2 * R.task.b + (R.task.b + n) = 3 * R.task.b + n by omega, show 13 * R.task.b + (R.task.b + n) = 14 * R.task.b + n by omega] at e
  rw [s, show xb R.task 4 = 0 from rfl, Nat.zero_add, e, sg_get _ (x := (_, _)) rfl] at q
  refine ⟨q, ?_⟩
  rw [lin4 hp hR cs a h0 (by omega), s, imask, ← Nat.add_assoc]
  exact congrArg (· - _) (ev_nil _)
theorem round5 {p : Nat} (b : p < R.task.b) {x : Nat} (hx : x = xb R.task 5 + 10 * p) :
    (∀ k y, (Packed.Real.wsg R.task (part R.task p).a p : List (FP × Nat))[k]? = some y →
      (fX R.task (R.lay cs) a (x + k), fY R.task (R.lay cs) a (x + k)) = (y.1 * a (isrc R.task y.2), a (iρb R.task y.2))) ∧
    fX R.task (R.lay cs) a (x + 9) = res R.task a p ∧ fY R.task (R.lay cs) a (x + 9) = res R.task a (R.task.b + p) ∧
    fL R.task (R.lay cs) a (lb R.task 5 + p) = 0 := by
  have c : p < R.task.cnt 5 := show _ < R.task.b + 159 * R.task.G by omega
  have s := at_is (.en p) b 5 p rfl rfl
  have q := fun u (hu : u < 10) => rel_prod hp hR cs (a := a) (n := 5) (e := u) (by omega) c (by
    unfold np; rw [if_neg (by omega), if_pos rfl, if_pos b]; exact hu)
  rw [s, (pre_vals hp hR).2.2.1 _ (by omega), ← hx] at q
  have q9 := q 9 (by omega)
  rw [pr_get _ rfl (by simp [spec, Packed.Real.wsg]), ev_res, ev_res, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at q9
  have l := rel_lin hp hR cs (a := a) (n := 5) (by omega) c
  rw [s, if_neg fun m => m.2.2.2.1 ⟨rfl, b⟩] at l
  refine ⟨fun k y hy => ?_, (Prod.mk.inj q9).1, (Prod.mk.inj q9).2, ?_⟩
  · have lk : k < 9 := by simpa [Packed.Real.wsg] using (List.getElem?_eq_some_iff.1 hy).1
    rw [q k (by omega), sg_get _ hy]
  · rw [l]; show evA a (Packed.Layout.form R.task ([], 0)) - 0 = 0; rw [ev_nil]; grind
theorem round6 {p : Nat} (b : p < R.task.b) :
    fX R.task (R.lay cs) a (xb R.task 6 + p) = res R.task a (2 * R.task.b + p) ∧
    fY R.task (R.lay cs) a (xb R.task 6 + p) = lsum (List.range (R.task.nu p)) (fun y =>
      (((part R.task p).mix (256 * R.task.uOf p) (256 * y) : Int) : FP) * evA a (Packed.Layout.mxA R.task (R.task.mate p y))) ∧
    fL R.task (R.lay cs) a (lb R.task 6 + p) = 0 := by
  have c : p < R.task.cnt 6 := show _ < R.task.b + 187 * R.task.G by omega
  have s := at_is (.nonce p) b 6 p rfl rfl
  have q := rel_prod hp hR cs (a := a) (n := 6) (e := 0) (by omega) c (by simp [np])
  rw [s, (pre_vals hp hR).2.2.2.2.1 6 _ (by omega), pr_get _ (t := 0) rfl rfl, ev_res, ev_mix, Nat.add_zero, Nat.mul_comm _ 2] at q
  have l := rel_lin hp hR cs (a := a) (n := 6) (by omega) c
  rw [s, if_neg fun m => m.2.2.2.2.1 ⟨rfl, b⟩] at l
  refine ⟨(Prod.mk.inj q).1, (Prod.mk.inj q).2, ?_⟩
  rw [l]; show evA a (Packed.Layout.form R.task ([], 0)) - 0 = 0; rw [ev_nil]; grind
end Threshold.JPf.Pk
