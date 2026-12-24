import LedgerRules.ChildRelation
import LedgerRules.QuadSlotEvidence
/-! The child's rows give rows that pass innerQuad, with no collision term (child_inner); with V's port rows, rows that pass chkQuad (child_chk). -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildWeights
open Safe
variable {o : Ops W4} {P : Par} {L : Tab}
def Tab.blk (L : Tab) (i l : Nat) : List W4 := [w4 (L.T i) (16*l), w4 (L.T i) (16*l+4), w4 (L.T i) (16*l+8), w4 (L.T i) (16*l+12)]
theorem out_tree (i l) (h : l < 14) :
    L.out i l = L.Kp (l4 (w4 (L.T i) 264) ++ ((L.blk i l).flatMap l4 ++ [L.T i (if l = 0 then 269 else 268)])) := by
  have a : l ≠ 14 := by omega
  have b : ¬ 14 < l := by omega
  by_cases z : l = 0 <;> simp [Tab.out, List.range_succ, inSrc, a, b, h, z, l4, w4, Tab.blk]
theorem out_link (i) : L.out i 14 = L.Kp (l4 (w4 (L.T i) 256) ++ ((L.blk i 14).flatMap l4 ++ [L.T i 270])) := rfl
def pk4 (x : U) (k : Nat) : Nat := if tb x (k+3) then 3 else if tb x (k+2) then 2 else if tb x (k+1) then 1 else 0
theorem pk4_ok {x k} (h : par4 x k = true) : pk4 x k < 4 ∧ tb x (k + pk4 x k) = true := by
  unfold pk4; (repeat' split) <;> simp_all [par4]
/-- first level with the exit bit, else a + f -/
def exit (x : U) : Nat → Nat → Nat | 0, a => a | f+1, a => if tb x a then a else exit x f (a+1)
theorem exit_ok (x : U) : ∀ f a, exit x f a ≤ a + f ∧ (∀ l, a ≤ l → l < exit x f a → tb x l = false) ∧
    (tb x (exit x f a) = false → exit x f a = a + f)
  | 0, a => ⟨Nat.le_refl _, fun l p q => by simp only [exit] at q; omega, fun _ => rfl⟩
  | f+1, a => by
    have ⟨p, q, r⟩ := exit_ok x f (a+1)
    unfold exit; split
    · next h => exact ⟨by omega, fun l p q => by omega, fun z => by simp [h] at z⟩
    · next h => exact ⟨by omega, fun l u v => if e : l = a then by simpa [e] using h else q l (by omega) v, fun z => by have := r z; omega⟩
def Tab.e (L : Tab) (i : Nat) : Nat := exit (L.T i 273) 13 0
def Tab.src (L : Tab) (i l : Nat) : Nat := if l ≤ L.e i then l else 14
def Tab.c (L : Tab) (i l : Nat) : Nat := if l < L.e i then pk4 (L.T i 272) (4*l) else pk4 (L.T i 273) 20
theorem f_link (H : L.Holds) {i} (hi : i < L.R) (lv : L.s2 i 24 = true) (l) (h : l ≤ L.e i) :
    L.c i l < 4 ∧ w4 (L.T i) (16 * L.src i (l+1) + 4 * L.c i l) = L.out i l := by
  have pqr : L.e i ≤ 13 ∧ (∀ l, 0 ≤ l → l < L.e i → L.s2 i l = false) ∧ (L.s2 i (L.e i) = false → L.e i = 13) := exit_ok (L.T i 273) 13 0
  obtain ⟨p, q, r⟩ := pqr
  have k : ∀ l, l ≤ L.e i → L.s2 i l = false → l < 13 ∧ par4 (L.T i 272) (4*l) = true := by
    intro l
    induction l with
    | zero => exact fun _ z => f_par H hi 0 (by omega) z lv
    | succ l ih => exact fun u z => f_par H hi (l+1) (by omega) z (ih (by omega) (q l (by omega) u)).2
  unfold Tab.c Tab.src
  by_cases u : l < L.e i
  · have a := k l h (q l (by omega) u)
    rw [if_pos u, if_pos (show l + 1 ≤ L.e i from u)]
    exact ⟨(pk4_ok a.2).1, f_sel H hi a.1 (pk4_ok a.2).1 (pk4_ok a.2).2⟩
  · obtain rfl : l = L.e i := by omega
    have a := pk4_ok (f_live H hi lv).2.2.2.2.2.2.1
    have x : L.s2 i (L.e i) = true := by
      cases z : L.s2 i (L.e i); · have := r z; have := (k _ h z).1; omega
      rfl
    rw [if_neg u, if_neg (by omega)]
    exact ⟨a.1, (f_top H hi a.1 a.2).symm.trans (f_ex H hi (by omega) x)⟩

/-- row i lies on a run that starts at hr -/
def Tab.on (L : Tab) : Nat → Bool
  | 0 => L.s2 0 24 && L.s2 0 26
  | i+1 => L.s2 (i+1) 24 && (L.s2 (i+1) 26 || (L.on i && L.ka (i+1) == L.ka i))
def Tab.row (L : Tab) (i : Nat) : Row W4 U Bool :=
  ⟨(List.range 62).map fun j => if j = 61 then L.ka i else w4 (L.T i) (if j = 0 then 256 else 16 * L.src i ((j-1)/4) + 4*((j-1)%4)),
   [L.T i 270 >>> 24 &&& 0xffffff, L.T i 270 &&& 0xffffff, L.T i 270 >>> 48 &&& 0xff],
   (List.range 53).map fun j => if j = 0 then L.on i else if j < 3 then L.s2 i (16+j) else
     if 44 ≤ j then L.on i && (if j = 44 then !L.s2 i 26 else tb (L.T i 274) (j-45) && tb (L.T i 276) (j-45))
     else if 30 < j then decide (30 + L.e i < j)
     else if j % 2 = 0 then L.c i ((j-3)/2) / 2 == 1 else L.c i ((j-3)/2) % 2 == 1, []⟩
theorem on_live {i} (h : L.on i = true) : L.s2 i 24 = true := by cases i <;> simp_all [Tab.on]
theorem row_ex (i) {j} (h : j < 8) : (L.row i).ex (val o) 13 j = (L.on i && (tb (L.T i 274) j && tb (L.T i 276) j)) :=
  (getD_range _ _ (by omega)).trans (by
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), show 3*13+6+j-45 = j by omega])
theorem row_ok (hP : P.Ok) (w : WiredQuad o L.pk L.Kp finB) (H : L.Holds) {i} (hi : i < L.R) {c} (hc : L.on i = true → c = L.out i 14) :
    P.ok (rowQuad (val o) P true 13 c (L.row i)) = true := by
  have el : L.e i ≤ 13 := (exit_ok _ 13 0).1
  have ww : ∀ l k, l < 15 → k < 4 → (L.row i).w (val o) (4*l+(k+1)) = w4 (L.T i) (16 * L.src i l + 4*k) := fun l k h u =>
    (getD_range _ _ (by omega)).trans (by
      rw [if_neg (by omega), if_neg (by omega), show (4*l+(k+1)-1)/4 = l by omega, show (4*l+(k+1)-1)%4 = k by omega])
  have q : ∀ l, l < 15 → (L.row i).q (val o) l = L.blk i (L.src i l) := fun l h => by
    simp only [Row.q, Tab.blk, ww l 0 h (by omega), ww l 1 h (by omega), ww l 2 h (by omega), ww l 3 h (by omega)]; rfl
  have ps : ∀ l, l < 14 → (L.row i).pass (val o) 13 l = decide (L.e i < l) := fun l h => by
    unfold Row.pass; split
    · next z => simp [z, val]
    · exact (getD_range _ _ (by omega)).trans (by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp)
  refine (rowQuad_ok o true 13 hP _ _).2 ⟨fun on => ?_, fun l h s => ?_⟩
  rotate_left
  · rw [ps l h, decide_eq_true_eq] at s
    rw [q _ (by omega), q _ (by omega), Tab.src, Tab.src, if_neg (by omega), if_neg (by omega)]
  have lv := on_live (show L.on i = true from on)
  obtain ⟨f1, f2, f3, f4, f5, f6, _, _, f7, f8⟩ := f_live H hi lv
  have g : (L.row i).gap (val o) 0 = w4 (L.T i) 244 ∧ (L.row i).gap (val o) 1 = w4 (L.T i) 248 := by
    have b1 : (L.row i).b (val o) 1 = L.s2 i 17 := rfl
    have b2 : (L.row i).b (val o) 2 = L.s2 i 18 := rfl
    have w0 : ∀ k, k < 4 → (L.row i).w (val o) (k+1) = w4 (L.T i) (4*k) := fun k h => by simpa [Tab.src] using ww 0 k (by omega) h
    simp only [Row.gap, b1, b2, w0 0 (by omega), w0 1 (by omega), w0 2 (by omega), w0 3 (by omega)]
    cases u2 : L.s2 i 18
    · cases u1 : L.s2 i 17
      · exact (f_gap H hi (a := 0) (by omega) (f6 u1 u2)).imp .symm .symm
      · exact (f_gap H hi (a := 1) (by omega) u1).imp .symm .symm
    · exact (f_gap H hi (a := 2) (by omega) u2).imp .symm .symm
  have t : finOf (val o) P true ((L.row i).ka (val o) 13) ((L.row i).n (val o) 1) = w4 (L.T i) 240 := (w.fin ..).trans f5.symm
  refine ⟨?_, by rw [g.1, t, w.lt]; exact f7, by rw [g.2, t, w.lt]; exact f8, fun l h s => ?_⟩
  · rw [hc on, w.link, q _ (by omega), out_link, ← f4, Tab.src, if_neg (by omega)]; rfl
  · rw [ps l h, decide_eq_false_iff_not] at s
    have e : o.H (tagQuad l) ((L.row i).q (val o) l) = L.out i l := by
      rw [tagQuad, w.tree, q l (by omega), out_tree i l h, f1, Tab.src, if_pos (by omega)]; split <;> simp only [f2, f3]
    have b3 : (L.row i).b (val o) (2*l+3) = (L.c i l % 2 == 1) := (getD_range _ _ (by omega)).trans (by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show (2*l+3-3)/2 = l by omega])
    have b4 : (L.row i).b (val o) (2*l+4) = (L.c i l / 2 == 1) := (getD_range _ _ (by omega)).trans (by
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show (2*l+4-3)/2 = l by omega])
    have ⟨c4, k⟩ := f_link H hi lv l (by omega)
    rw [e, Row.pick, b3, b4, ← k, ← ww (l+1) _ (by omega) c4]
    generalize L.c i l = c at *
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
theorem nx_eq {i} (h : i + 1 < L.R) : L.nx i = L.T (i+1) := funext fun _ => if_pos h
theorem runs_ok (hP : P.Ok) (w : WiredQuad o L.pk L.Kp finB) (H : L.Holds) : ∀ k i lv pv ky, i + k = L.R →
    (i < L.R → L.on i = true → L.s2 i 26 = false → lv = true ∧ L.ka i = ky ∧ pv = w4 (L.T i) 260) →
    P.ok (runsQuad (val o) P true 13 (w4 L.X 0) lv pv ky ((List.range' i k).map L.row)) = true
  | 0, _, _, _, _, _, _ => rfl
  | k+1, i, lv, pv, ky, r, h => by
    have hi : i < L.R := by omega
    have g : (L.row i).go (val o) 13 = (L.on i && !L.s2 i 26) := rfl
    rw [List.range'_succ, List.map_cons, runsQuad_cons o true 13 hP, g]
    refine ⟨fun t => ?_, row_ok hP w H hi fun on => ?_, runs_ok hP w H k (i+1) _ _ _ (by omega) fun l on s => ?_⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at t
      exact ⟨(h hi t.1 t.2).1, (h hi t.1 t.2).2.1⟩
    · cases s : L.s2 i 26
      · rw [on, (h hi on s).2.2]; exact f_ct H hi ((f_live H hi (on_live on)).2.2.2.2.2.2.2.1 s)
      · rw [on]; exact f_sa H hi s
    · simp only [Tab.on, s, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at on
      exact ⟨on.2.1, on.2.2, nx_eq l ▸ f_prev H hi⟩
/-- a run with id a, once on, reaches its end bit -/
theorem reach (H : L.Holds) {a} (ha : a < 8) : ∀ k i, i + (k+1) = L.R → L.on i = true → tb (L.T i 274) a = true →
    ∃ j, j < L.R ∧ (L.on j && (tb (L.T j 274) a && tb (L.T j 276) a)) = true := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro i r on id
    have hi : i < L.R := by omega
    cases en : tb (L.T i 276) a
    · have n := f_next H hi a
      have lt : i + 1 < L.R := Classical.byContradiction fun c => by simp [Tab.nx, c, tb_zero, id, en] at n
      rw [nx_eq lt, id, en] at n
      have id' : tb (L.T (i+1) 274) a = true := by
        cases s : tb (L.T (i+1) 275) a
        · simpa [s] using n
        · exact (f_st H lt ha s).1
      exact ih (k-1) (by omega) (i+1) (by omega)
        (by simp [Tab.on, on, (f_rid H lt ha id').1, (f_rid H lt ha id').2, (f_rid H hi ha id).1]) id'
    · exact ⟨i, hi, by simp [on, id, en]⟩
theorem started (H : L.Holds) {a} (ha : a < 8) (b : L.be a = true) : ∃ i, i < L.R ∧ tb (L.T i 275) a = true := by
  have e : ∀ n, tb (L.stSum n) a = true → ∃ i, i < n ∧ tb (L.T i 275) a = true := by
    intro n
    induction n with
    | zero => simp [Tab.stSum, tb_zero]
    | succ n ih =>
      rw [Tab.stSum, tb_xor]
      cases s : tb (L.T n 275) a
      · exact fun h => (ih (by simpa using h)).imp fun _ z => ⟨by omega, z.2⟩
      · exact fun _ => ⟨n, by omega, s⟩
  refine e _ (H.sum ▸ ?_)
  have t : ∀ n, n < 8 → ∀ a, a < 8 → tb (eb n) a = decide (n = a) := by decide +kernel
  have : ∀ n, n ≤ 8 → tb (L.beW n) a = decide (a < n) := by
    intro n
    induction n with
    | zero => simp [Tab.beW, tb_zero]
    | succ n ih =>
      intro l
      rw [Tab.beW, tb_xor, ih (by omega)]
      by_cases q : n = a
      · simp [q, b, t a ha a ha]
      · have : (a < n + 1) = (a < n) := propext (by omega)
        cases L.be n <;> simp [t n l a ha, q, tb_zero, this]
  simp [this 8 (Nat.le_refl _), ha]

def Tab.rows (L : Tab) : Rows W4 := (List.range' 0 L.R).map L.row
theorem rows_shape : L.rows.map Row.shape = .replicate L.R (shapeQuad 13 8) :=
  List.eq_replicate_iff.2 ⟨by simp [Tab.rows], fun s m => by
    simp only [Tab.rows, List.mem_map] at m; obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := m; rfl⟩
/-- CHILD => innerQuad, on the port words of the table -/
theorem child_inner (hP : P.Ok) (w : WiredQuad o L.pk L.Kp finB) (H : L.Holds) {ports : Rows W4}
    (h : ∀ y ∈ ports.zipIdx, y.2 < 8 ∧ y.1.w (val o) 0 = w4 L.X (6+6*y.2) ∧ y.1.n (val o) 0 = L.X (10+6*y.2) ∧
      (y.1.b (val o) 0 = true → L.be y.2 = true)) : P.ok (innerQuad (val o) P true 13 (w4 L.X 0) ports L.rows) = true := by
  refine (innerQuad_iff o true 13 hP ..).2 ⟨⟨fun r mr => ?_, runs_ok hP w H _ 0 _ _ _ (by omega) fun _ on s => by simp [Tab.on, s] at on⟩, fun y m => ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 mr
    exact ⟨low_lt _, low_lt _, Nat.lt_of_le_of_lt (by show (_ &&& (0xff : U)).toNat ≤ _; rw [UInt64.toNat_and]; exact Nat.and_le_right) (by decide)⟩
  obtain ⟨a, b, c, d⟩ := h y m
  refine ⟨fun t => ?_, fun r mr e => ?_⟩
  · obtain ⟨i, hi, s⟩ := started H a (d t)
    have ⟨s1, s2⟩ := f_st H hi a s
    obtain ⟨j, hj, e⟩ := reach H a (L.R - i - 1) i (by omega) (by cases i <;> simp [Tab.on, s2, (f_rid H hi a s1).2]) s1
    exact ⟨_, List.mem_map_of_mem (by simpa using hj), (row_ex j a).trans e⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 mr
    have hi : i < L.R := by simpa using hi
    rw [row_ex i a, Bool.and_eq_true, Bool.and_eq_true] at e
    exact ⟨e.1, b ▸ (f_rid H hi a e.2.1).1, c ▸ f_en H hi a e.2.2⟩
/-- with no port in use, idle rows serve any hr (the constant null child) -/
theorem null_inner {W : Type} [DecidableEq W] (o : Ops W) (hP : P.Ok) (cv d m R hr) {ports : Rows W}
    (h : ∀ y ∈ ports, y.b (val o) 0 = false) : P.ok (innerQuad (val o) P cv d hr ports (.replicate R (idleQuad o d m))) = true :=
  (innerQuad_iff o cv d hP ..).2 ⟨⟨fun _ mr => List.eq_of_mem_replicate mr ▸ idleQuad_wid o d m, idleQuad_free o cv d m hP hr R ..⟩, fun y my => ⟨fun t => (by
    rw [h _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 my))] at t; cases t), fun r mr e => by
    rw [List.eq_of_mem_replicate mr, Row.ex, idleQuad_b] at e; cases e⟩⟩

/-- V's rows for one action: pick = some j where nd = 1 -/
def Duty (L : Tab) (o : Ops W4) (hr : W4) (lo0 : Nat) (y : (Bool × W4 × U) × Option Nat) : Prop := match y.2 with
  | none => y.1.1 = true → lo0 ≤ y.1.2.2.toNat
  | some j => j < 8 ∧ w4 L.X 0 = hr ∧ L.be j = true ∧ w4 L.X (6+6*j) = kaOf (val o) true y.1.2.1 ∧
      (y.1.1 = true → (L.X (10+6*j)).toNat ≤ y.1.2.2.toNat)
/-- CHILD + V's rows => the slot's check on rows of the slot's shape -/
theorem child_chk (hP : P.Ok) (w : WiredQuad o L.pk L.Kp finB) (H : L.Holds) (two : Bool) {hr x} (hx : x < 2^62)
    (ys : List ((Bool × W4 × U) × Option Nat)) (l : ys.length = P.C) (D : ∀ y ∈ ys, Duty L o hr (x - two.toNat) y) :
    ∃ rows : Rows W4, rows.map Row.shape = (hQuad P two true 13 8 L.R).shape ∧
      P.ok ((hQuad P two true 13 8 L.R).chk (val o) hr (.ofNat x) (ys.map (·.1)) rows) = true := by
  let pt : Nat → Row W4 U Bool := fun j => ⟨[w4 L.X (6+6*j)], [L.X (10+6*j)], [L.be j && w4 L.X 0 == hr], []⟩
  let pk : (Bool × W4 × U) × Option Nat → Row W4 U Bool := fun y => ⟨[], [], (List.range 8).map fun j => y.1.1 && y.2 == some j, []⟩
  have pz : ∀ y, y ∈ ((List.range 8).map pt).zipIdx ↔ y.2 < 8 ∧ pt y.2 = y.1 := fun y => by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_map]; by_cases h : y.2 < 8
    · rw [List.getElem?_range h]; simp [h]
    · rw [List.getElem?_eq_none (by simpa using h)]; simp [h]
  obtain ⟨rs, s, ok⟩ : ∃ rs : Rows W4, rs.map Row.shape = .replicate L.R (shapeQuad 13 8) ∧
      P.ok (innerQuad (val o) P true 13 hr ((List.range 8).map pt) rs) = true := by
    by_cases e : w4 L.X 0 = hr
    · refine ⟨_, rows_shape, e ▸ child_inner hP w H fun y m => ?_⟩
      obtain ⟨a, b⟩ := (pz y).1 m
      rw [← b]; exact ⟨a, rfl, rfl, fun t => (Bool.and_eq_true_iff.1 t).1⟩
    · refine ⟨_, by simp [idleQuad, Row.shape], null_inner o hP true 13 8 L.R hr fun y m => ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 m
      simp [pt, Row.b, e]
  have l1 : ((List.range 8).map pt).length = 8 := by simp
  refine ⟨(List.range 8).map pt ++ (ys.map pk ++ rs), ?_, ?_⟩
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
end LedgerRules.ChainCircuits.ChildWeights
#print axioms LedgerRules.ChainCircuits.ChildWeights.child_chk
