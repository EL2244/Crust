import NistP.GoSmall.Asm.PairsNames
import NistP.GoSmall.Asm.PairsFits
/-! # From the turns on elements to the tasks double and step -/
namespace NistP.GoSmall.Asm.Pairs
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Trace Turns

theorem down {f} (I : ℕ → List W → Prop) : ∀ (n : ℕ) {a b}, (∀ r a c, r < n → I (r + 1) a → f (r + 1) a c → I r c) → I n a → Down f n a b → I 0 b
  | 0, _, _, _, i, rfl => i
  | n + 1, _, _, h, i, ⟨c, x, y⟩ => down I n (fun r a c l => h r a c (l.trans n.lt_succ_self)) (h n _ c n.lt_succ_self i x) y

theorem el_elems {k b n i} (g : Place → W) (hi : i < n) : el k ((elems k b n).map g) i = (List.range k).map fun j => g (.cell b (1032 * j + i)) :=
  List.map_congr_left fun j hj => by
    obtain ⟨a, c, d⟩ := place hi (List.mem_range.1 hj)
    rw [elems, List.map_map, getD_range_map _ _ _ _ a]; simp only [Function.comp, c, d]
theorem el_left {k n i} {a : List W} (c) (l : a.length = k * n) (hi : i < n) : el k (a ++ c) i = el k a i :=
  List.map_congr_left fun j hj => List.getD_append _ _ _ _ (l ▸ (place hi (List.mem_range.1 hj)).1)
theorem el_right {k n} {a : List W} (c i) (l : a.length = k * n) : el k (a ++ c) (n + i) = el k c i :=
  List.map_congr_left fun j _ => by rw [List.getD_append_right _ _ _ _ (by rw [l, Nat.mul_add]; omega), l]; congr 1; rw [Nat.mul_add]; omega
theorem length_elems (k b n) : (elems k b n).length = k * n := by simp [elems]
theorem cells_el (k i c) (m : ℕ → W) : (Trace.Pairs.el k i c).cells.map m = (List.range k).map fun j => m (1032 * j + i) := by simp [Trace.Pairs.el, inPlanes]

theorem same_eval (F n x) : (same n).eval F x = Turns.fit n x := by
  simp only [Fn.eval, Turns.fit]; rw [show (same n).outs = (List.range n).map .n from rfl, List.map_map]
  exact List.map_congr_left fun i hi => (same n).nodes_in F x i (List.mem_range.1 hi)
theorem behind_eval (F) {n a b c} {x : List W} (l : x.length = n) : (behind n).eval F (a :: b :: x ++ [c]) = x := by
  simp only [Fn.eval]; rw [show (behind n).outs = (List.range' 2 n).map .n from rfl, List.map_map]
  refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range', Function.comp, Atom.eval]
  rw [(behind n).nodes_in F _ _ (by simp [behind]; omega), Nat.one_mul, Nat.add_comm]
  simp [List.getElem?_append_left h2, h2]

theorem task_eq (big) : (pairs big).task = Trace.Pairs.task (planesOf big) := by cases big <;> rfl

variable {env : Env} {q : Program} {big : Bool} {p : ℕ} {t : List (Option Fn)} {x : Found} {Hs : List Half} {label : String}
local notation "k" => planesOf big

/-- The state at the start, the turns, and the state at the end. -/
theorem performs (hl : Loaded env q) {step unit} (frame : x.frame q label k step) (len : Hs.length = x.parts.length) (parts : ∀ i H, Hs[i]? = some H → x.part q k step t i H)
    (fits : ∀ args T, (pairs big).task unit (fun _ => 0) args = some T → (x.loop q k step).Fits q.data.length (12 * 1032) args T ∧ args.getD (x.loop q k step).count 0 ≤ 1032)
    (does : ∀ args (m m' : ℕ → W), let L := x.loop q k step; let at' (m : ℕ → W) (r) := m ∘ L.cell q.data.length args r
      Down (fun r a b => a.length = k * (sizes step).1 → b.length = k * (sizes step).1 ∧ ∀ i < (sizes step).2, el k (b ++ L.cols.map (at' m r)) i = Hs.foldl (Half.on (calls t) k) (el k (a ++ L.cols.map (at' m r))) i)
        (args.getD L.count 0) (L.state.map (at' m 1)) (L.state.map (at' m' 1)) → (pairs big).Does p unit args m m') :
    Performs env q label { a64 := false, guard := true, below := 24 } (pairs big) p unit := by
  have k0 : 0 < k := by cases big <;> decide
  simp only [Found.frame, Bool.and_eq_true, beq_iff_eq] at frame
  obtain ⟨⟨⟨⟨⟨e, fine⟩, heads⟩, first⟩, again⟩, last⟩ := frame
  have sl : (x.loop q k step).state.length = k * (sizes step).1 := by cases step <;> exact length_elems ..
  obtain ⟨T, h⟩ := turns_sound hl fine (F := noCalls) nofun heads (.of first (.nil _)) (gs := Hs.map (Half.Does t k (sizes step).1)) (by rw [List.length_map]; exact len)
    (fun j g hj => by obtain ⟨H, a, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ hj); exact Found.relates (parts j H a) k0 _) again last (g := fun a b => b = (behind _).eval noCalls a)
    fun f a y => sameFn_sound (.nil _) a y
  refine ⟨_, e, T, fun args tk w s u a E => ?_⟩
  obtain ⟨n, s', r, b, ⟨y, z, st, _, _, _, ly, hy, rfl, D, fin⟩, c⟩ := h _ args tk w s u (fits _ _ a).1 (fits _ _ a).2 E
  refine ⟨n, s', r, b, does args _ _ ?_, c⟩
  have fine (H) (hH : H ∈ Hs) : H.fine (sizes step).1 (sizes step).2 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hH
    have := parts i _ (List.getElem?_eq_getElem hi)
    simp only [Found.part, Bool.and_eq_true] at this; exact this.1.1
  have y0 : Turns.fit (x.loop q k step).state.length ((same (x.loop q k step).state.length).eval noCalls y) = (x.loop q k step).state.map (word s.mem w ∘ (x.loop q k step).cell q.data.length args 1) := by
    rw [same_eval]
    refine List.ext_getElem (by simp [Turns.fit]) fun i h1 h2 => ?_
    have h3 : i < (x.loop q k step).state.length := by simpa using h2
    simp only [Turns.fit, List.getElem_map, List.getElem_range, getD_range_map _ _ _ _ h3]
    refine hy i _ (List.getElem?_eq_getElem h3) ?_
    obtain ⟨j, -, e⟩ := List.mem_map.1 (List.getElem_mem h3)
    rw [← e]; rfl
  rw [y0, sl] at D
  have ls : st.length = k * (sizes step).1 := down (fun _ a => a.length = k * (sizes step).1) _ (fun r a c _ l h => (through Hs a c _ fine l h fun _ _ => rfl).1) (by simpa using sl) D
  rw [behind_eval _ (ls.trans sl.symm)] at fin
  rw [show List.map _ (x.loop q k step).state = st from fin]
  clear ls fin y0
  generalize List.map _ (x.loop q k step).state = a at D ⊢
  generalize args.getD _ 0 = n at D ⊢
  induction n generalizing a with
  | zero => exact D
  | succ n ih => obtain ⟨c, u, v⟩ := D; exact ⟨c, fun l => through Hs a c _ fine l u fun _ _ => rfl, ih c v⟩

local notation "R" => Trace.ring p
local notation "F" c => Fit big p (Pairs.range big c)

theorem double_plane (P : Plane (ZMod p)) : let q := (R).double P; (R).plane q.σ q.η q.t (q.w + q.σ) = q := by
  simp [SmallBase.Ops.double, SmallBase.Ops.plane, Trace.ring]

theorem double_performs (hl : Loaded env q) (frame : x.frame q label k false) (len : Hs.length = x.parts.length) (parts : ∀ i H, Hs[i]? = some H → x.part q k false t i H)
    (turn : ∀ (E : ℕ → List W) {s eta u H : ZMod p}, (F 17) (E 4) s → (F 17) (E 5) eta → (F 17) (E 6) u → (F 17) (E 7) H →
      let q := (R).double ((R).plane s eta u H); let E := Hs.foldl (Half.on (calls t) k) E; (F 17) (E 4) q.σ ∧ (F 17) (E 5) q.η ∧ (F 17) (E 6) q.t ∧ (F 17) (E 7) (q.w + q.σ)) :
    Performs env q label { a64 := false, guard := true, below := 24 } (pairs big) p "double" := by
  refine performs hl frame len parts (fun args T h => fits_double (by cases big <;> decide) (task_eq big ▸ h)) ?_
  intro args m m' L at' D known T h ν src _
  rw [task_eq] at h
  unfold Trace.Pairs.task at h
  split at h <;> (try simp only [String.reduceEq, false_and, if_false, reduceCtorEq] at h)
  rename_i d n
  split at h <;> cases h
  have cell (m : ℕ → W) (i c) (hi : i < 4) : el k (L.state.map (at' m 1)) (4 + i) = (Trace.Pairs.el k (d + 4 + i) c).cells.map m := by
    rw [cells_el]; refine (el_elems (n := 8) _ (by omega)).trans (List.map_congr_left fun j _ => ?_)
    simp [at', L, Loop.cell, Loop.pane, Found.loop, loop, Pane.at]; congr 1; omega
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, Elem.srcs, List.forall_mem_cons,
    Elem.value, Trace.Chain.run, List.getD_cons_zero, List.getD_cons_succ, holds_iff, Nat.zero_add, Nat.reduceAdd] at src ⊢
  obtain ⟨h0, h1, h2, h3, -⟩ := src
  generalize ν _ = v0, ν _ = v1, ν _ = v2, ν _ = v3 at *
  obtain ⟨-, s, eta, u, H, a0, a1, a2, a3, e⟩ := down (fun r a => a.length = k * 8 ∧ ∃ s eta u H, (F 17) (el k a 4) s ∧ (F 17) (el k a 5) eta ∧ (F 17) (el k a 6) u ∧ (F 17) (el k a 7) H ∧
      (R).doubles r ((R).plane s eta u H) = (R).doubles n ((R).plane v0 v1 v2 v3)) n (fun r a c _ ⟨l, s, eta, u, H, a0, a1, a2, a3, e⟩ h => by
    obtain ⟨lc, h⟩ := h l
    simp only [show L.cols = [] from rfl, List.map_nil, List.append_nil] at h
    have := turn _ a0 a1 a2 a3
    simp only [← h 4 (by decide), ← h 5 (by decide), ← h 6 (by decide), ← h 7 (by decide)] at this
    exact ⟨lc, _, _, _, _, this.1, this.2.1, this.2.2.1, this.2.2.2, by rw [double_plane]; exact e⟩)
    ⟨(List.length_map _).trans (length_elems ..), _, _, _, _, cell m 0 17 (by decide) ▸ h0, cell m 1 17 (by decide) ▸ h1, cell m 2 17 (by decide) ▸ h2, cell m 3 17 (by decide) ▸ h3, rfl⟩ D
  rw [← e]
  exact ⟨cell m' 0 17 (by decide) ▸ a0, cell m' 1 17 (by decide) ▸ a1, cell m' 2 17 (by decide) ▸ a2, cell m' 3 17 (by decide) ▸ (show (F 17) _ (H - s + s) by rwa [sub_add_cancel]), nofun⟩

theorem step_performs (hl : Loaded env q) (frame : x.frame q label k true) (len : Hs.length = x.parts.length) (parts : ∀ i H, Hs[i]? = some H → x.part q k true t i H)
    (turn : ∀ (E : ℕ → List W) {z e X w b v x n m : ZMod p}, (F 16) (E 15) z → (F 16) (E 16) e → (F 19) (E 17) X → (F 19) (E 18) w → (F 17) (E 19) b →
      (F 16) (E 20) v → (F 16) (E 21) x → (F 16) (E 22) n → (F 16) (E 23) m →
      let q := (R).turn ⟨z, e, X, w, b⟩ m (x, n) v; let E := Hs.foldl (Half.on (calls t) k) E; (F 16) (E 15) q.z ∧ (F 16) (E 16) q.e ∧ (F 19) (E 17) q.X ∧ (F 19) (E 18) q.w ∧ (F 17) (E 19) q.b) :
    Performs env q label { a64 := false, guard := true, below := 24 } (pairs big) p "step" := by
  refine performs hl frame len parts (fun args T h => fits_step (by cases big <;> decide) (by cases big <;> decide) (task_eq big ▸ h)) ?_
  intro args m m' L at' D known T h ν src _
  rw [task_eq] at h
  unfold Trace.Pairs.task at h
  split at h <;> (try simp only [String.reduceEq, false_and, if_false, reduceCtorEq] at h)
  rename_i d a b n
  split at h <;> cases h
  rename_i c
  have cell (m : ℕ → W) (i c) (hi : i < 20) : el k (L.state.map (at' m 1)) i = (Trace.Pairs.el k (d + i) c).cells.map m := by
    rw [cells_el]; refine (el_elems _ hi).trans (List.map_congr_left fun j _ => ?_)
    simp [at', L, Loop.cell, Loop.pane, Found.loop, loop, Pane.at]; congr 1; omega
  have col (r i) (hi : i < 2) (s : List W) (l : s.length = k * 20) : el k (s ++ L.cols.map (at' m (r + 1))) (20 + i) = (Trace.Pairs.el k (a - 1 + (r + i)) 16).cells.map m ∧
      el k (s ++ L.cols.map (at' m (r + 1))) (20 + (2 + i)) = (Trace.Pairs.el k (b + (r + i)) 16).cells.map m := by
    rw [el_right _ _ l, el_right _ _ l, show L.cols = elems k _ 2 ++ elems k _ 2 from rfl, List.map_append, el_left _ (by simpa using length_elems ..) hi, el_right _ _ (by simpa using length_elems ..),
      el_elems _ hi, el_elems _ hi, cells_el, cells_el]
    constructor <;> refine List.map_congr_left fun j _ => ?_ <;> simp [at', L, Loop.cell, Loop.pane, Found.loop, loop, Pane.at] <;> congr 1 <;> omega
  generalize hi : (_ ++ _ ++ _ : List Trace.Src) = ins at src ⊢
  replace src (y) (hy : y ∈ ins) : (F y.cls) (y.cells.map m) (ν y) := holds_iff.1 (src y (by simp [Elem.srcs, hy]))
  have gx (j) (hj : j ≤ n) : (ins.map ν).getD (5 + j) (R).zero = ν (Trace.Pairs.el k (a - 1 + j) 16) ∧ (ins.map ν).getD (6 + n + j) (R).zero = ν (Trace.Pairs.el k (b + j) 16) := by
    subst hi
    simp only [List.map_append, List.map_map]
    rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    rw [getD_range_map _ _ _ _ (by omega), getD_range_map _ _ _ _ (by omega)]
    constructor <;> simp only [Function.comp] <;> congr 3 <;> omega
  have hx (j) (hj : j ≤ n) : (F 16) ((Trace.Pairs.el k (a - 1 + j) 16).cells.map m) ((ins.map ν).getD (5 + j) (R).zero) ∧ (F 16) ((Trace.Pairs.el k (b + j) 16).cells.map m) ((ins.map ν).getD (6 + n + j) (R).zero) := by
    rw [(gx j hj).1, (gx j hj).2]
    exact ⟨src _ (hi ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (by omega))))), src _ (hi ▸ List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (by omega))))⟩
  have st (i c j) (h : ins[j]? = some (Trace.Pairs.el k (d + i) c)) (l : i < 20) : (F c) (el k (L.state.map (at' m 1)) i) ((ins.map ν).getD j (R).zero) := by
    rw [cell m i c l, List.getD_eq_getElem?_getD, List.getElem?_map, h]; exact src _ (List.mem_of_getElem? h)
  simp only [List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, Elem.value, Trace.Chain.run, List.getD_cons_zero, List.getD_cons_succ, holds_iff, Nat.zero_add, Nat.reduceAdd]
  generalize hg : Trace.Chain.steps _ _ _ _ _ = goal
  obtain ⟨-, s, a0, a1, a2, a3, a4, rfl⟩ := down (fun r y => y.length = k * 20 ∧ ∃ s : SmallBase.Turn (ZMod p), (F 16) (el k y 15) s.z ∧ (F 16) (el k y 16) s.e ∧ (F 19) (el k y 17) s.X ∧ (F 19) (el k y 18) s.w ∧ (F 17) (el k y 19) s.b ∧
      Trace.Chain.steps (R) (fun j => (ins.map ν).getD (5 + j) (R).zero) (fun j => (ins.map ν).getD (6 + n + j) (R).zero) r s = goal) n (fun r y c lt ⟨l, s, a0, a1, a2, a3, a4, e⟩ h => by
    obtain ⟨lc, h⟩ := h l
    have := turn (el k (y ++ L.cols.map (at' m (r + 1)))) (el_left _ l (show 15 < 20 by decide) ▸ a0) (el_left _ l (show 16 < 20 by decide) ▸ a1) (el_left _ l (show 17 < 20 by decide) ▸ a2) (el_left _ l (show 18 < 20 by decide) ▸ a3) (el_left _ l (show 19 < 20 by decide) ▸ a4)
      ((col r 0 (by decide) y l).1 ▸ (hx r lt.le).1) ((col r 1 (by decide) y l).1 ▸ (hx (r + 1) lt).1) ((col r 0 (by decide) y l).2 ▸ (hx r lt.le).2) ((col r 1 (by decide) y l).2 ▸ (hx (r + 1) lt).2)
    simp only [← h 15 (by decide), ← h 16 (by decide), ← h 17 (by decide), ← h 18 (by decide), ← h 19 (by decide), el_left _ lc (show 15 < 20 by decide), el_left _ lc (show 16 < 20 by decide),
      el_left _ lc (show 17 < 20 by decide), el_left _ lc (show 18 < 20 by decide), el_left _ lc (show 19 < 20 by decide)] at this
    exact ⟨lc, _, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, e⟩)
    ⟨(List.length_map _).trans (length_elems ..), ⟨_, _, _, _, _⟩, st 15 16 0 (hi ▸ rfl) (by decide), st 16 16 1 (hi ▸ rfl) (by decide), st 17 19 2 (hi ▸ rfl) (by decide), st 18 19 3 (hi ▸ rfl) (by decide), st 19 17 4 (hi ▸ rfl) (by decide), hg⟩ D
  exact ⟨cell m' 15 16 (by decide) ▸ a0, cell m' 16 16 (by decide) ▸ a1, cell m' 17 19 (by decide) ▸ a2, cell m' 18 19 (by decide) ▸ a3, cell m' 19 17 (by decide) ▸ a4, nofun⟩

end NistP.GoSmall.Asm.Pairs
