import NistP.GoSmall.Asm.PlanesFits
import NistP.GoSmall.Asm.PlanesCalls
/-! # From the turns on residues to the tasks double and steps -/
namespace NistP.GoSmall.Asm.Planes
open Isa Trace Trace.Planes Turns

theorem grid_get {α} {L : ℕ} (f : ℕ → ℕ → α) : ∀ n, ((List.range n).flatMap fun i => (List.range L).map (f i)).length = L * n ∧
    ∀ i < n, ∀ k < L, ((List.range n).flatMap fun i => (List.range L).map (f i))[L * i + k]? = some (f i k)
  | 0 => ⟨rfl, nofun⟩
  | n + 1 => by
    obtain ⟨l, h⟩ := grid_get (L := L) f n
    rw [List.range_succ, List.flatMap_append]
    refine ⟨by simp only [List.length_append, l]; simp [Nat.mul_succ], fun i hi k hk => ?_⟩
    by_cases e : i < n
    · have : L * (i + 1) ≤ L * n := Nat.mul_le_mul_left _ e
      rw [List.getElem?_append_left (by rw [l]; rw [Nat.mul_succ] at this; omega), h i e k hk]
    · obtain rfl : i = n := by omega
      rw [List.getElem?_append_right (by rw [l]; omega), l]; simp [hk]

theorem pick_group {z : List W} {L i} {g : ℕ → W} (h : ∀ k < L, z.getD (L * i + k) 0 = g k) : pick z (group L i) = (List.range L).map g := by
  rw [group, pick, List.range'_eq_map_range, List.map_map]; exact List.map_congr_left fun k hk => h k (List.mem_range.1 hk)
theorem el_cells {L i c} (m : ℕ → W) : (el L i c).cells.map m = (List.range L).map fun k => m (1032 * k + i) := by simp [el, inPlanes]
theorem below {L i n k : ℕ} (h : i < n) (hk : k < L) : L * i + k < L * n := by have : L * (i + 1) ≤ L * n := Nat.mul_le_mul_left _ h; rw [Nat.mul_succ] at this; omega

theorem Els.congr {α In L z z' l} {vs : List α} (h : Els In L z l vs) (e : ∀ x ∈ l, ∀ k < L, z'.getD (L * x.1 + k) 0 = z.getD (L * x.1 + k) 0) : Els In L z' l vs := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (by rwa [pick_group (e _ (.head _)), ← pick_group fun _ _ => rfl]) (ih fun x m => e x (.tail _ m))
theorem left_get {a r : List W} {i} (h : i < a.length) : (a ++ r).getD i 0 = a.getD i 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

variable {nD L e r : ℕ} {ps cs : List ℕ} {ms u sn} {m m' : ℕ → W} {steps : Bool} {d : ℕ} {args : List ℕ}
local notation "Λ" => loop nD L steps e r ps ms cs u sn

theorem cell0 (i) : (Λ).cell nD (d :: args) 1 (.cell (nD + 1 + 0) i) = d + i := by
  simp [Loop.cell, Loop.pane, loop, windows, Pane.at]

theorem start_el {x : List W} (h : ∀ j pl, (Λ).start[j]? = some pl → Loop.isCell pl → x.getD j 0 = m ((Λ).cell nD (d :: args) 1 pl)) {i} (hi : i < if steps then 20 else 8) (c) :
    pick x (group L i) = (el L (d + i) c).cells.map m := by
  rw [el_cells]
  refine pick_group fun k hk => (h _ (.cell (nD + 1 + 0) (1032 * k + (0 + i))) ?_ rfl).trans (by rw [cell0]; congr 1; omega)
  have := grid_get (L := L) (fun i k => Place.cell (nD + 1 + 0) (1032 * k + (0 + i))) (if steps then 20 else 8)
  exact (List.getElem?_append_left (this.1 ▸ below hi hk)).trans (this.2 i hi k hk)

theorem final_el {st : List W} {a b c first n} (f : (Λ).final = cells nD L 0 first n) (l : L * (first + n) ≤ st.length)
    (h : (Λ).final.map (m' ∘ (Λ).cell nD (d :: args) 1) = pick (a :: b :: st ++ [c]) (List.range' (2 + L * first) (Λ).final.length)) {i} (hi : i < n) (k) :
    (el L (d + (first + i)) k).cells.map m' = pick st (group L (first + i)) := by
  rw [el_cells]
  refine (pick_group fun k hk => ?_).symm
  have g := grid_get (L := L) (fun i k => Place.cell (nD + 1 + 0) (1032 * k + (first + i))) n
  have := congrArg (·[L * i + k]?) h
  have lt := below hi hk
  rw [f] at this
  simp only [cells, List.getElem?_map, g.2 i hi k hk, g.1, pick, List.getElem?_range' lt, Option.map_some, Function.comp, cell0, Option.some.injEq, Nat.one_mul] at this
  rw [show 2 + L * first + (L * i + k) = L * (first + i) + k + 1 + 1 by rw [Nat.mul_add]; omega, List.cons_append, List.cons_append, List.getD_cons_succ, List.getD_cons_succ,
    left_get (by rw [Nat.mul_add] at l ⊢; omega)] at this
  rw [← this]; congr 1; omega

theorem state_length (h : cs.length = L) : (Λ).state.length = L * ((if steps then 20 else 8) + 4) := by
  simp only [loop, cells, List.length_append, (grid_get _ _).1]; cases steps <;> simp [h, List.range_succ] <;> ring

variable {p : ℕ} {V : Vector} {In : ℕ → List W → ZMod p → Prop} {F : Calls}

def Ends (first n : ℕ) (x y : List W) : Prop := y = pick x (List.range' (2 + first) n)

theorem down {σ : Type} {P : List W → σ → Prop} {f : ℕ → List W → List W → Prop} {g : ℕ → σ → σ} {G : ℕ → σ → σ} (G0 : ∀ s, G 0 s = s) (G1 : ∀ j s, G (j + 1) s = G j (g j s)) :
    ∀ n a b s, (∀ j < n, ∀ a b s, P a s → f (j + 1) a b → P b (g j s)) → Down f n a b → P a s → P b (G n s)
  | 0, _, _, s, _, h, k => by cases h; rwa [G0]
  | n + 1, _, _, s, t, ⟨c, h, r⟩, k => G1 n s ▸ down G0 G1 n c _ _ (fun j hj => t j (by omega)) r (t n (by omega) _ _ _ k h)

theorem does_double {start ds c0 c1 c2 c3} (hV : V.task = task L) (hc : cs.length = L) (iff : ∀ {c x v}, c ∈ [16, 17, 18] → (V.Holds p c x v ↔ In c x v)) (out : ∀ c ∈ [c0, c1, c2, c3], ∀ x v, In c x v → In 18 x v)
    (enter : ∀ {z0 z1 s η t H}, Moves F (12 * L) start z0 z1 → Els In L z0 [(4, 17), (5, 17), (6, 17), (7, 17)] [s, η, t, H] → Els In L z1 [(4, c0), (5, c1), (6, c2), (7, c3)] [s, η, t, H])
    (turn : ∀ {z0 y s η t H}, Goes F (12 * L) ds z0 y → Els In L z0 [(4, c0), (5, c1), (6, c2), (7, c3)] [s, η, t, H] →
      let q := (ring p).double ((ring p).plane s η t H); Els In L y [(4, c0), (5, c1), (6, c2), (7, c3)] [q.σ, q.η, q.t, q.w + q.σ])
    (h : let T := loop nD L false e r ps ms cs u sn; T.Rel nD args (Part F 0 T.state.length start) (ds.map (Part F 2 T.state.length)) (Ends (4 * L) T.final.length) m m') : V.Does p "double" args m m' := by
  intro known T hT ν src _
  rw [hV] at hT
  obtain ⟨d, n, pace, rfl, -, -, -, rfl⟩ := task_double hT
  obtain ⟨x, y, st, a, b, c, l, cell, first, D, last⟩ := h
  have len : (loop nD L false e r ps ms cs u sn).state.length = 12 * L := (state_length hc).trans (by simp [Nat.mul_comm])
  rw [len] at first D
  have s (i) (hi : i < 8) (k : el L (d + i) 17 ∈ [el L (d + 4) 17, el L (d + 5) 17, el L (d + 6) 17, el L (d + 7) 17]) : In 17 (pick (x ++ []) (group L i)) (ν (el L (d + i) 17)) := by
    rw [List.append_nil, start_el cell hi 17]; exact (iff (by decide)).1 (src _ (List.mem_append_left _ k))
  have e0 := enter (first [] x [] rfl (l.trans len) (by simp)) (.cons (s 4 (by decide) (by simp)) (.cons (s 5 (by decide) (by simp)) (.cons (s 6 (by decide) (by simp)) (.cons (s 7 (by decide) (by simp)) .nil))))
  have back (q : Plane (ZMod p)) (k : q.e = q.w - q.t) : (ring p).plane q.σ q.η q.t (q.w + q.σ) = q := by cases q; simp_all [SmallBase.Ops.plane, ring]
  have := down (P := fun a (q : Plane (ZMod p)) => a.length = 12 * L ∧ q.e = q.w - q.t ∧ Els In L (a ++ []) [(4, c0), (5, c1), (6, c2), (7, c3)] [q.σ, q.η, q.t, q.w + q.σ])
    (g := fun _ => (ring p).double) (G := (ring p).doubles) (fun _ => rfl) (fun _ _ => rfl) n _ _ ((ring p).plane _ _ _ _)
    (fun j _ a b q k t => have := goes_of ds k.1 t; ⟨this.2, rfl, back q k.2.1 ▸ turn this.1 k.2.2⟩) D ⟨by simp [fit], rfl, by simpa [SmallBase.Ops.plane, ring] using e0⟩
  rw [List.append_nil] at this
  obtain ⟨ls, -, _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, -⟩⟩⟩⟩⟩ := this
  have f (i) (hi : i < 4) := final_el (steps := false) (first := 4) (n := 4) rfl (by omega) (Nat.mul_comm L 4 ▸ last) hi 18
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons]
  exact ⟨(iff (c := 18) (by decide)).2 (f 0 (by decide) ▸ out _ (by simp) _ _ h0), (iff (c := 18) (by decide)).2 (f 1 (by decide) ▸ out _ (by simp) _ _ h1), (iff (c := 18) (by decide)).2 (f 2 (by decide) ▸ out _ (by simp) _ _ h2),
    (iff (c := 18) (by decide)).2 (f 3 (by decide) ▸ out _ (by simp) _ _ h3), nofun⟩

theorem does_steps {ds c0 c1 c2 c3 c4} (hV : V.task = task L) (hc : cs.length = L) (iff : ∀ {c x v}, c ∈ [16, 17, 18] → (V.Holds p c x v ↔ In c x v))
    (up : ∀ c ∈ [c0, c1, c2, c3, c4], ∀ x v, In 17 x v → In c x v) (out : ∀ c ∈ [(c0, 17), (c1, 17), (c2, 16), (c3, 17), (c4, 17)], ∀ x v, In c.1 x v → In c.2 x v)
    (turn : ∀ {z0 y z e X w b v x n m}, Goes F (24 * L) ds z0 y → Els In L z0 [(15, c0), (16, c1), (17, c2), (18, c3), (19, c4), (24, 17), (25, 17), (26, 16), (27, 16)] [z, e, X, w, b, v, x, n, m] →
      let q := (ring p).turn ⟨z, e, X, w, b⟩ m (x, n) v; Els In L y [(15, c0), (16, c1), (17, c2), (18, c3), (19, c4)] [q.z, q.e, q.X, q.w, q.b])
    (h : let T := loop nD L true e r ps ms cs u sn; T.Rel nD args (Part F 0 T.state.length ([], List.range (24 * L))) (ds.map (Part F 2 T.state.length)) (Ends (15 * L) T.final.length) m m') : V.Does p "steps" args m m' := by
  intro known T hT ν src _
  rw [hV] at hT
  obtain ⟨d, a, b, n, pace, rfl, c, rfl⟩ := task_steps hT
  obtain ⟨x, y, st, a', b', c', l, cell, first, D, last⟩ := h
  have len : (loop nD L true e r ps ms cs u sn).state.length = 24 * L := (state_length hc).trans (by simp [Nat.mul_comm])
  rw [len] at first D
  replace src (y) (k) := src y (List.mem_append_left _ k)
  have mv := first [] x [] rfl (l.trans len) (by simp)
  have s (i c) (hi : i < 20) (k : el L (d + i) 17 ∈ [el L (d + 15) 17, el L (d + 16) 17, el L (d + 17) 17, el L (d + 18) 17, el L (d + 19) 17]) (hc : c ∈ [c0, c1, c2, c3, c4]) :
      In c (pick (fit (24 * L) y) (group L i)) (ν (el L (d + i) 17)) := by
    have : pick (fit (24 * L) y ++ []) (group L i) = pick (x ++ []) (group L i) := List.map_congr_left fun j hj => mv.2 j (.inl (by
      simp only [group, List.mem_range'_1, List.mem_range] at hj ⊢; nlinarith))
    rw [List.append_nil, List.append_nil] at this
    rw [this, start_el cell hi 17]; exact up c hc _ _ ((iff (by decide)).1 (src _ (List.mem_append_left _ (List.mem_append_left _ k))))
  have := down (P := fun a (q : SmallBase.Turn (ZMod p)) => a.length = 24 * L ∧ Els In L a [(15, c0), (16, c1), (17, c2), (18, c3), (19, c4)] [q.z, q.e, q.X, q.w, q.b])
    (G := Chain.steps (ring p) (fun j => ν (el L (a - 1 + j) 17)) fun j => ν (el L (b + j) 16)) (fun _ => rfl) (fun _ _ => rfl) n _ _ ⟨_, _, _, _, _⟩ (fun j hj z z' q k t => by
      obtain ⟨g, lz⟩ := goes_of ds k.1 t
      have col (w i o cl) (hw : w = 2 ∧ i < 2 ∧ o = a - 1 + j + i ∨ w = 3 ∧ i < 2 ∧ o = b + j + i) :
          pick (z ++ (loop nD L true e r ps ms cs u sn).cols.map (m ∘ (loop nD L true e r ps ms cs u sn).cell nD [d, a, b, n, pace] (j + 1))) (group L (24 + (2 * (w - 2) + i))) = (el L o cl).cells.map m := by
        rw [el_cells]
        refine pick_group fun k' hk => ?_
        have g2 := grid_get (L := L) (fun i k => Place.cell (nD + 1 + 2) (1032 * k + (0 + i))) 2
        have g3 := grid_get (L := L) (fun i k => Place.cell (nD + 1 + 3) (1032 * k + (0 + i))) 3
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [k.1]; nlinarith), k.1, List.getElem?_map, show (loop nD L true e r ps ms cs u sn).cols = cells nD L 2 0 2 ++ cells nD L 3 0 3 from rfl, cells, cells]
        rcases hw with ⟨rfl, hi, rfl⟩ | ⟨rfl, hi, rfl⟩
        · rw [show L * (24 + (2 * (2 - 2) + i)) + k' - 24 * L = L * i + k' by simp only [Nat.mul_add]; omega, List.getElem?_append_left (g2.1 ▸ below hi hk), g2.2 i hi k' hk]
          simp only [Option.map_some, Option.getD_some, Function.comp, Loop.cell, Loop.pane, loop, windows, if_true, show nD + 1 + 2 - nD - 1 = 2 by omega, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Pane.at]
          congr 1; omega
        · rw [List.getElem?_append_right (by rw [g2.1]; simp only [Nat.mul_add]; omega), g2.1, show L * (24 + (2 * (3 - 2) + i)) + k' - 24 * L - L * 2 = L * i + k' by simp only [Nat.mul_add]; omega, g3.2 i (by omega) k' hk]
          simp only [Option.map_some, Option.getD_some, Function.comp, Loop.cell, Loop.pane, loop, windows, if_true, show nD + 1 + 3 - nD - 1 = 3 by omega, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, Pane.at]
          congr 1; omega
      have hx (i) (hi : i < n + 1) := (iff (c := 17) (by decide)).1 (src (el L (a - 1 + i) 17) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hi)))))
      have hy (i) (hi : i < n + 1) := (iff (c := 16) (by decide)).1 (src (el L (b + i) 16) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hi))))
      have inside (w : List W) (lw : w.length = 24 * L) (cols) : ∀ x ∈ [(15, c0), (16, c1), (17, c2), (18, c3), (19, c4)], ∀ k < L, (w ++ cols).getD (L * x.1 + k) 0 = w.getD (L * x.1 + k) 0 := fun x hx k hk =>
        left_get (by rw [lw, Nat.mul_comm 24]; exact below (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp) hk)
      have := turn g (List.rel_append (k.2.congr (inside z k.1 _)) (.cons (col 2 0 (a - 1 + j) 17 (by simp) ▸ hx j (by omega)) (.cons (col 2 1 _ 17 (.inl ⟨rfl, by decide, (Nat.add_assoc ..).symm⟩) ▸ hx (j + 1) (by omega))
        (.cons (col 3 0 (b + j) 16 (by simp) ▸ hy j (by omega)) (.cons (col 3 1 _ 16 (.inr ⟨rfl, by decide, (Nat.add_assoc ..).symm⟩) ▸ hy (j + 1) (by omega)) .nil)))))
      exact ⟨lz, this.congr fun x hx k hk => (inside z' lz _ x hx k hk).symm⟩) D
    ⟨by simp [fit], .cons (s 15 _ (by decide) (by simp) (by simp)) (.cons (s 16 _ (by decide) (by simp) (by simp)) (.cons (s 17 _ (by decide) (by simp) (by simp)) (.cons (s 18 _ (by decide) (by simp) (by simp)) (.cons (s 19 _ (by decide) (by simp) (by simp)) .nil))))⟩
  obtain ⟨ls, _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, -⟩⟩⟩⟩⟩⟩ := this
  have f (i) (hi : i < 5) := final_el (steps := true) (first := 15) (n := 5) rfl (by omega) (Nat.mul_comm L 15 ▸ last) hi
  have same : ∀ k s, k ≤ n → ∀ l : List (ZMod p), (∀ j ≤ n, l.getD (5 + j) 0 = ν (el L (a - 1 + j) 17) ∧ l.getD (6 + n + j) 0 = ν (el L (b + j) 16)) →
      Chain.steps (ring p) (fun j => l.getD (5 + j) 0) (fun j => l.getD (6 + n + j) 0) k s = Chain.steps (ring p) (fun j => ν (el L (a - 1 + j) 17)) (fun j => ν (el L (b + j) 16)) k s := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ => rfl
    | succ k ih => intro s hk l h; simp only [Chain.steps, (h k (by omega)).1, (h k (by omega)).2, (h (k + 1) hk).1, (h (k + 1) hk).2]; exact ih _ (by omega) l h
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, Elem.value, Trace.Chain.run]
  rw [show (ring p).zero = 0 from rfl, same n _ le_rfl _ fun j hj => by
    constructor
    · rw [List.map_append, List.map_append, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]; simp [Nat.lt_succ_of_le hj]
    · rw [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]; simp [show 6 + n + j - (n + 1 + 1 + 1 + 1 + 1 + 1) = j by omega, Nat.lt_succ_of_le hj]]
  exact ⟨(iff (c := 17) (by decide)).2 (f 0 (by decide) 17 ▸ out (_, _) (by simp) _ _ h0), (iff (c := 17) (by decide)).2 (f 1 (by decide) 17 ▸ out (_, _) (by simp) _ _ h1), (iff (c := 16) (by decide)).2 (f 2 (by decide) 16 ▸ out (_, _) (by simp) _ _ h2),
    (iff (c := 17) (by decide)).2 (f 3 (by decide) 17 ▸ out (_, _) (by simp) _ _ h3), (iff (c := 17) (by decide)).2 (f 4 (by decide) 17 ▸ out (_, _) (by simp) _ _ h4), nofun⟩

theorem ends {f : Fn} {first n} (h : (f.outs == (List.range' (2 + first) n).map .n && decide (2 + first + n ≤ f.nIn)) = true) (x) : Ends first n x (f.eval F x) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [Ends, Fn.eval, h.1, List.map_map]
  exact List.map_congr_left fun i hi => f.nodes_in F x i (by have := List.mem_range'_1.1 hi; omega)

end NistP.GoSmall.Asm.Planes
