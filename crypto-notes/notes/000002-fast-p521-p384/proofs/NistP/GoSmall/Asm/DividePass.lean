import NistP.GoSmall.Asm.DivideLanes
import NistP.Cert.Inv.LagScaled
/-! # A pass of the inversion with IFMA -/
namespace NistP.GoSmall.Asm.Divide
open Isa NistP.Inversion NistP.Cert.Inv NistP.Cert.Inv.Neon
set_option exponentiation.threshold 600
set_option maxRecDepth 100000
variable {F : Calls}

/-- From word o on, lane l holds a. -/
def Lane (x : List W) (o l : Nat) (a : Int) : Prop := ∀ k < 12, x.getD (o + 4 * k + l) 0 = limbOf a k
/-- From word o on lies the matrix, raised by 2^48. -/
def Rows (x : List W) (o : Nat) (P : Mat) : Prop := ∀ l < 8, x.getD (o + l) 0 = word ([P.u, P.r, P.u, P.r, P.v, P.q, P.v, P.q].getD l 0 + 2 ^ 48)

/-- F gives the functions of the table. -/
def Gives (F : Calls) : Prop := ∀ i g, table[i]? = some (some g) → ∀ x, F.fn i x = g.eval F x

def upd (F : Calls) (x : List W) (r m : Nat) (i : W) (f : W → W) (l : Nat) : List W :=
  let b := F.fn 12 [x.getD l 0, x.getD (l ^^^ 1) 0, x.getD (r + l) 0, x.getD (r + 4 + l) 0, i]
  F.fn 15 ([x.getD (r + l) 0, x.getD (r + 4 + l) 0, f (b.getD 0 0), b.getD 1 0] ++
    (List.range 12).flatMap fun k => [x.getD (4 * k + l) 0, x.getD (4 * k + (l ^^^ 1)) 0, x.getD (m + 4 * k + l) 0])

theorem raised {u : Int} (h : |u| ≤ 2 ^ 48) : ((word (u + 2 ^ 48)).toNat : Int) = u + 2 ^ 48 ∧ u + 2 ^ 48 < 2 ^ 50 := by
  have := word_toNat (u + 2 ^ 48); rw [abs_le] at h; omega

/-- One lane: a multiple j of μ, in [least, least + 2^48), that clears the low limb if μ·i = −1; and the quotient, if it is exact. -/
theorem upd_spec (G : Gives F) {x r m l i f} {a b μ u v least : Int} (la : Lane x 0 l a) (lb : Lane x 0 (l ^^^ 1) b) (lm : Lane x m l μ)
    (eu : x.getD (r + l) 0 = word (u + 2 ^ 48)) (ev : x.getD (r + 4 + l) 0 = word (v + 2 ^ 48)) (row : |u| + |v| ≤ 2 ^ 48)
    (ha : |a| ≤ 2 ^ 526) (hb : |b| ≤ 2 ^ 526) (hm : 0 ≤ μ ∧ μ ≤ 2 ^ 521) (hl : 0 ≤ least ∧ least ≤ 2 ^ 47)
    (hf : ∀ z, f (word (z % 2 ^ 48)) = word (least + (z - least) % 2 ^ 48)) :
    ∃ j, (least ≤ j ∧ j < least + 2 ^ 48) ∧ ((2 : Int) ^ 48 ∣ μ * i.toNat + 1 → (2 : Int) ^ 48 ∣ u * a + v * b + j * μ) ∧
      ∀ n, 2 ^ 48 * n = u * a + v * b + j * μ → upd F x r m i f l = (List.range 12).map (limbOf n) := by
  have := abs_nonneg u; have := abs_nonneg v
  have hu := raised (u := u) (by omega); have hv := raised (u := v) (by omega)
  have a0 := la 0 (by omega); have b0 := lb 0 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at a0 b0
  set z := ((u + 2 ^ 48) * digit a 0 + (v + 2 ^ 48) * digit b 0) * i.toNat with hz
  refine ⟨least + (z - least) % 2 ^ 48, by omega, fun ⟨w, h⟩ => ?_, fun n hn => ?_⟩
  · have s (x : Int) := Int.emod_add_mul_ediv x (2 ^ 48)
    simp only [digit, Nat.mul_zero, pow_zero, Int.ediv_one] at hz
    exact ⟨u * (a / 2 ^ 48) + v * (b / 2 ^ 48) - a % 2 ^ 48 - b % 2 ^ 48 - (z - least) / 2 ^ 48 * μ + ((u + 2 ^ 48) * (a % 2 ^ 48) + (v + 2 ^ 48) * (b % 2 ^ 48)) * w, by
      linear_combination μ * s (z - least) + μ * hz - u * s a - v * s b + ((u + 2 ^ 48) * (a % 2 ^ 48) + (v + 2 ^ 48) * (b % 2 ^ 48)) * h⟩
  · have e : ((List.range 12).flatMap fun k => [x.getD (4 * k + l) 0, x.getD (4 * k + (l ^^^ 1)) 0, x.getD (m + 4 * k + l) 0]) = laneIn a b μ :=
      List.flatMap_congr fun k hk => by
        have := la k (List.mem_range.1 hk); have := lb k (List.mem_range.1 hk); have := lm k (List.mem_range.1 hk); simp only [Nat.zero_add] at *; simp only [*]
    have j := word_toNat (least + (z - least) % 2 ^ 48)
    have s := update_size (j := 0) (t := least + (z - least) % 2 ^ 48 - 2 ^ 48) (N := 48) (d' := n - μ) hm.1 row ha hb (by rw [abs_le]; omega) (by linear_combination hn)
    rw [upd, e, a0, b0, eu, ev, G 12 _ rfl, begin_spec F hu hv (low_limb (by omega) (by omega)) (low_limb (by omega) (by omega)), G 15 _ rfl]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ← hz, hf]
    exact lane_spec (J := least + (z - least) % 2 ^ 48) (G 13 _ rfl) (G 14 _ rfl) hu hv ⟨j.trans (by omega), by omega⟩ (by omega) (by omega) (by rw [abs_lt]; omega) (by linear_combination hn)
      (by simp only [pow_zero, one_mul, abs_le, abs_lt] at s ⊢; omega)

theorem _root_.NistP.Cert.Inv.Neon.Md.lo {k a b x y} (h : Md k a x) (g : Md k b y) (hk : k ≤ 52) : Md k (Divide.lo a b) (x * y) := by
  have c {w : W} {z} (h : Md k w z) : (2 : Int) ^ k ∣ (w.toNat % 2 ^ 52 : Nat) - z := by
    have := h.low hk (by omega); rwa [Md, c1_toNat _ _ (by omega), pow_zero, Nat.div_one] at this
  have e : ((Divide.lo a b).toNat : Int) = ((a.toNat % 2 ^ 52 : Nat) * (b.toNat % 2 ^ 52 : Nat) : Int) % 2 ^ 52 := by
    simp only [Divide.lo, Op.eval, BitVec.toNat_ofNat]; rw [← Nat.cast_mul]; omega
  rw [Md, e]
  have s := c h; have t := c g
  generalize ((a.toNat % 2 ^ 52 : Nat) : Int) = p, ((b.toNat % 2 ^ 52 : Nat) : Int) = q at s t ⊢
  convert (((pow_dvd_pow 2 hk).trans (Int.dvd_self_sub_emod (x := p * q))).neg_right.add (s.mul_right q)).add (t.mul_left x) using 1; ring

theorem above_spec (a : Int) : Md 24 (c1 (limbOf a 0) 28 36) (a / 2 ^ 24) ∧ Md 48 ((above.eval F [limbOf a 0, limbOf a 1]).getD 0 0) (a / 2 ^ 24) := by
  have e (x y : W) : above.eval F [x, y] = [c1 x 28 36 ||| upW y 20 44] := by kernel_rfl
  have a0 := word_toNat (16 * (a / 2 ^ (48 * 0) % 2 ^ 48)); have a1 := word_toNat (16 * (a / 2 ^ (48 * 1) % 2 ^ 48))
  rw [e, List.getD_cons_zero, Md, Md, BitVec.toNat_or, upW, c1_toNat _ _ (by omega), c2_toNat _ _ _ _ (by omega)]
  change ((limbOf a 0).toNat : Int) = _ at a0; change ((limbOf a 1).toNat : Int) = _ at a1
  generalize (limbOf a 0).toNat = x, (limbOf a 1).toNat = y at *
  rw [show (0 : W).toNat / 2 ^ 0 % 2 ^ 20 + 2 ^ 20 * (y / 2 ^ 0 % 2 ^ 44) = 2 ^ 24 * (y % 2 ^ 44 / 16) by simp; omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem window_spec {u v z a b : Int} {x y : W} (hx : Md 48 x a) (hy : Md 48 y b) : Md 24 ((window.eval F [word u, word v, word z, x, y]).getD 0 0) ((z + (u * a + v * b)) / 2 ^ 24) := by
  have e (u v z : W) : window.eval F [u, v, z, x, y] = [c1 (z + lo u x + lo v y) 24 40] := by kernel_rfl
  have := ((Md.word (k := 48) (by omega) z).add (by omega) ((Md.word (by omega) u).lo hx (by omega))).add (by omega) ((Md.word (by omega) v).lo hy (by omega))
  rw [e, List.getD_cons_zero, Md, c1_toNat _ _ (by omega), ← add_assoc]
  unfold Md at this; omega

theorem entry_spec {a b c d : Int} (ha : |a| ≤ 2 ^ 24) (hb : |b| ≤ 2 ^ 24) (hc : |c| ≤ 2 ^ 24) (hd : |d| ≤ 2 ^ 24) :
    entry.eval F [word a, word b, word c, word d] = [word (b * a + d * c + 2 ^ 48)] := by
  have e (a b c d : W) : entry.eval F [a, b, c, d] = [word (a.sval 32 * b.sval 32) + word (c.sval 32 * d.sval 32) + word (2 ^ 48)] := by kernel_rfl
  have s {z : Int} (h : |z| ≤ 2 ^ 24) : W.sval (word z) 32 = z := by have := word_toNat z; rw [abs_le] at h; simp only [W.sval]; split <;> omega
  rw [e, s ha, s hb, s hc, s hd, word_add, word_add, mul_comm a, mul_comm c]

/-- The first 56 words hold f, g, d, e and the matrix that waits after i passes. -/
def Holds (M c X : Int) (i : Nat) (y : List W) : Prop := ∃ f g d e P, Lane y 0 0 f ∧ Lane y 0 1 g ∧ Lane y 0 2 d ∧ Lane y 0 3 e ∧ Rows y 48 P ∧
  Waits periodThree M c X 48 48 i f g d e P ∧ (|f| ≤ M ∧ |g| ≤ M) ∧ (g = 0 → (after periodThree M X 48 i).g = 0)
/-- And the other four the words for the steps. -/
def At (M c X : Int) (i : Nat) (y : List W) : Prop := Holds M c X i y ∧ y.getD 56 0 = wordF (after periodThree M X 48 i).f ∧ y.getD 57 0 = wordG (after periodThree M X 48 i).g ∧
  ∃ s w, Counts (y.getD 58 0) s ∧ y.getD 59 0 = word (-w) ∧ |s| ≤ 64 ∧ Shadow 63 w s (after periodThree M X 48 i).y
/-- From word o on: the modulus in the lanes of d and e. -/
def Modulus (x : List W) (o : Nat) (M : Int) : Prop := Lane x o 0 0 ∧ Lane x o 1 0 ∧ Lane x o 2 M ∧ Lane x o 3 M

theorem lanes_get {Y : Nat → List W} {n : Nat → Int} (h : ∀ l < 4, Y l = (List.range 12).map (limbOf (n l))) (r : List W) {l} (hl : l < 4) :
    Lane (((List.range 48).map fun i => (Y (i % 4)).getD (i / 4) 0) ++ r) 0 l (n l) := fun k hk => by
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
    show (0 + 4 * k + l) % 4 = l by omega, show (0 + 4 * k + l) / 4 = k by omega, h l hl]
  simp [hk]

theorem pass_spec (G : Gives F) {M c X : Int} {i : Nat} {x : List W} (hM : M % 2 = 1 ∧ M ≤ 2 ^ 521) (hX : 0 ≤ X ∧ X ≤ M) (hi : i < 30) (h : At M c X i x) (hm : Modulus x 60 M)
    (inv : ∀ l < 4, (2 : Int) ^ 48 ∣ M * (x.getD (108 + l) 0).toNat + 1) : At M c X (i + 1) (pass.eval F x) := by
  have e : pass.eval F x =
      let Y := fun l => upd F x 48 60 (x.getD (108 + l) 0) id l
      let y := fun i => (Y (i % 4)).getD (i / 4) 0
      let a := fun n => (F.fn 16 [x.getD 56 0, x.getD 57 0, x.getD 58 0, c1 (y 0) 28 36, c1 (y 1) 28 36]).getD n 0
      let f := (F.fn 9 [y 0, y 4]).getD 0 0; let g := (F.fn 9 [y 1, y 5]).getD 0 0
      let b := fun n => (F.fn 16 [a 0, a 1, a 2, (F.fn 10 [a 3, a 4, a 5, f, g]).getD 0 0, (F.fn 10 [a 6, a 7, a 8, f, g]).getD 0 0]).getD n 0
      let c := fun n => (F.fn 4 [b 2, x.getD 59 0]).getD n 0
      let t := fun i j k l => (F.fn 11 [a i, b j, a k, b l]).getD 0 0
      (List.range 48).map y ++ [t 3 3 6 4, t 4 6 7 7, t 3 3 6 4, t 4 6 7 7, t 4 3 7 4, t 3 6 6 7, t 4 3 7 4, t 3 6 6 7, b 0, b 1, c 0, c 1] := by kernel_rfl
  obtain ⟨⟨f, g, d, e', P, lf, lg, ld, le, rows, W, ⟨bf, bg⟩, -⟩, wf, wg, s, w, cs, cw, bs, sh⟩ := h
  have M0 : 0 ≤ M := by omega
  have i30 : (i : Int) < 30 := by exact_mod_cast hi
  have big {z : Int} (h : |z| ≤ (i + 2) * M) : |z| ≤ 2 ^ 526 := h.trans (by nlinarith)
  have same (z : Int) : id (word (z % 2 ^ 48)) = word (0 + (z - 0) % 2 ^ 48) := by simp
  obtain ⟨r1, r2⟩ := W.rows
  obtain ⟨_, -, -, y0⟩ := upd_spec G (r := 48) (i := x.getD (108 + 0) 0) lf lg hm.1 (rows 0 (by omega)) (rows 4 (by omega)) r1 (by omega) (by omega) (by omega) (by omega) same
  obtain ⟨_, -, -, y1⟩ := upd_spec G (r := 48) (i := x.getD (108 + 1) 0) lg lf hm.2.1 (rows 1 (by omega)) (rows 5 (by omega)) (add_comm |P.q| _ ▸ r2) (by omega) (by omega) (by omega) (by omega) same
  obtain ⟨j, bj, dj, y2⟩ := upd_spec G (r := 48) (i := x.getD (108 + 2) 0) ld le hm.2.2.1 (rows 2 (by omega)) (rows 6 (by omega)) r1 (big W.sd) (big W.se) (by omega) (by omega) same
  obtain ⟨k, bk, dk, y3⟩ := upd_spec G (r := 48) (i := x.getD (108 + 3) 0) le ld hm.2.2.2 (rows 3 (by omega)) (rows 7 (by omega)) (add_comm |P.q| _ ▸ r2) (big W.se) (big W.sd) (by omega) (by omega) same
  obtain ⟨d', hd⟩ := dj (inv 2 (by omega)); obtain ⟨e'', he⟩ := dk (inv 3 (by omega))
  have W' := W.pass hM.1 M0 le_rfl (j := j) (k := k) (by rw [abs_le]; omega) (by rw [abs_le]; omega) hd.symm (by rw [← he]; simp; ring)
  have z := after_zero (r := periodThree) (M := M) (X := X) (n := 48) (i := i)
  have bb := after_le (r := periodThree) (n := 48) (i := i) hM.1 hX.1 hX.2
  have by' := after_y (r := periodThree) (M := M) (X := X) (n := 48) (i := i + 1)
  have od := after_odd (r := periodThree) (X := X) (n := 48) (i := i) hM.1
  unfold At Holds
  rw [after_succ] at z by' ⊢
  rw [show 48 * i = 3 * (16 * i) by omega, periodThree_drop] at W' z by' ⊢
  replace y0 := y0 _ (by rw [W.row_f]; simp); replace y1 := y1 _ (by rw [W.row_g]; simp; ring)
  replace y2 := y2 _ hd.symm; replace y3 := y3 _ he.symm
  generalize after periodThree M X 48 i = S at *
  obtain ⟨Y, Ff, Gg⟩ := S
  have off : ∀ k, (periodThree k).off = false := fun k => by unfold periodThree; split <;> rfl
  obtain ⟨t1, t2, t3, t4, t5⟩ := sh.run periodThree off Ff Gg (3 * 16) (by rw [periodThree_incs]; norm_num)
  rw [periodThree_incs] at t4 t5
  have H : Words F := ⟨fun j hj => by interval_cases j <;> exact G _ _ rfl, G 3 _ rfl, G 5 _ rfl, G 6 _ rfl, G 7 _ rfl⟩
  obtain ⟨y', g1, c1'⟩ := H.group (G 8 _ rfl) (s := ⟨s, Ff, Gg⟩) od (by dsimp only; omega) cs (above_spec (F := F) Ff).1 (above_spec (F := F) Gg).1
  have sp := run_split periodThree (State.low 24 ⟨s, Ff, Gg⟩) (State.low_odd ⟨s, Ff, Gg⟩ od (by omega)) 24 (Ff / 2 ^ 24) (Gg / 2 ^ 24)
  rw [(mat_low periodThree ⟨s, Ff, Gg⟩ od 24).1, show (⟨_, _, _⟩ : State) = ⟨s, Ff, Gg⟩ by simp only [State.low, State.mk.injEq, true_and]; omega] at sp
  have y24 := periodThree_y_abs_le ⟨s, Ff, Gg⟩ 8
  obtain ⟨y'', g2, c2'⟩ := H.group (G 8 _ rfl) (s := Inversion.run periodThree ⟨s, Ff, Gg⟩ 24) (run_odd _ ⟨s, Ff, Gg⟩ od _) (by simp only [Nat.reduceMul] at y24; omega) c1'
    (by rw [sp]; exact window_spec (F := F) (above_spec (F := F) Ff).2 (above_spec (F := F) Gg).2) (by rw [sp]; exact window_spec (F := F) (above_spec (F := F) Ff).2 (above_spec (F := F) Gg).2)
  have two : Inversion.run periodThree (Inversion.run periodThree ⟨s, Ff, Gg⟩ 24) 24 = Inversion.run periodThree ⟨s, Ff, Gg⟩ 48 := by
    rw [show 48 = 3 * 8 + 24 from rfl, run_add, periodThree_drop]
  have mm : mat periodThree ⟨s, Ff, Gg⟩ 48 = (mat periodThree (Inversion.run periodThree ⟨s, Ff, Gg⟩ 24) 24).mul (mat periodThree ⟨s, Ff, Gg⟩ 24) := by
    rw [show 48 = 3 * 8 + 24 from rfl, mat_add, periodThree_drop]
  rw [two] at g2 c2'
  obtain ⟨y3', s', w', g3, c3, b3, sh'⟩ := Byte.clamp_rep F c2' t4 (by norm_num) (by simp only [Nat.reduceMul] at t5; omega)
    (by simp only [Nat.reduceMul]; push_cast at by'; omega)
  have ⟨p1, p2⟩ := mat_rowsLe periodThree ⟨s, Ff, Gg⟩ 24
  have ⟨q1, q2⟩ := mat_rowsLe periodThree (Inversion.run periodThree ⟨s, Ff, Gg⟩ 24) 24
  simp only [Nat.reduceMul] at t1 t2 t3 sh'
  rw [← t3, mm] at W'
  generalize mat periodThree (Inversion.run periodThree ⟨s, Ff, Gg⟩ 24) 24 = B, mat periodThree ⟨s, Ff, Gg⟩ 24 = A at *
  have n (z : Int) := abs_nonneg z
  have l := fun r l hl => lanes_get (Y := fun l => upd F x 48 60 (x.getD (108 + l) 0) id l) (n := ([Ff, Gg, d', e''].getD · 0)) (fun l hl => by interval_cases l <;> assumption) r (l := l) hl
  have k0 (z) : ((List.range 12).map (limbOf z)).getD 0 0 = limbOf z 0 := by simp
  have k1 (z) : ((List.range 12).map (limbOf z)).getD 1 0 = limbOf z 1 := by simp
  rw [e]
  simp only [Nat.reduceMod, Nat.reduceDiv, y0, y1, wf, wg, cw, G 16 group rfl, G 9 above rfl, G 10 window rfl, G 4 Byte.clamp rfl, G 11 entry rfl, k0, k1,
    g1, g2, g3, List.getD_cons_zero, List.getD_cons_succ]
  rw [entry_spec (by linarith [n A.v]) (by linarith [n B.v]) (by linarith [n A.r]) (by linarith [n B.u]), entry_spec (by linarith [n A.u]) (by linarith [n B.r]) (by linarith [n A.q]) (by linarith [n B.q]),
    entry_spec (by linarith [n A.u]) (by linarith [n B.v]) (by linarith [n A.q]) (by linarith [n B.u]), entry_spec (by linarith [n A.v]) (by linarith [n B.r]) (by linarith [n A.r]) (by linarith [n B.q])]
  have tl (y : Nat → Isa.W) (r : List Isa.W) (k : Nat) : ((List.range 48).map y ++ r).getD (48 + k) 0 = r.getD k 0 := by
    rw [List.getD_append_right _ _ _ _ (by simp)]; simp
  generalize Inversion.run periodThree ⟨s, Ff, Gg⟩ 48 = T, Inversion.run periodThree ⟨Y, Ff, Gg⟩ 48 = T' at *
  refine ⟨⟨_, _, _, _, _, l _ 0 (by omega), l _ 1 (by omega), l _ 2 (by omega), l _ 3 (by omega), fun j hj => ?_, W', bb, z⟩, (tl _ _ 8).trans (congrArg wordF t1),
    (tl _ _ 9).trans (congrArg wordG t2), s', w', (tl _ _ 10).symm ▸ c3, tl _ _ 11, b3, sh'⟩
  rw [tl]
  interval_cases j <;> simp [Mat.times, Mat.mul]

theorem lane_pad {x : List W} {o l n a} (h : o + 48 ≤ n) (hl : l < 4) : Lane (pad n x) o l a ↔ Lane x o l a :=
  forall₂_congr fun k hk => by rw [pad_getD _ (by omega)]

end NistP.GoSmall.Asm.Divide
