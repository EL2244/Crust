import RecursiveGate.WholeMessages
import RecursiveVerifier.HashLayerRounds
import RecursiveVerifier.KeyedHashStep
/-! If the primitives give entries of a log Ms of whole messages, the layer gives runs and acceptance in any layout of the keyed hash step. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveGate
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep
open TowerProofs (IOP Log)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek ptE σ wd)
attribute [local irreducible] Wp
/-- cl: the cell of the call that a handle names; Hv: the handle is sound; TI k t j w s: s stands for the first j pairs w of a root message of t pairs under the key k -/
structure Hp.Ok (P : Hp) (ρ : Env) (B : ℕ → Cu → Prop) (Ms : Log Wi Cell) where
  cl : P.Hd → Cell
  Hv : P.Hd → Prop
  TI : Leaf.D Tm → ℕ → ℕ → List K → P.Tp → Prop
  kh : ∀ k m, 4 < m.length ∧ m.length ≤ 128 → Wp ρ B (P.kh k m) fun y => Hv y.2 ∧ (cl y.2 0).lo = D4 ρ y.1 ∧ ∃ z, Ms (z, cl y.2) ∧ ms z = vk ρ m ∧ z.1 = D4 ρ k
  xo : ∀ {h}, Hv h → ∀ j hi, 0 < j ∧ j < 256 → Wp ρ B (P.xo h j hi) fun y => vk ρ y = (cl h (.ofNat _ j)).lo.l ++ if hi then (cl h (.ofNat _ j)).hi.l else []
  lf : ∀ k m, 0 < m.length ∧ m.length ≤ 256 → Wp ρ B (P.lf k m) fun y => ∃ e, Ms e ∧ dg e = D4 ρ y ∧ ms e.1 = vk ρ m ∧ e.1.1 = D4 ρ k
  nd : ∀ k u {b c}, b.v ρ = RowChecker.bitK c → Wp ρ B (P.nd k u b) fun y => ∃ e, Ms e ∧ dg e = D4 ρ y ∧ w4 (ms e.1) (4 * c.toNat) = D4 ρ u
  t0 : ∀ k t, TI k t 0 [] P.t0
  tp : ∀ {k t j w s} u {b c}, TI k t j w s → j < t ∧ t ≤ 256 → b.v ρ = RowChecker.bitK c → Wp ρ B (P.tp k j t s u b) fun y => ∃ p : List K, p.length = 8 ∧ w4 p (4 * c.toNat) = D4 ρ u ∧ TI k t (j + 1) (w ++ p) y
  te : ∀ {k t w s}, TI k t t w s → 0 < t ∧ t ≤ 256 → w.length = 8 * t → Wp ρ B (P.te k t s) fun y => ∃ e, Ms e ∧ dg e = D4 ρ y ∧ ms e.1 = w
variable {P : Hp} {ρ : Env} {B : ℕ → Cu → Prop} {Ms : Log Wi Cell} (O : P.Ok ρ B Ms) (N : WholeMessageStep.Lay) (x : N.X) {α : Type}
namespace Hp.Ok
/-- the run so far: words and coin cell of each segment -/
def hist (t : Tw P) : List (List K × Cell) := t.hs.map fun y => (vk ρ y.1, O.cl y.2.2)
def Inv (t : Tw P) : Prop := (D4 ρ t.k0 = N.key → N.Run Ms x t.n (O.hist t) (D4 ρ t.st)) ∧ ∀ y ∈ t.hs, O.Hv y.2.2 ∧ (O.cl y.2.2 0).lo = D4 ρ y.2.1
def Co (t : Tw P) (c : Cell) : Prop := c = O.cl t.h ∧ (c 0).lo = D4 ρ t.st
def St (t : Tw P) (m : List K) (f : Bool) (u : Tw P) : Prop := (O.Inv N x u ∧ O.Hv u.h) ∧ O.Co u (O.cl u.h) ∧ u.k0 = t.k0 ∧ O.hist u = O.hist t ++ [(m, O.cl u.h)] ∧
  ∃ z o, wds (z :: o) = m ∧ w4 (ms z) 4 = .of (m.getD · 0) 0 ∧ N.Seg Ms x t.n (D4 ρ t.st) (z :: o) (O.cl u.h) ∧ u.n = t.n + (z :: o).length ∧ N.cm x (u.n - 1) = f
/-- from t the verifier p accepts; its segments lead to the history of e -/
def Kp (e t : Tw P) (rs : List Wi) (p : Pg α) (a : α) : Prop := ∃ o G, N.Ex Ms x p t.n (D4 ρ t.st) o (wds o) rs false G a ∧ O.hist t ++ G = O.hist e ∧ e.k0 = t.k0
/-- places from the root message down to leaf X -/
def rte (d X : ℕ) : List ℕ := (8 * (X / 2 ^ d) + 4 * (X.testBit (d - 1)).toNat) :: (R (d - 1) fun h => 4 * (X.testBit h).toNat).reverse
variable {N x}
theorem wp_abL : ∀ c (t : Tw P) (m : List Tm), 124 * c < m.length ∧ m.length ≤ 124 * (c + 1) → (t.n = 0 → ∀ z, (ms z).drop 4 = (vk ρ m).take 124 → N.hd z = x) → Wp ρ B (abL (N.en x) (c + 1) t m) fun u =>
    O.Hv u.h ∧ (O.cl u.h 0).lo = D4 ρ u.st ∧ u.k0 = t.k0 ∧ u.n = t.n + (c + 1) ∧ ∃ z o, wds (z :: o) = vk ρ m ∧ ms z = (D4 ρ t.st).l ++ (vk ρ m).take 124 ∧ N.Seg Ms x t.n (D4 ρ t.st) (z :: o) (O.cl u.h) ∧ o.length = c := by
  intro c; induction c with
  | zero =>
    intro t m l h; unfold abL
    wp wp_need _ with -, e
    wp O.kh _ _ (by simp [Leaf.D.l]; omega) with y, ⟨a, b, z, c, d, -⟩
    have d : ms z = (D4 ρ t.st).l ++ (vk ρ m).take 124 := by rw [d, vk, map_append, map_take]; rfl
    have q : (ms z).drop 4 = (vk ρ m).take 124 := by rw [d]; rfl
    exact .pure ⟨a, b, rfl, rfl, z, [], by rw [wds, flatMap_singleton, q, take_of_length_le (by simp [vk]; omega)], d, .last ⟨by rw [d]; rfl, fun n => h n z q⟩ (by simpa using e) c, rfl⟩
  | succ n ih =>
    intro t m l h; unfold abL
    wp wp_need _ with -, e
    wp O.kh _ _ (by simp [Leaf.D.l]; omega) with y, ⟨a, b, z, c, d, -⟩
    have d : ms z = (D4 ρ t.st).l ++ (vk ρ m).take 124 := by rw [d, vk, map_append, map_take]; rfl
    have q : (ms z).drop 4 = (vk ρ m).take 124 := by rw [d]; rfl
    refine (ih _ _ (by simp; omega) fun h => (Nat.succ_ne_zero _ h).elim).mono fun u ⟨u1, u2, u3, u4, z', o, u5, _, u7, u8⟩ => ⟨u1, u2, u3, by rw [u4]; dsimp only; omega, z, z' :: o, ?_, d, .more ⟨by rw [d]; rfl, fun n => h n z q⟩ (by simpa using e) c (b ▸ u7), congrArg (· + 1) u8⟩
    rw [wds, flatMap_cons, ← wds, u5, q, vk, vk, map_drop, take_append_drop]
theorem wp_abW {z0} (hz : ∀ m z, (∀ t ∈ z0 m, t.v ρ = 0) → (ms z).drop 4 = (vk ρ m).take 124 → N.hd z = x) {t} (i : O.Inv N x t) (m f) : Wp ρ B (abW (N.en x) (N.cm x) z0 t m f) (O.St N x t (vk ρ m) f) := by
  unfold abW
  wp wp_need _ with -, e
  wp wp_zeros _ with -, h
  simp only [decide_eq_true_eq] at e
  obtain ⟨c, q⟩ : ∃ c, (m.length + 123) / 124 = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos e.1).symm⟩
  rw [q] at e ⊢
  wp O.wp_abL c t m (by omega) (fun n z => hz m z (by rwa [if_pos n] at h)) with u, ⟨u1, u2, u3, u4, z, o, u5, u6, u7, u8⟩
  have hh : O.hist { u with hs := t.hs ++ [(m, u.st, u.h)] } = O.hist t ++ [(vk ρ m, O.cl u.h)] := map_append
  have ln : u.n = t.n + (z :: o).length := by rw [u4, length_cons, u8]
  refine .pure ⟨⟨⟨fun k => ?_, fun y v => (mem_append.1 v).elim (i.2 y) fun v => by rw [mem_singleton.1 v]; exact ⟨u1, u2⟩⟩, u1⟩, ⟨rfl, u2⟩, u3, hh, z, o, u5, ?_, u7, ln, u4 ▸ e.2⟩
  · rw [hh, ← u5]; exact ln ▸ u2 ▸ (i.1 (u3 ▸ k)).snoc u7
  · rw [u6]; simp [w4, TowerProofs.Rows.D.of, TowerProofs.Rows.D.l, getD]
theorem flat_get (k) : ∀ (y : List (List K)) j, (∀ i < y.length, (y.getD i []).length = k + 1) → j < (k + 1) * y.length → y.flatten.getD j 0 = (y.getD (j / (k + 1)) []).getD (j % (k + 1)) 0
  | [], _, _, h => nomatch h
  | b :: y, j, h, u => by
    have hb : b.length = k + 1 := h 0 (by simp)
    rw [flatten_cons]
    by_cases q : j < k + 1
    · rw [getD_append _ _ _ _ (hb ▸ q), Nat.div_eq_of_lt q, Nat.mod_eq_of_lt q]; rfl
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + (k + 1) := ⟨j - (k + 1), by omega⟩
      rw [getD_append_right _ _ _ _ (by omega), hb, Nat.add_sub_cancel, Nat.add_div_right _ (by omega), Nat.add_mod_right]
      exact flat_get k y _ (fun i l => h (i + 1) (by simpa)) (by rw [length_cons, Nat.mul_succ] at u; omega)
theorem wp_sqW {t : Tw P} (i : O.Hv t.h) (n hi) : Wp ρ B (sqW t n hi) fun u => ∀ c, O.Co t c → ∀ j < 4 + (if hi then 8 else 4) * n, (gk u j).v ρ = if hi then cw c j else wd c (8 * (j / 4) + j % 4) := by
  unfold sqW
  wp wp_need _ with -, l
  simp only [decide_eq_true_eq] at l
  wp wp_mr n fun j m => O.xo i (j + 1) hi (by omega) with y, ⟨y1, y2⟩
  refine .pure fun c g j m => ?_
  rw [← g.1] at y2
  rw [v_gk, vk, map_append, show map (·.v ρ) t.st.l = (c 0).lo.l from congrArg TowerProofs.Rows.D.l g.2.symm, cw]
  by_cases q : j < 4
  · rw [getD_append _ _ _ _ q, if_pos q]; interval_cases j <;> cases hi <;> rfl
  obtain ⟨j, rfl⟩ : ∃ i, j = 4 + i := ⟨j - 4, by omega⟩
  have e : ∀ i < n, (map (vk ρ) y).getD i [] = vk ρ (y.getD i []) := fun i _ => getD_map y [] (vk ρ)
  rw [getD_append_right _ _ _ _ (Nat.le_add_right 4 j), show 4 + j - (c 0).lo.l.length = j from Nat.add_sub_cancel_left .., if_neg q, map_flatten]
  cases hi <;> simp only [Bool.false_eq_true, if_true, if_false, append_nil] at m y2 ⊢
  · erw [flat_get 3 (map (vk ρ) y) j (fun i l => by rw [length_map, y1] at l; rw [e i l, y2 [] i l]; rfl) (by rw [length_map]; omega), e _ (by omega), y2 [] _ (by omega)]
    rw [TowerProofs.HiddenFolds.wd, show (8 * ((4 + j) / 4) + (4 + j) % 4) / 8 = j / 4 + 1 by omega]
    show _ = getD _ ((8 * ((4 + j) / 4) + (4 + j) % 4) % 8) _
    rw [show (8 * ((4 + j) / 4) + (4 + j) % 4) % 8 = j % 4 by omega]; exact (getD_append _ _ _ _ (show j % 4 < 4 by omega)).symm
  · erw [flat_get 7 (map (vk ρ) y) j (fun i l => by rw [length_map, y1] at l; rw [e i l, y2 [] i l]; rfl) (by rw [length_map]; omega), e _ (by omega), y2 [] _ (by omega)]
    rw [TowerProofs.HiddenFolds.wd, show (4 + j + 4) / 8 = j / 8 + 1 by omega]
    show _ = getD _ ((4 + j + 4) % 8) _
    rw [show (4 + j + 4) % 8 = j % 8 by omega]
include O in
theorem wp_ndW {km y d ws u} {X : ℕ} (hy : ∀ i < d, (gk y i).v ρ = RowChecker.bitK (X.testBit i)) (p : Pa Ms [] ws (D4 ρ u)) : ∀ h < d, Wp ρ B (ndW P km y h u) fun v => Pa Ms (R h fun h => 4 * (X.testBit h).toNat).reverse ws (D4 ρ v)
  | 0, _ => .pure p
  | h + 1, e => (wp_ndW hy p h (by omega)).bind fun v q => (O.nd _ _ (hy h (by omega))).mono fun _ ⟨z, a, b, c⟩ => by
    have := Bool.toNat_le (X.testBit h)
    rw [← b, R_add, reverse_append]; exact .cons (o := 4 * (X.testBit h).toNat) a (by omega) (c ▸ q)
theorem w4_app {w p q : List K} {j o} (l : w.length = 8 * j) (h : p.length = 8) (b : o ≤ 4) : w4 (w ++ p ++ q) (8 * j + o) = w4 p o := by
  have e : ∀ i < 8, (w ++ p ++ q).getD (8 * j + i) 0 = p.getD i 0 := fun i a => by rw [append_assoc, getD_append_right _ _ _ _ (by omega), l, Nat.add_sub_cancel_left, getD_append _ _ _ _ (by omega)]
  simp only [w4, TowerProofs.Rows.D.of, Nat.add_assoc]; rw [e, e, e, e] <;> omega
theorem wp_qsW {km l d t W m b f} {Q : ℕ → List K → α → Prop} {X : ℕ → ℕ} (d0 : 0 < d ∧ t ≤ 256 ∧ W < 128) (hb : ∀ j < t, X j / 2 ^ d = j ∧ X j < 2 ^ 24 ∧ ∀ i < d, (gk b (j * d + i)).v ρ = RowChecker.bitK ((X j).testBit i))
    (hf : ∀ c p y, c.length = W → (vk ρ p).map ek = R m (σ^[·] (ptE y)) → Wp ρ B (f c p) (Q y (vk ρ c))) : ∀ n j c w, j + n = t → w.length = 8 * j → O.TI (km 31) t j w c → Wp ρ B (qsW P km l d t W m b f n j c) fun A =>
    A.1.length = n ∧ ∃ v, O.TI (km 31) t t (w ++ v) A.2 ∧ v.length = 8 * n ∧ ∀ i < n, ∃ ws, Pa Ms (rte d (X (j + i))).tail ws (w4 (w ++ v) (rte d (X (j + i))).head!) ∧ ∀ y, Q (X (j + i)) (ws.take W) (A.1.getD i y)
  | 0, _, _, _, e, _, h => .pure ⟨rfl, [], by subst e; rwa [append_nil], rfl, nofun⟩
  | n + 1, j, c, w, e, lw, h => by
    have jt : j < t := by omega
    have hy : ∀ i < d, (gk (R d fun i => gk b (j * d + i)) i).v ρ = RowChecker.bitK ((X j).testBit i) := fun i u => by rw [gk, get_R, if_pos u]; exact (hb j jt).2.2 i u
    unfold qsW
    generalize R d (fun i => gk b (j * d + i)) = y at hy ⊢
    wp wp_news _ with v, lv
    wp O.lf _ _ (by simp; omega) with u0, ⟨z, z1, z2, z3, -⟩
    wp O.wp_ndW hy (z2 ▸ Pa.nil z1) _ (by omega) with u1, p1
    wp O.tp _ h ⟨jt, d0.2.1⟩ (hy _ (by omega)) with u, ⟨p, a1, a2, a3⟩
    wp hf v _ (X j) lv (by simp only [vk, R, map_map]; exact map_congr_left fun i _ => pt_eq' hy (hb j jt).1 (hb j jt).2.1) with a, q
    wp wp_qsW d0 hb hf n (j + 1) u _ (by omega) (by rw [length_append]; omega) a3 with A, ⟨A1, r, A2, A3, A4⟩
    refine .pure ⟨congrArg (· + 1) A1, p ++ r, append_assoc .. ▸ A2, by rw [length_append]; omega, fun i l => ?_⟩
    rw [← append_assoc]
    cases i with
    | zero =>
      have := Bool.toNat_le ((X j).testBit (d - 1))
      refine ⟨ms z.1, ?_, fun _ => by rw [z3, vk, map_append, take_left' ((length_map _).trans lv)]; exact q⟩
      rw [Nat.add_zero, rte, head!_cons, (hb j jt).1, w4_app lw a1 (by omega), a2]; exact p1
    | succ i => have := A4 i (by omega); rwa [Nat.add_right_comm j 1 i] at this
theorem wp_opnW {l d tt W gr m root z} {t : Tw P} {f : List Tm → List Tm → M α} {Q : ℕ → List K → α → Prop} (lv : N.rt x l = rte d ∧ N.nw x l = W) (i : O.Hv t.h) (rt : w4 (ms z) 4 = D4 ρ root)
    (hf : ∀ c p y, c.length = W → (vk ρ p).map ek = R m (σ^[·] (ptE y)) → Wp ρ B (f c p) (Q y (vk ρ c))) : Wp ρ B (opnW t l d tt gr W m root f) fun A =>
    ∃ Xf, ∃ (X : ℕ → ℕ) (cs : ℕ → List K), (∀ c, O.Co t c → qc gr tt d c = some (Xf, ev ρ A.2)) ∧ (∀ j, (ps _ _ Xf j : ℕ) = X j ∧ N.Opn Ms x l z (X j) (cs j)) ∧ A.1.length = tt ∧ ∀ y, ∀ j < tt, Q (X j) (cs j) (A.1.getD j y) := by
  unfold opnW
  wp wp_need _ with -, nd
  simp only [decide_eq_true_eq] at nd
  wp O.wp_sqW i _ true with u, hu
  wp wp_mr _ fun i _ => wp_bits (gk u i) (lo := if i = 0 then gr else 0) (by split <;> omega) with b, ⟨b1, b2⟩
  let bw := fun p => ((gk u (p / 64)).v ρ).getLsbD (p % 64)
  let Xf : Fin tt → Fin (2 ^ d) := fun j => ⟨Nat.ofBits fun i : Fin d => bw (gr + j * d + i), Nat.ofBits_lt_two_pow _⟩
  let X := fun j => 2 ^ d * j + Nat.ofBits fun i : Fin d => bw (gr + j * d + i)
  have bd : ∀ j < tt, ∀ i < d, gr + (j * d + i) < 64 * ((gr + tt * d + 63) / 64) := fun j a i c => by have := Nat.mul_le_mul_right d a; rw [Nat.succ_mul] at this; omega
  have hX : ∀ j, X j / 2 ^ d = j := fun j => by rw [Nat.mul_add_div (Nat.two_pow_pos d), Nat.div_eq_of_lt (Nat.ofBits_lt_two_pow _)]; rfl
  wp O.wp_qsW (X := X) (by omega) (fun j a => ⟨hX j, lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 ((hX j).symm ▸ a)) nd.2.2.1, fun i c => by
    rw [flat_bits (fun i => (gk u i).v ρ) _ b 0 (.inl rfl) nd.2.1.le b1 (fun i a => by simpa using (b2 [] i a).1) _ (bd j a i c), Nat.testBit_two_pow_mul_add _ (Nat.ofBits_lt_two_pow _), if_pos c, Nat.testBit_ofBits_lt _ _ c, Nat.zero_add, ← Nat.add_assoc]⟩)
    hf _ 0 _ [] (by omega) rfl (O.t0 ..) with A, ⟨A1, v, A2, A3, A4⟩
  wp O.te A2 (by omega) A3 with y, ⟨e, e1, e2, e3⟩
  wp wp_eqs rfl with -, ey
  simp only [Nat.zero_add] at A4
  choose! ws h1 h2 using A4
  refine .pure ⟨Xf, X, fun j => (ws j).take W, fun c q => ?_, fun j => ⟨Nat.add_comm .., ws j, ?_, by rw [lv.2]⟩, A1, fun y j a => h2 j a y⟩
  · have hu := hu c q; simp only [if_true] at hu
    have e : ∀ p < 64 * ((gr + tt * d + 63) / 64), bt c p = bw p := fun p a => by rw [bt, ← hu _ (by omega)]
    rw [qc, if_pos fun p a => (e p (by omega)).trans (by have := (b2 [] 0 (by omega)).2 p a; simp only [bw]; rwa [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])]
    refine congrArg some (Prod.ext (funext fun j => Fin.ext (congrArg Nat.ofBits (funext fun i => e _ (by have := bd j j.2 i i.2; omega)))) ?_)
    simp only [RecursiveVerifier.el, NodeText.ev, NodeText.el]; rw [hu _ (by omega), hu _ (by omega), hu _ (by omega)]
  · have := Bool.toNat_le ((X j).testBit (d - 1)); have := j.2
    rw [lv.1, rt, ← show D4 ρ y = D4 ρ root from D4_of (y := y.l) (d := D4 ρ root) (e := []) ey, ← e2]
    exact .cons e1 (by rw [hX]; omega) (e3 ▸ h1 j j.2)
omit O in
theorem snd {p : Pg α} {b k i s o r f G a} (h : Snd p b k) (e : ∀ n b, N.Ex Ms x (.coin n k) i s o b r f G a) : N.Ex Ms x p i s o b r f G a := by induction h with | coin => exact e .. | send _ i => exact .send (i e)
omit O in
theorem ex_map {β} (g : α → β) {p : Pg α} {i s o b r f G a} (e : N.Ex Ms x p i s o b r f G a) : N.Ex Ms x (p.bind fun x => .ret (g x)) i s o b r f G (g a) := by
  induction e with
  | ret => exact .ret
  | send _ i => exact .send i
  | commit _ i => exact .commit i
  | coin o t _ i => exact .coin o t i
  | read m o _ i => exact .read m o i
theorem St.coin {t m f u} (h : O.St N x t m f u) : ∃ z o, wds (z :: o) = m ∧ w4 (ms z) 4 = .of (m.getD · 0) 0 ∧ ∀ {α e rs k} {q : Pg α} {a}, (∀ c, O.Co u c → k c = q) → O.Kp N x e u rs q a →
    ∃ G, (∀ n b, N.Ex Ms x (.coin n k) t.n (D4 ρ t.st) (z :: o) b rs f G a) ∧ O.hist t ++ G = O.hist e ∧ e.k0 = t.k0 :=
  let ⟨_, c, k0, hh, z, o, a1, a2, a3, a4, a5⟩ := h; ⟨z, o, a1, a2, fun e ⟨o', G, y, y1, y2⟩ => ⟨(wds (z :: o), O.cl u.h) :: G, fun n b => by rw [← a5, a4]; exact .coin o' a3 (by rw [e _ c, c.2, ← a4]; exact y), by rw [← y1, hh, a1, append_assoc]; rfl, y2.trans k0⟩⟩
variable (N x)
/-- The layer is sound for any layout N and format x -/
def whole {z0} (hz : ∀ m z, (∀ t ∈ z0 m, t.v ρ = 0) → (ms z).drop 4 = (vk ρ m).take 124 → N.hd z = x) : (RecursiveGate.whole P (N.en x) (N.cm x) z0).Ok ρ B where
  Z := Wi
  Ini ky t := t.k0 = ky ∧ t.st = ky ∧ t.n = 0 ∧ t.hs = []
  Inv := O.Inv N x
  Lst t := O.Hv t.h
  St := O.St N x
  Co := O.Co
  Kp := O.Kp N x
  Rt z d := w4 (ms z) 4 = d
  Opn := N.Opn Ms x
  Lv l d _ W := N.rt x l = rte d ∧ N.nw x l = W
  start ky := (wp_any _).bind fun _ _ => .pure ⟨⟨fun k => by rw [show D4 ρ _ = N.key from k]; exact .nil, nofun⟩, rfl, rfl, rfl, rfl⟩
  ab := O.wp_abW hz
  rd i n f := (wp_news n).bind fun m l => (O.wp_abW hz i m f).bind fun _ s => .pure ⟨(length_map _).trans l, s⟩
  inv h := h.1
  st h := h.2
  sq := O.wp_sqW
  opn := O.wp_opnW
  coin h s e y := let ⟨_, _, a, _, b⟩ := St.coin O h; let ⟨G, c⟩ := b e y; ⟨_, G, snd (a ▸ s) c.1, c.2⟩
  root h := let ⟨z, _, a, r, b⟩ := St.coin O h; ⟨z, r, fun s e y => let ⟨G, c⟩ := b e y; ⟨_, G, .commit (snd (a ▸ s) c.1), c.2⟩⟩
  read m o := fun ⟨u, G, y, c⟩ => ⟨u, G, .read m o y, c⟩
  ret _ := ⟨[], [], .ret, append_nil _, rfl⟩
  map g := fun ⟨u, G, y, c⟩ => ⟨u, G, ex_map g y, c⟩
variable {N x}
/-- from the first state: acceptance with the history of the last state -/
theorem Kp.acc {e t : Tw P} {ky} {p : Pg α} {a} (i : t.k0 = ky ∧ t.st = ky ∧ t.n = 0 ∧ t.hs = []) (k : D4 ρ ky = N.key) (h : O.Kp N x e t [] p a) : N.Acc Ms x p (O.hist e) a ∧ e.k0 = ky := by
  obtain ⟨o, G, y, a1, a2⟩ := h; rw [hist, i.2.2.2] at a1; rw [i.2.1, i.2.2.1, k, show G = _ from a1] at y; exact ⟨⟨o, y⟩, a2.trans i.1⟩
#print axioms whole
end Hp.Ok
end RecursiveGate
