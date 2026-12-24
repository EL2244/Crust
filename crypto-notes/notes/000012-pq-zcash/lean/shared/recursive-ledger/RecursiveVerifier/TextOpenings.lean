import RecursiveVerifier.TextCalls
/-! The openings of the text are paths of the tagged layout (Tag.builtIop). -/
set_option linter.unusedSectionVars false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField List RecursiveVerifier.Tag
open Leaf hiding Out
open TowerProofs.Rows (In Out)
open TowerProofs.ChildLayoutSteps (Cell w8 part)
open TowerProofs.HiddenFolds (ek ptE σ)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {w : Ow} {r : ℕ} {Y α : Type} {sh : Y → Sh} {ok : ∀ x, (sh x).ok} {dm : ∀ x y, (sh x).dm = (sh y).dm → x = y} {hr : r < 256} {key : DD} {x : Y}
local notation "N" => builtIop sh ok dm hr key
local notation "s" => sh x
def unG (a : Tg × Bool × Bool) : G := ⟨a.1.cl, a.1.bk, a.1.ln, a.1.fl, a.2.1, a.2.2⟩
theorem calls_eq : ∀ sg n, NodeText.calls n sg = (Tag.calls n sg).map unG
  | [], _ => rfl
  | a :: l, n => by simp only [NodeText.calls, Tag.calls, calls_eq l, map_append, segC, map_flatMap, Tag.stepC, NodeText.stepC, R, map_map]; rfl
theorem ct_un {d} {a : Tg × Bool × Bool} : ct r d (tT a.1.ro (unG a)) = ct r d a.1 := by unfold ct cn dn; rfl
theorem R_take (v e : List K) {n} (h : v.length ≤ n) : (R n ((v ++ e).getD · 0)).take v.length = v :=
  ext_getElem (by simp [h]) fun i a b => by simp [R, getElem?_append_left b, b]
theorem cls0 (i) : (clsw i).getLsbD 0 = false := by unfold clsw; generalize (LedgerRules.BackendDecider.cls .z i).a.toBitVec = a; simp
attribute [local irreducible] clsw
theorem side0 {c y b} (h : c.getLsbD 0 = false) (e : y.v ρ = RowChecker.bitK b) : ((FrameRows.xr (cs c) y).v ρ).getLsbD 0 = b := by rw [v_xr, e, v_cs, BitVec.getLsbD_xor, h]; cases b <;> rfl
theorem xor0 : ∀ l : List K, (∀ a ∈ l, a.getLsbD 0 = false) → (l.foldr (· ^^^ ·) 0).getLsbD 0 = false
  | [], _ => rfl
  | a :: l, h => by rw [foldr_cons, BitVec.getLsbD_xor, h a (.head _), xor0 l fun b m => h b (.tail _ m)]; rfl
theorem ix0 {y : List Tm} {d c} {X : ℕ → Bool} (h : ∀ i < d + 1, (gk y i).v ρ = RowChecker.bitK (X i)) (e : c % 2 = 0) : ((lin (.ofNat 64 c) (R (d + 1) fun i => (.twoPow 64 i, gk y i))).v ρ).getLsbD 0 = X 0 := by
  have k : ∀ b i, (kmul (RowChecker.bitK b) (.twoPow 64 i)).getLsbD 0 = (b && i == 0) := fun b i => by cases b <;> simp [RowChecker.bitK, zero_kmul, one_kmul, BitVec.getLsbD_twoPow]; cases i <;> simp
  simp only [lin, v_ap, sem, R, range_succ_eq_map, map_cons, foldr_cons, getD_cons_zero, BitVec.getLsbD_xor, v_sc, v_cs, h 0 (by omega), k]
  rw [xor0 _ (by simp only [forall_mem_map, mem_range, v_sc]; intro i l; rw [h _ (by omega), k]; simp), BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero, e]
theorem flat_bits {gr} (U : ℕ → K) : ∀ n (l : List (List Tm)) i0, (i0 = 0 ∨ gr = 0) → gr ≤ 64 → l.length = n → (∀ i < n, vk ρ (l.getD i []) = R (64 - if i = 0 then gr else 0) fun j => RowChecker.bitK ((U (i0 + i)).getLsbD ((if i = 0 then gr else 0) + j))) →
    ∀ p, gr + p < 64 * n → (gk l.flatten p).v ρ = RowChecker.bitK ((U (i0 + (gr + p) / 64)).getLsbD ((gr + p) % 64))
  | 0, _, _, _, _, _, _, _, h => by omega
  | n + 1, b :: l, i0, _, g, e, h, p, u => by
    have h0 := h 0 (by omega); simp only [getD_cons_zero, if_true] at h0
    have hb : (vk ρ b).length = 64 - gr := by rw [h0, len_R]
    rw [v_gk, flatten_cons, vk, map_append]
    by_cases q : p < 64 - gr
    · rw [getD_append _ _ _ _ (hb ▸ q), show map _ b = _ from h0, get_R, if_pos q, show (gr + p) / 64 = 0 by omega, Nat.mod_eq_of_lt (by omega)]
    · have := flat_bits (gr := 0) U n l (i0 + 1) (.inr rfl) (by omega) (Nat.succ.inj e) (fun i m => by have := h (i + 1) (by omega); simpa [Nat.add_assoc, Nat.add_comm 1] using this) (p - (64 - gr)) (by omega)
      rw [getD_append_right _ _ _ _ (by unfold vk at hb; omega), show (map _ b).length = _ from hb, ← vk, ← v_gk, this, show i0 + 1 + (0 + (p - (64 - gr))) / 64 = i0 + (gr + p) / 64 by omega, show (0 + (p - (64 - gr))) % 64 = (gr + p) % 64 by omega]
variable (rk : w.rk.v ρ = .ofNat 64 r) (wd : w.dm = (sh x).dm)
include rk wd
theorem tr_builtIop (o2 : (s).okShape) : Tr ρ w r (N) x 1 ((s).cs.map unG) where
  hr := hr
  rk := rk
  hd := wd ▸ (ok x).1
  lk i a e := by
    rw [getElem?_map] at e; obtain ⟨b, e', rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e'
    refine ⟨congrArg (·.2.1) (getD_eq_getElem _ _ l), congrArg (·.2.2) (getD_eq_getElem _ _ l), fun z v c q => Tag.lk l ?_ (fun e0 => o2.2 _ (by subst e0; rw [head?_eq_getElem?]; exact e')) q⟩
    rw [c, wd, ← ((ok x).2.1 _ (getElem_mem l)).2, ct_un]
  wf := forall_mem_map.2 fun a m => have u := ((ok x).2.1 a m).1; ⟨⟨by show 1 < 8; omega, u.2.1, u.2.2.1⟩, u.2.2.2, (o2.1 a m).1⟩
local notation "PA" => fun L => Lay.Pa (N) (BB ρ B w.o) (Tag.mp r (Sh.dm s) L)
include hr ok in
theorem ctv {t : Tg} (h : t.ok) : ctD ((w.ct t.ro t.cl t.bk).v ρ) (lfK t.ln t.fl) = ct r (s).dm t := wd ▸ ct_v hr rk (wd ▸ (ok x).1) ⟨by have := h.1.2; omega, h.2.1, h.2.2.1⟩
include hr ok in
theorem ctw {a b c d e f} (h : Tg.ok ⟨a, b, c, d, e, f⟩) : ctD ((w.ct a b d).v ρ) (lfK e f) = ct r (s).dm ⟨a, b, c, d, e, f⟩ := by
  have := ctv (ok := ok) (hr := hr) rk wd h; dsimp only at this; exact this
variable {l : ℕ}
section
variable {X : ℕ} (hl : l < 8 ∧ (sh x).w l < 128 ∧ (sh x).d l < 32 ∧ (sh x).t l ≤ 256 ∧ X / 2 ^ (sh x).d l < (sh x).t l)
include hl
theorem wp_blks {m : List Tm} (lm : m.length = (s).w l + 1) (i0 : ((vk ρ m).getD ((s).w l) 0).getLsbD 0 = X.testBit 0) : ∀ c b v, b + c ≤ (s).w l / 8 + 1 → (0 < b → PA ((s).lf l X (b - 1)) (R (8 * b) ((vk ρ m).getD · 0)) (D4 ρ v)) →
    Wp ρ B (blks w 2 (32 * l) m c b v) fun u => 0 < b + c → PA ((s).lf l X (b + c - 1)) (R (8 * (b + c)) ((vk ρ m).getD · 0)) (D4 ρ u)
  | 0, _, _, _, h => .pure h
  | c + 1, b, v, e, h => by
    unfold blks; rw [lm]
    wp wp_call .. with o, ⟨Y, a, ho⟩
    erw [ctv (ok := ok) (hr := hr) rk wd (tL_ok (b := b) hl (by omega))] at a; rw [D4_q4, D4_q4] at a
    have w8e := w8_of ((vk ρ m).getD · 0) (D4 ρ v) (ct r (s).dm ((s).tL l X b)) (8 * b)
    have sd := fun q : b = (s).w l / 8 => show ((w8 _).getD ((s).w l % 8) 0).getLsbD 0 = X.testBit 0 by rw [w8e, ← R, get_R, if_pos (by omega), ← i0]; congr 2; omega
    rw [show b + (c + 1) = b + 1 + c by omega]
    refine wp_blks lm i0 c (b + 1) _ (by omega) fun _ => ?_
    rw [D4_of ho, Nat.mul_succ, R_add, R, R, ← w8e]
    cases b
    · exact pa_leaf0 hl rfl sd a
    · exact pa_leaf hl (by omega) rfl sd a (h (by omega))
theorem wp_nds {y : List Tm} {ws u} (hy : ∀ i < (s).d l, (gk y i).v ρ = RowChecker.bitK (X.testBit i)) (p : PA ((s).nd l X 0) ws (D4 ρ u)) (h) (e : h < (s).d l) : Wp ρ B (nds w l y h u) fun v => PA ((s).nd l X h) ws (D4 ρ v) := by
  induction h with
  | zero => exact .pure p
  | succ h ih =>
    unfold nds
    wp ih (by omega) with v, q
    wp wp_any _ with k, -
    refine (wp_node _ _ _ _ _ (hy h (by omega))).mono fun _ ⟨z, Y, a, b, c, d, f⟩ => ?_
    rw [f]; refine pa_node hl (by omega) (c.trans (ctw (ok := ok) (hr := hr) rk wd (tN_ok (h := h + 1) hl (by omega)))) ?_ a (by rwa [d])
    rw [b]; exact side0 (cls0 _) (hy _ e)
end
variable {X : ℕ → ℕ} (hl : l < 8 ∧ (sh x).w l < 128 ∧ (sh x).d l < 32 ∧ (sh x).t l ≤ 256) (hX : ∀ j < (sh x).t l, X j / 2 ^ (sh x).d l = j)
include hl hX
omit rk wd in
theorem hj {j} (h : j < (s).t l) : l < 8 ∧ (s).w l < 128 ∧ (s).d l < 32 ∧ (s).t l ≤ 256 ∧ X j / 2 ^ (s).d l < (s).t l := ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, (hX j h).symm ▸ h⟩
theorem wp_qs {b : List Tm} {m f} {Q : ℕ → List K → α → Prop} (d0 : 0 < (s).d l) (hb : ∀ j < (s).t l, X j < 2 ^ 24 ∧ ∀ i < (s).d l, (gk b (j * (s).d l + i)).v ρ = RowChecker.bitK ((X j).testBit i))
    (hf : ∀ c p y, c.length = (s).w l → (vk ρ p).map ek = R m (σ^[·] (ptE y)) → Wp ρ B (f c p) (Q y (vk ρ c))) : ∀ n j c, j + n ≤ (s).t l → Wp ρ B (qs w l ((s).d l) ((s).t l) ((s).w l) m b f n j c) fun A =>
    A.length = n ∧ ∀ i a, A[i]? = some a → (∃ ws, PA ((s).ch l (X (j + i)) 0) ws (D4 ρ a.2) ∧ Q (X (j + i)) (ws.take ((s).w l)) a.1) ∧
      ((j + i) % 16 ≠ 0 → ∃ z y, BB ρ B w.o (z, y) ∧ z.ct = ct r (s).dm ((s).tC l (j + i)) ∧ (∀ p, (c :: A.map (·.2))[i]? = some p → z.cv = D4 ρ p) ∧ y.lo = D4 ρ a.2)
  | 0, _, _, _ => .pure ⟨rfl, nofun⟩
  | n + 1, j, c, e => by
    have jt : j < (s).t l := by omega
    have h := hj hl hX jt
    have hy : ∀ i < (s).d l, (gk (R ((s).d l) fun i => gk b (j * (s).d l + i)) i).v ρ = RowChecker.bitK ((X j).testBit i) := fun i u => by rw [gk, get_R, if_pos u]; exact (hb j jt).2 i u
    unfold qs
    generalize R ((s).d l) (fun i => gk b (j * (s).d l + i)) = y at hy ⊢
    wp wp_news _ with v, lv
    wp wp_any _ with k0, -
    wp wp_blks (ok := ok) (dm := dm) (hr := hr) (key := key) rk wd h (by simp [lv]) (by
      rw [← v_gk, gk, getD_append_right _ _ _ _ lv.le, lv, Nat.sub_self, getD_cons_zero]
      obtain ⟨d, q⟩ : ∃ d, (s).d l = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos d0).symm⟩
      rw [q] at hy ⊢; exact ix0 hy (by rw [pow_succ 2 d, ← Nat.mul_assoc]; omega)) _ 0 _ (by omega) nofun with u0, p0
    simp only [Nat.zero_add, Nat.add_sub_cancel] at p0
    wp wp_nds rk wd h hy (p0 (by omega)) _ (by omega) with u1, p1
    wp wp_any _ with k1, -
    wp wp_node _ _ _ _ _ (hy _ (by omega)) with u, ⟨z, Y, a1, a2, a3, a4, a5⟩
    have zc : z.ct = ct r (s).dm ((s).tC l j) := a3.trans (by rw [← ctv (ok := ok) (hr := hr) rk wd (tC_ok h jt), show ((s).tC l j).ln = 64 by simp only [Sh.tC, Tag.lfk]; split <;> omega]; rfl)
    wp hf v _ (X j) lv (by simp only [vk, R, map_map]; exact map_congr_left fun i _ => pt_eq' hy (hX j jt) (hb j jt).1) with a, q
    wp wp_qs d0 hb hf n (j + 1) u (by omega) with A, ⟨A1, A2⟩
    refine .pure ⟨congrArg (· + 1) A1, fun i a' e' => ?_⟩
    cases i with
    | zero =>
      cases e'
      refine ⟨⟨_, a5 ▸ pa_top h (by rw [hX j jt]; exact zc) a1 (a4 ▸ p1), ?_⟩, fun g => ⟨z, Y, a1, zc, fun _ t => Option.some.inj t ▸ a2.trans (congrArg _ (if_neg g)), a5.symm⟩⟩
      have := R_take (vk ρ v) (n := 8 * ((s).w l / 8 + 1)); rw [show (vk ρ v).length = _ from (length_map _).trans lv] at this
      rw [vk, map_append, ← vk, this _ (by omega)]; exact q
    | succ i => have := A2 i a' e'; rwa [Nat.add_right_comm j 1 i] at this
omit hX in
theorem wp_par {ky v} : ∀ h a n f, h ≤ 4 → n ≤ 2 ^ h → a + n ≤ 16 → Wp ρ B (par w 5 (32 * l) ky v h a n f) fun y => ∀ X ws, X / 2 ^ (s).d l < (s).t l → a ≤ X / 2 ^ (s).d l / 16 → X / 2 ^ (s).d l / 16 < a + n →
    PA ((s).ch l X ((s).up l X)) ws (D4 ρ (v (X / 2 ^ (s).d l / 16))) → PA ((s).pr l X h a n f) ws (D4 ρ y)
  | 0, a, n, _, _, u, _ => .pure fun X ws _ p q z => by rwa [show X / 2 ^ (s).d l / 16 = a by omega] at z
  | h + 1, a, n, f, e, u, g => by
    have p16 : 2 ^ h ≤ 2 ^ 3 := Nat.pow_le_pow_right two_pos (by omega)
    unfold par
    refine .ite (fun c => (wp_par h a n f (by omega) c g).mono fun y t X ws p1 p2 p3 p4 => by rw [Sh.pr, if_pos c]; exact t X ws p1 p2 p3 p4) fun c => ?_
    wp wp_par h a (2 ^ h) false (by omega) le_rfl (by omega) with p, hp
    wp wp_par h (a + 2 ^ h) (n - 2 ^ h) false (by omega) (by omega) (by omega) with q, hq
    wp wp_any _ with k, -
    wp wp_call .. with o, ⟨Y, b, ho⟩
    refine .pure fun X ws p1 p2 p3 p4 => ?_
    have H : l < 8 ∧ (s).w l < 128 ∧ (s).d l < 32 ∧ (s).t l ≤ 256 ∧ X / 2 ^ (s).d l < (s).t l := ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, p1⟩
    rw [D4_of ho]
    refine pa_par H (by omega) (by omega) (by omega) (ctv (ok := ok) (hr := hr) rk wd (tP_ok (h := 2 ^ h) (a := a) (f := f) H (by omega) (by omega))) b ?_
    split
    · exact hp X ws p1 p2 ‹_› p4
    · exact hq X ws p1 (by omega) (by omega) p4
omit hX in
/-- grinding, positions, the columns under the root that z holds -/
theorem wp_opn (o2 : (s).okShape) {t : Ts} (i : t.g ∈ (s).cs.map unG) {gr m root f z} {Q : ℕ → List K → α → Prop} (rt : ∃ i, ∃ a : i < (s).cs.length, z.ct = ct r (s).dm (s).cs[i].1 ∧ z.m1 = D4 ρ root)
    (hf : ∀ c p y, c.length = (s).w l → (vk ρ p).map ek = R m (σ^[·] (ptE y)) → Wp ρ B (f c p) (Q y (vk ρ c))) : Wp ρ B (opn w t l ((s).d l) ((s).t l) gr ((s).w l) m root f) fun A =>
    ∃ Xf, ∃ (X : ℕ → ℕ) (cs : ℕ → List K), (∀ c, Co ρ B w r 1 t c → qc gr ((s).t l) ((s).d l) c = some (Xf, ev ρ A.2)) ∧ (∀ j, (ps _ _ Xf j : ℕ) = X j ∧ (N).Opn (BB ρ B w.o) x l z (X j) (cs j)) ∧
      A.1.length = (s).t l ∧ ∀ y, ∀ j < (s).t l, Q (X j) (cs j) (A.1.getD j y) := by
  unfold opn
  generalize hd : (s).d l = d; generalize ht : (s).t l = tt
  wp wp_need _ with -, nd
  simp only [decide_eq_true_eq] at nd
  wp wp_sq (tr_builtIop (ok := ok) (dm := dm) (hr := hr) (key := key) rk wd o2) i _ true (.inl rfl) with u, hu
  wp wp_mr _ fun i _ => wp_bits (gk u i) (lo := if i = 0 then gr else 0) (by split <;> omega) with b, ⟨b1, b2⟩
  let bw := fun p => ((gk u (p / 64)).v ρ).getLsbD (p % 64)
  let Xf : Fin tt → Fin (2 ^ d) := fun j => ⟨Nat.ofBits fun i : Fin d => bw (gr + j * d + i), Nat.ofBits_lt_two_pow _⟩
  let X := fun j => 2 ^ d * j + Nat.ofBits fun i : Fin d => bw (gr + j * d + i)
  have bd : ∀ j < tt, ∀ i < d, gr + (j * d + i) < 64 * ((gr + tt * d + 63) / 64) := fun j a i c => by have := Nat.mul_le_mul_right d a; rw [Nat.succ_mul] at this; omega
  have hX : ∀ j, X j / 2 ^ d = j := fun j => by rw [Nat.mul_add_div (Nat.two_pow_pos d), Nat.div_eq_of_lt (Nat.ofBits_lt_two_pow _)]; rfl
  subst hd ht
  wp wp_qs (ok := ok) (dm := dm) (hr := hr) (key := key) (X := X) rk wd hl (fun j _ => hX j) nd.1 (fun j a => ⟨lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 ((hX j).symm ▸ a)) nd.2.2, fun i c => by
    rw [flat_bits (fun i => (gk u i).v ρ) _ b 0 (.inl rfl) nd.2.1.le b1 (fun i a => by simpa using (b2 [] i a).1) _ (bd j a i c), Nat.testBit_two_pow_mul_add _ (Nat.ofBits_lt_two_pow _), if_pos c, Nat.testBit_ofBits_lt _ _ c, Nat.zero_add, ← Nat.add_assoc]⟩) hf _ 0 _ (by omega) with A, ⟨A1, A2⟩
  wp wp_par (ok := ok) (dm := dm) (hr := hr) (key := key) rk wd hl 4 0 _ true le_rfl (by omega) (by omega) with y, hy
  wp wp_eqs rfl with -, ey
  simp only [Nat.zero_add] at A2
  have g : ∀ j < (s).t l, ∃ a, A[j]? = some a := fun j a => ⟨_, getElem?_eq_getElem (A1 ▸ a)⟩
  have U : ∀ {j a}, A[j]? = some a → (A.map (·.2)).getD j root = a.2 := fun e => by simp [getD, e]
  have : ∀ j, ∃ c, j < (s).t l → (N).Opn (BB ρ B w.o) x l z (X j) c ∧ ∀ y, Q (X j) c ((A.map (·.1)).getD j y) := fun j => by
    by_cases a : j < (s).t l; swap; exact ⟨[], fun h => (a h).elim⟩
    obtain ⟨p, e⟩ := g j a; obtain ⟨ws, p1, p2⟩ := (A2 j p e).1; obtain ⟨i, i1, i2, i3⟩ := rt
    have H := hj hl (fun j _ => hX j) a
    have ch : ∀ k, j + k < (s).t l → (j + k) / 16 = j / 16 → PA ((s).ch l (X j) k) ws (D4 ρ ((A.map (·.2)).getD (j + k) root)) := fun k => by
      induction k with
      | zero => exact fun _ _ => U e ▸ p1
      | succ k ih =>
        intro c1 c2; obtain ⟨q, e1⟩ := g _ c1; obtain ⟨q', e2⟩ := g (j + k) (by omega); obtain ⟨v, Y, v1, v2, v3, v4⟩ := (A2 _ q e1).2 (by omega)
        rw [U e1, ← v4]; refine pa_chain H (by rwa [hX]) (by rwa [hX]) v1 ?_
        rw [v3 q'.2 (by simp [← Nat.add_assoc, e2]), ← U e2]; exact ih (by omega) (by omega)
    refine ⟨_, fun _ => ⟨Tag.opn H i1 i2 ?_, fun y => by simpa [getD, e] using p2⟩⟩
    rw [i3, ← show D4 ρ y = D4 ρ root from D4_of (y := y.l) (d := D4 ρ root) (e := []) ey]
    refine hy _ _ H.2.2.2.2 (Nat.zero_le _) (by rw [hX]; omega) ?_
    have := ch ((s).up l (X j)) (by rw [Sh.up, hX]; omega) (by rw [Sh.up, hX]; omega)
    rwa [hX, show min (16 * (j / 16) + 15) ((s).t l - 1) = j + (s).up l (X j) by rw [Sh.up, hX]; omega]
  choose cs hc using this
  refine .pure ⟨Xf, X, cs, fun c q => ?_, fun j => ⟨Nat.add_comm .., (hc j j.2).1⟩, (length_map _).trans A1, fun y j a => (hc j a).2 y⟩
  have hu := hu c q; simp only [if_true] at hu
  have e : ∀ p < 64 * ((gr + (s).t l * (s).d l + 63) / 64), bt c p = bw p := fun p a => by rw [bt, ← hu _ (by omega)]
  rw [qc, if_pos fun p a => (e p (by omega)).trans (by have := (b2 [] 0 (by omega)).2 p a; simp only [bw]; rwa [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])]
  refine congrArg some (Prod.ext (funext fun j => Fin.ext (congrArg Nat.ofBits (funext fun i => e _ (by have := bd j j.2 i i.2; omega)))) ?_)
  simp only [RecursiveVerifier.el, ev, el]; rw [hu _ (by omega), hu _ (by omega), hu _ (by omega)]
end RecursiveVerifier.NodeText
