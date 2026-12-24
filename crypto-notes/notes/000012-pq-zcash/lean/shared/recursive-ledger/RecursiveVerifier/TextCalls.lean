import RecursiveVerifier.TextArithmetic
import RecursiveVerifier.SliceSegments
/-! The calls of the text are the steps of Ex: segments, squeezes, openings. -/
set_option linter.unusedSectionVars false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField List RecursiveVerifier.Tag
open Leaf hiding Out
attribute [local irreducible] Wp
open TowerProofs (IOP IP readF)
open TowerProofs.Rows (In Out)
open TowerProofs.ChildLayoutSteps (Cell w8 part)
open TowerProofs.HiddenFolds (ek ptE σ)
abbrev DD := TowerProofs.Rows.D
def cD (x : Dg) : DD := ⟨x.a, x.b, x.c, x.d⟩
def ctD (t l : K) : DD := ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, l⟩
/-- a call and its output block under c -/
def io (c : Cf) (u : Cu) : In × Out := let y := c u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2; (⟨cD u.2.2.1, ctD u.1 u.2.1, cD u.2.2.2.1, cD u.2.2.2.2⟩, ⟨cD y.1, cD y.2⟩)
variable (ρ : Env) (B : ℕ → Cu → Prop)
def BB (o : ℕ) (g : In × Out) : Prop := ∃ u, B o u ∧ g = io ρ.c u
def D4 (x : D Tm) : DD := cD (V4 ρ x)
variable {ρ B}
theorem D4_q4 (l o) : D4 ρ (q4 l o) = .of ((vk ρ l).getD · 0) o := by simp only [← v_gk]; rfl
theorem D4_l (x) : (D4 ρ x).l = vk ρ x.l := rfl
theorem D4_of {y : List Tm} {d : DD} {e} (h : vk ρ y = d.l ++ e) : D4 ρ (q4 y 0) = d := by rw [D4_q4, h]; rfl
theorem wp_copy (a) : Wp ρ B (copy a) fun c => D4 ρ c = D4 ρ a := (wp_vars _ _).bind fun _ l => (wp_eqs l).bind fun _ e => .pure (D4_of (e.trans (append_nil _).symm))
theorem wp_outv (w o n fr nd a) : Wp ρ B (outv w o n fr nd a) fun y => ∃ v, B w (cuo o (vk ρ a ++ [v])) ∧ vk ρ y = R n ((sem ρ o (vk ρ a ++ [v])).getD · 0) :=
  (wp_any _).bind fun v _ => (wp_log _ _).bind fun _ b => (wp_eqs (by simp)).bind fun _ e => .pure ⟨.ofNat 64 v, by rw [Cq.v, map_append] at b; exact b, e.trans (by simp only [vk, R, map_map, Function.comp_def, v_out, map_append]; rfl)⟩
theorem wp_call (o t n f hi x p q) : Wp ρ B (call o t n f hi x p q) fun y => ∃ Y, BB ρ B o (⟨D4 ρ x, ctD (t.v ρ) (lfK n f), D4 ρ p, D4 ρ q⟩, Y) ∧ vk ρ y = Y.lo.l ++ if hi then Y.hi.l else [] :=
  (wp_outv ..).mono fun _ ⟨_, b, e⟩ => ⟨_, ⟨_, b, rfl⟩, e.trans (by cases hi <;> rfl)⟩
theorem wp_node (o t f x u) {b c} (h : b.v ρ = RowChecker.bitK c) : Wp ρ B (node o t f x u b) fun y => ∃ z Y, BB ρ B o (z, Y) ∧ z.cv = D4 ρ x ∧ z.ct = ctD (t.v ρ) (lfK 64 f) ∧ (if c then z.m1 else z.m0) = D4 ρ u ∧ D4 ρ y = Y.lo :=
  (wp_any _).bind fun s _ => (wp_outv ..).bind fun _ ⟨_, l, e⟩ => .pure ⟨_, _, ⟨_, l, rfl⟩, rfl, rfl, by
    simp only [cuo, vk, D.l, map_cons, cons_append, nil_append, getD_cons_succ, getD_cons_zero, h]; cases c <;> rfl, D4_of (e.trans (by
    simp only [cuo, sem, vk, D.l, map_cons, cons_append, nil_append, getD_cons_succ, getD_cons_zero, h]; cases c <;> rfl) : _ = _ ++ [])⟩
theorem rk55 : ∀ r < 256, kmul (.ofNat 64 r) (.twoPow 64 55) = .ofNat 64 (2 ^ 55 * r + 0) ∧ 256 ^^^ r = 256 + r := by decide +kernel
variable {w : Ow} {r : ℕ} (hr : r < 256) (rk : w.rk.v ρ = .ofNat 64 r) (hd : w.dm < 256)
def Tk (t : Tg) : Prop := t.ro < 8 ∧ t.cl < 4096 ∧ t.bk < 256
section
include hr rk hd
theorem ct_x {t : Tg} (h : Tk t) {x} (l : x < 256) : (w.ct t.ro t.cl t.bk x).v ρ = .ofNat 64 (cn r w.dm t + x) ∧ cn r w.dm t + x < 2 ^ 64 := by
  obtain ⟨a, b, c⟩ := h
  have e : ∀ n, 65536 * (t.bk + 65536 * (t.cl + 4096 * (t.ro + 8 * (w.dm + 256 * n)))) + x = 2 ^ 55 * n + (65536 * (t.bk + 65536 * (t.cl + 4096 * (t.ro + 8 * w.dm))) + x) := fun n => by ring
  have u : 65536 * (t.bk + 65536 * (t.cl + 4096 * (t.ro + 8 * w.dm))) + x < 2 ^ 55 := by omega
  unfold cn; rw [Ow.ct, v_xr, v_sc, v_c64, rk, (rk55 r hr).1, e, e 256, ← BitVec.ofNat_xor]
  refine ⟨congrArg _ (Nat.eq_of_testBit_eq fun j => ?_), by omega⟩
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ u, Nat.testBit_two_pow_mul_add _ u, Nat.testBit_two_pow_mul_add _ (by norm_num), Nat.add_comm r, ← (rk55 r hr).2]; split <;> simp
omit hr rk hd in
theorem lf_dn (t : Tg) : lfK t.ln t.fl = .ofNat 64 (dn t) := by unfold dn; rw [← show 2 ^ 32 = 4294967296 by norm_num]; rfl
theorem ct_v {t : Tg} (h : Tk t) : ctD ((w.ct t.ro t.cl t.bk).v ρ) (lfK t.ln t.fl) = ct r w.dm t := by rw [(ct_x hr rk hd h (by omega)).1, Nat.add_zero, lf_dn]; rfl
/-- a call with the tag t -/
theorem wp_tc {t : Tg} (h : Tk t) (x p q) : Wp ρ B (call w.o (w.ct t.ro t.cl t.bk) t.ln t.fl false x p q) fun y => ∃ Y, BB ρ B w.o (⟨D4 ρ x, ct r w.dm t, D4 ρ p, D4 ρ q⟩, Y) ∧ D4 ρ (q4 y 0) = Y.lo :=
  (wp_call ..).mono fun _ ⟨Y, a, b⟩ => ⟨Y, ct_v hr rk hd h ▸ a, D4_of b⟩
end
theorem xt_n {a p q m n} (h : n + 0 < 2 ^ 64) (j) : Tag.xt ⟨a, ctD (.ofNat 64 n) m, p, q⟩ j = ⟨a, ctD (.ofNat 64 (n + j)) m, p, q⟩ := by
  rw [Tag.xt, ctD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) h]; rfl
theorem ct_D (d t) : ct r d t = ctD (.ofNat 64 (cn r d t)) (.ofNat 64 (dn t)) := rfl
def tT (ro : ℕ) (a : G) : Tg := ⟨ro, a.cl, false, a.bk, a.ln, a.fl⟩
theorem wz_ct {z : In} {d} {t : Tg} (e : z.ct = ct r d t) (l : t.ln ≤ 64 ∧ t.fl < 256) : wz z = ((w8 z).take (t.ln / 8)).drop (if t.fl % 2 = 1 then 4 else 0) := by
  have : z.ct.d.toNat = t.ln + 4294967296 * t.fl := by rw [e, ct]; unfold dn; exact Nat.mod_eq_of_lt (by omega)
  rw [wz, ← BitVec.testBit_toNat, this, show (t.ln + 4294967296 * t.fl) % 2 ^ 32 = t.ln by omega, Nat.testBit_eq_decide_div_mod_eq, show (t.ln + 4294967296 * t.fl) / 2 ^ 32 = t.fl by omega]; simp
variable (ρ B w r) (N : Tag.Lay) (x : N.X) (ro : ℕ) (cs : List G) {α : Type}
/-- the layout N has the transcript calls cs for x -/
structure Tr : Prop where
  hr : r < 256
  rk : w.rk.v ρ = .ofNat 64 r
  hd : w.dm < 256
  lk : ∀ i a, cs[i]? = some a → N.en x i = a.en ∧ N.cm x i = a.cm ∧ ∀ z v, z.ct = ct r w.dm (tT ro a) → (if a.bk = 0 then z.m0 else z.cv) = v → N.Lk x i v z
  wf : ∀ a ∈ cs, Tk (tT ro a) ∧ (a.ln ≤ 64 ∧ a.fl < 256) ∧ (a.fl % 2 = 1 ↔ a.bk = 0)
def zl (t : Ts) : In := ⟨D4 ρ t.x, ct r w.dm (tT ro t.g), D4 ρ t.p, D4 ρ t.q⟩
/-- the coin c fits the last call of t -/
def Co (t : Ts) (c : Cell) : Prop := (c 0).lo = D4 ρ t.st ∧ ∀ j : Fin 257, j.1 < 256 → ∀ y, BB ρ B w.o (xt (zl ρ w r ro t) j, y) → c j = y
def ix (t : Ts) : ℕ := cs.length - t.L.length
/-- from the state t the verifier p accepts -/
def Kp (t : Ts) (rs : List In) (p : IOP (List K) Cell (List K) α) (a : α) : Prop := ∃ o, N.Ex (BB ρ B w.o) x p (ix cs t) (D4 ρ t.st) o (wds o) rs false a
/-- the calls o lead from t to u on the words m -/
def St (t : Ts) (m : List K) (f : Bool) (u : Ts) : Prop := (u.L <:+ cs ∧ u.g ∈ cs) ∧ ∃ o, wds o = m ∧ o ≠ [] ∧ (∀ (k : ℕ) (z : In), o[k]? = some z → ∃ a, t.L[k]? = some a ∧ z.ct = ct r w.dm (tT ro a)) ∧
  ∀ α n k b rs (a : α) p, (∀ c, Co ρ B w r ro u c → k c = p) → Kp ρ B w N x cs u rs p a → N.Ex (BB ρ B w.o) x (.coin n k) (ix cs t) (D4 ρ t.st) o b rs f a
variable {ρ B w r N x ro cs} (T : Tr ρ w r N x ro cs)
theorem of_l4 {u : List K} (h : u.length = 4) : (TowerProofs.Rows.D.of (u.getD · 0) 0).l = u := match u, h with | [_, _, _, _], _ => rfl
theorem of_l8 {u : List K} (h : u.length = 8) : (TowerProofs.Rows.D.of (u.getD · 0) 0).l ++ (TowerProofs.Rows.D.of (u.getD · 0) 4).l = u := match u, h with | [_, _, _, _, _, _, _, _], _ => rfl
include T
theorem wp_abL (f) : ∀ L v m i, cs.drop i = L → Wp ρ B (abL w ro f L v m) fun u => ∃ o y, N.Seg (BB ρ B w.o) x i (D4 ρ v) o (zl ρ w r ro u) y ∧ y.lo = D4 ρ u.st ∧ wds o = vk ρ m ∧ cs.drop (i + o.length) = u.L ∧
    N.cm x (i + o.length - 1) = f ∧ u.g ∈ cs ∧ 0 < o.length ∧ o.length ≤ L.length ∧ ∀ (k : ℕ) (z : In), o[k]? = some z → ∃ a, L[k]? = some a ∧ z.ct = ct r w.dm (tT ro a)
  | [], _, _, _, _ => (wp_need false).bind fun _ h => nomatch h
  | a :: L, v, m, i, e => by
    have ia : cs[i]? = some a := by rw [← Nat.add_zero i, ← getElem?_drop, e]; rfl
    have e' : cs.drop (i + 1) = L := by rw [← drop_drop, e]; rfl
    obtain ⟨l1, l2, l3⟩ := T.lk i a ia; obtain ⟨f1, f2, f3⟩ := T.wf a (mem_of_getElem? ia)
    unfold abL
    wp wp_need _ with -, n
    wp wp_copy _ with c, hc
    wp wp_any _ with y, -
    wp wp_vars _ _ with z, hz
    wp wp_tc T.hr T.rk T.hd (t := tT ro a) f1 _ _ _ with o, ⟨Y, b, ho⟩
    simp only [decide_eq_true_eq, length_replicate] at n hz
    generalize hZ : (⟨_, _, _, _⟩ : In) = Z at b
    have zc : Z.ct = ct r w.dm (tT ro a) := by rw [← hZ]
    have lk := l3 Z (D4 ρ v) zc (by rw [← hZ, ← hc]; split <;> rfl)
    have wz' : wz Z = vk ρ (m.take (a.ln / 8 - if a.bk = 0 then 4 else 0)) := by
      rw [wz_ct zc f2, ← hZ]; simp only [tT, f3, w8]
      split <;> simp only [*, if_true, if_false, D4_q4, Nat.sub_zero] at n hz ⊢
      · rw [of_l4 (by simp [vk, hz]; omega), drop_take, drop_left' (show (D4 ρ v).l.length = 4 from rfl), vk, map_append, take_left' (by simp [n.1])]; rfl
      · rw [of_l8 (by simp [vk, hz]; omega), vk, map_append, take_left' (by simp [n.1])]; rfl
    refine .ite (fun en => .pure ⟨[Z], Y, hZ ▸ .last (hZ ▸ lk) (l1.trans en) (hZ ▸ b), ho.symm, by simp [wds, wz', n.2.2 en], e', l2.trans n.2.1, mem_of_getElem? ia, by simp, by simp, fun k z q => ?_⟩) fun en =>
      (wp_abL f L _ _ _ e').mono fun u ⟨o', y', s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ => ⟨Z :: o', y', .more lk (l1.trans (by simpa using en)) b (ho ▸ s1), s2, by
        rw [wds, flatMap_cons, wz', ← wds, s3, vk, vk, ← map_append, take_append_drop]; rfl, by rw [← s4, length_cons]; congr 1; omega, by rw [← s5, length_cons]; congr 1; omega, s6, by simp, by simpa using s8, fun k z q => ?_⟩
    · cases k <;> simp at q; exact ⟨a, rfl, q ▸ zc⟩
    · cases k; exacts [⟨a, rfl, Option.some.inj q ▸ zc⟩, s9 _ z q]
theorem wp_ab {t : Ts} (i : t.L <:+ cs) (m f) : Wp ρ B (ab w ro t m f) (St ρ B w r N x ro cs t (vk ρ m) f) := (wp_any _).bind fun _ _ => (wp_abL T f _ _ _ _ (suffix_iff_eq_drop.1 i).symm).mono fun u ⟨o, y, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ =>
  ⟨⟨s4 ▸ drop_suffix .., s6⟩, o, s3, length_pos_iff.1 s7, s9, fun _ n k b rs a p h ⟨o', e⟩ => s5 ▸ .coin o' s1 fun c g => by
    have := i.length_le
    rw [h c ⟨g.1 ▸ s2, g.2⟩, s2, show ix cs t + o.length = ix cs u by rw [ix, ix, ← s4, length_drop]; omega]; exact e⟩
theorem wp_rd {t : Ts} (i : t.L <:+ cs) (n f) : Wp ρ B (rd w ro t n f) fun m => (vk ρ m.1).length = n ∧ St ρ B w r N x ro cs t (vk ρ m.1) f m.2 :=
  (wp_news n).bind fun m l => (wp_ab T i m f).bind fun _ s => .pure ⟨(length_map _).trans l, s⟩
/-- a segment that starts with a root: z holds it -/
theorem wp_rc {t : Ts} (i : t.L <:+ cs) (n) : Wp ρ B (rd w ro t n true) fun m => (vk ρ m.1).length = n ∧ (m.2.L <:+ cs ∧ m.2.g ∈ cs) ∧ ∃ z, (∃ a ∈ cs, z.ct = ct r w.dm (tT ro a) ∧ z.m1 = D4 ρ (q4 m.1 0)) ∧
    ∀ α C j (π : Cell → Option C) y β (k : List K → C → IP (List K) Cell β) (κ : List K → β → IOP (List K) Cell (List K) α) rs (a : α), (∀ c, Co ρ B w r ro m.2 c → π c = some y) → let e := ((vk ρ m.1).drop 4).take j
      Kp ρ B w N x cs m.2 (rs ++ [z]) ((k e y).andThen (κ e)) a → Kp ρ B w N x cs t rs (.commit 0 (.send j fun e => (IP.chal π (k e)).andThen (κ e))) a ∧ Kp ρ B w N x cs t rs (.commit 0 ((IP.chal π (k e)).andThen (κ e))) a :=
  (wp_news n).bind fun m l => ((wp_ab T i m true).and ((wp_need _).bind fun _ h => (wp_any _).mono fun _ _ => h)).bind fun u ⟨⟨s1, o, s2, s3, s4, s5⟩, h⟩ => .pure ⟨(length_map _).trans l, s1, by
    obtain _ | ⟨z, o⟩ := o; exact (s3 rfl).elim
    obtain ⟨a, a1, a2⟩ := s4 0 z rfl; have ma := i.subset (mem_of_getElem? a1); have f := T.wf a ma
    rw [head?_eq_getElem?, a1] at h; simp only [Bool.not_true, Bool.false_or, Option.all_some, decide_eq_true_eq] at h
    refine ⟨z, ⟨a, ma, a2, (D4_of (e := wds o) ?_).symm⟩, fun _ _ j π y _ k κ rs b e q => ?_⟩
    · rw [← s2, wds, flatMap_cons, wz_ct a2 f.2.1]; simp only [tT, f.2.2, h]; rfl
    · rw [← s2] at q ⊢
      exact ⟨⟨_, .commit (.send (.send (s5 _ _ _ _ _ _ _ (fun c g => by simp only [e c g]) q)))⟩, ⟨_, .commit (.send (s5 _ _ _ _ _ _ _ (fun c g => by simp only [e c g]) q))⟩⟩⟩
theorem wp_sq {t : Ts} (i : t.g ∈ cs) (n hi) (k : hi = true ∨ n = 1) : Wp ρ B (sq w ro t n hi) fun u => ∀ c, Co ρ B w r ro t c → ∀ j < (if hi then 4 + 8 * n else 8), (gk u j).v ρ = cw c j := by
  unfold sq
  wp wp_need _ with -, l
  simp only [decide_eq_true_eq] at l
  wp wp_mr (Q := fun j y => ∀ c, Co ρ B w r ro t c → vk ρ y = (c (.ofNat _ (j + 1))).lo.l ++ if hi then (c (.ofNat _ (j + 1))).hi.l else []) n (fun j m => (wp_call ..).mono fun _ ⟨Y, a, b⟩ c g => by
    have e := ct_x T.hr T.rk T.hd (T.wf _ i).1 (x := j + 1) (by omega); have e0 := (ct_x T.hr T.rk T.hd (T.wf _ i).1 (x := 0) (by omega)).2
    have q : (Fin.ofNat 257 (j + 1)).1 = j + 1 := Nat.mod_eq_of_lt (by omega)
    rw [g.2 _ (by omega) Y, b]
    rw [show (w.ct ro t.g.cl t.g.bk (j + 1)).v ρ = _ from e.1, show lfK t.g.ln t.g.fl = _ from lf_dn (tT ro t.g)] at a
    rwa [q, zl, ct_D, xt_n e0]) with y, ⟨y1, y2⟩
  refine .pure fun c g j m => ?_
  rw [v_gk, vk, map_append, show map (·.v ρ) t.st.l = (c 0).lo.l from congrArg TowerProofs.Rows.D.l g.1.symm, cw]
  split
  · rw [getD_append _ _ _ _ ‹_›]; interval_cases j <;> rfl
  obtain ⟨j, rfl⟩ : ∃ i, j = 4 + i := ⟨j - 4, by omega⟩
  rw [getD_append_right _ _ _ _ (Nat.le_add_right 4 j), show 4 + j - (c 0).lo.l.length = j from Nat.add_sub_cancel_left .., TowerProofs.HiddenFolds.wd, show (4 + j + 4) / 8 = j / 8 + 1 by omega]
  show _ = getD _ ((4 + j + 4) % 8) _
  rw [show (4 + j + 4) % 8 = j % 8 by omega]
  cases hi
  · obtain rfl := k.resolve_left nofun; obtain ⟨b, rfl⟩ := length_eq_one_iff.1 y1
    have := y2 [] 0 (by omega) c g; simp only [getD_cons_zero, vk] at this
    rw [flatten_singleton, this]; have : j < 4 := by simp at m; omega
    interval_cases j <;> rfl
  have : ∀ (y : List (List Tm)) j, (∀ i < y.length, (y.getD i []).length = 8) → j < 8 * y.length → (vk ρ y.flatten).getD j 0 = (vk ρ (y.getD (j / 8) [])).getD (j % 8) 0 := fun y => by
    induction y with
    | nil => intro _ _ h; cases h
    | cons b y ih =>
      intro j h u; have hb : (vk ρ b).length = 8 := (length_map _).trans (h 0 (by simp))
      rw [flatten_cons, vk, map_append]
      by_cases q : j < 8
      · rw [getD_append _ _ _ _ (hb ▸ q), Nat.div_eq_of_lt q, Nat.mod_eq_of_lt q]; rfl
      · rw [getD_append_right _ _ _ _ (by unfold vk at hb; omega), show (map _ b).length = 8 from hb, show j / 8 = (j - 8) / 8 + 1 by omega, show j % 8 = (j - 8) % 8 by omega]
        exact ih _ (fun i l => h (i + 1) (by simpa)) (by simp at u; omega)
  simp only [if_true] at m y2
  exact (this y j (fun i l => (length_map _).symm.trans (congrArg length (y2 [] i (y1 ▸ l) c g))) (by omega)).trans (by rw [y2 [] _ (by omega) c g])
omit T
variable {t u : Ts} {m : List K} {rs : List In} {a : α}
theorem Co.ch {c} (h : Co ρ B w r ro t c) : ch c = some (ev ρ t.ch) := by have := h.1; exact congrArg (some <| iF ·) (T.ext (congrArg (·.a) this) (congrArg (·.b) this) (congrArg (·.c) this))
/-- a message, then a challenge -/
theorem St.msg {β C} (h : St ρ B w r N x ro cs t m false u) {n} (l : m.length = n) {π : Cell → Option C} {y} (e : ∀ c, Co ρ B w r ro u c → π c = some y) {k : List K → IP (List K) Cell β} {k' κ}
    (q : (k m).andThen κ = (IP.chal π k').andThen κ) (z : Kp ρ B w N x cs u rs ((k' y).andThen κ) a) : Kp ρ B w N x cs t rs ((IP.send n k).andThen κ) a := by
  obtain ⟨-, o, rfl, -, -, h⟩ := h
  refine ⟨o, .send ?_⟩
  rw [take_of_length_le l.le, q]; exact .send (h _ _ _ _ _ _ _ (fun c g => by simp only [e c g]) z)
theorem Kp.reads {l z} (e : rs[l]? = some z) : ∀ (n) (X : Fin n → ℕ) (c : Fin n → List K) (k : (Fin n → List K) → IOP (List K) Cell (List K) α), (∀ j, N.Opn (BB ρ B w.o) x l z (X j) (c j)) → Kp ρ B w N x cs t rs (k c) a → Kp ρ B w N x cs t rs (readF l n X k) a
  | 0, _, c, k, _, h => by rwa [show c = Fin.elim0 from funext (·.elim0)] at h
  | n + 1, X, c, k, p, h => let ⟨o, y⟩ := Kp.reads e n (fun i => X i.succ) (Fin.tail c) (fun d => k (Fin.cons (c 0) d)) (fun i => p i.succ) (by rwa [Fin.cons_self_tail]); ⟨o, .read e (p 0) y⟩
end RecursiveVerifier.NodeText
