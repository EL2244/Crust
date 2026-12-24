import RecursiveVerifier.TextOpenings
import RecursiveVerifier.TextStages
import RecursiveVerifier.ClosedPads
/-! The text follows the rounds and the front. -/
set_option linter.unusedSectionVars false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField List RecursiveVerifier.Tag
open TowerProofs (IOP IP mle trunc)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek ptE)
attribute [local irreducible] Wp
variable (ρ : Env) (B : ℕ → Cu → Prop) (w : Ow) {r : ℕ} (N : Tag.Lay) (x : N.X) (cs : List G) {β γ : Type}
/-- p leads from t to u with the result b -/
def Fw (t : Ts) (p : IP (List K) Cell β) (b : β) (u : Ts) : Prop := ∀ α rs κ (a : α), Kp ρ B w N x cs u rs (κ b) a → Kp ρ B w N x cs t rs (p.andThen κ) a
variable {ρ B w N x cs} {t u v : Ts}
local notation "FW" => Fw ρ B w N x cs
theorem bind_then {α} (p : IP (List K) Cell β) (q : β → IP (List K) Cell γ) (k : γ → IOP (List K) Cell (List K) α) : (p.bind q).andThen k = p.andThen fun a => (q a).andThen k := by induction p <;> simp only [IP.bind, IP.andThen, *]
theorem Fw.ret {b c : β} (e : b = c) : FW t (.ret b) c t := fun _ _ _ _ h => e ▸ h
theorem Fw.bind {p b} {f : β → IP (List K) Cell γ} {c} (h : FW t p b u) (k : FW u (f b) c v) : FW t (p.bind f) c v := fun _ _ _ _ z => bind_then p f _ ▸ h _ _ _ _ (k _ _ _ _ z)
theorem Fw.msg {C m n ro} (h : m.length = n ∧ St ρ B w r N x ro cs t m false u) {π : Cell → Option C} {y} (e : ∀ c, Co ρ B w r ro u c → π c = some y) {k : List K → C → IP (List K) Cell β} {b} (z : FW u (k m y) b v) :
    FW t (.send n fun e => IP.chal π (k e)) b v := fun _ _ _ _ q => h.2.msg h.1 e rfl (z _ _ _ _ q)
theorem padv_app (P Q l) : padv ρ (P ++ Q) l = padv ρ Q (padv ρ P l) := foldl_append
theorem padv_add (l) : ∀ P : List E, padv ρ (P.map (false, ·)) l = l ++ vs ρ P := fun P => by induction P generalizing l <;> simp_all [padv, vs]
theorem wp_flv {f : E → β → M E} (F : FF → β → FF) (h : ∀ a j, Wp ρ B (f a j) fun b => ev ρ b = F (ev ρ a) j) (l a) : Wp ρ B (fl f a l) fun b => ev ρ b = l.foldl F (ev ρ a) :=
  wp_fl (fun k b => k.foldl F (ev ρ b) = l.foldl F (ev ρ a)) (fun j _ b i => (h b j).mono fun _ e => by rw [e]; exact i) l a rfl
theorem el0 (m) : ev ρ (el m 0) = dE (vk ρ m) 0 := ev_el m 0
theorem el3 (m) : ev ρ (el m 3) = dE (vk ρ m) 1 := ev_el m 1
variable (T : Tr ρ w r N x 1 cs)
include T
theorem wp_sr (pd) : ∀ n t c, t.L <:+ cs → Wp ρ B (sr w 1 pd (ZS n) t c) fun o => o.2.2.2.L <:+ cs ∧ o.1.length = n ∧ (o.2.2.1.filter (!·.1)).length = 2 * n ∧
    ∀ C l, C = ev ρ c → ∃ l', (pd → l' = padv ρ o.2.2.1 l) ∧ FW t (RecursiveVerifier.sr dE ch n C l) (vs ρ o.1, ev ρ o.2.1, l') o.2.2.2
  | 0, _, _, i => .pure ⟨i, rfl, rfl, fun _ l e => ⟨l, fun _ => rfl, .ret (by rw [e]; rfl)⟩⟩
  | n + 1, t, c, i => by
    rw [ZS, replicate_succ, sr, ← ZS]
    wp wp_rd T i _ _ with m, hm
    wp wp_mad .. with u, hu
    wp wp_mad .. with c', hc
    wp (Wp.ite (Φ := fun y => pd → ev ρ y = ev ρ m.2.ch + ev ρ m.2.ch * ev ρ m.2.ch) (fun _ => (wp_mad ..).mono fun _ e _ => by simp [e, add_comm]) fun n => .pure fun e => (n e).elim) with y, hy
    wp wp_sr pd n _ _ hm.2.1.1 with o, ⟨o1, o2, o3, o4⟩
    refine .pure ⟨o1, congrArg (· + 1) o2, by simp [o3]; omega, fun C l e => ?_⟩
    obtain ⟨l', p, q⟩ := o4 (nx C (dE (vk ρ m.1) 0) (dE (vk ρ m.1) 1) (ev ρ m.2.ch)) (pl l (ev ρ m.2.ch)) (by simp [hc, hu, nx_eq, e, el0, el3])
    exact ⟨l', fun z => by simp [p z, padv, pl, hy z], .msg hm (fun _ => Co.ch) (q.bind (.ret (by simp [vs])))⟩
theorem wp_er : ∀ a t c, t.L <:+ cs → Wp ρ B (er w a t c) fun o => o.2.2.2.L <:+ cs ∧ o.1.length = a.length ∧ (o.2.2.1.filter (!·.1)).length = 2 * a.length ∧
    ∀ C l, C = ev ρ c → FW t (RecursiveVerifier.er dE ch (vs ρ a) C l) (vs ρ o.1, ev ρ o.2.1, padv ρ o.2.2.1 l) o.2.2.2
  | [], _, _, i => .pure ⟨i, rfl, rfl, fun _ l e => .ret (by rw [e]; rfl)⟩
  | a :: n, t, c, i => by
    rw [er]
    wp wp_rd T i _ _ with m, hm
    wp wp_mad .. with u, hu
    wp wp_dot .. with c', hc
    wp wp_er n _ _ hm.2.1.1 with o, ⟨o1, o2, o3, o4⟩
    exact .pure ⟨o1, congrArg (· + 1) o2, by simp [o3]; omega, fun C l e => .msg hm (fun _ => Co.ch) ((o4 _ _ (by simp [hc, hu, e, el0, el3, add_comm])).bind (.ret (by simp [vs, padv, hu, add_comm])))⟩
variable {S : Shp} {d : ℕ} {mb : ℕ → ℕ → ℕ → Bool}
theorem wp_zr (i : t.L <:+ cs) (n) : Wp ρ B (zr w (sp S d) n t) fun q => q.2.L <:+ cs ∧ if S.zk then (vk ρ q.1).length = n ∧ St ρ B w r N x 1 cs t (vk ρ q.1) false q.2 else q = ([], t) :=
  .ite (fun z => (wp_rd T i _ _).mono fun _ h => ⟨h.2.1.1, (if_pos z).mpr h⟩) fun z => .pure ⟨i, (if_neg z).mpr rfl⟩
omit T in
theorem fw_zr {n q Mg} (h : if S.zk then (vk ρ q.1).length = 3 * n ∧ St ρ B w r N x 1 cs t (vk ρ q.1) false q.2 else q = ([], t)) (c l) : let y := ev ρ (if S.zk then q.2.ch else Z)
    ∃ l', (S.zk → l' = l ++ R n fun i => y ^ (i + 1)) ∧ FW t ((frM S mb Mg).zr dE n c l) (y, c + ∑ i ∈ Finset.range n, y ^ (i + 1) * dE (vk ρ q.1) i, l') q.2 := by
  unfold Fr.zr; dsimp only; split
  · rw [if_pos ‹_›] at h; exact ⟨_, fun _ => rfl, .msg h (fun _ => Co.ch) (.ret rfl)⟩
  · rw [if_neg ‹_›] at h; subst h; exact ⟨l, fun e => absurd e ‹_›, .ret (by simp)⟩
omit T in
/-- the front after its first coin -/
noncomputable def frontK (F : Fr FF Cell) (x : ℕ → FF) (p : FF) : IP (List K) Cell ((ℕ → FF) × FF × List FF) := .send 189 fun R => IP.chal F.ch fun u =>
  (RecursiveVerifier.er dE F.ch (F.r6 ++ TowerProofs.OracleLayers.kr p (F.nb + 2)) (∑ j ∈ Finset.range 63, u ^ j * F.s6 u * dE R j) ((List.range 63).map fun j => u ^ j * F.s6 u)).bind (F.mid dE x (p ^ 2 ^ (F.nb + 2)) u)
attribute [local irreducible] dual dwK frK ek be iF
set_option maxHeartbeats 1600000 in
theorem wp_front (mb) (xs) (i : t.L <:+ cs) : Wp ρ B (front w (sp S d) xs t) fun f => f.t.L <:+ cs ∧ FoOk ρ S mb f ∧ ∀ Mg, V1 ρ S mb f → ∃ l, (S.zk → l = padv ρ f.P (padTable ρ S mb f)) ∧
    FW t (frontK (frM S mb Mg) (fk ρ xs) (ev ρ t.ch)) (tabA ρ S mb Mg f, ev ρ f.c, l) f.t := by
  unfold front
  wp wp_sqs .. with ps, ⟨p1, p2⟩
  wp wp_pows _ two_pos with mu, ⟨-, hmu⟩
  wp wp_rd T i _ _ with m, hm
  wp wp_sqs .. with zp, ⟨-, hz⟩
  wp wp_div .. with q0, h0
  wp wp_horner .. with c0, h1
  wp wp_mul .. with c1, h2
  wp wp_er T _ _ _ hm.2.1.1 with xx, ⟨x1, x2, x3, x4⟩
  wp wp_zr T x1 _ with q, ⟨q1, q2⟩
  generalize hl1 : (if (sp S d).zk then q.2.ch else Z) = l1
  wp wp_mad .. with c2, h3
  wp wp_mad .. with c3, h4
  wp wp_mul .. with l11, h5
  wp wp_rd T q1 _ _ with v, hv
  wp wp_pows _ (by norm_num) with ap, ⟨-, ha⟩
  wp wp_dot .. with c4, h6
  wp wp_mul .. with y1, k1
  wp wp_mul .. with y2, k2
  wp wp_mad .. with u1, h7
  wp wp_dot .. with c5, h8
  wp wp_mul .. with y3, k3
  wp wp_mul .. with y4, k4
  wp wp_mad .. with u2, h9
  wp wp_dot .. with c6, h10
  wp wp_mul .. with y5, k5
  wp wp_mul .. with y6, k6
  wp wp_fold .. with u3, h11
  wp wp_mad .. with c7, h12
  wp wp_eqT _ (by norm_num) with e, ⟨-, he⟩
  wp wp_mul .. with dc, hdc
  wp wp_mr (Q := fun i y => ev ρ y.1 = ek (dwK i) * (fn ρ ap 6 * fn ρ e i) ∧ ev ρ y.2 = fn ρ ap 7 * fn ρ e i) 8 (fun i _ => (wp_mul ..).bind fun a p => (wp_mul ..).bind fun b q => .pure ⟨by rw [ev_sc, p]; rfl, q⟩) with dd, ⟨d1, d2⟩
  wp wp_sr T _ _ _ _ hv.2.1.1 with rl, ⟨r1, r2, r3, r4⟩
  wp wp_prod .. with s0, hs
  wp wp_zr T r1 _ with q', ⟨q3, q4⟩
  generalize hl2 : (if (sp S d).zk then q'.2.ch else Z) = l2
  wp wp_mad .. with c8, h13
  wp wp_rd T q3 _ _ with sm, hsm
  wp wp_sq T hsm.2.1.2 1 false (.inr rfl) with u, hu
  wp wp_any _ with v1, -
  wp wp_flv (fun a j => ev ρ (el u (4 * (j / 32))) * (∑ b ∈ Finset.range 64, ek ((dual.getD j #[]).getD b 0) * fn ρ (els sm.1 64) b) + a * a) (fun a j => (wp_dot0 _).mono fun y e => by
    rw [e, dv_cons, dv_cons, dv_nil, add_zero, ev_def ⟨lin _ _, _, _⟩]; simp only [ek_lin, fn, ev_def (g _ _), mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, show ek 0 = 0 from TowerProofs.HiddenFolds.ek_0, zero_add]) _ _ with a, h14
  rw [foldl_reverse, ev_Z, ← ring_eq _ _ be _ fun _ a _ b => dual_eq a b] at h14
  have lp : (ps.take (S.nb + 2)).length = S.nb + 2 := (length_map _).symm.trans ((congrArg length p1).trans (TowerProofs.OracleLayers.kr_len ..))
  replace x2 : xx.1.length = S.nb + 8 := by rw [x2, length_append, len_R]; exact (congrArg _ lp).trans (by omega)
  have s6 : ev ρ (g zp 6 + g zp 4 + (g zp 2 + m.2.ch)) = (S.fr mb).s6 (ev ρ m.2.ch) := by rw [Fr.s6, s6_eq, ← hz 6 le_rfl, ← hz 4 (by omega), ← hz 2 (by omega)]; simp only [ev_add]; rfl
  have hμ : ev ρ (g mu 1) = ev ρ t.ch ^ 2 ^ (S.nb + 2) := (hmu 1 one_le_two).trans ((pow_one _).trans (p2 _ le_rfl))
  have m2 : ev ρ (g mu 2) = ev ρ (g mu 1) ^ 2 := (hmu 2 le_rfl).trans (by rw [show ev ρ (g mu 1) = _ from hmu 1 one_le_two, pow_one])
  have a1 : ev ρ (g ap 1) = ev ρ v.2.ch := (ha 1 (by omega)).trans (pow_one _)
  replace ha : ∀ i ≤ 8, ev ρ (g ap i) = ev ρ (g ap 1) ^ i := a1 ▸ ha
  have e8 : ∀ i < 8, fn ρ e i = TowerProofs.eqT (((vs ρ xx.1).drop 3).take 3) i := fun i l => by rw [he, trunc, if_pos l, vs, vs, map_take, map_drop]
  refine .pure ⟨hsm.2.1.1, ⟨x2, r2, len_R .., ha 8 le_rfl, hs, ⟨s6, fun z => by rw [z] at h0; simp at h0⟩, fun z => by rw [← hl2, if_neg (by simp [sp, z]), ev_Z], ⟨by simp [ZS, d1], fun j l => ?_⟩, by simp [vs, ha 2], by
    simp [x3, r3, show (sp S d).nb = S.nb from rfl, lp, -length_take]; omega⟩, fun Mg hv1 => ?_⟩
  · simp only [fn_app, length_append, length_cons, length_nil, ZS, length_replicate, length_map, d1, Fr.cf]
    have f : ∀ (h : E × E → E) i, h (Z, Z) = Z → fn ρ (dd.map h) i = ev ρ (h (dd.getD i (Z, Z))) := fun h i z => by rw [fn, g, ← z, getD_map, z]
    by_cases j16 : j < 16
    · interval_cases j <;> simp [fn, g, ← ha, m2, hdc, show ev ρ (e[0]?.getD Z) = _ from e8 0 (by omega), dw_eq, mul_comm]
      exacts [ha 3 (by omega), ha 4 (by omega), ha 5 (by omega), .inl (.inl m2)]
    by_cases j24 : j < 24
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg j16, if_pos j24, f _ _ rfl, (d2 _ _ (by omega)).1, dw_eq (by omega), e8 _ (by omega), ← ha 6 (by omega), mul_comm]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg j16, if_neg j24, f _ _ rfl, (d2 _ _ (by omega)).2, e8 _ (by omega), ← ha 7 (by omega)]; rfl
  obtain ⟨L1, z1, w1⟩ := fw_zr (n := 2) (mb := mb) (Mg := Mg) q2 (ev ρ xx.2.1) (padv ρ xx.2.2.1 ((List.range 63).map fun j => ev ρ m.2.ch ^ j * (S.fr mb).s6 (ev ρ m.2.ch)))
  rw [show (if S.zk then q.2.ch else Z) = l1 from hl1] at z1 w1
  obtain ⟨L2, z2, w2⟩ := r4 _ (L1 ++ (List.range 6).map fun i => ev ρ l1 * ev ρ v.2.ch ^ Fr.ex i) rfl
  obtain ⟨L3, z3, w3⟩ := fw_zr (n := 1) (mb := mb) (Mg := Mg) q4 (ev ρ rl.2.1) L2
  rw [show (if S.zk then q'.2.ch else Z) = l2 from hl2] at z3 w3
  refine ⟨L3, fun z => ?_, .msg hm (fun _ => Co.ch) (.bind (b := (vs ρ xx.1, ev ρ xx.2.1, padv ρ xx.2.2.1 _)) ?_ (w1.bind (.msg hv (fun _ => Co.ch) (.bind (b := (vs ρ rl.1, ev ρ rl.2.1, L2)) ?_ (w3.bind (.msg hsm (y := (ev ρ (el u 0), ev ρ (el u 4))) (fun c y => ?_) (.ret ?_)))))))⟩
  · rw [z3 z, z2 rfl, z1 z, padv_app, padv_app, padv_app, padv_add, padTable]
    simp [padv, vs, R, range_succ, Fr.ex, h5, k1, k2, k3, k4, k5, k6, ← a1, ← ha, _root_.sq]
  · have := x4 (∑ j ∈ Finset.range 63, ev ρ m.2.ch ^ j * (S.fr mb).s6 (ev ρ m.2.ch) * dE (vk ρ m.1) j) ((List.range 63).map fun j => ev ρ m.2.ch ^ j * (S.fr mb).s6 (ev ρ m.2.ch)) (by
      rw [h2, h1, s6, Finset.sum_mul, els, len_R, ← els, fn_els]; exact Finset.sum_congr rfl fun j l => by rw [trunc, if_pos (Finset.mem_range.1 l)]; ring)
    rwa [vs, map_append, ← vs, ← vs, r6_eq, p1] at this
  · convert w2 using 2
    simp only [h12, h11, h10, h9, h8, h7, h6, h4, h3, dv_cons, dv_nil, ev_add, ev_el, el0, el3, fn_mapk, m2, hμ, Finset.sum_range_succ, Finset.sum_range_zero, Fr.ex, getD_cons_succ, getD_cons_zero, vs, map_take]
    rw [ha 2 (by omega), ha 3 (by omega), ha 4 (by omega), ha 6 (by omega), ha 7 (by omega), ha 8 (by omega), a1]; ring
  · have := hu c y; simp only [Bool.false_eq_true, if_false] at this
    simp only [RecursiveVerifier.c2, RecursiveVerifier.el, ev, el, this, Nat.reduceAdd, Nat.reduceLT]
  · refine Prod.ext (by unfold tabA; rw [hμ, a1]) (Prod.ext ?_ (by dsimp only))
    have t : ∀ f : ℕ → FF → FF, ∑ b ∈ Finset.range 64, f b (fn ρ (els sm.1 64) b) = ∑ b ∈ Finset.range 64, f b (dE (vk ρ sm.1) b) := fun f => Finset.sum_congr rfl fun b l => by rw [fn_els, trunc, if_pos (Finset.mem_range.1 l)]
    rw [V1, t fun b y => _ * y, a1] at hv1
    rw [ev_add, ev_add, h13, hv1, h14, el0 q'.1]
    dsimp only
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by simp [add_comm]) (Finset.sum_congr rfl fun _ _ => rfl)) (Finset.sum_congr rfl fun j l => ?_)
    have := Finset.mem_range.1 l
    rw [t fun b y => be b * y ^ 2 ^ j]; split
    · rw [show j / 32 = 0 by omega]
    · rw [show j / 32 = 1 by omega]
end RecursiveVerifier.NodeText
