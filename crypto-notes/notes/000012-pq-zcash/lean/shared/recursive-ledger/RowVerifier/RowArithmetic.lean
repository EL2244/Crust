import RowVerifier.RootPsiValues
import RowVerifier.PublicPartValues
/-! The arithmetic of a row is Fr.Ari. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.BlakeRowVerifier.Emb
open TowerField Leaf TowerProofs TowerProofs.SlotPrograms
variable {F : Type} [Field F] [CharP F 2] (e : Emb F) (ρ : Env) (ch : Tm → Bool) (c : Par)
attribute [local irreducible] BlakeRowVerifier.dot mu ad plain sw pc sqStep tn BlakeRowVerifier.eq BlakeRowVerifier.psi muT roots lvls kap pu cm cj BlakeRowVerifier.fr PP
theorem len7 {α} {q : List α} (h : q.length = 7) : ∃ a b c d f g k, q = [a, b, c, d, f, g, k] := by
  obtain _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩⟩ := q <;> simp at h; exact ⟨_, _, _, _, _, _, _, rfl⟩
theorem v_inv {s : List Rd} {sg h1 : List E} (n : s.map (·.1.length) = [2, 1, 1, 1, 1, 1, 1]) (k : sg.length = 7) (j : h1.length = 12) : let b := s.reverse; let a6 := (b.getD 6 ([], E0)).1; let bm := b.map (·.1.getLastD E0)
    let f := roots (bm.zip [1, 2, 4, 8, 16, 32] ++ sg.zip [1, 2, 4, 8, 16, 32]) h1; let tv := b.zipIdx.map fun x => mu ch x.1.2 (if x.2 < 6 then BlakeRowVerifier.fr f.1 (6 + x.2) 0 else cj (g sg 6) 64)
    (∀ t ∈ f.2, t.v ρ = 0) → e.v ρ (g a6 0) = ((s.map (e.rv ρ)).headD (0, 0)).1 0 ∧ tv.length = 7 ∧ (∀ i < 7, e.v ρ (g tv i) = ((s.map (e.rv ρ)).map (·.2)).getD (6 - i) 0 * SlotPrograms.fi (2 ^ i) ((e.l ρ sg).getD i 0)) ∧
      e.v ρ (dot ch (b.zipIdx.map fun x => (x.1.2, if x.2 < 6 then BlakeRowVerifier.fr f.1 x.2 0 else cj (g a6 1) 64)) (ad (g a6 0 :: bm))) = runR (stI id) [] (e.v ρ (g a6 0)) (s.map (e.rv ρ)) := by
  obtain ⟨⟨a0, c0⟩, ⟨a1, c1⟩, ⟨a2, c2⟩, ⟨a3, c3⟩, ⟨a4, c4⟩, ⟨a5, c5⟩, ⟨a6, c6⟩, rfl⟩ := len7 (q := s) (by simpa using congrArg List.length n)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, rfl⟩ := len7 k
  simp only [List.map, List.cons.injEq, List.length_eq_two, List.length_eq_one_iff] at n
  obtain ⟨⟨a, m6, rfl⟩, ⟨m5, rfl⟩, ⟨m4, rfl⟩, ⟨m3, rfl⟩, ⟨m2, rfl⟩, ⟨m1, rfl⟩, ⟨m0, rfl⟩, -⟩ := n
  intro b a6 bm f tv o
  have r := fun i (x : E × ℕ) (a : _ = some x) b n => Nat.sub_self x.2 ▸ e.v_roots ρ o (i := i) a (j ▸ b) n le_rfl
  have hb : b.zipIdx = [(([m0], c6), 0), (([m1], c5), 1), (([m2], c4), 2), (([m3], c3), 3), (([m4], c2), 4), (([m5], c1), 5), (([a, m6], c0), 6)] := rfl
  have r0 := r 0 (m0, 1) rfl (by omega) (by simp); have r1 := r 1 (m1, 2) rfl (by omega) (by simp); have r2 := r 2 (m2, 4) rfl (by omega) (by simp); have r3 := r 3 (m3, 8) rfl (by omega) (by simp)
  have r4 := r 4 (m4, 16) rfl (by omega) (by simp); have r5 := r 5 (m5, 32) rfl (by omega) (by simp)
  refine ⟨rfl, rfl, fun i h => ?_, ?_⟩
  · simp only [tv, hb]; interval_cases i <;> refine (e.v_mu ρ ch _ _).trans (congrArg _ ?_)
    exacts [r 6 (s0, 1) rfl (by omega) (by simp), r 7 (s1, 2) rfl (by omega) (by simp), r 8 (s2, 4) rfl (by omega) (by simp), r 9 (s3, 8) rfl (by omega) (by simp), r 10 (s4, 16) rfl (by omega) (by simp), r 11 (s5, 32) rfl (by omega) (by simp), e.v_cj64 ρ _]
  · have r6 : e.v ρ (cj m6 64) = SlotPrograms.fi 64 (e.v ρ m6) := e.v_cj64 ρ _
    rw [hb, show bm = [m0, m1, m2, m3, m4, m5, m6] from rfl, show a6 = [a, m6] from rfl]
    simp only [f, v_dot, ps, v_ad, l, List.map, List.sum_cons, List.sum_nil, runR, stI, rv, id, List.length, List.nil_append, List.cons_append, Nat.reduceAdd, Nat.reduceLT, if_true, if_false, Nat.reduceSub, Nat.reducePow, Nat.reduceEqDiff, g,
      List.getD_cons_zero, List.getD_cons_succ, r0, r1, r2, r3, r4, r5, r6, Nat.lt_irrefl]; ring
theorem v_ip8 {p : List E} (h : p.length = 6) {Y : List E} (m : Y.length ≤ 64) : e.ps ρ (ip8 ch (eq ch (p.drop 3)) (eq ch (p.take 3)) Y ((Y.length + 7) / 8)) = ∑ x ∈ range Y.length, eqT (e.l ρ p) x * e.v ρ (g Y x) := by
  rw [sum_subset (s₂ := range ((Y.length + 7) / 8 * 8)) (range_subset_range.2 (by omega)) fun i _ n => by rw [g, List.getD_eq_default _ _ (by simpa using n), v0, mul_zero], sum_grid, ps, ip8, R, List.map_map, ← R, sum_R]
  refine sum_congr rfl fun a u => ?_
  have u := mem_range.1 u
  simp only [Function.comp, v_dot, v0, add_zero, ps_zip, eq_len, List.length_take, h, mul_sum]; refine sum_congr rfl fun i k => ?_
  have k : i < 8 := mem_range.1 k
  rw [← e.v_eq6 ρ ch h (n := 999) (by omega) (by omega), eq6, e.v_tn ρ ch _ _ (m := 8) (by simp [eq_len, h]) (by omega) (by omega), show (a * 8 + i) / 8 = a by omega, show (a * 8 + i) % 8 = i by omega, mul_assoc]
  congr 3; simp [g, sl, List.getElem?_take, k, mul_comm]
theorem rv_get (q : List Rd) (i) : (q.map (e.rv ρ)).getD i (0, 0) = e.rv ρ (q.getD i ([], E0)) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases q[i]?; simp [rv, g]; rfl; rfl
set_option maxHeartbeats 1000000 in
theorem v_arith {Msg Cell} (A : Fr F Msg Cell) {u ta q a h1 h2} (fit : e.Fits c (fun i => (w u i).v ρ) A) (o : c.P.ok = true) (k : c.okV = true) (lt : ta.length = 9) (lq : q.map (·.1.length) = c.fr.map (·.1)) (la : a.map (·.1.length) = c.ax.map (·.1))
    (l1 : h1.length = 12) (l2 : h2.length = 5) : let y := arith ch c u ta q a h1 h2 (PP ch ((a.take 6).map (·.2)) ((a.drop 13).map (·.2))); let τ := e.l ρ (ta.set 6 (C tau6.1, C tau6.2))
    (∀ t ∈ y.1, t.v ρ = 0) → A.Ari τ (q.map (e.rv ρ)) (a.map (e.rv ρ)) ∧ ∀ i < c.s.w + 2, e.v ρ (g y.2 i) = A.co (A.coOf τ (q.map (e.rv ρ))) i := by
  obtain ⟨fP, fu, fw, fm, fH, fL, fx, fτ⟩ := fit
  simp only [Par.okV, Bool.and_eq_true, decide_eq_true_eq] at k; obtain ⟨kp, k4, k1, k6, k2, k3⟩ := k
  have nq : q.length = 33 + c.s.LR := by have := congrArg List.length lq; simp [Par.fr] at this; omega
  have na : a.length = 19 + c.s.LR := by have := congrArg List.length la; simp [Par.ax] at this; omega
  unfold arith; extract_lets lr m co rh s r sg U ab n Y y1 t2 ya T1 lo hi pq gA gB el eh T2 T3 b2 T4 w3 w2 w1 rw y TShort p xi b a6 bm n6 z1 f T6' tv f2 ka y' τ
  intro z; simp only [y', List.forall_mem_append] at z ⊢; obtain ⟨⟨⟨z1', zf⟩, zg⟩, z2⟩ := z
  have nc : ∀ i j, i + j ≤ 33 + lr → (co i j).length = j := fun i j h => by simp [co, sl, nq]; omega
  have sm : ∀ i j, ((q.map (e.rv ρ)).drop i).take j = (sl q i j).map (e.rv ρ) := fun i j => by simp [sl]
  obtain ⟨d, hd⟩ : ∃ d : Co F, d = ⟨τ, e.l ρ rh, e.l ρ s, e.l ρ r, e.l ρ sg, e.l ρ U, e.v ρ (g ab.1 0), e.v ρ (g ab.1 1), e.v ρ ab.2, e.v ρ n.2⟩ := ⟨_, rfl⟩
  have cd : A.coOf τ (q.map (e.rv ρ)) = d := by simp only [hd, Fr.coOf, sm, rv_get, fL, List.map_map, l, rh, s, r, sg, U, co]; rfl
  have sq : ∀ x, e.v ρ (g (sqStep [x]) 0) = e.v ρ x ^ 2 := fun x => by rw [v_g, l_sqStep]; rfl
  have ns := nc 10 6 (by omega); have nr := nc 17 7 (by omega); have n9 := nc 1 9 (by omega); have nU := nc 31 lr (by omega); have ng := nc 24 7 (by omega)
  have e6 : ∀ x, ∀ i < 64, e.v ρ (g (tn ch hi (tn ch [x] lo)) i) = e.v ρ x * eqT (e.l ρ s) i := fun x i h => by
    have : lo.length = 8 := by simp [lo, eq_len, s, ns]
    rw [e.v_tn ρ ch _ _ (m := 8) (by simp [tn_len, this]) (by omega) (by omega), e.v_tn ρ ch _ _ this (by omega) (by omega), ← e.v_eq6 ρ ch ns (n := 999) (by omega) h, eq6, e.v_tn ρ ch _ _ this (by omega) (by omega),
      show i % 8 / 8 = 0 by omega, Nat.mod_mod]; simp only [g, List.getD_cons_zero]; ring
  have tb : e.Tb ρ gA gB pq (A.gW d.s d.th) := fun i h => by
    have : i < (tn ch hi (tn ch [ab.2] lo)).length := by simp [tn_len, hi, lo, eq_len, s, ns, h]
    simp only [Fr.gW, hd, fx, if_true, one_ne_zero, if_false, Nat.reduceEqDiff]; refine ⟨?_, ?_, ?_⟩
    · rw [← e6 _ i h]; simp [gA, g, this, v_cm, mul_comm]; exact .inl (e.k0 _)
    · rw [← sq, ← e6 _ i h]; simp [gB, g, t2]
    · obtain ⟨a, b, c, d, f, g, _, v⟩ := len7 (q := s ++ [E0]) (by simp [s, ns]); have v := (List.append_inj' (s₂ := [a, b, c, d, f, g]) v rfl).1
      simp only [pq, lo, hi, v_mu, v_eqs, v]; simp [l, eqT]; ring
  have hy := e.v_y1 ρ τ (sl q 1 9) (ta.set 6 (C tau6.1, C tau6.2)) (sqStep rh) [] 0 (e.l_sqStep ρ _) rfl (by simpa [co, lt] using n9.symm) fun x h => by
    have := List.mem_map_of_mem (f := fun x : Rd => x.1.length) h; rw [sl, List.map_take, List.map_drop, lq] at this; simpa [Par.fr, List.replicate] using this
  have h3 : e.v ρ T3 = A.SOf τ (q.map (e.rv ρ)) := by
    simp only [Fr.SOf, cd, sm, fL, fP]
    rw [e.v_plain ρ ch _ _ [], e.v_sw ρ ch (by simpa [co] using ng), e.v_plain ρ ch _ _ [], v_dot, e.v_pub ρ ch c tb k4 u A.u fu kp n9, v_dot, e.v_plain ρ ch _ _ [], v_dot, v0, show e.ps ρ (y1.zip _) + 0 = _ from (add_comm ..).trans hy.2]
    refine congrArg (fun x => runR _ _ (runR _ _ (runR _ _ x _) _) _) ?_; simp only [ps, List.map, List.sum_cons, List.sum_nil, ya, t2, sq, v_ad2, hd]; ring
  have hw : ∀ i < c.s.w, e.v ρ (g rw i) = d.be * eqT d.u i := fun i h => by
    have : i < 2 ^ lr := h.trans_le k3
    rw [e.v_tn ρ ch _ _ (m := 2 ^ lr) (by rw [eq_len, nU]) (by omega) h, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, v_eqs, hd]; rfl
  have nw : rw.length = c.s.w := by simp only [rw, tn_len, eq_len, U, nU, List.length_singleton, one_mul]; exact Nat.min_eq_left k3
  have hY : ∀ i, (e.rv ρ (q.getD (32 + lr) ([], E0))).1 (c.s.t + 1 + i) = e.v ρ (g Y i) := fun i => by simp [rv, g, Y]
  have nY : Y.length = m := by
    have := congrArg (·.getD (32 + lr) 0) lq; have u : 32 + lr < q.length := by omega
    simp only [Par.fr, List.map_append, List.map_cons, List.map_nil] at this; rw [List.getD_append_right _ _ _ _ (by simp; omega)] at this
    simp only [List.length_append, List.length_cons, List.length_map, List.length_replicate] at this; rw [show 32 + lr - _ = 1 by omega] at this
    simp [u] at this; simp [Y, u, this, Sh.K0, m]
  have h5 : e.v ρ TShort = A.T0 d (e.v ρ T3) (e.rv ρ n).1 (e.rv ρ (q.getD (32 + lr) ([], E0))).1 := by
    have p3 := e.v_pc ρ ch r E1; have p2 := e.v_pc ρ ch s w3.2; have p1 := e.v_pc ρ ch U E1; simp only [v1, one_mul, List.map_id'] at p1 p3; rw [p3.2] at p2
    rw [Fr.T0, fH]; simp only [hY]
    rw [← pads A d ⟨by omega, by simp [hd, l, U, nU, fL, lr]⟩ _ rfl (by simp [Fr.y, Fr.NS, hd, ew_len, pw_len, l, rh, s, r, sg, n9, ns, nr, ng, fL, fw, fm]; unfold Sh.NS at k2; omega) _ (fun i => e.v ρ (g rw i)) (fw ▸ hw),
      v_dot, ← add_zero (ps ..), ← e.v0 ρ, ← e.v_dot ρ ch, e.dot_by ρ ch (fun k => mu ch (g (E1 :: w1.2 :: rw) (k / 3)) (g [E1, w2.2, w3.2] (k % 3))) (fun x => dot ch x.2) (fun x => e.v ρ x.1 * e.v ρ x.2) fun x => by rw [v_dot, v0, add_zero, ps], add_comm]
    congr 1; · simp only [T4, v_dot, ps, List.map, List.sum_cons, List.sum_nil, b2, sq, Fr.out, hd, rv]; ring
    have ey : pw d.u ++ (((ew d.ta d.rho).map (d.s.prod * ·) ++ pw d.s).map (d.r.prod * ·) ++ (pw d.r ++ ([d.bb + d.th, d.ab + d.th ^ 2, 1].map (d.r.prod * ·) ++ (List.replicate 7 1 ++ d.sg)))) = y.map fun x => e.v ρ (g [E1, w2.2, w3.2] x.1) * e.v ρ x.2 := by
      have u := fun (x : F) (z : List E) => show z.map (fun t => x * e.v ρ t) = (e.l ρ z).map (x * ·) by simp [l]
      simp only [y, List.map_append, List.map_map, Function.comp_def, g, List.getD_cons_zero, List.getD_cons_succ, u, w1, w2, w3, p1, p2, p3, show e.l ρ y1 = ew τ (e.l ρ rh) from hy.1, v1, one_mul, List.map_id', List.append_assoc, hd, mul_assoc]
      simp only [l, List.map, ya, t2, sq, v_ad2, v1, List.replicate]
      exact congrArg₂ _ p1.1.symm (congrArg₂ _ ((congrArg _ hy.1.symm).trans (List.map_map ..)) (congrArg₂ _ p2.1.symm (congrArg₂ _ p3.1.symm rfl)))
    rw [ey, List.zipIdx_map, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun x h => ?_)
    have : x.1.1 < 3 := by have := List.fst_mem_of_mem_zipIdx h; simp only [y, List.mem_append, List.mem_map] at this; rcases this with (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> simp [← h]
    simp only [Function.comp, Prod.map, id, v_mu, Nat.mul_add_mod, Nat.mod_eq_of_lt this, Nat.mul_add_div (show 3 > 0 by omega), Nat.div_eq_of_lt this, add_zero, Fr.NS, fw, fm, fL, Sh.NS, lr, m]
    split_ifs <;> simp only [g, List.getD_cons_zero, List.getD_cons_succ, v1, w1, p1, hd, Nat.add_comm 2] <;> ring
  have iv := e.v_inv ρ ch (s := sl a 6 7) (by rw [sl, List.map_take, List.map_drop, la]; rfl) ng l1 zf
  have np : p.length = 6 := by simp [p, na]; omega
  refine ⟨?_, fun i h => ?_⟩
  · simp only [Fr.Ari, Fr.App, cd, ← h3, rv_get, fL, fH, fm, ← List.map_take, ← List.map_drop]; erw [← h5]
    have u := fun z : List Rd => show (z.map (e.rv ρ)).map (·.2) = e.l ρ (z.map (·.2)) by simp [l, rv]
    have z1' := e.zE0 ρ z1'; have z2 := e.zE0 ρ z2
    rw [v_dot, e.v_plain ρ ch _ _ [], CharTwo.add_eq_zero] at z1' z2; simp only [ps, List.map, List.sum_cons, List.sum_nil, add_zero] at z1' z2
    refine ⟨z1'.symm.trans ?_, Eq.trans ?_ (z2.symm.trans ?_)⟩
    · rw [v_dot, v0, add_zero, ← nY, e.v_ip8 ρ ch np (by omega), nY, v_mu, u]; erw [iv.1]; simp only [← hY, hd]; rfl
    · erw [iv.2.2.2, iv.1]; rfl
    · obtain ⟨r0, r1, r2, r3, r4, r5, r6, hr⟩ := len7 nr
      rw [e.v_psi ρ ch A d fτ np (nU.trans fL.symm) (by rw [hd]) (by rw [hd]) (by rw [hd]; exact iv.2.2.1) fun j h k v => ?_,
        e.v_muT ρ ch c A d fP fm o (by omega) (r := e.l ρ (r.take 6)) (by simp only [hd, r, hr]; rfl) (by simp [l, r, nr]) n9 (by simp [xi, na]; omega) (by rw [hd]) fun k => ?_]
      · simp only [u]; rfl
      · rw [g_R]; split; exact e.v_kap ρ ch c tb (by simp [r, nr]) k
        simp only [SlotPrograms.Prog.kap, SlotPrograms.Prog.kern]; rw [List.getD_eq_default _ _ (by omega)]; simp
      · obtain ⟨_, _, _, _, _, _, _, ht⟩ := len7 (q := tv) iv.2.1
        exact e.v_roots ρ zg (x := (g tv j, 2 ^ j - 1)) (by rw [ht]; interval_cases j <;> rfl) (by simp; omega) (by interval_cases j <;> simp) (by dsimp only; omega)
  · rw [cd, Fr.co, fw]; split_ifs with u v
    · rw [← hw i u, g, List.getD_append _ _ _ _ (by omega)]; rfl
    · rw [g, List.getD_append_right _ _ _ _ (by omega), show i - rw.length = 0 by omega, hd]; exact sq _
    · rw [g, List.getD_append_right _ _ _ _ (by omega), show i - rw.length = 1 by omega]; exact e.v1 ρ
#print axioms v_arith
end CompiledCircuits.BlakeRowVerifier.Emb
