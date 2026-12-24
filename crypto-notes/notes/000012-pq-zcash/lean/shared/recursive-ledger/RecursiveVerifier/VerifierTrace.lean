import RecursiveVerifier.HashLayerRounds
/-! The trace of the verifier's text: its segments, and which coin is which, whatever the tests say. -/
set_option linter.unusedSectionVars false
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List
open TowerProofs.ChildLayoutSteps (Cell)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {H : Hl} {Ω : H.Ok ρ B} (Hist : H.Ts → List (List K × Cell) → Prop)
noncomputable def cn (G : List (List K × Cell)) (i : ℕ) : FF := RecursiveVerifier.el (G.getD i default).2 0
noncomputable def cns (G : List (List K × Cell)) (a n : ℕ) : List FF := R n fun i => cn G (a + i)
/-- words and first coin of the segments from t to u -/
def Tc (t : H.Ts) (L : List (List K × FF)) (u : H.Ts) : Prop := ∀ G, Hist t G → ∃ F, Hist u (G ++ F) ∧ F.map (fun g => (g.1, RecursiveVerifier.el g.2 0)) = L
/-- n rounds of w words with the coins y -/
def Rs (t : H.Ts) (n w : ℕ) (y : List FF → Prop) (u : H.Ts) : Prop := Ω.Inv u ∧ ∃ L, Tc Hist t L u ∧ L.map (·.1.length) = replicate n w ∧ y (L.map (·.2))
variable {Hist} {t u v : H.Ts}
theorem Tc.nil : Tc Hist t [] t := fun G h => ⟨[], (append_nil G).symm ▸ h, rfl⟩
theorem Tc.app {a b} (h : Tc Hist t a u) (k : Tc Hist u b v) : Tc Hist t (a ++ b) v := fun G z => let ⟨F, p, q⟩ := h G z; let ⟨E, r, s⟩ := k _ p; ⟨F ++ E, append_assoc G F E ▸ r, by rw [map_append, q, s]⟩
theorem cns_at {G : List (List K × Cell)} (A L C : List (List K × FF)) (e : G.map (fun g => (g.1, RecursiveVerifier.el g.2 0)) = A ++ (L ++ C)) {a n} (p : A.length = a) (q : n ≤ L.length) : cns G a n = (L.map (·.2)).take n :=
  ext_getElem (by simp [cns, q]) fun i l _ => by
    have l : i < n := by simpa [cns] using l
    have := congrArg (·[a + i]?) e
    simp only [getElem?_map, ← p, getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, getElem?_append_left (l.trans_le q), getElem?_eq_getElem (l.trans_le q), Option.map_eq_some_iff] at this
    obtain ⟨g, g1, g2⟩ := this
    simp [cns, cn, R, ← p, g1, ← g2]
theorem cn_at {G : List (List K × Cell)} (A C : List (List K × FF)) {x} (e : G.map (fun g => (g.1, RecursiveVerifier.el g.2 0)) = A ++ x :: C) {a} (p : A.length = a) : (G.getD a default).1 = x.1 ∧ cn G a = x.2 := by
  have := congrArg (·[a]?) e
  simp only [getElem?_map, ← p, getElem?_append_right le_rfl, Nat.sub_self, getElem?_cons_zero, Option.map_eq_some_iff] at this
  obtain ⟨g, g1, rfl⟩ := this; simp [cn, ← p, g1]
variable (hs : ∀ t m f u G, Ω.St t m f u → Hist t G → ∃ c, Ω.Co u c ∧ Hist u (G ++ [(m, c)]))
include hs
theorem Tc.one {m f} (h : Ω.St t m f u) : Tc Hist t [(m, ev ρ (H.ch u))] u := fun _ z => let ⟨c, p, q⟩ := hs _ _ _ _ _ h z; ⟨_, q, by rw [← Option.some.inj (co_ch p)]; rfl⟩
theorem tc_rd (i : Ω.Inv t) (n f) : Wp ρ B (H.rd t n f) fun m => Ω.Inv m.2 ∧ (vk ρ m.1).length = n ∧ Tc Hist t [(vk ρ m.1, ev ρ (H.ch m.2))] m.2 := (Ω.rd i n f).mono fun _ h => ⟨(Ω.inv h.2).1, h.1, .one hs h.2⟩
theorem tc_sr (pd) : ∀ n t c, Ω.Inv t → Wp ρ B (sr H pd (ZS n) t c) fun o => Rs (Ω := Ω) Hist t n 6 (· = vs ρ o.1) o.2.2.2
  | 0, _, _, i => .pure ⟨i, [], .nil, rfl, rfl⟩
  | n + 1, t, c, i => by
    rw [ZS, replicate_succ, sr, ← ZS]
    exact (tc_rd hs i _ _).bind fun m h => (wp_any _).bind fun _ _ => (wp_any _).bind fun _ _ => (wp_any _).bind fun _ _ => (tc_sr pd n _ _ h.1).bind fun o ⟨a, L, b, c, d⟩ =>
      .pure ⟨a, _, h.2.2.app b, congrArg₂ cons h.2.1 c, congrArg₂ cons (by simp) d⟩
theorem tc_er : ∀ a t c, Ω.Inv t → Wp ρ B (er H a t c) fun o => Rs (Ω := Ω) Hist t a.length 6 (· = vs ρ o.1) o.2.2.2
  | [], _, _, i => .pure ⟨i, [], .nil, rfl, rfl⟩
  | _ :: n, _, _, i => (tc_rd hs i _ _).bind fun _ h => (wp_any _).bind fun _ _ => (wp_any _).bind fun _ _ => (tc_er n _ _ h.1).bind fun _ ⟨a, _, b, c, d⟩ =>
      .pure ⟨a, _, h.2.2.app b, congrArg₂ cons h.2.1 c, congrArg₂ cons rfl d⟩
variable {s : Sp}
theorem tc_zr (i : Ω.Inv t) (n) : Wp ρ B (zr H s n t) fun q => Rs (Ω := Ω) Hist t s.zk.toNat n (fun _ => True) q.2 :=
  .ite (fun z => (tc_rd hs i _ _).mono fun _ h => ⟨h.1, _, h.2.2, by rw [z]; exact congrArg (· :: []) h.2.1, trivial⟩) fun z => .pure ⟨i, [], .nil, by simp [z], trivial⟩
macro "skip" n:num : tactic => `(tactic| iterate $n (refine Wp.bind (wp_any _) ?_; intro _ _))
theorem tc_front (xs) (i : Ω.Inv t) : Wp ρ B (front H s xs t) fun f => Ω.Inv f.2 ∧ ev ρ f.1.mu = ev ρ (H.ch t) ^ 2 ^ (s.nb + 2) ∧ ∃ a x p b r q m y, Tc Hist t ((a, ev ρ f.1.z) :: (x ++ (p ++ (b, ev ρ f.1.al) :: (r ++ (q ++ [(m, y)]))))) f.2 ∧
    (a.length = 189 ∧ x.map (·.1.length) = replicate (s.nb + 8) 6 ∧ p.map (·.1.length) = replicate s.zk.toNat 6 ∧ b.length = 18 ∧ r.map (·.1.length) = replicate 8 6 ∧ q.map (·.1.length) = replicate s.zk.toNat 3 ∧ m.length = 192) ∧
    x.map (·.2) = vs ρ f.1.xz ∧ r.map (·.2) = vs ρ f.1.rl ∧ vs ρ f.1.s = R 64 (dE m) := by
  unfold front
  wp wp_sqs .. with ps, ⟨p1, p2⟩
  wp wp_pows _ two_pos with mu, ⟨-, hmu⟩
  wp tc_rd hs i _ _ with m, ⟨m1, m2, m3⟩
  skip 4
  wp tc_er hs _ _ _ m1 with xx, ⟨x1, x, x2, x3, x4⟩
  wp tc_zr hs x1 _ with q, ⟨q1, p, q2, q3, -⟩
  skip 3
  wp tc_rd hs q1 _ _ with v, ⟨v1, v2, v3⟩
  wp wp_pows _ (by norm_num) with ap, ⟨-, ha⟩
  skip 16
  wp tc_sr hs _ _ _ _ v1 with rl, ⟨r1, r, r2, r3, r4⟩
  skip 1
  wp tc_zr hs r1 _ with q', ⟨z1, z, z2, z3, -⟩
  skip 1
  wp tc_rd hs z1 _ _ with sm, ⟨s1, s2, s3⟩
  skip 3
  have lp : (ps.take (s.nb + 2)).length = s.nb + 2 := (length_map _).symm.trans ((congrArg length p1).trans (TowerProofs.OracleLayers.kr_len ..))
  rw [← pow_one (ev ρ _), ← ha 1 (by omega)] at v3; rw [length_append, len_R, lp, show 6 + (s.nb + 2) = s.nb + 8 by omega] at x3
  exact .pure ⟨s1, (hmu 1 one_le_two).trans ((pow_one _).trans (p2 _ le_rfl)), _, x, p, _, r, z, _, _, m3.app (x2.app (q2.app (v3.app (r2.app (z2.app s3))))), ⟨m2, x3, q3, v2, r3, z3, s2⟩, x4, r4, (map_R ..).trans (R_cg fun _ _ => ev_el ..)⟩
theorem tc_opening (m c) (i : Ω.Inv t) : Wp ρ B (opening H s m t c) fun o => ∃ r q a b x y d e z k, Tc Hist t (r ++ (q ++ a :: b :: ((x ++ y) ++ d :: e :: (z ++ k)))) o.2 ∧
    (r.map (·.1.length) = replicate s.k0 6 ∧ q.map (·.1.length) = replicate s.zk.toNat 6 ∧ a.1.length = 4 ∧ b.1.length = s.k1 + 1 ∧ x.map (·.1.length) = replicate s.kk 6 ∧ y.map (·.1.length) = replicate s.mm 6 ∧
      d.1.length = 3 * s.H ∧ e.1.length = s.k2 + 1 ∧ z.map (·.1.length) = replicate s.li 6 ∧ k.map (·.1.length) = replicate s.mq 6) ∧ r.map (·.2) = vs ρ o.1.rr ∧ (x ++ y).map (·.2) = vs ρ o.1.r1 ∧ k.map (·.2) = vs ρ o.1.ra := by
  unfold opening
  wp tc_sr hs _ _ _ _ i with rr, ⟨r1, r, r2, r3, r4⟩
  skip 1
  wp tc_zr hs r1 _ with q, ⟨q1, p, q2, q3, -⟩
  skip 3
  wp tc_rd hs q1 _ _ with a, ⟨a1, a2, a3⟩
  skip 1
  wp tc_rd hs a1 _ _ with b, ⟨b1, b2, b3⟩
  skip 3
  wp tc_sr hs _ _ _ _ b1 with x, ⟨x1, x', x2, x3, x4⟩
  skip 1
  wp tc_sr hs _ _ _ _ x1 with y, ⟨y1, y', y2, y3, y4⟩
  wp tc_rd hs y1 _ _ with d, ⟨d1, d2, d3⟩
  skip 3
  wp tc_rd hs d1 _ _ with e, ⟨e1, e2, e3⟩
  skip 10
  wp tc_sr hs _ _ _ _ e1 with z, ⟨z1, z', z2, z3, -⟩
  wp tc_sr hs _ _ _ _ z1 with k, ⟨-, k', k2, k3, k4⟩
  exact .pure ⟨r, p, _, _, x', y', _, _, z', k', r2.app (q2.app (a3.app (b3.app ((x2.app y2).app (d3.app (e3.app (z2.app k2))))))), ⟨r3, q3, a2, b2, x3, y3, d2, e2, z3, k3⟩, r4, by rw [map_append, x4, y4, vs, vs, vs, map_append], k4⟩
/-- The trace, field by field -/
theorem wp_trace (ky) (h0 : ∀ t, Ω.Ini ky t → Hist t []) (mh : s.mh ≤ s.mq) (xs) : Wp ρ B (ver H s ky xs) fun y => ∃ G, Hist y.2.2.2 G ∧ G.map (·.1.length) = s.sg.map (·.1) ∧ (G.headD default).1 = vk ρ xs ∧
    let n := s.nb + 8; let z := s.zk.toNat; let a := 13 + n + 2 * z; let r := cns G (a + s.k0 + z + 2) (s.kk + s.mm) ++ cns G (a + s.k0 + z + 4 + s.kk + s.mm + s.li) s.mh
    ev ρ y.1.mu = cn G 1 ^ 2 ^ (s.nb + 2) ∧ ev ρ y.1.al = cn G (3 + n + z) ∧ ev ρ y.1.z = cn G 2 ∧ vs ρ y.1.xz = cns G 3 n ∧ vs ρ y.1.rl = cns G (4 + n + z) 8 ∧
      vs ρ y.2.1 = r.take (8 - s.k0) ++ cns G a s.k0 ++ r.drop (8 - s.k0) ∧ vs ρ y.1.s = R 64 (dE (G.getD (a - 1) default).1) := by
  unfold ver
  wp wp_need _ with -, l8
  wp Ω.start _ with t0, ⟨i0, i1⟩
  wp Ω.ab i0 _ _ with t1, a1
  wp tc_rd hs (Ω.inv a1).1 _ _ with m, ⟨m1, m2, m3⟩
  wp tc_front hs _ m1 with f, ⟨f1, f2, a, x, p, b, r, q, w, y, f3, ⟨l1, l2, l3, l4, l5, l6, l7⟩, f4, f5, f6⟩
  wp tc_opening hs _ _ f1 with o, ⟨r', q', a', b', x', y', d, e, z, k, o1, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩, o2, o3, o4⟩
  skip 3
  obtain ⟨G, g1, g2⟩ := ((Tc.one hs a1).app (m3.app (f3.app o1))) [] (h0 _ i1)
  have ln : ∀ {l : List (List K × FF)} {n w}, l.map (·.1.length) = replicate n w → l.length = n := fun e => by simpa using congrArg length e
  have n2 := ln l2; have n3 := ln l3; have n5 := ln l5; have n6 := ln l6; have j1 := ln k1; have j2 := ln k2; have j5 := ln k5; have j6 := ln k6; have j9 := ln k9; have j10 := ln k10
  generalize hA : (vk ρ xs, ev ρ (H.ch t1)) = A at g2; generalize hC : (vk ρ m.1, ev ρ (H.ch m.2)) = C at g2; generalize hD : (a, ev ρ f.1.z) = D at g2; generalize hE : (b, ev ρ f.1.al) = E at g2; generalize hF : (w, y) = F at g2
  simp only [append_assoc, cons_append, nil_append] at g2
  refine .pure ⟨G, g1, ?_, by rw [headD_eq_getD, (cn_at [] _ g2 (a := 0) rfl).1, ← hA], by rw [f2, (cn_at [A] _ g2 (a := 1) rfl).2, ← hC], ?_, by rw [(cn_at [A, C] _ g2 (a := 2) rfl).2, ← hD], ?_, ?_, ?_, ?_⟩
  · have := congrArg (map (·.1.length)) g2
    subst hA hC hD hE hF
    simp only [map_map, Function.comp_def, map_cons, map_append, m2, l1, l2, l3, l4, l5, l6, l7, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10] at this
    rw [this, Sp.sg, vk, length_map, of_decide_eq_true l8]; cases s.zk <;> simp [replicate_add, -replicate_append_replicate, -reduceReplicate]
  · rw [(cn_at (A :: C :: D :: (x ++ p)) _ (by simpa using g2) (by simp; omega)).2, ← hE]
  · rw [cns_at [A, C, D] x _ g2 (a := 3) rfl n2.ge, ← f4, take_of_length_le (by simp [n2])]
  · rw [cns_at (A :: C :: D :: (x ++ (p ++ [E]))) r _ (by simpa using g2) (by simp; omega) n5.ge, ← f5, take_of_length_le (by simp [n5])]
  · rw [cns_at (A :: C :: D :: (x ++ (p ++ E :: (r ++ (q ++ [F]))))) r' _ (by simpa using g2) (by simp; omega) j1.ge,
      cns_at (A :: C :: D :: (x ++ (p ++ E :: (r ++ (q ++ F :: (r' ++ (q' ++ [a', b']))))))) (x' ++ y') _ (by simpa using g2) (by simp; omega) (by simp; omega),
      cns_at (A :: C :: D :: (x ++ (p ++ E :: (r ++ (q ++ F :: (r' ++ (q' ++ a' :: b' :: (x' ++ (y' ++ d :: e :: z))))))))) k [] (by simpa using g2) (by simp; omega) (by omega),
      take_of_length_le (l := map _ r') (by simp [j1]), take_of_length_le (l := map _ (x' ++ y')) (by simp; omega), o2, o3, o4]
    simp only [vs, map_append, map_take, map_drop]
  · rw [f6, (cn_at (A :: C :: D :: (x ++ (p ++ E :: (r ++ q)))) _ (by simpa using g2) (by simp; omega)).1, ← hF]
#print axioms wp_trace
end RecursiveVerifier.NodeText.WideChildren
