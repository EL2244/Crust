import Twins.ToyCompleteness
import Twins.VerifierCells
/-! The honest prover of the toy, on any family of logs that can be extended by a call. -/
open Classical
noncomputable section
namespace LazyTwins.Toy
open Sys
variable {K : Type} [Field K] {a : Par K} {D D' : L (T K)} {Q n : ℕ} {X : List (Link (T K) × Rec K)}
/-- logs after n ≤ Q calls -/
structure Wld (a : Par K) (Q : ℕ) where
  P : ℕ → L (T K) → Prop
  su : ∀ {n D}, P n D → Sub (D0 a) D
  ext : ∀ {n D}, P n D → n < Q → ∀ c, ∃ D' v, P (n + 1) D' ∧ Sub D D' ∧ get D' c = some v
/-- accepted with true claims on D, and its record R is in X -/
def Sett (a : Par K) (D : L (T K)) (X : List (Link (T K) × Rec K)) (u : Node (T K)) (R : Rec K) : Prop :=
  u.rk = 0 ∧ ∃ o, run (B0 D) ((S a).ver a.reg u) = some o ∧ (S a).True' u o.2 ∧ ((S a).link u o.2, R) ∈ X
theorem Sett.mono {u R X'} (h : Sett a D X u R) (s : Sub D D') (x : X ⊆ X') : Sett a D' X' u R :=
  let ⟨r, o, h1, h2, h3⟩ := h; ⟨r, o, run_mono s.b0 h1, h2, x h3⟩
variable {w : Wld a Q}
/-- one prover run: six calls -/
theorem prove (p : w.P n D) (q : n + 6 ≤ Q) (F : (S a).Filed (get D) X) {i x root acc R} (tb : ∀ q ∈ lift R.tbl, get D q.1 = some q.2)
    (c : chk a ⟨i, 0, x⟩ R) (wd : R.word = a.mu i) (hx : run (B0 D) ((S a).stm a.reg i 0 root acc) = some x)
    (ta : (S a).tru acc) (lk : ∀ l ∈ linksOf a i R, ∃ R', (l, R') ∈ X) :
    ∃ D' l u, w.P (n + 6) D' ∧ Sub D D' ∧ (S a).Filed (get D') ((l, R) :: X) ∧ Sett a D' ((l, R) :: X) u R ∧
      u.id = i ∧ u.root = root := by
  obtain ⟨D1, v0, p1, s1, g0⟩ := w.ext p (by omega) (.inr (i, R))
  generalize hk : (S a).ks (.inl (i = .hist)) = k
  obtain ⟨D2, v1, p2, s2, g1⟩ := w.ext p1 (by omega) (.inl (.leaf k 1))
  obtain ⟨D3, v2, p3, s3, g2⟩ := w.ext p2 (by omega) (.inl (.node k 0 v1.1 0))
  obtain ⟨D4, v3, p4, s4, g3⟩ := w.ext p3 (by omega) (.inl (.root k [v2.1, 0]))
  obtain ⟨D5, v4, p5, s5, g4⟩ := w.ext p4 (by omega) (.inl (.step k 0 0 (.one i 0 x v0.1)))
  obtain ⟨D6, v5, p6, s6, g5⟩ := w.ext p5 (by omega) (.inl (.step k 1 v4.1 (.com v3.1)))
  have t4 := s5.trans s6; have t3 := s4.trans t4; have t2 := s3.trans t3; have t1 := s2.trans t2; have t0 := s1.trans t1
  have V := ver_ok (h := a.mu i) (v0 := a.mu i) (hk ▸ key_ok (w.su p6) _) (run_mono t0.b0 hx) (t2.inl g1) (t3.inl g2)
    (t4.inl g3) (s6.inl g4) (Sub.rfl.inl g5) (by simp)
  refine ⟨D6, _, _, p6, t0, fun y hy => ?_, ⟨rfl, _, V, ⟨fun c hc => ?_, fun _ => ta⟩, List.mem_cons_self⟩, rfl, rfl⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · refine ⟨⟨v0, call_ok (t1 _ _ g0), rfl⟩, ?_, fun q hq => ⟨q.2, t0 _ _ (tb q hq), rfl⟩,
        fun l hl => (lk l hl).imp fun _ => List.mem_cons_of_mem _⟩
      change a.mu i = R.word + if chk a ⟨i, 0, x⟩ R then 0 else _
      rw [if_pos c, wd, add_zero]
    · obtain ⟨h1, h2, h3, h4⟩ := F.mono t0 y hy
      exact ⟨h1, h2, h3, fun l hl => (h4 l hl).imp fun _ => List.mem_cons_of_mem _⟩
  · change c ∈ (if i = .hist then [] else [(Pi.single i 1, a.mu i)]) at hc
    split_ifs at hc
    · cases hc
    · obtain rfl := List.mem_singleton.1 hc
      change ∑ j, _ = _
      simp [Pi.single_apply]
theorem out_eq {B κ c o} (h : run B ((S a).ver κ c) = some o) : outOf a B κ c = o := by
  unfold outOf S0; rw [ver_eq (Y := ⟨linksOf a, chk a, fbad a⟩)]; exact congrArg (fun x => Option.getD x (0, [])) h
theorem facc_tru {ks : List (Node (T K))} {out ρ} (h : ∀ c ∈ ks, (S a).True' c (out c).2 ∧ (S a).leaf c.id = false) :
    (S a).tru (facc a ks out ρ) := by
  refine comb_tru fun c hc => ?_
  simp only [fcl, List.zip_map', List.mem_flatMap, List.mem_map, List.mem_cons] at hc
  obtain ⟨_, ⟨k, hk, rfl⟩, rfl | hc⟩ := hc
  exacts [(h k hk).1.2 (h k hk).2, (h k hk).1.1 c hc]
def ra (y : K) : Rec K := ⟨r0.fr, [], 0, y⟩
theorem allow_len {i} {ks : List (Node (T K))} (al : (S a).allow i (ks.map (·.id))) : ks.length ≤ 2 ∧ (i = .hist → ks = []) := by
  cases i
  · simp [List.map_eq_nil_iff.1 al]
  · simpa using (congrArg List.length al).trans_le (by simp)
  · obtain ⟨_, _, al⟩ := al; simpa using (congrArg List.length al).trans_le (by simp)
  · obtain ⟨_, _, _, _, al⟩ := al; simpa using (congrArg List.length al).trans_le (by simp)
theorem proj_len (D : L (T K)) : (proj D).length ≤ D.length := by
  induction D with
  | nil => rfl
  | cons p D ih => rcases p with ⟨_ | _, v⟩ <;> simp [proj] <;> omega
theorem chk_ok {i x root π y v z s} {ks : List (Node (T K))} {out : Node (T K) → K × Ct (T K)} (su : Sub (D0 a) D)
    (al : (S a).allow i (ks.map (·.id))) (k : ∀ c ∈ ks, c.rk = 0 ∧ run (B0 D) ((S a).ver a.reg c) = some (out c))
    {ks'} (e : ks' = ks.filter fun c => !(S a).leaf c.id)
    (h1 : get D (.inl (.fp π)) = some z) (h2 : get D (.inl (.fc 0)) = some v)
    (h3 : get D (.inl (.step (some a.k2) 0 0 (fm ks' out v.1 z.1))) = some s)
    (hx : run (B0 D) ((S a).stm a.reg i 0 root (facc a ks' out (s.2 + π))) = some x)
    {r} (ap : run (B0 D) ((S0 a).app i (ra y, 0) (ks.map (·.root))) = some r)
    (br : root = r ∨ ∃ s, get D (.inl (.trap s)) = some a.tau) (ln : D.length ≤ 22) {R}
    (hR : R = ⟨cvF (⟨a.reg, root, facc a ks' out (s.2 + π), ks, [fm ks' out v.1 z.1], 0, π⟩ : Frame (T K)), proj D, a.mu i, y⟩) :
    chk a ⟨i, 0, x⟩ R ∧ linksOf a i R = ks.map (fun c => (S a).link c (out c).2) ∧ (cvF R.fr : Frame (T K)).kids = ks := by
  have l := allow_len al
  have lk : linksOf a i R = ks.map fun c => (S a).link c (out c).2 := by
    subst hR; unfold linksOf; rw [cvF_cvF]
    exact List.map_congr_left fun c hc => congrArg (fun o : K × Ct (T K) => (S a).link c o.2) (out_eq (k c hc).2)
  subst hR
  refine ⟨⟨⟨out, holds_of (X := ⟨linksOf a, chk a, fbad a⟩) (Y := ⟨linksOf a, fun _ _ => True, fun _ _ _ _ => False⟩)
    rfl (fun _ _ e => e) ?_⟩, (proj_len D).trans ln, r, ?_,
    br.imp_right fun ⟨s, e⟩ => ⟨_, get_mem (Sub.rfl.inl e), ⟨s, rfl⟩, rfl⟩⟩, lk, ?_⟩
  · rw [cvF_cvF]
    refine ⟨hx, fun h => l.2 (of_decide_eq_true h), al, fun c hc => ⟨(k c hc).1.le, (k c hc).2⟩, lk, fun _ => ?_⟩
    subst e
    exact fold_ok ((List.length_filter_le _ _).trans l.1) (key_ok su (.inr ())) (Sub.rfl.inl h1) (Sub.rfl.inl h2) (Sub.rfl.inl h3)
  · rw [cvF_cvF]; exact (congrArg (run _) (app_a i (by rfl) _)).trans ap
  · rw [cvF_cvF]
theorem stm_ok {i root acc v} (h : get D (.inl (.hdr i 0 a.reg root acc)) = some v) :
    run (B0 D) ((S a).stm a.reg i 0 root acc) = some (if i = .hist then .inr root else .inl v.1) := by
  have := Sub.rfl.inl h
  cases i
  · rfl
  all_goals exact call_ok this
/-- E is a part of D without record calls -/
def In (D E : L (T K)) : Prop := ∀ p ∈ E, B0 D p.1 = some p.2
theorem In.le {E} (h : In D E) (c v) (e : get E c = some v) : B0 D c = some v := h _ (get_mem e)
theorem In.grow {α} {P : P (T K) α} {x E m} (h : In D E) (r : run (B0 D) P = some x) (l : Len P m) :
    ∃ E', In D E' ∧ Sub E E' ∧ E'.length ≤ E.length + m ∧ run (B0 E') P = some x := by
  obtain ⟨E', e, i⟩ : ∃ E', Ends P E (some x) E' ∧ In D E' := by
    clear l
    induction P generalizing E with
    | ret => cases r; exact ⟨E, .ret, h⟩
    | fail => cases r
    | call c k ih =>
      obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 r
      cases g : get E c with
      | none =>
        obtain ⟨E', e, i⟩ := ih v (E := (c, v) :: E) (List.forall_mem_cons.2 ⟨h1, h⟩) h2
        exact ⟨E', .new g e, i⟩
      | some u =>
        cases (h.le _ _ g).symm.trans h1
        obtain ⟨E', e, i⟩ := ih v h h2
        exact ⟨E', .old g e, i⟩
  refine ⟨E', i, e.keep, l _ _ _ e, run_mono (fun c v g => ?_) e.ran⟩
  obtain ⟨_, rfl⟩ : ∃ x, c = .inl x := (proj_mem (get_mem (i.le _ _ g))).2
  exact Sub.rfl.inl g
theorem len_call {α c} {f : K × K → α} : Len (T := T K) (.call c fun v => .ret (f v)) 1 := fun _ _ _ x => by
  cases x with
  | old _ y => cases y; simp
  | new _ y => cases y; simp
theorem In.one {E c v} (h : In D E) (g : get D (.inl c) = some v) :
    ∃ E', In D E' ∧ Sub E E' ∧ E'.length ≤ E.length + 1 ∧ get E' (.inl c) = some v := by
  obtain ⟨E', a, b, c, d⟩ := h.grow (call_ok (Sub.rfl.inl g)) (len_call (f := id))
  exact ⟨E', a, b, c, by simpa [B0_inl] using d⟩
theorem len_ver {u} : Len ((S a).ver a.reg u) 7 :=
  Len.le (n := 1 + (1 + (2 + (3 + 0)))) (Len.key.bind fun _ => Len.stm.bind fun _ => .test_bind fun e =>
    (Len.chain.le e.1.le).bind fun o => Len.bind (Len.opns _) fun _ => Len.test_bind fun _ => .ret) le_rfl
theorem len_app {i W l} : Len ((S0 a).app i W l) 1 := by
  cases i <;> rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> first | exact len_call | exact .fail | exact Len.ret.le (by omega)
theorem In.kids {E} {out : Node (T K) → K × Ct (T K)} {ks : List (Node (T K))} (h : In D E)
    (k : ∀ c ∈ ks, run (B0 D) ((S a).ver a.reg c) = some (out c)) :
    ∃ E', In D E' ∧ Sub E E' ∧ E'.length ≤ E.length + 7 * ks.length ∧ ∀ c ∈ ks, run (B0 E') ((S a).ver a.reg c) = some (out c) := by
  induction ks with
  | nil => exact ⟨E, h, .rfl, le_rfl, by simp⟩
  | cons c ks ih =>
    obtain ⟨E1, i1, s1, l1, r1⟩ := ih fun c m => k c (List.mem_cons_of_mem _ m)
    obtain ⟨E2, i2, s2, l2, r2⟩ := i1.grow (k c List.mem_cons_self) len_ver
    exact ⟨E2, i2, s1.trans s2, by simp only [List.length_cons]; omega,
      List.forall_mem_cons.2 ⟨r2, fun c m => run_mono s2.b0 (r1 c m)⟩⟩
/-- one node over settled children: ten calls -/
theorem node (p : w.P n D) (q : n + 10 ≤ Q) (F : (S a).Filed (get D) X) (i) (root π y : K) (ks : List (Node (T K)))
    (al : (S a).allow i (ks.map (·.id))) (k : ∀ c ∈ ks, ∃ R, Sett a D X c R)
    {r} (ap : run (B0 D) ((S0 a).app i (ra y, 0) (ks.map (·.root))) = some r)
    (br : root = r ∨ ∃ s, get D (.inl (.trap s)) = some a.tau) :
    ∃ D' l R u, w.P (n + 10) D' ∧ Sub D D' ∧ (S a).Filed (get D') ((l, R) :: X) ∧ Sett a D' ((l, R) :: X) u R ∧
      u.id = i ∧ u.root = root ∧ (cvF R.fr : Frame (T K)).kids = ks := by
  obtain ⟨out, ho⟩ : ∃ out : Node (T K) → K × Ct (T K), ∀ c ∈ ks, c.rk = 0 ∧ run (B0 D) ((S a).ver a.reg c) = some (out c) ∧
      (S a).True' c (out c).2 ∧ ∃ R, ((S a).link c (out c).2, R) ∈ X :=
    ⟨outOf a (B0 D) a.reg, fun c hc => by
      obtain ⟨R, r, o, h1, h2, h3⟩ := k c hc
      rw [out_eq h1]; exact ⟨r, h1, h2, R, h3⟩⟩
  generalize e : (ks.filter fun c => !(S a).leaf c.id) = ks'
  obtain ⟨D1, z, p1, s1, g1⟩ := w.ext p (by omega) (.inl (.fp π))
  obtain ⟨D2, v, p2, s2, g2⟩ := w.ext p1 (by omega) (.inl (.fc 0))
  obtain ⟨D3, s, p3, s3, g3⟩ := w.ext p2 (by omega) (.inl (.step (some a.k2) 0 0 (fm ks' out v.1 z.1)))
  obtain ⟨D4, h, p4, s4, g4⟩ := w.ext p3 (by omega) (.inl (.hdr i 0 a.reg root (facc a ks' out (s.2 + π))))
  have t2 := s3.trans s4; have t1 := s2.trans t2; have t0 := s1.trans t1
  have i0 : In D4 (D0 a) := List.forall_mem_cons.2 ⟨(w.su p4).inl (by simp [D0, LazyTwins.get]),
    List.forall_mem_cons.2 ⟨(w.su p4).inl (by simp [D0, LazyTwins.get]), by simp⟩⟩
  obtain ⟨E1, i1, u1, l1, r1⟩ := i0.kids fun c hc => run_mono t0.b0 (ho c hc).2.1
  obtain ⟨E2, i2, u2, l2, r2⟩ := i1.one (t1 _ _ g1)
  obtain ⟨E3, i3, u3, l3, r3⟩ := i2.one (t2 _ _ g2)
  obtain ⟨E4, i4, u4, l4, r4⟩ := i3.one (s4 _ _ g3)
  obtain ⟨E5, i5, u5, l5, r5⟩ := i4.one g4
  obtain ⟨E6, i6, u6, l6, r6⟩ := i5.grow (run_mono t0.b0 ap) len_app
  obtain ⟨E, i7, u7, l7, r7⟩ : ∃ E, In D4 E ∧ Sub E6 E ∧ E.length ≤ E6.length + 1 ∧
      (root = r ∨ ∃ s, get E (.inl (.trap s)) = some a.tau) := by
    rcases br with b | ⟨s, b⟩
    · exact ⟨E6, i6, .rfl, by omega, .inl b⟩
    · obtain ⟨E, x1, x2, x3, x4⟩ := i6.one (t0 _ _ b)
      exact ⟨E, x1, x2, x3, .inr ⟨s, x4⟩⟩
  have v5 := u6.trans u7; have v4 := u5.trans v5; have v3 := u4.trans v4; have v2 := u3.trans v3; have v1 := u2.trans v2
  obtain ⟨c1, c2, c3⟩ := chk_ok (u1.trans v1) al (fun c hc => ⟨(ho c hc).1, run_mono v1.b0 (r1 c hc)⟩) e.symm
    (v2 _ _ r2) (v3 _ _ r3) (v4 _ _ r4) (stm_ok (v5 _ _ r5)) (run_mono u7.b0 r6) r7
    (by have := (allow_len al).1; have : (D0 a).length = 2 := rfl; omega) rfl
  obtain ⟨D', l, u, h1, h2, h3, h4, h5, h6⟩ := prove p4 (by omega) (F.mono t0)
    (fun q hq => Sub.rfl.le _ _ (i7 q (proj_mem hq).1)) c1 rfl (stm_ok g4)
    (facc_tru fun c hc => by
      obtain ⟨x, y⟩ := List.mem_filter.1 (e ▸ hc)
      exact ⟨(ho c x).2.2.1, by simpa using y⟩)
    (fun l hl => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (c2 ▸ hl)
      exact (ho c hc).2.2.2)
  exact ⟨D', l, _, u, h1, t0.trans h2, h3, h4, h5, h6, c3⟩
/-- a derivation: a payment over a history leaf, a re-mask with a pad, a merge -/
inductive Der (K : Type) | pay (x y : K) | mask (π : K) (d : Der K) | merge (d e : Der K)
def Der.cost : Der K → ℕ | .pay .. => 22 | .mask _ d => d.cost + 10 | .merge d e => d.cost + e.cost + 11
def Der.depth : Der K → ℕ | .pay .. => 1 | .mask _ d => d.depth + 1 | .merge d _ => d.depth + 1
def Der.root : Der K → P (T K) K
  | .pay x y => .call (.inl (.app x 0)) fun v => .call (.inl (.app y v.1)) fun w => .ret w.1
  | .mask _ d => d.root
  | .merge d e => d.root.bind fun r => e.root.bind fun s => .call (.inl (.app r s)) fun w => .ret w.1
/-- a path of m slots down from u, through records of X -/
inductive Deep (a : Par K) (D : L (T K)) (X : List (Link (T K) × Rec K)) : ℕ → Node (T K) → Prop
  | zero {u R} : Sett a D X u R → Deep a D X 0 u
  | succ {m u R c} : Sett a D X u R → c ∈ (cvF R.fr : Frame (T K)).kids → Deep a D X m c → Deep a D X (m + 1) u
theorem Deep.mono {m u X'} (h : Deep a D X m u) (s : Sub D D') (x : X ⊆ X') : Deep a D' X' m u := by
  induction h with
  | zero h => exact .zero (h.mono s x)
  | succ h c _ ih => exact .succ (h.mono s x) c ih
theorem Deep.sett {m u} (h : Deep a D X m u) : ∃ R, Sett a D X u R := by cases h <;> exact ⟨_, ‹_›⟩
theorem honest (d : Der K) {n D X} (p : w.P n D) (q : n + d.cost ≤ Q) (F : (S a).Filed (get D) X) :
    ∃ D' X' u, w.P (n + d.cost) D' ∧ Sub D D' ∧ X ⊆ X' ∧ (S a).Filed (get D') X' ∧ Deep a D' X' d.depth u ∧
      u.id ≠ .hist ∧ run (get D') d.root = some u.root := by
  have tl : ∀ {x} {X : List (Link (T K) × Rec K)}, X ⊆ x :: X := fun {_ _ _} h => List.mem_cons_of_mem _ h
  induction d generalizing n D X with
  | pay x y =>
    simp only [Der.cost] at q
    obtain ⟨D1, v, p1, s1, g1⟩ := w.ext p (by omega) (.inl (.app x 0))
    obtain ⟨D2, l, R, u, p2, s2, F2, k2, i2, r2, -⟩ := node p1 (by omega) (F.mono s1) .hist v.1 0 x [] rfl (by simp)
      (call_ok (Sub.rfl.inl g1)) (.inl rfl)
    obtain ⟨D3, z, p3, s3, g3⟩ := w.ext p2 (by omega) (.inl (.app y u.root))
    obtain ⟨D4, l', R', u', p4, s4, F4, k4, i4, r4, c4⟩ := node p3 (by omega) (F2.mono s3) .base z.1 0 y [u]
      (congrArg (fun i => [i]) i2) (by simpa using ⟨_, k2.mono s3 fun _ e => e⟩)
      (call_ok (Sub.rfl.inl g3)) (.inl rfl)
    refine ⟨D4, _, u', p4, (s1.trans s2).trans (s3.trans s4), List.Subset.trans tl tl, F4,
      .succ k4 (by simp [c4]) (.zero (k2.mono (s3.trans s4) tl)), by simp [i4], ?_⟩
    simp [Der.root, (s2.trans (s3.trans s4)) _ _ g1, ← r2, s4 _ _ g3, r4]
  | mask π d ih =>
    simp only [Der.cost] at q
    obtain ⟨D1, X1, u, p1, s1, x1, F1, k1, i1, r1⟩ := ih p (by omega) F
    obtain ⟨D2, l, R, u', p2, s2, F2, k2, i2, r2, c2⟩ := node p1 (by omega) F1 .mask u.root π 0 [u]
      ⟨_, i1, rfl⟩ (by simpa using k1.sett) rfl (.inl rfl)
    exact ⟨D2, _, u', p2, s1.trans s2, List.Subset.trans x1 tl, F2, .succ k2 (by simp [c2]) (k1.mono s2 tl), by simp [i2],
      r2 ▸ run_mono s2 r1⟩
  | merge d e ih ih' =>
    simp only [Der.cost] at q
    obtain ⟨D1, X1, u, p1, s1, x1, F1, k1, i1, r1⟩ := ih p (by omega) F
    obtain ⟨D2, X2, u2, p2, s2, x2, F2, k2, i2, r2⟩ := ih' p1 (by omega) F1
    obtain ⟨D3, z, p3, s3, g3⟩ := w.ext p2 (by omega) (.inl (.app u.root u2.root))
    obtain ⟨D4, l, R, u', p4, s4, F4, k4, i4, r4, c4⟩ := node p3 (by omega) (F2.mono s3) .merge z.1 0 0 [u, u2]
      ⟨_, i1, _, i2, rfl⟩ (by simpa using ⟨(k1.mono (s2.trans s3) x2).sett, (k2.mono s3 fun _ e => e).sett⟩)
      (call_ok (Sub.rfl.inl g3)) (.inl rfl)
    refine ⟨D4, _, u', by convert p4 using 1; simp only [Der.cost]; omega, (s1.trans s2).trans (s3.trans s4),
      List.Subset.trans (List.Subset.trans x1 x2) tl, F4, .succ k4 (by simp [c4]) (k1.mono (s2.trans (s3.trans s4)) (List.Subset.trans x2 tl)), by simp [i4], ?_⟩
    simp [Der.root, run_mono (s2.trans (s3.trans s4)) r1, run_mono (s3.trans s4) r2, s4 _ _ g3, r4]
end LazyTwins.Toy
