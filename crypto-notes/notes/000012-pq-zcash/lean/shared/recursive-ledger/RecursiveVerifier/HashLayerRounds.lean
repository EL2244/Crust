import RecursiveVerifier.ChildVerifierRun
import RecursiveVerifier.LayerVerifierText
/-! What a hash layer must give, and the rounds and the front over it. -/
set_option linter.unusedSectionVars false
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField List
open TowerProofs (IOP IP mle trunc readF)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek ptE σ wd)
attribute [local irreducible] Wp
abbrev Pg := IOP (List K) Cell (List K)
/-- p cuts its messages from the words b and comes to the coin k -/
inductive Snd {α : Type} : Pg α → List K → (Cell → Pg α) → Prop
  | coin {n k b} : Snd (.coin n k) b k
  | send {n k b k'} : Snd (k (b.take n)) (b.drop n) k' → Snd (.send n k) b k'
/-- Z: holders of roots. Ini: first state for a key. Inv: may absorb. Lst: may squeeze. St t m f u: the words m lead from t to u. Co t c: the coin c fits t. Lv: tree l has depth d, n strata, W words.
    Kp e t rs p a: from t, with roots rs, p accepts with result a and ends in the state e. -/
structure Hl.Ok (H : Hl) (ρ : Env) (B : ℕ → Cu → Prop) where
  Z : Type
  Ini : Leaf.D Tm → H.Ts → Prop
  (Inv Lst : H.Ts → Prop)
  St : H.Ts → List K → Bool → H.Ts → Prop
  Co : H.Ts → Cell → Prop
  Kp : {α : Type} → H.Ts → H.Ts → List Z → Pg α → α → Prop
  Rt : Z → DD → Prop
  Opn : ℕ → Z → ℕ → List K → Prop
  Lv : ℕ → ℕ → ℕ → ℕ → Prop
  start : ∀ ky, Wp ρ B (H.start ky) fun t => Inv t ∧ Ini ky t
  ab : ∀ {t}, Inv t → ∀ m f, Wp ρ B (H.ab t m f) (St t (vk ρ m) f)
  rd : ∀ {t}, Inv t → ∀ n f, Wp ρ B (H.rd t n f) fun m => (vk ρ m.1).length = n ∧ St t (vk ρ m.1) f m.2
  inv : ∀ {t m f u}, St t m f u → Inv u ∧ Lst u
  st : ∀ {t c}, Co t c → (c 0).lo = D4 ρ (H.st t)
  sq : ∀ {t}, Lst t → ∀ n hi, Wp ρ B (H.sq t n hi) fun u => ∀ c, Co t c → ∀ j < 4 + (if hi then 8 else 4) * n, (gk u j).v ρ = if hi then cw c j else wd c (8 * (j / 4) + j % 4)
  opn : ∀ {α l d n W t gr m root z} {f : List Tm → List Tm → M α} {Q : ℕ → List K → α → Prop}, Lv l d n W → Lst t → Rt z (D4 ρ root) →
    (∀ c p y, c.length = W → (vk ρ p).map ek = R m (σ^[·] (ptE y)) → Wp ρ B (f c p) (Q y (vk ρ c))) → Wp ρ B (H.opn t l d n gr W m root f) fun A =>
    ∃ Xf, ∃ (X : ℕ → ℕ) (cs : ℕ → List K), (∀ c, Co t c → qc gr n d c = some (Xf, ev ρ A.2)) ∧ (∀ j, (ps _ _ Xf j : ℕ) = X j ∧ Opn l z (X j) (cs j)) ∧ A.1.length = n ∧ ∀ y, ∀ j < n, Q (X j) (cs j) (A.1.getD j y)
  coin : ∀ {α t m u e rs k} {p q : Pg α} {a}, St t m false u → Snd p m k → (∀ c, Co u c → k c = q) → Kp e u rs q a → Kp e t rs p a
  root : ∀ {t m u}, St t m true u → ∃ z, Rt z (.of (m.getD · 0) 0) ∧ ∀ {α e rs k n} {p q : Pg α} {a}, Snd p (m.drop 4) k → (∀ c, Co u c → k c = q) → Kp e u (rs ++ [z]) q a → Kp e t rs (.commit n p) a
  read : ∀ {α e t rs l z j c} {k : List K → Pg α} {a}, rs[l]? = some z → Opn l z j c → Kp e t rs (k c) a → Kp e t rs (.read l j k) a
  ret : ∀ {α t rs} {a : α}, Inv t → Kp t t rs (.ret a) a
  map : ∀ {α β e t rs} {p : Pg α} {a} (g : α → β), Kp e t rs p a → Kp e t rs (p.bind fun x => .ret (g x)) (g a)
variable {ρ : Env} {B : ℕ → Cu → Prop} {H : Hl} (Ω : H.Ok ρ B) {α β γ : Type}
/-- p leads from t to u with the result b -/
def Fw (t : H.Ts) (p : IP (List K) Cell β) (b : β) (u : H.Ts) : Prop := ∀ α e rs κ (a : α), Ω.Kp e u rs (κ b) a → Ω.Kp e t rs (p.andThen κ) a
variable {Ω} {t u v e : H.Ts}
local notation "FW" => Fw Ω
theorem co_ch {c} (h : Ω.Co t c) : ch c = some (ev ρ (H.ch t)) := by have := Ω.st h; exact congrArg (some <| iF ·) (T.ext (congrArg (·.a) this) (congrArg (·.b) this) (congrArg (·.c) this))
theorem wp_rd (i : Ω.Inv t) (n f) : Wp ρ B (H.rd t n f) fun m => (vk ρ m.1).length = n ∧ Ω.St t (vk ρ m.1) f m.2 := Ω.rd i n f
theorem wp_s1 (i : Ω.Lst t) : Wp ρ B (H.sq t 1 false) fun u => ∀ c, Ω.Co t c → ∀ j < 8, (gk u j).v ρ = cw c j := (Ω.sq i 1 false).mono fun _ h c y j l => (h c y j l).trans (by interval_cases j <;> rfl)
/-- a message, tests, then a challenge -/
theorem ask {m rs C n} {a : α} (h : m.length = n ∧ Ω.St t m false u) {π : Cell → Option C} {y} (c : ∀ c, Ω.Co u c → π c = some y) {f : List K → IP (List K) Cell β} {κ} {f' : C → IP (List K) Cell γ} {κ'}
    (q : (f m).andThen κ = (IP.chal π f').andThen κ') (z : Ω.Kp e u rs ((f' y).andThen κ') a) : Ω.Kp e t rs ((IP.send n f).andThen κ) a :=
  Ω.coin h.2 (.send (by rw [take_of_length_le h.1.le, q]; exact .send .coin)) (fun x g => by simp only [c x g]) z
theorem wp_rc (i : Ω.Inv t) (n) : Wp ρ B (H.rd t n true) fun m => (vk ρ m.1).length = n ∧ (Ω.Inv m.2 ∧ Ω.Lst m.2) ∧ ∃ z, Ω.Rt z (D4 ρ (q4 m.1 0)) ∧
    ∀ α C j (π : Cell → Option C) y β (f : List K → C → IP (List K) Cell β) (κ : List K → β → Pg α) e rs (a : α), (∀ c, Ω.Co m.2 c → π c = some y) → let x := ((vk ρ m.1).drop 4).take j
      Ω.Kp e m.2 (rs ++ [z]) ((f x y).andThen (κ x)) a → Ω.Kp e t rs (.commit 0 (.send j fun x => (IP.chal π (f x)).andThen (κ x))) a ∧ Ω.Kp e t rs (.commit 0 ((IP.chal π (f x)).andThen (κ x))) a :=
  (Ω.rd i n true).mono fun _ h => let ⟨z, p, q⟩ := Ω.root h.2; ⟨h.1, Ω.inv h.2, z, D4_q4 .. ▸ p, fun _ _ _ _ _ _ _ _ _ _ _ c y =>
    ⟨q (.send (.send .coin)) (fun x g => by simp only [c x g]) y, q (.send .coin) (fun x g => by simp only [c x g]) y⟩⟩
theorem reads {rs l z} {a : α} (h : rs[l]? = some z) : ∀ (n) (X : Fin n → ℕ) (c : Fin n → List K) (f : (Fin n → List K) → Pg α), (∀ j, Ω.Opn l z (X j) (c j)) → Ω.Kp e t rs (f c) a → Ω.Kp e t rs (readF l n X f) a
  | 0, _, c, f, _, y => by rwa [show c = Fin.elim0 from funext (·.elim0)] at y
  | n + 1, X, c, f, p, y => Ω.read h (p 0) (reads h n (fun i => X i.succ) (Fin.tail c) (fun d => f (Fin.cons (c 0) d)) (fun i => p i.succ) (by rwa [Fin.cons_self_tail]))
theorem Fw.ret {b c : β} (e : b = c) : FW t (.ret b) c t := fun _ _ _ _ _ h => e ▸ h
theorem Fw.bind {p b} {f : β → IP (List K) Cell γ} {c} (h : FW t p b u) (y : FW u (f b) c v) : FW t (p.bind f) c v := fun _ _ _ _ _ z => bind_then p f _ ▸ h _ _ _ _ _ (y _ _ _ _ _ z)
theorem Fw.msg {C m n} (h : m.length = n ∧ Ω.St t m false u) {π : Cell → Option C} {y} (e : ∀ c, Ω.Co u c → π c = some y) {f : List K → C → IP (List K) Cell β} {b} (z : FW u (f m y) b v) :
    FW t (.send n fun e => IP.chal π (f e)) b v := fun _ _ _ _ _ q => ask h e rfl (z _ _ _ _ _ q)
theorem Fw.two {δ p b c} {q : β → IP (List K) Cell γ} (f : β → γ → δ) (h : FW t p b u) (y : FW u (q b) c v) : FW t (p.bind fun o => (q o).bind fun y => .ret (f o y)) (f b c) v := h.bind (y.bind (.ret rfl))
theorem wp_sr (pd) : ∀ n t c, Ω.Inv t → Wp ρ B (sr H pd (ZS n) t c) fun o => Ω.Inv o.2.2.2 ∧ o.1.length = n ∧ (o.2.2.1.filter (!·.1)).length = 2 * n ∧
    ∀ C l, C = ev ρ c → ∃ l', (pd → l' = padv ρ o.2.2.1 l) ∧ FW t (RecursiveVerifier.sr dE ch n C l) (vs ρ o.1, ev ρ o.2.1, l') o.2.2.2
  | 0, _, _, i => .pure ⟨i, rfl, rfl, fun _ l e => ⟨l, fun _ => rfl, .ret (by rw [e]; rfl)⟩⟩
  | n + 1, t, c, i => by
    rw [ZS, replicate_succ, sr, ← ZS]
    wp wp_rd i _ _ with m, hm
    wp wp_mad .. with u, hu
    wp wp_mad .. with c', hc
    wp (Wp.ite (Φ := fun y => pd → ev ρ y = ev ρ (H.ch m.2) + ev ρ (H.ch m.2) * ev ρ (H.ch m.2)) (fun _ => (wp_mad ..).mono fun _ e _ => by simp [e, add_comm]) fun n => .pure fun e => (n e).elim) with y, hy
    wp wp_sr pd n _ _ (Ω.inv hm.2).1 with o, ⟨o1, o2, o3, o4⟩
    refine .pure ⟨o1, congrArg (· + 1) o2, by simp [o3]; omega, fun C l e => ?_⟩
    obtain ⟨l', p, q⟩ := o4 (nx C (dE (vk ρ m.1) 0) (dE (vk ρ m.1) 1) (ev ρ (H.ch m.2))) (pl l (ev ρ (H.ch m.2))) (by simp [hc, hu, nx_eq, e, el0, el3])
    exact ⟨l', fun z => by simp [p z, padv, pl, hy z], .msg hm (fun _ => co_ch) (q.bind (.ret (by simp [vs])))⟩
theorem wp_er : ∀ a t c, Ω.Inv t → Wp ρ B (er H a t c) fun o => Ω.Inv o.2.2.2 ∧ o.1.length = a.length ∧ (o.2.2.1.filter (!·.1)).length = 2 * a.length ∧
    ∀ C l, C = ev ρ c → FW t (RecursiveVerifier.er dE ch (vs ρ a) C l) (vs ρ o.1, ev ρ o.2.1, padv ρ o.2.2.1 l) o.2.2.2
  | [], _, _, i => .pure ⟨i, rfl, rfl, fun _ l e => .ret (by rw [e]; rfl)⟩
  | a :: n, t, c, i => by
    rw [er]
    wp wp_rd i _ _ with m, hm
    wp wp_mad .. with u, hu
    wp wp_dot .. with c', hc
    wp wp_er n _ _ (Ω.inv hm.2).1 with o, ⟨o1, o2, o3, o4⟩
    exact .pure ⟨o1, congrArg (· + 1) o2, by simp [o3]; omega, fun C l e => .msg hm (fun _ => co_ch) ((o4 _ _ (by simp [hc, hu, e, el0, el3, add_comm])).bind (.ret (by simp [vs, padv, hu, add_comm])))⟩
variable {S : Shp} {d : ℕ} {mb : ℕ → ℕ → ℕ → Bool}
theorem wp_zr (i : Ω.Inv t) (n) : Wp ρ B (zr H (sp S d) n t) fun q => Ω.Inv q.2 ∧ if S.zk then (vk ρ q.1).length = n ∧ Ω.St t (vk ρ q.1) false q.2 else q = ([], t) :=
  .ite (fun z => (wp_rd i _ _).mono fun _ h => ⟨(Ω.inv h.2).1, (if_pos z).mpr h⟩) fun z => .pure ⟨i, (if_neg z).mpr rfl⟩
theorem fw_zr {n q Mg} (h : if S.zk then (vk ρ q.1).length = 3 * n ∧ Ω.St t (vk ρ q.1) false q.2 else q = ([], t)) (c l) : let y := ev ρ (if S.zk then (H.ch q.2) else Z)
    ∃ l', (S.zk → l' = l ++ R n fun i => y ^ (i + 1)) ∧ FW t ((frM S mb Mg).zr dE n c l) (y, c + ∑ i ∈ Finset.range n, y ^ (i + 1) * dE (vk ρ q.1) i, l') q.2 := by
  unfold Fr.zr; dsimp only; split
  · rw [if_pos ‹_›] at h; exact ⟨_, fun _ => rfl, .msg h (fun _ => co_ch) (.ret rfl)⟩
  · rw [if_neg ‹_›] at h; subst h; exact ⟨l, fun e => absurd e ‹_›, .ret (by simp)⟩
attribute [local irreducible] dual dwK frK ek be iF
set_option maxHeartbeats 1600000 in
theorem wp_front (mb) (xs) (i : Ω.Inv t) : Wp ρ B (front H (sp S d) xs t) fun f => (Ω.Inv f.2 ∧ f.1.t.st = H.st t ∧ ev ρ f.1.mu = ev ρ f.1.t.ch ^ 2 ^ (S.nb + 2)) ∧ FoOk ρ S mb f.1 ∧ ∀ Mg, V1 ρ S mb f.1 → ∃ l, (S.zk → l = padv ρ f.1.P (padTable ρ S mb f.1)) ∧
    FW t (frontK (frM S mb Mg) (fk ρ xs) (ev ρ (H.ch t))) (tabA ρ S mb Mg f.1, ev ρ f.1.c, l) f.2 := by
  unfold front
  wp wp_sqs .. with ps, ⟨p1, p2⟩
  wp wp_pows _ two_pos with mu, ⟨-, hmu⟩
  wp wp_rd i _ _ with m, hm
  wp wp_sqs .. with zp, ⟨-, hz⟩
  wp wp_div .. with q0, h0
  wp wp_horner .. with c0, h1
  wp wp_mul .. with c1, h2
  wp wp_er _ _ _ (Ω.inv hm.2).1 with xx, ⟨x1, x2, x3, x4⟩
  wp wp_zr x1 _ with q, ⟨q1, q2⟩
  generalize hl1 : (if (sp S d).zk then (H.ch q.2) else Z) = l1
  wp wp_mad .. with c2, h3
  wp wp_mad .. with c3, h4
  wp wp_mul .. with l11, h5
  wp wp_rd q1 _ _ with v, hv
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
  wp wp_sr _ _ _ _ (Ω.inv hv.2).1 with rl, ⟨r1, r2, r3, r4⟩
  wp wp_prod .. with s0, hs
  wp wp_zr r1 _ with q', ⟨q3, q4⟩
  generalize hl2 : (if (sp S d).zk then (H.ch q'.2) else Z) = l2
  wp wp_mad .. with c8, h13
  wp wp_rd q3 _ _ with sm, hsm
  wp wp_s1 (Ω.inv hsm.2).2 with u, hu
  wp wp_any _ with v1, -
  wp wp_flv (fun a j => ev ρ (el u (4 * (j / 32))) * (∑ b ∈ Finset.range 64, ek ((dual.getD j #[]).getD b 0) * fn ρ (els sm.1 64) b) + a * a) (fun a j => (wp_dot0 _).mono fun y e => by
    rw [e, dv_cons, dv_cons, dv_nil, add_zero, ev_def ⟨lin _ _, _, _⟩]; simp only [ek_lin, fn, ev_def (g _ _), mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, show ek 0 = 0 from TowerProofs.HiddenFolds.ek_0, zero_add]) _ _ with a, h14
  rw [foldl_reverse, ev_Z, ← ring_eq _ _ be _ fun _ a _ b => dual_eq a b] at h14
  have lp : (ps.take (S.nb + 2)).length = S.nb + 2 := (length_map _).symm.trans ((congrArg length p1).trans (TowerProofs.OracleLayers.kr_len ..))
  replace x2 : xx.1.length = S.nb + 8 := by rw [x2, length_append, len_R]; exact (congrArg _ lp).trans (by omega)
  have s6 : ev ρ (g zp 6 + g zp 4 + (g zp 2 + (H.ch m.2))) = (S.fr mb).s6 (ev ρ (H.ch m.2)) := by rw [Fr.s6, s6_eq, ← hz 6 le_rfl, ← hz 4 (by omega), ← hz 2 (by omega)]; simp only [ev_add]; rfl
  have hμ : ev ρ (g mu 1) = ev ρ (H.ch t) ^ 2 ^ (S.nb + 2) := (hmu 1 one_le_two).trans ((pow_one _).trans (p2 _ le_rfl))
  have m2 : ev ρ (g mu 2) = ev ρ (g mu 1) ^ 2 := (hmu 2 le_rfl).trans (by rw [show ev ρ (g mu 1) = _ from hmu 1 one_le_two, pow_one])
  have a1 : ev ρ (g ap 1) = ev ρ (H.ch v.2) := (ha 1 (by omega)).trans (pow_one _)
  replace ha : ∀ i ≤ 8, ev ρ (g ap i) = ev ρ (g ap 1) ^ i := a1 ▸ ha
  have e8 : ∀ i < 8, fn ρ e i = TowerProofs.eqT (((vs ρ xx.1).drop 3).take 3) i := fun i l => by rw [he, trunc, if_pos l, vs, vs, map_take, map_drop]
  refine .pure ⟨⟨(Ω.inv hsm.2).1, rfl, hμ⟩, ⟨x2, r2, len_R .., ha 8 le_rfl, hs, ⟨s6, fun z => by rw [z] at h0; simp at h0⟩, fun z => by rw [← hl2, if_neg (by simp [sp, z]), ev_Z], ⟨by simp [ZS, d1], fun j l => ?_⟩, by simp [vs, ha 2], by
    simp [x3, r3, show (sp S d).nb = S.nb from rfl, lp, -length_take]; omega⟩, fun Mg hv1 => ?_⟩
  · simp only [fn_app, length_append, length_cons, length_nil, ZS, length_replicate, length_map, d1, Fr.cf]
    have f : ∀ (h : E × E → E) i, h (Z, Z) = Z → fn ρ (dd.map h) i = ev ρ (h (dd.getD i (Z, Z))) := fun h i z => by rw [fn, g, ← z, getD_map, z]
    by_cases j16 : j < 16
    · interval_cases j <;> simp [fn, g, ← ha, m2, hdc, show ev ρ (e[0]?.getD Z) = _ from e8 0 (by omega), dw_eq, mul_comm]
      exacts [ha 3 (by omega), ha 4 (by omega), ha 5 (by omega), .inl (.inl m2)]
    by_cases j24 : j < 24
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg j16, if_pos j24, f _ _ rfl, (d2 _ _ (by omega)).1, dw_eq (by omega), e8 _ (by omega), ← ha 6 (by omega), mul_comm]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg j16, if_neg j24, f _ _ rfl, (d2 _ _ (by omega)).2, e8 _ (by omega), ← ha 7 (by omega)]; rfl
  obtain ⟨L1, z1, w1⟩ := fw_zr (n := 2) (mb := mb) (Mg := Mg) q2 (ev ρ xx.2.1) (padv ρ xx.2.2.1 ((List.range 63).map fun j => ev ρ (H.ch m.2) ^ j * (S.fr mb).s6 (ev ρ (H.ch m.2))))
  rw [show (if S.zk then (H.ch q.2) else Z) = l1 from hl1] at z1 w1
  obtain ⟨L2, z2, w2⟩ := r4 _ (L1 ++ (List.range 6).map fun i => ev ρ l1 * ev ρ (H.ch v.2) ^ Fr.ex i) rfl
  obtain ⟨L3, z3, w3⟩ := fw_zr (n := 1) (mb := mb) (Mg := Mg) q4 (ev ρ rl.2.1) L2
  rw [show (if S.zk then (H.ch q'.2) else Z) = l2 from hl2] at z3 w3
  refine ⟨L3, fun z => ?_, .msg hm (fun _ => co_ch) (.bind (b := (vs ρ xx.1, ev ρ xx.2.1, padv ρ xx.2.2.1 _)) ?_ (w1.bind (.msg hv (fun _ => co_ch) (.bind (b := (vs ρ rl.1, ev ρ rl.2.1, L2)) ?_ (w3.bind (.msg hsm (y := (ev ρ (el u 0), ev ρ (el u 4))) (fun c y => ?_) (.ret ?_)))))))⟩
  · rw [z3 z, z2 rfl, z1 z, padv_app, padv_app, padv_app, padv_add, padTable]
    simp [padv, vs, R, range_succ, Fr.ex, h5, k1, k2, k3, k4, k5, k6, ← a1, ← ha, _root_.sq]
  · have := x4 (∑ j ∈ Finset.range 63, ev ρ (H.ch m.2) ^ j * (S.fr mb).s6 (ev ρ (H.ch m.2)) * dE (vk ρ m.1) j) ((List.range 63).map fun j => ev ρ (H.ch m.2) ^ j * (S.fr mb).s6 (ev ρ (H.ch m.2))) (by
      rw [h2, h1, s6, Finset.sum_mul, els, len_R, ← els, fn_els]; exact Finset.sum_congr rfl fun j l => by rw [trunc, if_pos (Finset.mem_range.1 l)]; ring)
    rwa [vs, map_append, ← vs, ← vs, r6_eq, p1] at this
  · convert w2 using 2
    simp only [h12, h11, h10, h9, h8, h7, h6, h4, h3, dv_cons, dv_nil, ev_add, ev_el, el0, el3, fn_mapk, m2, hμ, Finset.sum_range_succ, Finset.sum_range_zero, Fr.ex, getD_cons_succ, getD_cons_zero, vs, map_take]
    rw [ha 2 (by omega), ha 3 (by omega), ha 4 (by omega), ha 6 (by omega), ha 7 (by omega), ha 8 (by omega), a1]; ring
  · have := hu c y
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
end RecursiveVerifier.NodeText.WideChildren
