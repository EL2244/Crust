import NistP.Small.Early
import NistP.Small.X86.InvertWide
/-! # The passes, the start and the end -/
namespace NistP.Small.X86.Invert
open Isa NistP.Inversion NistP.Small.Inv NistP.Cert.Inv NistP.Arith
set_option exponentiation.threshold 700
variable {F : Calls} {σ : ℕ → W} {m n : ℕ} {md la rd : ℕ}

theorem at_ {t : Word.Table} (ok : tableOk t) {i : ℕ} {f} (h : t[i]? = some (some f)) (x) : (meaning t).fn i x = f.eval (meaning t) x := ((meaning_ok ok).1 i f h x).1
theorem len_ {t : Word.Table} (ok : tableOk t) {i : ℕ} {f} (h : t[i]? = some (some f)) (x) : ((meaning t).fn i x).length = f.outs.length := by rw [at_ ok h]; simp [Fn.eval]

theorem then_eval {f g n a b} {x : List W} (l : x.length = n) (l1 : (F.fn f x).length = a) (l2 : ∀ y, (F.fn g y).length = b) : (thenFn f g n a b).eval F x = F.fn g (F.fn f x) := by
  obtain ⟨σ, s, e, z⟩ := opened (F := F) (thenFn f g n a b) x (by simp only [thenFn, wfBody, Stmt.atoms, Stmt.width, nodes_lt (Nat.zero_add n).le, nodes_lt le_rfl]; rfl) l
  simp only [thenFn, Sat, Stmt.Sat, Stmt.width, nodes_eval] at s e
  rw [← e] at s
  rw [← seg_of s.1 l1] at s
  rw [z, seg_of s.2.1 (l2 _)]; exact nodes_eval ..

theorem split80 {f g d e z : List W} (lf : f.length = 18) (lg : g.length = 18) (ld : d.length = 18) (le : e.length = 18) (h : f ++ g ++ (d ++ e) ++ z = seg σ 0 80) :
    f = seg σ 0 18 ∧ g = seg σ 18 18 ∧ d = seg σ 36 18 ∧ e = seg σ 54 18 ∧ z = seg σ 72 8 := by
  rw [seg_add 0 72 8, seg_add 0 36 36, seg_add 0 18 18, seg_add (0 + 36) 18 18] at h
  obtain ⟨h, z⟩ := List.append_inj h (by simp [*])
  obtain ⟨a, b⟩ := List.append_inj h (by simp [*])
  exact ⟨(List.append_inj a (by simp [*])).1, (List.append_inj a (by simp [*])).2, (List.append_inj b (by simp [*])).1, (List.append_inj b (by simp [*])).2, z⟩

theorem pass_eval (H : Parts n m F md la rd) {f g d e : List W} (lf : f.length = 18) (lg : g.length = 18) (ld : d.length = 18) (le : e.length = 18) (u v q r y a b w : W) :
    let f' := (F.fn 4 ([u <<< 3, v <<< 3] ++ f ++ g)).take 18
    let G := F.fn 4 ([r <<< 3, q <<< 3] ++ g ++ f)
    ∀ z, F.fn 17 [a, b, y, f'.getD 0 0, f'.getD 1 0, (G.take 18).getD 0 0, (G.take 18).getD 1 0] = z → z.length = 7 →
    (passFn md).eval F (f ++ g ++ (d ++ e) ++ [u, v, q, r, y, a, b, w]) = f' ++ G.take 18 ++ ((F.fn md ([u <<< 3, v <<< 3] ++ d ++ e)).take 18 ++
      (F.fn md ([r <<< 3, q <<< 3] ++ e ++ d)).take 18) ++ (z ++ [(F.fn 15 (G.getD 18 0 :: G.take 18)).getD 0 0]) := by
  intro f' G z hz lz
  obtain ⟨σ, s, x, t⟩ := opened (F := F) (passFn md) (f ++ g ++ (d ++ e) ++ [u, v, q, r, y, a, b, w]) (by rfl) (by simp [passFn, *])
  rw [t]; clear t
  obtain ⟨x1, x2, x3, x4, x5⟩ := split80 lf lg ld le x
  simp only [seg, List.range, List.range.loop, List.map, List.cons.injEq, Nat.reduceAdd] at x5
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, -⟩ := x5
  simp only [passFn, o, k, List.range, List.range.loop, List.map, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, evN, evC, List.map_append, List.map_cons, List.map_nil,
    nodes_eval, Nat.reduceAdd, ← x1, ← x2, ← x3, ← x4, ← y0, ← y1, ← y2, ← y3, ← y4, ← y5, ← y6] at s ⊢
  obtain ⟨s0, s1, s2, s3, c0, c1, c2, c3, c4, c5, -⟩ := s
  replace s0 : σ 80 = u <<< 3 := s0; replace s1 : σ 81 = v <<< 3 := s1; replace s2 : σ 82 = q <<< 3 := s2; replace s3 : σ 83 = r <<< 3 := s3
  simp only [s0, s1, s2, s3] at c0 c1 c2 c3
  have e0 : f' = seg σ 84 18 := (congrArg (List.take 18) (seg_of c0 (H.exact.2.2 _))).trans (take_seg (a := 18) (b := 1))
  have e1 : G = seg σ 103 19 := seg_of c1 (H.exact.2.2 _)
  have e1' : G.take 18 = seg σ 103 18 := e1 ▸ take_seg (a := 18) (b := 1)
  rw [e0, e1', seg_getD (by omega), seg_getD (by omega), seg_getD (by omega), seg_getD (by omega)] at hz
  erw [hz] at c5
  rw [e0, e1', seg_of c5 lz, c4 0 (by omega), show G.getD 18 0 = σ 121 by rw [e1, seg_getD (by omega)]]
  erw [seg_of c2 (H.mod.2.2.2.2 _), seg_of c3 (H.mod.2.2.2.2 _), take_seg (a := 18) (b := 2), take_seg (a := 18) (b := 2)]

theorem or_zero {x : List W} (w : n = 13 ∨ n = 17) (l : x.length = 19) (h : ((orFn n).eval F x).getD 0 0 = 0) : ∀ i < n + 2, x.getD i 0 = 0 := by
  obtain ⟨σ, s, e, t⟩ := opened (F := F) (orFn n) x (by rcases w with rfl | rfl <;> decide) l
  rw [t] at h
  intro i hi
  rw [e, seg_getD (show i < (orFn n).nIn from show i < 19 by omega)]
  rcases w with rfl | rfl
  all_goals
    simp only [orFn, o, List.range, List.range.loop, List.map, Sat, Stmt.Sat, Stmt.width, evN, evC, Op.eval, Nat.reduceAdd, List.getD_cons_zero] at s h hi
    simp only [s, show (0 : W) = 0#64 from rfl, BitVec.or_eq_zero_iff] at h
    interval_cases i <;> simp [h]

theorem tail_eval (H : Parts n m F md la rd) {f g d e z : List W} (lf : f.length = 18) (lg : g.length = 18) (ld : d.length = 18) (le : e.length = 18) (lz : z.length = 8) :
    (tailFn la rd).eval F (f ++ g ++ (d ++ e) ++ z) = F.fn rd (F.fn 6 ((F.fn la ([(1 - (f.getD 0 0 &&& 2)) <<< 20 <<< 3, word 0] ++ d ++ e)).take 18)) := by
  obtain ⟨σ, s, x, t⟩ := opened (F := F) (tailFn la rd) (f ++ g ++ (d ++ e) ++ z) (by rfl) (by simp [tailFn, *])
  rw [t]; clear t
  obtain ⟨x1, -, x3, x4, -⟩ := split80 lf lg ld le x
  simp only [tailFn, o, k, Sat, Stmt.Sat, Stmt.width, evN, evC, List.map_append, List.map_cons, List.map_nil, nodes_eval, Nat.reduceAdd, ← x3, ← x4] at s ⊢
  obtain ⟨a, b, c, d', e', -⟩ := s
  have a := a 0 (by omega)
  rw [show σ 0 = f.getD 0 0 by rw [x1, seg_getD (by omega)], H.sign] at a
  replace b : σ 81 = (1 - (f.getD 0 0 &&& 2)) <<< 20 <<< 3 := b.trans (by rw [show σ 80 = _ from a]; rfl)
  rw [b] at c
  erw [seg_of c (H.fin.2.2.2 _), take_seg (a := 18) (b := 2), seg_of d' (H.leave.2 _), seg_of e' (H.reduce _).1]

abbrev state (m : ℕ) (X : ℤ) (i : ℕ) : Inversion.State := run halfDelta (Inversion.start m X) (27 * i)

/-- Before group i: the matrix T waits, and leads to the state after 27 i steps; from i = 1 on the long numbers are those after 27 (i − 1) steps. -/
def At (n m : ℕ) (c X : ℤ) (i : ℕ) (y : List W) : Prop :=
  ∃ (f g d e : List W) (A B D E : ℤ) (T : Mat) (u q a b w : W), y = f ++ g ++ (d ++ e) ++ [u, word T.v, q, word T.r, word (state m X i).y, a, b, w] ∧
    (Long n tight f A ∧ Long n tight g B ∧ Long n tight d D ∧ Long n loose e E ∧ Top n e) ∧ lo u = lo (word T.u) ∧ lo q = lo (word T.q) ∧ T.RowsLe (2 ^ 27) ∧
    (2 : ℤ) ^ 27 ∣ a.toNat - (state m X i).f ∧ (2 : ℤ) ^ 27 ∣ b.toNat - (state m X i).g ∧ |A| ≤ m ∧ |B| ≤ m ∧
    2 ^ 27 * (state m X i).f = T.u * A + T.v * B ∧ 2 ^ 27 * (state m X i).g = T.q * A + T.r * B ∧
    Tracks m X c A D ∧ Tracks m X c B E ∧ |D| ≤ (i + 2) * m ∧ |E| ≤ (i + 2) * m ∧
    (X = 0 → (m : ℤ) ∣ D ∧ T.v = 0) ∧ ∀ j, i = j + 1 → A = (state m X j).f ∧ (w = 0 → (state m X j).g = 0)

theorem At.length {X c i y} (h : At n m c X i y) : y.length = 80 := by
  obtain ⟨f, g, d, e, _, _, _, _, _, _, _, _, _, _, rfl, ⟨a, b, c, k, -⟩, -⟩ := h; simp [a.len, b.len, c.len, k.len]

theorem lo_eight {u : W} {a : ℤ} (h : lo u = lo (word a)) : lo (u <<< 3) = lo (word (8 * a)) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, lo_mul, h, mul_comm, ← word_mul, lo_mul]; rfl

theorem fine0 (w : n = 13 ∨ n = 17) : (sideOk (rowIn n tight loose) ∧ sideOk (modSpec n m 0 tight loose).out ∧ tight ≤ loose ∧ loose ≤ loose) ∧
    (sideOk (rowIn n loose tight) ∧ sideOk (modSpec n m 0 loose tight).out ∧ loose ≤ loose ∧ tight ≤ loose) ∧
    sideOk (rowIn n tight loose) ∧ sideOk (modSpec n m (2 ^ 29) tight loose).out ∧ tight ≤ loose ∧ loose ≤ loose := by
  rcases w with rfl | rfl <;> exact ⟨⟨by decide, rfl, by decide, le_rfl⟩, ⟨by decide, rfl, le_rfl, by decide⟩, by decide, rfl, by decide, le_rfl⟩

theorem Parts.pass (H : Parts n m F md la rd) (odd : m % 2 = 1) (big : m ≤ 2 ^ (30 * n + 11)) {X k : ℤ} (h0 : 0 ≤ X) (hX : X ≤ m) {i : ℕ} (hi : i < 60) {y : List W}
    (h : At n m k X i y) : At n m k X (i + 1) ((passFn md).eval F y) := by
  have hM : (m : ℤ) % 2 = 1 := by omega
  have big : (m : ℤ) ≤ 2 ^ (30 * n + 11) := by exact_mod_cast big
  obtain ⟨f, g, d, e, A, B, D, E, T, u, q, a, b, w, rfl, ⟨lf, lg, ld, le, te'⟩, hu, hq, rows, ha, hb', sa, sb, e1, e2, td, te, sd, se, z, -⟩ := h
  have ho := run_odd halfDelta (Inversion.start m X) hM (27 * i)
  have hy := run_y_abs_le halfDelta (Inversion.start m X) (27 * i)
  have hb := run_abs_le halfDelta (Inversion.start m X) hM (B := m) (by simp only [Inversion.start]; rw [abs_le]; omega) (by simp only [Inversion.start]; rw [abs_le]; omega) (27 * i)
  have hz : X = 0 → (state m X i).g = 0 := fun h => (run_of_g_zero halfDelta (Inversion.start m X) (Nat.zero_le _) h).1
  have es : state m X (i + 1) = run halfDelta (state m X i) 27 := by rw [state, show 27 * (i + 1) = 27 * i + 27 by ring, run_add, halfDelta_drop]
  simp only [Inversion.start, abs_zero, zero_add] at hy
  change |(state m X i).y| ≤ _ at hy
  change (state m X i).f % 2 = 1 at ho
  change |(state m X i).f| ≤ _ ∧ |(state m X i).g| ≤ _ at hb
  have back : ∀ j, i + 1 = j + 1 → state m X j = state m X i := fun j e => by rw [show j = i by omega]
  unfold At
  rw [es]
  generalize state m X i = s at *
  have room : ((i : ℤ) + 3) * m ≤ 64 * 2 ^ (30 * n + 11) := mul_le_mul (by omega) big (by omega) (by omega)
  have mp : (0 : ℤ) ≤ m := by omega
  have tf := lf.top (by linarith); have tg := lg.top (by linarith); have td' := ld.top (by linarith)
  obtain ⟨r1, r2⟩ := rows
  have := abs_nonneg T.u; have := abs_nonneg T.v; have := abs_nonneg T.q; have := abs_nonneg T.r
  have c8 (z : ℤ) (h : |z| ≤ 2 ^ 27) : |8 * z| ≤ 2 ^ 30 := by rw [abs_le] at *; omega
  have bu := c8 T.u (by omega); have bv := c8 T.v (by omega); have bq := c8 T.q (by omega); have br := c8 T.r (by omega)
  have hu := lo_eight hu; have hq := lo_eight hq; have hv := lo_eight (u := word T.v) rfl; have hr := lo_eight (u := word T.r) rfl
  obtain ⟨⟨_, x1⟩, x2, x3⟩ := H.exact
  obtain ⟨⟨_, m1⟩, ⟨_, m2⟩, ⟨_, m3⟩, m4, m5⟩ := H.mod
  have nf := exact_row x1 x2 x3 hu hv bu bv lf lg tf tg (Z := s.f) (by linear_combination 8 * e1)
  have ng := exact_row x1 x2 x3 hr hq br bq lg lf tg tf (Z := s.g) (by linear_combination 8 * e2)
  obtain ⟨D', j, nd, hj, rd'⟩ := mod_row m1 m3 m4 m5 (fine0 lf.which).1 hu hv bu bv ld le td' te'
  obtain ⟨E', l, ne, hl, re⟩ := mod_row m2 m3 m4 m5 (fine0 lf.which).2.1 hr hq br bq le ld te' td'
  obtain ⟨u', q', a', b', eg, hu', hq', ha', hb''⟩ := H.groups s ho (by omega) ha hb' nf ng
  rw [pass_eval H lf.len lg.len ld.len le.len _ _ _ _ _ _ _ _ _ eg rfl]
  have r8 : |8 * T.u| + |8 * T.v| ≤ 2 ^ 30 ∧ |8 * T.q| + |8 * T.r| ≤ 2 ^ 30 := by simp only [abs_mul, show |(8 : ℤ)| = 8 from rfl]; omega
  have s2 := update_size (j := 0) (N := 30) (t := j) mp r8.1 sd se (by rw [abs_le]; omega) rd'
  have s3 := update_size (j := 0) (N := 30) (t := l) (d' := E') mp r8.2 sd se (by rw [abs_le]; omega) (by linear_combination re)
  obtain ⟨n1, n2⟩ := mat_spec halfDelta s ho 27
  refine ⟨_, _, _, _, _, _, D', E', mat halfDelta s 27, u', q', a', b', _, rfl, ⟨nf, ng, nd, ne.loose, ne.top (by linarith)⟩, hu', hq', mat_rowsLe _ _ _, ha', hb'', hb.1, hb.2, n1, n2,
    td.update (a := 8) (N := 27) (k := 30) hM te e1 ⟨j, by linear_combination rd'⟩ (by simp [show (2 : ℤ) ^ 30 = 8 * 2 ^ 27 by norm_num]),
    td.update (a := 8) (N := 27) (k := 30) hM te e2 ⟨l, by linear_combination re⟩ (by simp [show (2 : ℤ) ^ 30 = 8 * 2 ^ 27 by norm_num]),
    by push_cast; linarith, by push_cast; linarith, fun h => ⟨odd_dvd_of_dvd_pow_mul hM 30 ?_, by rw [mat_of_g_zero _ _ (hz h)]⟩, fun j e => ⟨by rw [back j e], fun t => ?_⟩⟩
  · rw [rd', (z h).2, mul_zero, zero_mul, add_zero]; exact ((z h).1.mul_left _).add (Dvd.intro_left _ rfl)
  · rw [H.or] at t
    have t := or_zero lf.which (by rw [List.length_cons, ng.len]) t
    rw [back j e, ← ng.val, num_congr (v' := fun _ => 0) (s' := 0) fun k hk => by
      rw [Nat.zero_add]
      by_cases c : k ≤ n
      · rw [sAt, show List.getD _ k _ = (0 : W) from t (k + 1) (by omega)]; rfl
      · rw [show k = n + 1 + (k - n - 1) by omega]; exact ng.above _ (by omega)]
    rfl

/-- What is checked by computation of the numbers of a modulus; R: the groups. -/
def numbersOk (n m scale R bits : ℕ) : Prop :=
  (m % 2 = 1 ∧ m ≤ 2 ^ (30 * n + 11) ∧ R ≤ 59 ∧ 129 * bits ≤ 56 * (27 * (R - 1)) + 110 ∧ m ≤ 2 ^ bits ∧ 1 ≤ R) ∧
  ((first30 m).length = 18 ∧ (∀ i < n, 0 ≤ sAt (first30 m) i ∧ sAt (first30 m) i ≤ tight) ∧ num 30 (sAt (first30 m)) 0 18 = m) ∧
  ((start30 m scale).length = 18 ∧ (∀ i < n, 0 ≤ sAt (start30 m scale) i ∧ sAt (start30 m scale) i ≤ loose) ∧ num 30 (sAt (start30 m scale)) 0 18 = 2 * (64 * scale % m)) ∧
  |sAt (start30 m scale) n| ≤ 2 ^ 20 ∧ linkIn (enterSpec n m).inp [.number (List.range 9) m] ∧
  (n = 13 ∨ n = 17) ∧ ∀ i < 17 - n, sAt (first30 m) (n + 1 + i) = 0 ∧ sAt (start30 m scale) (n + 1 + i) = 0
instance {n m scale R bits} : Decidable (numbersOk n m scale R bits) := by unfold numbersOk; infer_instance

def thirty (n : ℕ) : Group := .limbs (List.range 18) ((List.range 18).map (30 * ·)) ((List.range 18).map fun i => if i ≤ n then 2 ^ 30 - 1 else 0) none

theorem thirty_holds {l v} (len : l.length = 18) : (thirty n).Holds l v ↔ (∀ i < 18, uAt l i ≤ if i ≤ n then 2 ^ 30 - 1 else 0) ∧ num 30 (uAt l) 0 18 = v := by
  have w : words l (List.range 18) = l := Cert.Inv.range_map_getD len
  simp only [thirty, Group.Holds, Class.Fits, w, len, List.length_map, List.length_range, true_and, Option.not_mem_none, false_imp_iff, implies_true, and_true,
    ← wsum_num 30 l 18 len.ge, Nat.cast_inj]
  refine and_congr_left' ⟨fun h i hi => ?_, fun h e he => ?_⟩
  · have := h (l[i], if i ≤ n then 2 ^ 30 - 1 else 0) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp only [List.getElem_zip, List.getElem_map, List.getElem_range]⟩)
    simp only [uAt, List.getD_eq_getElem _ _ (show i < l.length by omega)] at this ⊢; split at this <;> simp only [*, if_true, if_false] <;> omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi : i < l.length := by rw [List.length_zip] at hi; omega
    have := h i (by omega)
    simp only [uAt, List.getD_eq_getElem _ _ hi, List.getElem_zip, List.getElem_map, List.getElem_range] at this ⊢; split at this <;> simp only [*, if_true, if_false] <;> omega

theorem Parts.first' (H : Parts n m F md la rd) {scale R bits} (ok : numbersOk n m scale R bits) {a : List W} (l : a.length = 9) (h : number a < m) :
    At n m (2 * (64 * scale % m)) (number a) 0 ((startFn m scale).eval F a) := by
  obtain ⟨-, k1, k2, k3, k4, wn, k5⟩ := ok
  obtain ⟨⟨_, E⟩, le⟩ := H.enter
  have w : words a (List.range 9) = a := Cert.Inv.range_map_getD l
  obtain ⟨y, t1, t2⟩ := through1 (o := thirty n) (k := 18) (c := 1) E.refines k4 (by rcases wn with rfl | rfl <;> rfl) (.cons (number_holds (w.symm ▸ h)) .nil)
  rw [Cert.Inv.range_map_getD (le _)] at t1
  have : (1 : ℤ) * (y : ℤ) = (number (words a (List.range 9)) : ℤ) := List.head_eq_of_cons_eq t2
  obtain rfl : y = number a := by rw [w] at this; omega
  obtain ⟨t1, t2⟩ := (thirty_holds (le _)).1 t1
  have su (i) (hi : i < 18) : sAt (F.fn 5 a) i = uAt (F.fn 5 a) i := s_of_u ((t1 i hi).trans_lt (by split <;> norm_num))
  have lg : Long n tight (F.fn 5 a) (number a) := ⟨le _, fun i hi => by have := t1 i (by omega); rw [su i (by omega)]; rw [if_pos hi.le] at this; simp only [uAt, tight] at *; omega,
    t2 ▸ num_congr fun i hi => su _ (by omega), fun i hi => by have := t1 (n + 1 + i) (by omega); rw [su _ (by omega)]; rw [if_neg (by omega)] at this; simp only [uAt] at *; omega, wn⟩
  have lf : Long n tight (first30 m) m := ⟨k1.1, k1.2.1, k1.2.2, fun i h => (k5 i h).1, wn⟩
  obtain ⟨σ, s, e, z⟩ := opened (F := F) (startFn m scale) a (by rfl) l
  simp only [startFn, Sat, Stmt.Sat, nodes_eval] at s e
  have s := seg_of (e ▸ s.1) (le _)
  have mp : (0 : ℤ) < m := by omega
  have c0 := Int.emod_nonneg (64 * scale) mp.ne'; have c1 := Int.emod_lt_of_pos (64 * scale) mp
  have cut : (2 : ℤ) ^ 27 ∣ 2 ^ 30 := by norm_num
  refine ⟨first30 m, F.fn 5 a, .replicate 18 0, start30 m scale, _, _, 0, _, ⟨2 ^ 27, 0, 0, 2 ^ 27⟩, word (2 ^ 27), word 0, (first30 m).getD 0 0, (F.fn 5 a).getD 0 0, word 0, ?_,
    ⟨lf, lg, by rcases wn with rfl | rfl <;> exact ⟨rfl, by decide, by decide, by decide, by decide⟩, ⟨k2.1, k2.2.1, k2.2.2, fun i h => (k5 i h).2, wn⟩, k3⟩, rfl, rfl, by simp [Mat.RowsLe], cut.trans lf.first, cut.trans lg.first, by simp, by rw [abs_le]; omega,
    by simp [state, run, Inversion.start], by simp [state, run, Inversion.start], by simp [Tracks], by simp [Tracks, mul_comm], by simp, by rw [abs_le]; push_cast; omega,
    fun _ => ⟨dvd_zero _, rfl⟩, nofun⟩
  rw [z, s, seg_getD (by omega)]
  simp only [startFn, List.map_append, consts_eval, nodes_eval, List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD]; rfl

theorem sign_word {f : W} : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (1 - (f &&& 2)) <<< 20 <<< 3 = word (s * 2 ^ 23) ∧ ∀ a : ℤ, a = 1 ∨ a = -1 → (2 : ℤ) ^ 30 ∣ f.toNat - a → s = a := by
  have e : (f &&& 2).toNat = 2 * (f.toNat / 2 % 2) := by
    rw [BitVec.toNat_and, show (2 : W).toNat = 2 ^ 1 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (f.toNat / 2) with h | h <;> simp [h]
  rcases Nat.mod_two_eq_zero_or_one (f.toNat / 2) with b | b <;> rw [b] at e
  · exact ⟨1, .inl rfl, by rw [show f &&& 2 = 0 from BitVec.eq_of_toNat_eq e]; decide, fun a ha h => by omega⟩
  · exact ⟨-1, .inr rfl, by rw [show f &&& 2 = 2 from BitVec.eq_of_toNat_eq e]; decide, fun a ha h => by omega⟩

/-- After j + 1 groups, where these are all or g is zero after 27 j steps. -/
theorem Parts.finish (H : Parts n m F md la rd) [hp : _root_.Fact m.Prime] {scale R bits : ℕ} (ok : numbersOk n m scale R bits) {X : ℕ} (hx : X < m) {j y} (hj : j + 1 ≤ R)
    (h : At n m (2 * (64 * scale % m)) X (j + 1) y) (fin : j = R - 1 ∨ (state m X j).g = 0) : number ((tailFn la rd).eval F y) = ((scale : ZMod m) / X).val := by
  obtain ⟨⟨odd, big, r59, hN, hb, -⟩, -⟩ := ok
  have mp : (0 : ℤ) < m := by omega
  have big : (m : ℤ) ≤ 2 ^ (30 * n + 11) := by exact_mod_cast big
  obtain ⟨f, g, d, e, A, B, D, E, T, u, q, a, b, w, rfl, ⟨lf, lg, ld, le, te⟩, -, -, -, -, -, -, -, -, -, td, -, sd, -, z, last⟩ := h
  have ef := (last j rfl).1
  have : ((j + 1 : ℕ) + 2 : ℤ) * m ≤ 61 * m := mul_le_mul_of_nonneg_right (by omega) mp.le
  obtain ⟨s, hs, e', k⟩ := sign_word (f := f.getD 0 0)
  obtain ⟨⟨_, m1⟩, ⟨_, m3⟩, m4, m5⟩ := H.fin
  obtain ⟨Z, i, lz, ⟨i0, i1⟩, r⟩ := mod_row m1 m3 m4 m5 (fine0 lf.which).2.2 (a := word (s * 2 ^ 23)) (b := word 0) rfl rfl (by rcases hs with rfl | rfl <;> norm_num) (by norm_num) ld le
    (ld.top (by linarith)) te
  rw [tail_eval H lf.len lg.len ld.len le.len rfl, e']
  generalize (F.fn la ([word (s * 2 ^ 23), word 0] ++ d ++ e)).take 18 = Y at *
  rw [abs_le] at sd
  have : 2 ^ 29 * (m : ℤ) ≤ i * m ∧ i * m ≤ (2 ^ 29 + 2 ^ 30) * m := by constructor <;> nlinarith
  have d0 : 0 ≤ Z ∧ Z < 2 * m := by rcases hs with rfl | rfl <;> constructor <;> linarith
  have all : ∀ i < 18, 0 ≤ sAt Y i ∧ sAt Y i < 2 ^ 30 := fun i hi => by
    rcases Nat.lt_trichotomy i n with c | rfl | c
    · have := lz.low i c; simp only [tight] at this; omega
    · obtain ⟨a, a0, a1, e⟩ := lz.split
      rcases lz.which with rfl | rfl <;> norm_num at e a1 big ⊢ <;> omega
    · rw [show i = n + 1 + (i - n - 1) by omega, lz.above _ (by omega)]; norm_num
  obtain ⟨⟨_, L⟩, ll⟩ := H.leave
  obtain ⟨y, t1, t2⟩ := through1 (gs := [thirty 17]) (o := .result (List.range 9) none) (k := 9) (c := 1) L.refines (by decide +kernel) (by decide +kernel)
    (.cons ((thirty_holds (v := Z.toNat) lz.len).2 ⟨fun i hi => by rw [u_of_s (all i hi).1, if_pos (by omega)]; have := (all i hi).2; omega, by
      rw [num_congr (v' := sAt Y) (s' := 0) fun i hi => u_of_s (all _ (by omega)).1, lz.val, Int.toNat_of_nonneg d0.1]⟩) .nil)
  rw [Cert.Inv.range_map_getD (ll _)] at t1
  have t1 := (result_holds t1).1
  rw [show words (F.fn 6 Y) (List.range 9) = _ from Cert.Inv.range_map_getD (ll _)] at t1
  have l : (number (F.fn 6 Y) : ℤ) = Z := by
    have : (1 : ℤ) * (y : ℤ) = (Z.toNat : ℤ) := List.head_eq_of_cons_eq t2
    omega
  rw [(H.reduce _).2 (ll _) (by omega)]
  refine val_of (Nat.mod_lt _ (by omega)) ?_
  rw [ZMod.natCast_mod]
  generalize number (F.fn 6 Y) = y at *
  rw [← l] at r
  have y2 : (m : ℤ) ∣ 128 * y - s * D := odd_dvd_of_dvd_pow_mul (by omega) 23 ⟨i, by linear_combination r⟩
  have cast : ∀ {a : ℤ}, (m : ℤ) ∣ a → (a : ZMod m) = 0 := fun h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  by_cases x0 : X = 0
  · have := cast (odd_dvd_of_dvd_pow_mul (M := m) (a := y) (by omega) 7 (by convert y2.add ((z (by omega)).1.mul_left s) using 1; ring))
    rw [x0]; simpa using this
  · have gcd : Int.gcd m X = 1 := by
      rw [Int.gcd_natCast_natCast]; exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have unit : A = 1 ∨ A = -1 := by
      rw [ef]
      rcases fin with rfl | fin
      · exact halfDelta_unit hN (Input.of_le (b := bits) (f := m) (g := X) (by omega) (by omega) (by omega) (by exact_mod_cast hb)) gcd
      · have := run_gcd halfDelta (Inversion.start m X) (show (m : ℤ) % 2 = 1 by omega) (27 * j)
        erw [fin, Int.gcd_zero_right] at this
        replace this : (state m X j).f.natAbs = 1 := this.trans gcd
        omega
    rw [← k _ unit lf.first] at td
    have ss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
    have c' : (m : ℤ) ∣ 64 * scale - 64 * scale % m := Int.dvd_self_sub_emod
    have := cast (odd_dvd_of_dvd_pow_mul (M := m) (a := y * X - scale) (by omega) 7 (by
      convert ((y2.mul_left X).add (td.mul_left s)).sub (c'.mul_left 2) using 1
      linear_combination (2 * (64 * scale % m) : ℤ) * ss))
    have nz : (X : ZMod m) ≠ 0 := fun h => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega
    push_cast at this
    rw [eq_div_iff nz]; exact sub_eq_zero.1 this

end NistP.Small.X86.Invert
