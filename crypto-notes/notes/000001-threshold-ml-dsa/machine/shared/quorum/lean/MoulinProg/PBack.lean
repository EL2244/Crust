import MoulinProg.PBack1
import MoulinProg.PNextCode
/-! The packed batch: sums and returned shares. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] fX fY fL
variable (O : Oracle)

section
variable {R : Par} (hp : R.pk) (hR : R.Ok) {n b5 b6 : Nat}
omit hp hR in
theorem back_nums (hG : 1 ≤ R.task.G) (h4 : 4 ≤ n) (h10 : n ≤ 10) (H5 : n = 5 ∧ b5 = R.task.b ∨ n ≠ 5 ∧ b5 = 0) (H6 : n = 6 ∧ b6 = R.task.b ∨ n ≠ 6 ∧ b6 = 0) :
    R.toS n + b6 = R.task.cnt n ∧ b5 < R.toS n ∧ lb R.task n + R.task.cnt n = lb R.task (n + 1) ∧ lb R.task (n + 1) ≤ lb R.task 12 ∧
    xb R.task (n + 1) ≤ xb R.task 12 := by
  obtain e | e | e | e | e | e | e : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  all_goals subst e; simp [lb, xb, Par.toS, Index.Task.cnt, Index.Task.zr] at *; omega
include hp hR
theorem rb_nums (h3 : 3 ≤ n) (h10 : n ≤ 10) : base R.task + rb R.task (n + 1) ≤ nS R.task ∧ rb R.task (n + 1) = rb R.task n + R.toS n := by
  have a := rb_succ hp hR h3 h10
  refine ⟨?_, a.1⟩
  rw [← a.2]
  obtain e | e | e | e | e | e | e | e : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  all_goals subst e; simp [rb, lb]; try omega
theorem back_log {a a' ret : Nat → FP} {sx out : Vec} {cs cs' : List Common} {e l u v : Nat} (hG : 1 ≤ R.task.G) (h4 : 4 ≤ n) (h10 : n ≤ 10)
    (H5 : n = 5 ∧ b5 = R.task.b ∨ n ≠ 5 ∧ b5 = 0) (H6 : n = 6 ∧ b6 = R.task.b ∨ n ≠ 6 ∧ b6 = 0) (hl : l = xL R.task e + 8 * (lb R.task n + b6))
    (L : Logged R.task e (R.lay cs) a (xb R.task (n + 1)) (lb R.task (n + 1)) sx) (hv : v ≤ xX R.task e)
    (k1 : But (fun x => Ico u v x ∨ Ico (l + 8 * b5) (l + 8 * R.toS n) x) sx out)
    (k3 : W8 out (l + 8 * b5) (R.toS n - b5) fun t => fL R.task (R.lay cs) a (lb R.task n + b6 + b5 + t) - ret (b5 + t))
    (low : ∀ y, y < base R.task + rb R.task n → a y = a' y)
    (hi : ∀ y, y < R.toS n → a' (base R.task + rb R.task n + y) = ret y ∧ a (base R.task + rb R.task n + y) = 0) :
    Logged R.task e (R.lay cs') a' (xb R.task (n + 1)) (lb R.task (n + 1)) out := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := back_nums hG h4 h10 H5 H6
  obtain ⟨-, y1, y2, -⟩ := bk_lay R.task e
  obtain ⟨c1, c2, c3⟩ := log_congr hp hR cs h4 (by omega) cs' low
  refine ⟨(wd_but (w8_iff.1 L.x') k1 fun w a b k => by simp only [Ico] at k; omega).congr fun y hy => (c1 y hy).1,
    (wd_but (w8_iff.1 L.y') k1 fun w a b k => by simp only [Ico] at k; omega).congr fun y hy => (c1 y hy).2,
    bk_all (by rw [k1.size]; exact L.l'.1) fun y hy => ?_⟩
  clear c1
  by_cases c : y < lb R.task n + b6 + b5
  · have q : fL R.task (R.lay cs') a' y = fL R.task (R.lay cs) a y := by
      by_cases c' : y < lb R.task n
      · exact (c2 y c').symm
      · have t := c3 (y - lb R.task n) (by omega)
        rw [show lb R.task n + (y - lb R.task n) = y by omega, if_neg fun m => by
          have z1 := m.2.2.2.1; have z2 := m.2.2.2.2.1; omega] at t
        rw [t, show ∀ u : FP, u - 0 = u by intros; grind]
    rw [q]
    exact wd_but (bk_one L.l' hy) k1 fun w a b k => by simp only [Ico] at k; omega
  · have m : R.task.IsMasked n (y - lb R.task n) := ⟨h4, h10, by omega, by omega, by omega, by omega⟩
    have ir := iret_at hp hR m
    have t := c3 (y - lb R.task n) (by omega)
    rw [show (if n = 6 then y - lb R.task n - R.task.b else y - lb R.task n) = y - (lb R.task n + b6) by split <;> omega] at ir
    rw [show lb R.task n + (y - lb R.task n) = y by omega, if_pos m, ir.1, (hi _ ir.2).1, (hi _ ir.2).2] at t
    have w := bk_one k3 (t := y - (lb R.task n + b6 + b5)) (by omega)
    rw [show lb R.task n + b6 + b5 + (y - (lb R.task n + b6 + b5)) = y by omega,
      show b5 + (y - (lb R.task n + b6 + b5)) = y - (lb R.task n + b6) by omega,
      show l + 8 * b5 + 8 * (y - (lb R.task n + b6 + b5)) = xL R.task e + 8 * y by omega] at w
    rw [t, show ∀ u v : FP, u - (v - 0) = u - v by intros; grind]
    exact w
end

variable {p : Nat} [FermatPrime p] {G : List Place} {i : Place} {sx inp : Vec} (hG : G.Nodup) (hi : i ∈ G) (hl : G.length ≤ 128)
  (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40)
include hG hi hl bs ss bi si
theorem psums_spec (hp : Md p) {o a dg wd cnt base gap ws : Nat} {old : Nat → Zp p} {got : List (Zp p)} (hw : ws = 8 ∨ ws = 4 ∧ p = 8380417)
    (h0 : 0 < wd) (h1 : wd ≤ 128) (h2 : cnt < 2 ^ 24) (h3 : base ≤ cnt) (h4 : dg < G.length) (ha : Wd ws sx a (cnt + gap) old)
    (hg : Has inp o (encZ got)) (hn : got.length = (summed G dg wd cnt i).length) :
    j_psums.Does O [o, a, G.length, dg, G.idxOf i, wd, Index.cdiv cnt wd, cnt, base, gap, ws, p] [sx, inp] fun _ out =>
      But (Ico a (a + ws * (cnt + gap))) sx (out 0) ∧ ∃ new : Nat → Zp p, Wd ws (out 0) a (cnt + gap) new ∧
        (∀ x, base ≤ x → x < base + gap → new x = old x) ∧ ∀ n, n < cnt → new (spot base gap n) = old (spot base gap n) +
          if i ∈ openSet G dg (n / wd) then got.getD ((summed G dg wd cnt i).idxOf n) 0 else 0 := by
  have ix := at_idx hi
  have sm : summed G dg wd cnt i = (List.range cnt).filter fun v => decide (rank G.length (G.idxOf i) (v / wd) < G.length - dg - 1) := by
    rw [summed_eq hG (.inl ⟨hi, rfl⟩)]; exact List.filter_congr fun v _ => by simp [ix.1]
  have cv := Index.le_mul_cdiv cnt h0
  refine (aux_sums O hp bs ss bi si hw h0 h1 h2 h3 h4 hl ix.1 (Index.cdiv_le_of_le_mul h0 (Nat.le_mul_of_pos_left _ h0)) ha hg (sm ▸ hn)
    fun _ => rfl).mono fun _ out k => ⟨k.1, _, k.2, fun x a b => by rw [upTo, if_neg fun c => by omega], fun n hn' => ?_⟩
  have e : (if spot base gap n < base then spot base gap n else spot base gap n - gap) = n := by unfold spot; split <;> (try split) <;> omega
  have r : spot base gap n < base ∨ base + gap ≤ spot base gap n := by unfold spot; split <;> omega
  have m := mem_open (dg := dg) (d := n / wd) hG ix.1
  rw [ix.2] at m
  rw [upTo, e]
  by_cases c : i ∈ openSet G dg (n / wd)
  · rw [if_pos ⟨r, by omega, decide_eq_true (m.1 c)⟩, if_pos c, sm, (idx_filter _ (decide_eq_true (m.1 c)) hn').1]
  · rw [if_neg fun k => c (m.2 (of_decide_eq_true k.2.2)), if_neg c, Lean.Grind.Semiring.add_zero]
theorem pret_spec {o a f cnt l lo : Nat} {g : Nat → FP} {got : List FP} (h1 : cnt < 2 ^ 24) (h2 : lo ≤ cnt) (h3 : f ≤ G.length)
    (ha : W8 sx a cnt fun _ => 0) (hl' : lo < cnt → W8 sx (l + 8 * lo) (cnt - lo) g) (h4 : a + 8 * cnt ≤ l) (h5 : l < 2 ^ 40)
    (hg : Has inp o (encP got)) (hn : got.length = (given G cnt f i).length) :
    j_pret.Does O [o, a, G.length, f, G.idxOf i, cnt, l, lo] [sx, inp] fun _ out =>
      But (fun x => Ico a (a + 8 * cnt) x ∨ Ico (l + 8 * lo) (l + 8 * cnt) x) sx (out 0) ∧
      W8 (out 0) a cnt ((returned G cnt f got i).getD · 0) ∧
      (lo < cnt → W8 (out 0) (l + 8 * lo) (cnt - lo) fun t => g t - (returned G cnt f got i).getD (lo + t) 0) := by
  refine aux_ret O bs ss bi si (Q := fun v => decide (f ≤ rank G.length (G.idxOf i) v)) h1 h2 hl (at_idx hi).1 ha hl' h4 h5 hg hn (fun _ => rfl)
    fun v hv => ?_
  rw [returned, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv, Option.map_some, Option.getD_some]
  by_cases c : f ≤ rank G.length (G.idxOf i) v
  · rw [if_pos c, if_pos (decide_eq_true c), E2E.given, (idx_filter _ (decide_eq_true c) hv).1]
  · rw [if_neg c, if_neg (by simpa using c)]
omit hG hi hl bs ss in
theorem back_key {R : Par} {hd px z : Vec} {s : Strm} {ts : List Reply} {x : Reply} {o n : Nat} (h : At R i hd px sx z) (h1 : 1 ≤ ts.length)
    (hN : ts.length + 2 = n) (h10 : n ≤ 10) (hg : Has inp o (encP x.prv.gS)) (hn : x.prv.gS.length = (R.gLen i n).1)
    (ha : W8 sx (eOf R) (nS R.task + 12) (R.onS (vw s) i ts))
    (hL : 2 ≤ ts.length → Logged R.task (eOf R) (R.lay (ts.map (·.com))) (R.onS (vw s) i ts) (xb R.task (n + 1)) (lb R.task (n + 1)) sx)
    (a c l b5 b6 : Nat) (ea : a = eOf R + 8 * (base R.task + rb R.task n)) (ec : c = R.toS n) (el : l = xL R.task (eOf R) + 8 * (lb R.task n + b6))
    (H : n = 3 ∧ b5 = c ∧ b6 = 0 ∨ 4 ≤ n ∧ (n = 5 ∧ b5 = R.task.b ∨ n ≠ 5 ∧ b5 = 0) ∧ (n = 6 ∧ b6 = R.task.b ∨ n ≠ 6 ∧ b6 = 0)) :
    j_pret.Does O [o, a, rd z 0, rd z 1, rd z 5, c, l, b5] [sx, inp] fun _ out =>
      But (fun y => Ico (eOf R) (xB R.task (eOf R)) y ∨ Ico (xL R.task (eOf R)) (xM R.task (eOf R)) y) sx (out 0) ∧
      W8 (out 0) (eOf R) (nS R.task + 12) (R.onS (vw s) i (ts ++ [x])) ∧
      (2 ≤ ts.length → Logged R.task (eOf R) (R.lay ((ts ++ [x]).map (·.com))) (R.onS (vw s) i (ts ++ [x])) (xb R.task (n + 1))
        (lb R.task (n + 1)) (out 0)) := by
  have hp := h.pk
  have hR := h.hdr.ok
  obtain ⟨rm, -⟩ := h.room
  obtain ⟨t1, t2, -, -, -, t6, -, -, -, -, t11, -⟩ := task_eq hp hR
  obtain ⟨g0, g1, -, -, -, g5, -⟩ := h.dims.get
  have ns : nS R.task < 2 ^ 23 ∧ R.task.f ≤ R.task.m ∧ 1 ≤ R.task.G := by have := h.dims.le; omega
  obtain ⟨y0, y1, y2, y3, y4, y5, y6⟩ := bk_lay R.task (eOf R)
  have tp := rm.top
  have sm := rm.small
  obtain ⟨r1, r2⟩ := rb_nums hp hR (n := n) (by omega) h10
  have gl : x.prv.gS.length = (E2E.given R.places (R.toS n) R.f i).length := by rw [hn, Par.gLen, if_neg (by omega)]
  have z0 : ∀ y, y < R.toS n → R.onS (vw s) i ts (base R.task + rb R.task n + y) = 0 := fun y hy =>
    onS_zero hp hR s (by rw [hN]; omega) (by omega) (by omega)
  have bk : ∀ y, y < R.toS n → R.onS (vw s) i (ts ++ [x]) (base R.task + rb R.task n + y) =
      (returned R.places (R.toS n) R.f x.prv.gS i).getD y 0 := fun y hy => by
    rw [onS_back hp hR s _ (by omega) h10 hy, show n - 2 = ts.length by omega]; simp
  have sn : ∀ y, y < base R.task + rb R.task n ∨ base R.task + rb R.task (n + 1) ≤ y → R.onS (vw s) i (ts ++ [x]) y = R.onS (vw s) i ts y :=
    fun y hy => onS_snoc hp hR s x h1 fun _ => by rw [hN, show ts.length + 3 = n + 1 by omega]; exact hy
  have ll : b5 ≤ c ∧ l + 8 * b5 ≥ xL R.task (eOf R) ∧ l ≤ xM R.task (eOf R) ∧ (b5 < c → 4 ≤ n ∧ lb R.task n + b6 + c = lb R.task (n + 1) ∧
      lb R.task (n + 1) ≤ lb R.task 12) := by
    rcases H with H | H
    · have : lb R.task n = 0 := by rw [H.1]; rfl
      omega
    · have := back_nums ns.2.2 H.1 h10 H.2.1 H.2.2; omega
  subst ea ec
  rw [g0, g1, g5, t1, t2]
  refine (pret_spec O t11 h.hdr.me (by omega) rm.bnd sm bi si (l := l) (lo := b5)
    (g := fun t => fL R.task (R.lay (ts.map (·.com))) (R.onS (vw s) i ts) (lb R.task n + b6 + b5 + t)) (by omega) ll.1 (by omega)
    ((Wd.sub (w8_iff.1 ha) (k := base R.task + rb R.task n) (m := R.toS n) (by omega)).congr z0) (fun k => ?_) (by omega) (by omega) hg gl).mono
    fun _ out ⟨k1, k2, k3⟩ => ⟨but_mono k1 fun y c => by simp only [Ico] at *; omega, ?_, fun h2 => ?_⟩
  · have t := Wd.sub (w8_iff.1 (hL (by omega)).l') (k := lb R.task n + b6 + b5) (m := R.toS n - b5) (by omega)
    rwa [show xL R.task (eOf R) + 8 * (lb R.task n + b6 + b5) = l + 8 * b5 by omega] at t
  · refine bk_all (by rw [k1.size]; omega) fun y hy => ?_
    by_cases c : base R.task + rb R.task n ≤ y ∧ y < base R.task + rb R.task (n + 1)
    · have t := bk_one k2 (t := y - (base R.task + rb R.task n)) (by omega)
      rwa [← bk _ (by omega), show base R.task + rb R.task n + (y - (base R.task + rb R.task n)) = y by omega,
        show eOf R + 8 * (base R.task + rb R.task n) + 8 * (y - (base R.task + rb R.task n)) = eOf R + 8 * y by omega] at t
    · rw [sn y (by omega)]
      exact wd_but (bk_one ha hy) k1 fun w a b k => by simp only [Ico] at k; omega
  · have H := H.resolve_left (by omega)
    exact back_log hp hR ns.2.2 H.1 h10 H.2.1 H.2.2 el (hL h2) (by omega) k1 (k3 (back_nums ns.2.2 H.1 h10 H.2.1 H.2.2).2.1)
      (fun y hy => (sn y (.inl hy)).symm) fun y hy => ⟨bk y hy, z0 y hy⟩
omit hG hi hl bs ss in
/-- The shares returned to S in the reply x to round n = |tr| + 2. -/
theorem pback_spec {R : Par} {hd px z ix : Vec} {s : Strm} {tr : List Reply} {x : Reply} (h : At R i hd px sx z) (h1 : 1 ≤ tr.length)
    (h8 : tr.length ≤ 8) (hx : ix.size = 1288) (h2 : rd ix 2 < 2 ^ 40) (hg : Has inp (rd ix 2) (encP x.prv.gS))
    (hn : x.prv.gS.length = (R.gLen i (tr.length + 2)).1) (ha : W8 sx (eOf R) (nS R.task + 12) (R.onS (vw s) i tr))
    (hL : 2 ≤ tr.length → Logged R.task (eOf R) (R.lay (tr.map (·.com))) (R.onS (vw s) i tr) (xb R.task (tr.length + 3)) (lb R.task (tr.length + 3)) sx) :
    j_pback.Does O [tr.length + 2] [sx, inp, ix, z] fun _ out =>
      But (fun y => Ico (eOf R) (xB R.task (eOf R)) y ∨ Ico (xL R.task (eOf R)) (xM R.task (eOf R)) y) sx (out 0) ∧
      W8 (out 0) (eOf R) (nS R.task + 12) (R.onS (vw s) i (tr ++ [x])) ∧
      (2 ≤ tr.length → Logged R.task (eOf R) (R.lay ((tr ++ [x]).map (·.com))) (R.onS (vw s) i (tr ++ [x])) (xb R.task (tr.length + 3))
        (lb R.task (tr.length + 3)) (out 0)) := by
  obtain ⟨ts, rfl⟩ : ∃ ts, ts = tr := ⟨_, rfl⟩
  have hz := h.dims
  have sz := hz.size
  have bz := hz.bnd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, g10, g11, -, -, -, -, -, -, -, -, -, -, g24, -⟩ := hz.get
  obtain ⟨g35, -, -, -, -, g40, -⟩ := hz.places
  generalize hN : ts.length + 2 = n at *
  rw [show ts.length + 3 = n + 1 by omega] at *
  have key := back_key O bi si h h1 hN (by omega) hg hn ha hL
  clear ha hL hn hg
  vc_start
  vc_split
  · have : rb R.task n = 0 ∧ R.toS n = 2 * R.task.R ∧ lb R.task n = 0 := by rw [hc]; exact ⟨rfl, rfl, rfl⟩
    vc_call (key _ _ _ _ 0 (by omega) (by omega) (by omega) (.inl ⟨hc, rfl, rfl⟩))
    vc
    exact h_j_pret
  · have r : rb R.task n = 2 * R.task.R + lb R.task n - (if 6 < n then rd z 10 else 0) := by rw [rb, if_neg (by omega), g10]
    have l : (if 6 < n then rd z 10 else 0) ≤ lb R.task n := by
      rw [g10]
      obtain e | e | e | e | e | e | e : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
      all_goals subst e; simp [lb]; try omega
    vc_call (plb_spec O hz (n := n) (by omega))
    vc_call (ptos_spec O hz (n := n) rfl (by omega))
    vc_call (plb_spec O hz (n := n) (by omega))
    have e1 := h_j_plb_0.1
    have e2 := h_j_plb.1
    vc_call (key _ _ _ _ (if n = 6 then rd z 10 else 0) (by omega) h_j_ptos.1 (by rw [g40, e2])
      (.inr ⟨by omega, by split <;> omega, by split <;> omega⟩))
    vc
    exact h_j_pret
    all_goals omega
  all_goals omega
end Threshold.JPf.Pk
