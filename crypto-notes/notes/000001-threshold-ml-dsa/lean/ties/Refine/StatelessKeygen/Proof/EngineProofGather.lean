import Refine.StatelessKeygen.Proof.EngineProofBase
import Refine.StatelessKeygen.Proof.EngineBaseWindows
/-! # The claims of a prover -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP Halving Finset

/-- The crate's claims hold what the products l add. -/
def TookClaims (R : ℕ → Round) (γ : K) (h : ℕ) (c : engine.Claims) (l : List Claim') : Prop :=
  IsPair c (l.map (xOf R γ h)) (l.map (yOf R)) ∧ Low c.linear.val ∧ elem c.linear = (l.map (linOf R γ h)).sum ∧
    ∀ y ∈ c.y.val, elem y = K.of (y.val[0]!).val

theorem window_spec (c : engine.Claims) (prover : Usize) (gamma before : extension.Fq16) (w : engine.Window) (p : engine.Product)
    {R : ℕ → Round} {l : List Claim'} {n : ℕ} (hh : prover.val < 4) (lg : Low gamma.val) (lb : Low before.val)
    (eb : elem before = elem gamma ^ n) (hw : (toWindow w).Sound) (hi : w.hi.val ≤ 5635) (hp : IsRound p (R w.segment.val))
    (hc : TookClaims R (elem gamma) prover.val c l) (hl : l.length ≤ 2 ^ 20) :
    engine.Claims.window c prover gamma before w p ⦃ pw c' => Low pw.val ∧ elem pw = elem gamma ^ (n + (w.hi.val - w.lo.val)) ∧
      TookClaims R (elem gamma) prover.val c' (l ++ if prover.val ∈ (toWindow w).parties then
        ((toWindow w).places.map (toWindow w, ·)).zipIdx (1 + n) else []) ⦄ := by
  have big := usize_big
  have lt : w.lo.val < w.hi.val := hw.1
  unfold engine.Claims.window
  step as ⟨mine, em⟩
  step as ⟨s, es⟩
  step with lagrange_spec s prover 0#u32 (fun i hi => hw.2.2 i.val (List.mem_map_of_mem (by simpa [es] using hi))) hh
    (by simp [q]) as ⟨lag, ll, el⟩
  have el' : (lag.val : Fq) = weight (toWindow w).parties prover.val 0 := by rw [el, es]; simp [toWindow]
  unfold engine.Claims.window_loop
  refine index_loop _ (fun k (x : engine.Claims × Bool × extension.Fq16) => w.lo.val ≤ k ∧ x.2.1 = mine ∧ Low x.2.2.val ∧
    elem x.2.2 = elem gamma ^ (n + (k - w.lo.val)) ∧ TookClaims R (elem gamma) prover.val x.1 (l ++ if mine then
      ((List.range' w.lo.val (k - w.lo.val)).map (toWindow w, ·)).zipIdx (1 + n) else []))
    _ _ _ _ lt.le ⟨le_rfl, rfl, lb, by simp [eb], by simpa using hc⟩ ?_ ?_
  · rintro i it it' ⟨d, m, pw⟩ hi' e ⟨lo, rfl, lp, ep, ⟨lx, ly, ex, ey, -⟩, lk, ek, hb⟩
    unfold engine.Claims.window_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨p1, l1, e1⟩
    have e1' : elem p1 = elem gamma ^ (n + (i.val + 1 - w.lo.val)) := by
      rw [e1, ep, ← pow_succ]; congr 1; omega
    cases m with
    | false => exact (spec_ok _).2 ⟨_, rfl, by omega, rfl, l1, e1', ⟨lx, ly, ex, ey, by simp⟩, lk, ek, hb⟩
    | true =>
      dsimp only at ex ey ek
      simp only [if_true] at ex ey ek ⊢
      have l3 : d.x.val.length ≤ 2 ^ 20 + 5635 := by have := congrArg List.length ex; simp at this; omega
      have l4 : d.y.val.length ≤ 2 ^ 20 + 5635 := by have := congrArg List.length ey; simp at this; omega
      have hx := hp.1.length; have hy := hp.2.1.length
      have gx := hp.1.get (i := i.val) (by omega); have gy := hp.2.1.get (i := i.val) (by omega)
      step as ⟨wt, lw, ew⟩
      step as ⟨i1, ei1⟩
      have a1 : i1 = p.x.val[i.val]! := by rw [ei1, getElem!_pos]
      step with fq_scale_spec wt i1 lw (a1 ▸ gx.1) as ⟨f, lf, ef⟩
      step as ⟨v, ev⟩
      step as ⟨i2, ei2⟩
      have a2 : i2 = p.y.val[i.val]! := by rw [ei2, getElem!_pos]
      step with fq_base_spec i2 (a2 ▸ gy.1) as ⟨f1, lf1, ef1, z1⟩
      step as ⟨v1, ev1⟩
      step as ⟨i3, l3', e3⟩
      step with linear_spec p _ hp i3 i prover.val l3' e3 (by omega) as ⟨i4, l4', e4⟩
      step as ⟨f2, lf2, ef2⟩
      step as ⟨f3, lf3, ef3⟩
      have grow : ((List.range' w.lo.val (i.val + 1 - w.lo.val)).map (toWindow w, ·)).zipIdx (1 + n) =
          ((List.range' w.lo.val (i.val - w.lo.val)).map (toWindow w, ·)).zipIdx (1 + n) ++
            [((toWindow w, i.val), n + (i.val + 1 - w.lo.val))] := by
        rw [show i.val + 1 - w.lo.val = (i.val - w.lo.val) + 1 by omega, List.range'_concat, List.map_append, List.zipIdx_append]
        simp; omega
      have ewt : elem wt = wtOf (elem gamma) prover.val ((toWindow w, i.val), n + (i.val + 1 - w.lo.val)) := by
        rw [ew, e1', el', wtOf]
      refine ⟨_, rfl, by omega, rfl, l1, e1', ⟨ev ▸ lx.snoc lf, ev1 ▸ ly.snoc lf1, ?_, ?_, by simp⟩, lf3, ?_, ?_⟩
      · rw [grow, ← List.append_assoc, List.map_append, ← ex, ev, List.map_append, List.map_singleton, List.map_singleton,
          ef, ewt, a1, gx.2]; rfl
      · rw [grow, ← List.append_assoc, List.map_append, ← ey, ev1, List.map_append, List.map_singleton, List.map_singleton,
          ef1, a2, gy.2]; rfl
      · rw [grow, ← List.append_assoc, List.map_append, List.sum_append, ← ek, ef3, ef2, ewt, e4]; simp [linOf, toWindow]
      · intro y hy
        rw [ev1] at hy
        rcases List.mem_append.1 hy with c | c
        · exact hb y c
        · rw [List.mem_singleton.1 c, ef1, z1]
  · rintro it it' ⟨d, m, pw⟩ e ⟨-, rfl, lp, ep, h⟩
    unfold engine.Claims.window_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lp, ep, ?_⟩
    by_cases c : prover.val ∈ (toWindow w).parties
    · rw [if_pos c]; rw [if_pos (em.2 c)] at h; exact h
    · rw [if_neg c]; rw [if_neg fun x => c (em.1 x)] at h; exact h

theorem gather_claims_spec (prover : Usize) (gamma : extension.Fq16) (windows : Slice engine.Window)
    (ps : Slice engine.Product) {R : ℕ → Round} (hh : prover.val < 4) (lg : Low gamma.val)
    (hc : Cover (windows.val.map toWindow)) (hp : List.Forall₂ IsRound ps.val (first 2 R)) :
    engine.Claims.gather prover gamma windows ps ⦃ c =>
      let x := claims R (elem gamma) (windows.val.map toWindow) prover.val
      IsPair c x.X x.Y ∧ Low c.linear.val ∧ elem c.linear = x.lin ∧ (∀ y ∈ c.y.val, elem y = K.of (y.val[0]!).val) ∧
      x.X.length = 2 ^ x.c ⦄ := by
  have big := usize_big
  set ws := windows.val.map toWindow with hws
  have tot := cover_total hc
  have dl := depth_le hc prover.val
  have ml := mine_le ws prover.val
  have mp := mine_le_pow ws prover.val
  unfold engine.Claims.gather
  step with levels_spec windows prover (by change (mineOf ws prover.val).length ≤ _; omega) as ⟨i, ei⟩
  have ei' : i.val = depth ws prover.val := ei
  have small : 2 ^ i.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have bits : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  step as ⟨size, es⟩
  have es' : size.val = 2 ^ depth ws prover.val := by
    rw [es, Nat.one_shiftLeft, ← ei', Nat.mod_eq_of_lt]
    have : Usize.size = Usize.max + 1 := by simp [Usize.size, Usize.max]
    omega
  have first_loop : engine.Claims.gather_loop0 ⟨0#usize, windows.len⟩ prover gamma windows ps
      ⟨alloc.vec.Vec.with_capacity _ size, alloc.vec.Vec.with_capacity _ size, extension.Fq16.ZERO⟩ extension.Fq16.ONE ⦃ c =>
      TookClaims R (elem gamma) prover.val c (mineOf ws prover.val) ⦄ := by
    unfold engine.Claims.gather_loop0
    refine index_loop _ (fun k (x : engine.Claims × extension.Fq16) => Low x.2.val ∧ elem x.2 = elem gamma ^ taken (ws.take k) ∧
      TookClaims R (elem gamma) prover.val x.1 (mineOf (ws.take k) prover.val)) _ _ _ _ (by simp)
      ⟨elem_one.2, by simp [elem_one.1, taken], ⟨by simp [alloc.vec.Vec.with_capacity, AllLow],
        by simp [alloc.vec.Vec.with_capacity, AllLow], by simp [alloc.vec.Vec.with_capacity, mineOf, products],
        by simp [alloc.vec.Vec.with_capacity, mineOf, products], by simp⟩, elem_zero.2, by simp [elem_zero.1, mineOf, products],
        by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
    · rintro k it it' ⟨c, pw⟩ hk e ⟨lp, ep, h⟩
      have hk' : k.val < windows.val.length := by simpa using hk
      unfold engine.Claims.gather_loop0.body
      simp only [e, bind_tc_ok]
      step as ⟨w, ew⟩
      step as ⟨w1, ew1⟩
      have mem : toWindow w ∈ ws := List.mem_map_of_mem (ew ▸ List.getElem_mem hk')
      have ins := cover_inside hc mem
      have pl : ps.val.length = 2 := by simpa using hp.length_eq
      have seg : w1.segment.val < 2 := by rw [ew1, ← ew]; exact ins.1
      step as ⟨p, ep'⟩
      have rd : IsRound p (R w.segment.val) := by
        have := hp.get (i := w1.segment.val) (by omega) (by simpa using seg)
        simp only [List.get_eq_getElem, first, List.getElem_map, List.getElem_range] at this
        rw [ep', ew, ← ew1]; exact this
      have := mine_le (ws.take k.val) prover.val
      have := taken_take ws k.val
      step with window_spec c prover gamma pw w p hh lg lp ep (hc.1 _ mem) ins.2 rd h (by omega) as ⟨pw', c', l1, e1, h1⟩
      have tk : ws.take (k.val + 1) = ws.take k.val ++ [toWindow w] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [hws] using hk')]; simp [hws, ew]
      exact ⟨_, rfl, l1, by rw [tk, taken_snoc]; exact e1, by rw [tk, mine_snoc]; exact h1⟩
    · rintro it it' ⟨c, pw⟩ e ⟨-, -, h⟩
      unfold engine.Claims.gather_loop0.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp [hws])] at h
  step with first_loop as ⟨c, took⟩
  obtain ⟨⟨lx, ly, ex, ey, -⟩, lk, ek, hb⟩ := took
  have second : engine.Claims.gather_loop1 size c ⦃ x y f =>
      let pad := List.replicate (size.val - (mineOf ws prover.val).length) extension.Fq16.ZERO
      x.val = c.x.val ++ pad ∧ y.val = c.y.val ++ pad ∧ f = c.linear ⦄ := by
    have lcx : c.x.val.length = (mineOf ws prover.val).length := by simpa using congrArg List.length ex
    have lcy : c.y.val.length = (mineOf ws prover.val).length := by simpa using congrArg List.length ey
    unfold engine.Claims.gather_loop1
    refine loop.spec_decr_nat (fun d : engine.Claims => size.val - d.x.val.length) (fun d => ∃ n,
      (mineOf ws prover.val).length + n ≤ size.val ∧ d.x.val = c.x.val ++ List.replicate n extension.Fq16.ZERO ∧
      d.y.val = c.y.val ++ List.replicate n extension.Fq16.ZERO ∧ d.linear = c.linear) _ _ _ ?_ ⟨0, by omega, by simp, by simp, rfl⟩
    rintro d ⟨n, hn, dx, dy, dk⟩
    have l1 : d.x.val.length = (mineOf ws prover.val).length + n := by simp [dx, lcx]
    have l2 : d.y.val.length = (mineOf ws prover.val).length + n := by simp [dy, lcy]
    unfold engine.Claims.gather_loop1.body
    dsimp only
    split
    · rename_i lt
      have lt' : d.x.val.length < size.val := by scalar_tac
      step as ⟨v, ev⟩
      step as ⟨v1, ev1⟩
      exact ⟨⟨n + 1, by omega, by simp [ev, dx, List.replicate_succ'], by simp [ev1, dy, List.replicate_succ'], dk⟩,
        by simp [ev]; omega⟩
    · rename_i ge
      have ge' : ¬ d.x.val.length < size.val := by scalar_tac
      have : size.val - (mineOf ws prover.val).length = n := by omega
      simp [this, dx, dy, dk]
  step with second as ⟨x, y, f, dx, dy, df⟩
  have z := elem_zero
  have z0 : elem extension.Fq16.ZERO = K.of ((extension.Fq16.ZERO.val[0]!).val : Fq) := by
    rw [← elem_coeff _ (by norm_num : 0 < 16), z.1]; simp [K.coeff]
  rw [claims_eq]
  refine ⟨⟨?_, ?_, ?_, ?_, by simp⟩, df ▸ lk, df ▸ ek, ?_, by simp; omega⟩
  · intro a ha; rw [dx] at ha
    exact (List.mem_append.1 ha).elim (lx a) fun h => List.eq_of_mem_replicate h ▸ z.2
  · intro a ha; rw [dy] at ha
    exact (List.mem_append.1 ha).elim (ly a) fun h => List.eq_of_mem_replicate h ▸ z.2
  · simp only [dx, List.map_append, ex, List.map_replicate, z.1, es']; rfl
  · simp only [dy, List.map_append, ey, List.map_replicate, z.1, es']; rfl
  · intro a ha; rw [dy] at ha
    exact (List.mem_append.1 ha).elim (hb a) fun h => List.eq_of_mem_replicate h ▸ z0

end Refine.StatelessKeygen
