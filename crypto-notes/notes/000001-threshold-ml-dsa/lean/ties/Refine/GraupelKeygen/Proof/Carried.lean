import Refine.GraupelKeygen.Proof.Tests
import Refine.Graupel.Proof.Start
import Graupel.Keygen.Checks.Main
/-! # The bound on the code's calls -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
open Finset
open _root_.Graupel.Keygen.Checks (Passes odds Bits)

namespace Join
/-! ## One call of a party from round 23 on -/
theorem takes_late (rounds : Rounds) (hU : Lawful U) {E} {I : moulin_mpc.engine.Engine E} {c Q} {p : party.Party E} {s st y ys} (he : p.early = none)
    (hs : p.late = some s) (h : LateIs U s st) (ht : Takes I c Q p (y :: ys)) : ∃ m o p', st.step calls U (bytes y.val) = .ok (m, o) ∧
      p'.early = none ∧ Option.Rel (LateIs U) p'.late o ∧ Takes I c Q p' ys := by
  obtain ⟨m, p', e, ht⟩ := ht
  obtain ⟨r, hr, hg⟩ := spec_imp_exists (rounds U hU s st y h)
  unfold party.Party.round party.Party.step at e
  simp only [Std.lift, bind_tc_ok, Refine.Graupel.held_eq, core.mem.replace, core.option.Option.take, he, hs, core.option.Option.ok_or, branch_ok,
    Std.uncurry_apply_pair, hr] at e
  rcases r with ⟨o, m'⟩ | a
  · simp only [branch_ok, bind_tc_ok, Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at e
    rcases hz' : st.step calls U (bytes y.val) with a | ⟨m₁, o₁⟩ <;> rw [hz'] at hg
    · exact hg.elim
    · exact ⟨m₁, o₁, p', rfl, by rw [← e.2], by rw [← e.2]; exact hg.2, ht⟩
  · simp [branch_err, residual_err] at e

omit X
/-! ## What the steps keep and test -/
variable {O : Calls} {s : Late} {y : Bytes} {m : Move} {o : Option Late}
theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {b} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem test_ok {a p u} (h : test a p = .ok u) : p := by unfold test at h; split at h; assumption; cases h
theorem receive_ok {ch : Chan} {r l ch'} (h : engine (ch.receive O r y) = .ok (l, ch')) :
    land r.fields ch.parties ch.place y = some l ∧ ch'.place = ch.place := by
  unfold engine at h
  rcases e : ch.receive O r y with a | x <;> rw [e] at h
  · cases h
  obtain rfl : x = (l, ch') := by cases h; rfl
  unfold Chan.receive at e
  split at e
  · obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
    refine ⟨by assumption, ?_⟩
    unfold Chan.absorb; split <;> rfl
  · cases e
/-- t follows s: the same committee and place, and the same public values but for more coins and the projections. -/
structure Follows (s t : Late) : Prop where
  (com : t.com = s.com) (place : t.ch.place = s.ch.place) (round : t.round = s.round + 1)
  (pub : ∃ x, t.pub = { s.pub with omega := s.pub.omega ++ x, shown := t.pub.shown })
def shownOf (T : ℕ) (v : Public) (bits : Bits) (y : Bytes) (b : Fin 55) (r : Fin 512) : ℤ :=
  (((read ((ofUploaders 26).map (·.summed T)) y).getD b []).getD r 0 : ℕ) - T * 2 ^ (width b - 1) + if b.val < 54 then 0 else
    Projection.image bits (Graupel.Keygen.Checks.padded (tie v.gamma fun k => v.opened (At.a + k))) 0 r
theorem step25 (hr : s.round = 25) (h : s.step O U y = .ok (m, o)) : ∃ t, o = some t ∧ Follows s t ∧ t.forms = s.forms := by
  simp only [Late.step, hr, Nat.reduceEqDiff, if_false] at h
  obtain ⟨⟨l, ch⟩, e, h⟩ := bind_ok h
  simp only [Late.project] at h
  split at h <;> repeat (obtain ⟨_, -, h⟩ := bind_ok h)
  all_goals
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨_, rfl, ⟨rfl, (receive_ok e).2, by rw [hr]; rfl, _, rfl⟩, rfl⟩
theorem step26 (hr : s.round = 26) (h : s.step O U y = .ok (m, o)) : ∃ t, o = some t ∧ Follows s t ∧ t.pub.K1 s.com.T ∧
    Public.Short s.com.T t.forms 2 (2 ^ 63) ∧ Public.Short s.com.T t.forms 514 (2 ^ 69) ∧
    t.pub.shown = shownOf s.com.T s.pub (s.pub.bits U) y := by
  simp only [Late.step, hr, Nat.reduceEqDiff, if_false, if_true] at h
  obtain ⟨t, e, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  obtain ⟨u, e0, e⟩ := bind_ok e
  obtain ⟨_, -, e0⟩ := bind_ok e0
  obtain rfl := Except.ok.inj e0
  obtain ⟨_, k1, e⟩ := bind_ok e
  obtain ⟨_, k2, e⟩ := bind_ok e
  obtain ⟨_, k3, e⟩ := bind_ok e
  obtain rfl := Except.ok.inj e
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, [], by simp [Late.sendValues, Late.send]⟩, test_ok k1, test_ok k2, test_ok k3, rfl⟩
theorem step27 (hr : s.round = 27) (h : s.step O U y = .ok (m, o)) : ∃ t, o = some t ∧ Follows s t ∧ t.forms = s.forms ∧
    t.pub.shown = s.pub.shown := by
  simp only [Late.step, hr, Nat.reduceEqDiff, if_false] at h
  obtain ⟨⟨l, ch⟩, e, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨_, rfl, ⟨rfl, (receive_ok e).2, by rw [hr]; rfl, _, rfl⟩, rfl, rfl⟩
theorem step28 (hr : s.round = 28) (h : s.step O U y = .ok (m, o)) : ∃ t J, o = some t ∧ Follows s t ∧ t.forms = s.forms ++ J ∧
    t.pub = s.pub ∧ s.pub.K4 U s.com.T J := by
  simp only [Late.step, hr, Nat.reduceEqDiff, if_false] at h
  obtain ⟨⟨l, ch⟩, e, h⟩ := bind_ok h
  obtain ⟨_, k4, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨_, _, rfl, ⟨rfl, (receive_ok e).2, by rw [hr], [], by simp [Late.sendValues, Late.send]⟩, rfl, rfl, test_ok k4⟩
theorem step29 (hr : s.round = 29) (h : s.step O U y = .ok (m, o)) : ∃ t l, o = some t ∧ Follows s t ∧ t.forms = s.forms ∧
    t.pub.shown = s.pub.shown ∧ land s.waiting.fields s.ch.parties s.ch.place y = some l ∧
    s.pub.K5 U s.com.T s.com.N (s.forms.drop 1026) fun i a k => (((read (formsQ 10) (l.entry 1 (i - 1))).getD a []).getD k 0 : ℕ) := by
  simp only [Late.step, hr, Nat.reduceEqDiff, if_false] at h
  obtain ⟨⟨l, ch⟩, e, h⟩ := bind_ok h
  obtain ⟨_, k5, h⟩ := bind_ok h
  obtain ⟨⟨k, r⟩, -, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨_, l, rfl, ⟨rfl, (receive_ok e).2, by rw [hr]; rfl, _, rfl⟩, rfl, rfl, (receive_ok e).1, test_ok k5⟩

/-! ## Public values that differ in later coins -/
/-- w has the values of v, and its first n coins. -/
structure Alike (n : ℕ) (v w : Public) : Prop where
  (sid : w.sid = v.sid) (came : w.came = v.came) (limbs : w.limbs = v.limbs) (t : w.t = v.t) (coin : ∀ k < n, w.coin k = v.coin k)
theorem Follows.alike {s t : Late} (h : Follows s t) {n} (hn : 12 * n ≤ s.pub.omega.length) : Alike n s.pub t.pub := by
  obtain ⟨x, e⟩ := h.pub
  refine ⟨by rw [e], by rw [e], by rw [e], by rw [e], fun k hk => ?_⟩
  rw [e]
  show ((s.pub.omega ++ x).drop (12 * k)).take 12 = _
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  rfl
theorem Alike.trans {n m u v w} (h : Alike n u v) (h' : Alike m v w) (hm : n ≤ m) : Alike n u w :=
  ⟨h'.sid.trans h.sid, h'.came.trans h.came, h'.limbs.trans h.limbs, h'.t.trans h.t, fun k hk => (h'.coin k (by omega)).trans (h.coin k hk)⟩
namespace Alike
variable {n : ℕ} {v w : Public} (h : Alike n v w)
include h
theorem opened : w.opened = v.opened := by unfold Public.opened; rw [h.came]
theorem gamma : w.gamma = v.gamma := by unfold Public.gamma; rw [h.opened]
theorem rho (hn : 0 < n) : w.rho = v.rho := by unfold Public.rho; rw [h.coin 0 hn]
theorem halves (hn : 0 < n) : w.halves U = v.halves U := by unfold Public.halves Public.seed; rw [h.coin 0 hn, h.limbs]
theorem bits (hn : 1 < n) : w.bits U = v.bits U := by unfold Public.bits; rw [h.coin 1 hn, h.sid]
theorem drawn (hn : 2 < n) : w.drawn U = v.drawn U := by unfold Public.drawn; rw [h.coin 2 hn, h.sid]
theorem weigh (hn : 2 < n) (hs : w.shown = v.shown) : w.weigh U = v.weigh U := by
  have a : w.alpha U = v.alpha U := by unfold Public.alpha; rw [h.drawn hn]
  have b : w.beta U = v.beta U := by unfold Public.beta; rw [h.drawn hn]
  have e : w.entry U = v.entry U := by unfold Public.entry; rw [h.bits (by omega)]
  funext c k
  cases k <;> simp only [Public.weigh, a, b, e, h.drawn hn, h.halves (by omega), h.rho (by omega), h.t, hs]
end Alike

theorem carried_of (rounds : ∀ X, @Rounds X) : Carried := by
  rintro ⟨X, U, U₀, E, I, crs, p, s, st, e, z, H, x, y⟩ ⟨he, hs, hr, hc, hy, hH, sized⟩ wrong
  dsimp only [Trial.upload] at he hs hr hc hy hH sized wrong
  unfold Trial.Passes
  dsimp only
  obtain ⟨c₀⟩ : Nonempty Coins' := inferInstance
  obtain ⟨-, h₀, -⟩ := hc c₀
  obtain ⟨T2, TN, N128, -⟩ := h₀.held.2.2.1
  let answer (b : Bits) := shownOf st.com.T st.pub b (bytes (y (b, c₀.2) 1).val)
  refine le_trans (Graupel.Keygen.Checks.odds_mono fun c ⟨ht, hev⟩ => ?_)
    (Graupel.Keygen.Checks.sound groups st.com.T _ answer fits (by omega) (by omega) sized wrong)
  obtain ⟨hU, h0, hA, hW⟩ := hc c
  letI := X c
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at ht hev
  obtain ⟨_, _, p1, e1, he, hl, ht⟩ := takes_late (rounds _) hU he hs h0 ht
  obtain ⟨s1, rfl, f1, g1⟩ := step25 hr e1
  rcases hs : p1.late with _ | t1 <;> rw [hs] at hl <;> cases hl
  rename_i h1
  obtain ⟨_, _, p2, e2, he, hl, ht⟩ := takes_late (rounds _) hU he hs h1 ht
  obtain ⟨s2, rfl, f2, k1, k2, k3, g2⟩ := step26 (by rw [f1.round, hr]) e2
  rcases hs : p2.late with _ | t2 <;> rw [hs] at hl <;> cases hl
  rename_i h2
  obtain ⟨_, _, p3, e3, he, hl, ht⟩ := takes_late (rounds _) hU he hs h2 ht
  obtain ⟨s3, rfl, f3, g3, g3'⟩ := step27 (by rw [f2.round, f1.round, hr]) e3
  rcases hs : p3.late with _ | t3 <;> rw [hs] at hl <;> cases hl
  rename_i h3
  obtain ⟨_, _, p4, e4, he, hl, ht⟩ := takes_late (rounds _) hU he hs h3 ht
  obtain ⟨s4, J, rfl, f4, g4, g4', k4⟩ := step28 (by rw [f3.round, f2.round, f1.round, hr]) e4
  rcases hs : p4.late with _ | t4 <;> rw [hs] at hl <;> cases hl
  rename_i h4
  obtain ⟨_, _, p5, e5, -, -, -⟩ := takes_late (rounds _) hU he hs h4 ht
  have r1 : s1.round = 26 := by rw [f1.round, hr]
  have r2 : s2.round = 27 := by rw [f2.round, r1]
  have r3 : s3.round = 28 := by rw [f3.round, r2]
  have r4 : s4.round = 29 := by rw [f4.round, r3]
  obtain ⟨s5, l, rfl, f5, g5, g5', hl, k5⟩ := step29 r4 e5
  obtain ⟨hA', true', lists⟩ := hev s5 (by simp only [Late.after, e1, e2, e3, e4, e5, Except.toOption, Option.bind_some])
  have c1 := f1.com; have c2 := f2.com.trans c1; have c3 := f3.com.trans c2; have c4 := f4.com.trans c3
  have a5 := f5.alike (n := 3) (by rw [h4.coins.2.2.2, r4])
  have a1 := ((f2.alike (n := 2) (by rw [h1.coins.2.2.2, r1])).trans (f3.alike (n := 2) (by rw [h2.coins.2.2.2, r2])) le_rfl).trans
    (g4' ▸ a5) (by omega)
  have a0 := (f1.alike (n := 1) (by rw [h0.coins.2.2.2, hr])).trans a1 (by omega)
  have l3 : s3.forms.length = 1026 := by rw [h3.forms.2, r3]; rfl
  have l4 : s4.forms.length = 5390 := by rw [h4.forms.2, r4]; rfl
  have eJ : s4.forms.drop 1026 = J := by rw [g4, List.drop_left' l3]
  have short {a b} (k : Public.Short s1.com.T s2.forms a b) (ha : a + 512 ≤ 1026) : Public.Short st.com.T s5.forms a b := by
    unfold Public.Short at k ⊢
    rw [g5, g4, ← c1]
    refine le_of_eq_of_le (congrArg (128 * Graupel.Keygen.Checks.lenSq ·) (funext fun r => ?_)) k
    rw [List.getD_append _ _ _ _ (by have := r.2; omega), g3]
  have shown : s5.pub.shown = s2.pub.shown := by rw [g5', g4', g3']
  have key := tests.2 (U c) s5.pub e z H x c st.com.T st.com.N s5.forms
    (fun i a k => (((read (formsQ 10) (l.entry 1 (i - 1))).getD a []).getD k 0 : ℕ))
    (by unfold Weighs at hW ⊢; rwa [a0.halves one_pos]) hA' (g5 ▸ l4) true' (fun i hi => ⟨hH i hi, fun a k hk => ?_⟩)
    (by unfold Public.K1 at k1 ⊢; rwa [shown, ← c1]) (short k2 (by norm_num)) (short k3 (by norm_num))
    (by unfold Public.K4 at k4 ⊢; rwa [g5, eJ, a5.weigh (by norm_num) g5', g4', ← c3])
    (by unfold Public.K5 at k5 ⊢; rwa [g5, a5.drawn (by norm_num), a5.opened, ← c4])
  · have up : upload (U c) s5.pub e z H x = upload U₀ st.pub e z H x := by
      unfold upload tPart; rw [a0.t, a0.rho one_pos, a0.opened, hA]
    have an : answer c.1 = s5.pub.shown := by
      rw [shown, g2, ← a1.bits (by norm_num), hA'.1, c1]
      have a := f1.alike (n := 1) (by rw [h0.coins.2.2.2, hr])
      show shownOf _ _ _ (bytes (y (c.1, c₀.2) 1).val) = _
      unfold shownOf
      rw [a.gamma, a.opened, hy (c.1, c₀.2) c rfl]
      rfl
    rw [up] at key
    unfold Passes at key ⊢
    rwa [an]
  · have hl' : l ∈ land (ofAll 29) st.ch.parties st.ch.place (bytes (y c 4).val) := by
      rw [(h4.waits (by omega) (by omega)).2, r4, h4.channel.2.2.1, c4, ← h0.channel.2.2.1, f4.place, f3.place, f2.place, f1.place] at hl
      exact hl
    have fine : List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count ∧ ∀ x ∈ v, x < 2 ^ f.bits ∧ (f.modulus = 0 ∨ x < f.modulus))
        (formsQ 10) (List.ofFn fun a : Fin 6 => upTo 10 fun k => (s5.pub.listed (U c) (x i) a k).val) := by
      rw [formsQ, List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      refine fun a _ => ⟨upTo_length _ _, fun w hw => ?_⟩
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
      have := ZMod.val_lt (s5.pub.listed (U c) (x i) a k)
      exact ⟨this.trans_le (Nat.le_pow_clog one_lt_two _), .inr this⟩
    show ((((read (formsQ 10) (l.entry 1 (i - 1))).getD a []).getD k 0 : ℕ) : ZMod (primeQ a)) = _
    rw [lists l hl' i hi, (fits_write fine).2, List.getD_eq_getElem (List.ofFn _) _ (by simp), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by rw [upTo_length]; exact hk), upTo_getElem, ZMod.natCast_zmod_val]

/-! ## What is not false -/
theorem one_row {n : ℕ} (hn : n < 54 * 61440) : ∃ r < 72, offset r ≤ n ∧ n < offset r + (shape r).count ∧
    ∀ r' < 72, offset r' ≤ n ∧ n < offset r' + (shape r').count → r' = r := by
  have key : ∀ a < 216, ∃ r < 72, offset' r ≤ 15360 * a ∧ 15360 * (a + 1) ≤ offset' r + (shape r).count ∧
      ∀ r' < 72, r' = r ∨ 15360 * (a + 1) ≤ offset' r' ∨ offset' r' + (shape r').count ≤ 15360 * a := by decide +kernel
  obtain ⟨r, hr, h1, h2, h3⟩ := key (n / 15360) (by omega)
  refine ⟨r, hr, by rw [offset_is]; omega, by rw [offset_is]; omega, fun r' hr' h => ?_⟩
  rw [offset_is] at h
  rcases h3 r' hr' with e | e | e
  · exact e
  all_goals omega
theorem sum_single {a : ℕ} (h : At.s ≤ a ∧ a < At.a) (ξ : ℕ → ℤ) :
    ∑ j : Fin 2816, (((Pi.single (At.s + j.val) 1 : ℕ → ℤ) a : ℤ) : Fq) * ξ (At.s + j) = ξ a := by
  rw [Fintype.sum_eq_single (⟨a - At.s, by simp only [At.s, At.a] at *; omega⟩ : Fin 2816) fun j hj => ?_]
  · simp only [Nat.add_sub_cancel' h.1, Pi.single_eq_same, Int.cast_one, one_mul]
  · rw [Pi.single_eq_of_ne fun e => hj (Fin.ext (by simp only; omega)), Int.cast_zero, zero_mul]
theorem tPart_linear (ξ : ℕ → ℤ) (ρ : Rho) (r) :
    ∑ j : Fin 2816, tPart U (Pi.single (At.s + j.val) 1) ρ r * ξ (At.s + j) = tPart U ξ ρ r := by
  simp only [tPart, Common.image, Pi.add_apply, Mat.app, ringMul, modq, add_mul, sum_add_distrib, sum_mul, mul_assoc]
  refine congrArg₂ (· + ·) ?_ (sum_single ⟨by omega, by have := r.2; simp only [At.s, At.a]; omega⟩ ξ)
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum, sum_single ⟨by omega, by have := (finProdFinEquiv (c, d)).2; simp only [At.s, At.a]; omega⟩ ξ]
theorem reads : Reads := by
  intro U v e z H x T hE W hW ξ
  simp only [Graupel.Keygen.Checks.Upload.False, not_or, not_exists, not_le, not_not] at hW
  obtain ⟨-, -, groups', key, -⟩ := hW
  refine ⟨funext fun r => ?_, ?_⟩
  · refine (congrFun key r).trans ?_
    show ∑ i : Fin At.bits, (if At.s ≤ i.val ∧ i.val < At.a then tPart U (Pi.single i.val 1) v.rho r else 0) * (ξ i : Fq) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => (if At.s ≤ i ∧ i < At.a then tPart U (Pi.single i 1) v.rho r else 0) * (ξ i : Fq)),
      sum_window _ At.s 2816 (by norm_num) _ fun i _ hi => by rw [if_neg hi, zero_mul]]
    refine Eq.trans (Fintype.sum_congr _ _ fun j => ?_) (tPart_linear ξ v.rho r)
    rw [if_pos ⟨by omega, by have := j.2; simp only [At.s, At.a]; omega⟩]
  · obtain ⟨g, hg, he⟩ := hE.2 ξ fun k => W.values (.inr (.ofNat 128 k))
    refine ⟨g, hg, fun b => lt_of_eq_of_lt (congrArg (128 * Projection.normSq _ ·) (funext fun j => ?_)) (groups' b.castSucc)⟩
    have hb := b.2; have hj := j.2
    obtain ⟨r, hr, h1, h2, h3⟩ := one_row (n := 61440 * b + j) (by omega)
    dsimp only
    rw [sum_eq_single_of_mem r (mem_filter.2 ⟨mem_range.2 hr, h1, h2⟩) fun r' h' ne =>
      (ne (h3 r' (mem_range.1 (mem_filter.1 h').1) (mem_filter.1 h').2)).elim, he r hr _ (by omega), Nat.add_sub_cancel' h1,
      show Fin.ofNat 54 ((61440 * b + j) / 61440) = b from Fin.ext (by simp only [Fin.val_ofNat]; omega),
      show Fin.ofNat 61440 (61440 * b + j) = j from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
    show _ = W.ct b.castSucc j - ∑ i : Fin At.bits ⊕ Fin 128, W.lin b.castSucc j i * W.values i
    have c : W.ct b.castSucc = e.ct b := by simp only [W, upload, Fin.val_castSucc, b.2, dif_pos, Fin.eta]
    rw [c, Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congrArg (_ - ·) (congrArg₂ (· + ·) ?_ (Fintype.sum_congr _ _ fun k => ?_))
    · let w (i : ℕ) : ℤ := (if h : i < At.a then e.lin (.inl ⟨i, h⟩) b j else 0) * ξ i
      have l (i : Fin At.bits) : W.lin b.castSucc j (.inl i) * W.values (.inl i) = w i := by
        simp only [W, upload, Fin.val_castSucc, b.2, dif_pos, Fin.eta]; rfl
      refine Eq.symm ((Fintype.sum_congr _ _ l).trans ((Fin.sum_univ_eq_sum_range w At.bits).trans
        ((sum_window _ 0 At.a (by norm_num) w fun i _ hi => by simp only [w]; rw [dif_neg (by omega), zero_mul]).trans
          (Fintype.sum_congr _ _ fun i => by simp only [w, zero_add, i.2, dif_pos, Fin.eta, Sum.elim_inl]))))
    · simp only [W, upload, Fin.val_castSucc, b.2, dif_pos, Fin.eta, Sum.elim_inr]
      rw [show Fin.ofNat 128 k.val = k from Fin.ext (Nat.mod_eq_of_lt k.2)]
      rfl
end Join
end Refine.GraupelKeygen
