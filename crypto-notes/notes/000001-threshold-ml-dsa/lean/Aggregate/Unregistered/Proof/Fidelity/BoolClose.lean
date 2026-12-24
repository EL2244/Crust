import Aggregate.Circuit.Proof.Fidelity.BoolClose
import Aggregate.Unregistered.Proof.Fidelity.BoolMap
import Aggregate.Unregistered.Proof.Fidelity.BoolWrow
import Aggregate.Unregistered.Proof.Fidelity.BoolZero
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.BoolHalf.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.Fidelity.Tree
open Aggregate.Iop.Inner.Any (top bs linkBase linkLen)

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K} {lb : R → ℕ → R} {C : Cn R} {B : Bool8 K E} {y : R}

theorem tab_low {pt : List (Lc R)} (h : pt.length = 23) : Tab σ (pt.take 17) 17 (evs σ pt) :=
  ⟨by simp [h], fun _ hi => evs_take hi⟩

theorem tab_high {pt : List (Lc R)} (h : pt.length = 23) : Tab σ (pt.drop 17) 6 (drop 17 (evs σ pt)) :=
  ⟨by simp [h], fun i _ => evs_drop _ _ i⟩

theorem own_parts {pj : List (Lc R)} {p : ℕ → R} (h : Tab σ pj 17 p) :
    Tab σ ((ownPoint pj 7).take 7) 7 p ∧ Tab σ ((ownPoint pj 7).drop 7) 5 (drop 12 p) := by
  have a := Tab.head h 7 (by norm_num)
  rw [ownPoint, List.take_left' a.1, List.drop_left' a.1]
  exact ⟨a, Tab.rest h 12 5 rfl⟩

theorem prod_compl (h1 : σ (stmt 0) = 1) {l : List (Lc R)} {n : ℕ} {f : ℕ → R} (h : Tab σ l n f) :
    ((l.map fun x => add X.O x (one X.O)).map (ev σ)).prod = ∏ k ∈ range n, (1 + f k) := by
  rw [prod_evs, List.length_map, h.1]
  refine prod_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  rw [evs_getElem (by rw [List.length_map, h.1]; exact hk), List.getElem_map, ev_add, ev_one h1, ← evs_getElem,
    h.2 k hk, add_comm]

theorem eqv_zero {F : Type} [Field F] (n : ℕ) (p : ℕ → F) : eqv n p 0 = ∏ k ∈ range n, (1 + p k) :=
  prod_congr rfl fun k _ => by simp

noncomputable def above (q : Fin 4) (p : ℕ → E) : E :=
  ∏ k ∈ Ico (linkLen q) 17, if (linkBase q).testBit k then p k else 1 + p k

theorem linkLen_le (q : Fin 4) : linkLen q ≤ 17 := by fin_cases q <;> decide

theorem v_link (eval : List (Lc R) → List (Lc R) → M R (Lc R))
    (h : ∀ ps pj, Spec X σ (eval ps pj) fun _ => True) (l : Link R) (lw : Lc R) (pt : List (Lc R)) :
    Spec X σ (linkWeight X.O eval l lw (pt.drop 17) (pt.take 17)) fun c => ∀ q, pt.length = 23 →
      l.base = linkBase q → l.logLen = linkLen q →
      ∃ e, Gives X σ (eval (pt.drop 17) ((pt.take 17).take (linkLen q))) e ∧
        Walk.val φ σ c = Walk.val φ σ lw * (Walk.val φ σ e * above q (vals φ σ pt)) :=
  (spec_linkWeight _ _ _ _ _ _ (spec_self (h _ _))).mono fun c _ ⟨e, g, hc⟩ q hp hb hl => by
    rw [hl] at g hc
    refine ⟨e, g, ?_⟩
    rw [Walk.val, hc _ (linkLen_le q) (tab_low hp), hb, map_mul, map_mul, map_prod]
    exact congrArg _ (congrArg _ (prod_congr rfl fun k _ => by split_ifs <;> simp [vals, Walk.val, evs]))

theorem v_start (L : Laws X lb) (F : FitsR X C (B.pull y)) (hy : φ y = B.Y)
    (eval : ℕ → List (Lc R) → List (Lc R) → M R (Lc R))
    (h0 : ∀ q ps pj, Spec X σ (eval q ps pj) fun _ => True) (a : Fin 4 → Link R) (p1w lw : List (Lc R))
    (count : Lc R) (rw : Rows R) (zo pt : List (Lc R)) (claim v : Lc R) :
    Spec X σ (closingStart X.O C eval (a 0) (a 1) (a 2) (a 3) p1w lw count rw zo pt claim v) fun S =>
      ∀ D, Agree σ (B.pull y) 12 rw D → pt.length = 23 → p1w.length = 17 →
        (∀ q, (a q).base = linkBase q ∧ (a q).logLen = linkLen q) → Slots σ S.tk D ∧ Factors σ S.b D (evs σ pt) ∧
        (∃ s, Holds X σ count s ∧ 1 ≤ s ∧ s ≤ 2 ^ zo.length ∧
          Walk.val φ σ S.se = (∑ j ∈ range s, eqv zo.length (vals φ σ zo) j) * eqv 23 (vals φ σ pt) 0) ∧
        ∃ e : Fin 4 → Lc R, (∀ q : Fin 4, Gives X σ (eval q (pt.drop 17) ((pt.take 17).take (linkLen q))) (e q)) ∧
          Walk.val φ σ S.claim = Walk.val φ σ claim + (Any.rr B (D.map φ) (vals φ σ pt) +
            (∑ q : Fin 4, vals φ σ lw q * (Walk.val φ σ (e q) * above q (vals φ σ pt)) +
              vals φ σ rw.al 5 * Any.sampleWeight B (vals φ σ p1w) (vals φ σ pt))) * Walk.val φ σ v +
            Walk.val φ σ S.se * Any.kr B (D.map φ) := by
  refine (v_link (φ := φ) _ (h0 0) _ _ _).bind fun w0 => (v_link (φ := φ) _ (h0 1) _ _ _).bind fun w1 =>
    (v_link (φ := φ) _ (h0 2) _ _ _).bind fun w2 => (v_link (φ := φ) _ (h0 3) _ _ _).bind fun w3 =>
    (spec_bindWeight L F _ _ _ _).bind fun w4 => spec_flush.bind fun _ =>
    (spec_signerSelector L _ _).bind fun sel => (spec_blocks (B := B.pull y) _ _).bind fun b =>
    (spec_slotTables (B := B.pull y) _).bind fun tk =>
    (spec_closed L F _ _ _ _ _).bind fun k => (spec_prodLoop _).bind fun e0 =>
    (v_mul (φ := φ) _ _).bind fun se => (v_mul (φ := φ) _ _).bind fun a' =>
    (v_mul (φ := φ) _ _).bind fun c => .pure ?_
  rintro o hc ha hse he0 hk htk hb ⟨s, s1, s2, s3, s4⟩ - hw4 hw3 hw2 hw1 hw0 D A hp hq hl
  obtain ⟨e0', g0, x0⟩ := hw0 0 hp (hl 0).1 (hl 0).2
  obtain ⟨e1, g1, x1⟩ := hw1 1 hp (hl 1).1 (hl 1).2
  obtain ⟨e2, g2, x2⟩ := hw2 2 hp (hl 2).1 (hl 2).2
  obtain ⟨e3, g3, x3⟩ := hw3 3 hp (hl 3).1 (hl 3).2
  have T := htk D A.block
  have G := hb D _ A (tab_low hp)
  have k1 := hk D _ A.block T (own_parts (tab_low hp)).1 (own_parts (tab_low hp)).2 (tab_high hp) G.eh
  refine ⟨T, G, ⟨s, s1, s2, s3, ?_⟩, ![e0', e1, e2, e3], fun q => ?_, ?_⟩
  · show Walk.val φ σ se = _
    rw [hse, Walk.val, Walk.val, s4, he0, prod_compl o (tab_self _ hp), ← eqv_zero, map_sum, Inner.map_eqv]
    simp only [Inner.map_eqv]
    rfl
  · fin_cases q
    exacts [g0, g1, g2, g3]
  · show Walk.val φ σ (sum X.O [claim, a', c]) = _
    have x4 := congrArg φ (hw4 _ _ (tab_low hp) (tab_high hp) (tab_self _ hq))
    have x5 := congrArg φ k1.1
    have x6 := congrArg φ k1.2
    rw [map_mul, map_sampleWeight] at x4
    rw [map_rr hy] at x5
    rw [map_kr hy] at x6
    change Walk.val φ σ w4 = vals φ σ rw.al 5 * Any.sampleWeight B (vals φ σ p1w) (vals φ σ pt) at x4
    change Walk.val φ σ k.1 = Any.rr B (D.map φ) (vals φ σ pt) at x5
    change Walk.val φ σ k.2 = _ at x6
    rw [val_sum, Fin.sum_univ_four]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hc, val_add, val_sum,
      add_zero, x0, x1, x2, x3, x4, x5, x6, add_assoc]
    rfl

def lastSum {F : Type} [Field F] [Algebra K F] (B : Bool8 K F) (D : Drawn F) (q p : ℕ → F) (v e tb kb ts ks : F) : F :=
  ∑ x : Fin 2, let r := if x = 0 then D.rt else D.zt
    Any.wb B D x q * (v * bs r p * tb + e * (1 + top r) * kb) +
      Any.ws B D x q * top r * (v * top p * ts + e * ks)

theorem map_lastSum (hy : φ y = B.Y) (D : Drawn R) (q p : ℕ → R) (v e tb kb ts ks : R) :
    φ (lastSum (B.pull y) D q p v e tb kb ts ks) = lastSum B (D.map φ) (fun k => φ (q k)) (fun k => φ (p k))
      (φ v) (φ e) (φ tb) (φ kb) (φ ts) (φ ks) := by
  simp only [lastSum, Fin.sum_univ_two, if_true, one_ne_zero, if_false, map_add, map_mul, map_one, map_bs, map_top,
    Any.wb, Any.ws, map_wrow hy]
  rfl

theorem lastSum_congr {D D' : Drawn E} (h : Same D D') (q p : ℕ → E) (v e tb kb ts ks : E) :
    lastSum B D q p v e tb kb ts ks = lastSum B D' q p v e tb kb ts ks := by
  simp only [lastSum, Fin.sum_univ_two, if_true, one_ne_zero, if_false, Any.wb, Any.ws,
    wrow_congr h (show 7 ≤ 12 by norm_num), wrow_congr h (show 8 ≤ 12 by norm_num), bs_congr h.rt, bs_congr h.zt,
    top_congr h.rt, top_congr h.zt]

theorem spec_lastTest {B : Bool8 K R} (L : Laws X lb) (F : FitsR X C B) (rw : Rows R) (S : Start R)
    (zc : List (Lc R)) (claim v tb kb ts ks : Lc R) :
    Spec X σ (lastTest X.O C rw S zc claim v tb kb ts ks) fun _ => ∀ D p q, Agree σ B 12 rw D → Slots σ S.tk D →
      Factors σ S.b D p → Tab σ zc 20 q →
      ev σ claim = lastSum B D q p (ev σ v) (ev σ S.se) (ev σ tb) (ev σ kb) (ev σ ts) (ev σ ks) := by
  refine (spec_wRowWide L F _ _ _).bind fun w => (spec_dot _ _).bind fun onTb => (spec_dot _ _).bind fun onKb =>
    (spec_dot _ _).bind fun onSig => (spec_mul _ _).bind fun vtb => (spec_mul _ _).bind fun ekb =>
    (spec_mul _ _).bind fun eks => (spec_prod _).bind fun vts => (spec_dot _ _).bind fun block =>
    (spec_assertMul _ _ _).mono fun _ h1 h hbl hvts heks hekb hvtb hS hK hT hw D p q A T G Z => ?_
  obtain ⟨l1, l2, hw⟩ := hw D q A T Z
  have b0 : evs σ w.1 0 = _ := (hw 0).1
  have b1 : evs σ w.1 1 = _ := (hw 1).1
  have s0 : evs σ w.2 0 = _ := (hw 0).2
  have s1 : evs σ w.2 1 = _ := (hw 1).2
  have p0 : evs σ S.b.pi 0 = top D.rt := G.pi.2 0 (by norm_num)
  have p1 : evs σ S.b.pi 1 = top D.zt := G.pi.2 1 (by norm_num)
  have g0 : evs σ S.b.sigma 0 = bs D.rt p := G.sigma.2 0 (by norm_num)
  have g1 : evs σ S.b.sigma 1 = bs D.zt p := G.sigma.2 1 (by norm_num)
  have hT := hT.2
  have hK := hK.2
  have hS := hS.2
  have hbl := hbl.2
  rw [l1, sum_range_succ, sum_range_one, b0, b1] at hT hK
  rw [l2, sum_range_succ, sum_range_one, s0, s1, p0, p1] at hS
  rw [g0, g1] at hT
  have k0 : evs σ [add X.O (nth S.b.pi 0) (one X.O), add X.O (nth S.b.pi 1) (one X.O)] 0 = top D.rt + 1 := by
    show ev σ (add X.O (nth S.b.pi 0) (one X.O)) = _
    rw [ev_add, ev_one h1, ev_nth, p0]
  have k1 : evs σ [add X.O (nth S.b.pi 0) (one X.O), add X.O (nth S.b.pi 1) (one X.O)] 1 = top D.zt + 1 := by
    show ev σ (add X.O (nth S.b.pi 1) (one X.O)) = _
    rw [ev_add, ev_one h1, ev_nth, p1]
  rw [k0, k1] at hK
  replace hbl : ev σ block = ev σ onTb * ev σ vtb + ev σ onKb * ev σ ekb := by
    rw [hbl, show [onTb, onKb].length = 1 + 1 from rfl, sum_range_succ, sum_range_one]; rfl
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, G.f] at hvts
  rw [ev_add, ev_add, hbl, hT, hK, hS, hvts, heks, hekb, hvtb] at h
  simp only [lastSum, Fin.sum_univ_two, if_true, one_ne_zero, if_false]
  linear_combination (-1 : R) * h - ((Any.wb B D 0 q * bs D.rt p + Any.wb B D 1 q * bs D.zt p) *
    (ev σ v * ev σ tb) + (Any.wb B D 0 q * (top D.rt + 1) + Any.wb B D 1 q * (top D.zt + 1)) *
    (ev σ S.se * ev σ kb)) * X.two

theorem own_zero (tl : ℕ) (p : ℕ → E) : eqv (6 + tl + 5) (Any.own tl p) 0 =
    (∏ k ∈ range tl, (1 + p k)) * (∏ k ∈ range 5, (1 + p (12 + k))) * ∏ k ∈ range 6, (1 + p (17 + k)) := by
  rw [eqv_zero, prod_range_add, prod_range_add, mul_assoc, mul_comm]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine prod_congr rfl fun k hk => ?_ <;>
    have := mem_range.1 hk
  · rw [Any.own, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [Any.own, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [Any.own, if_pos this]

theorem v_values (pt : List (Lc R)) (lam tb kb ts ks : Lc R) :
    Spec X σ (values X.O pt lam tb kb ts ks) fun c => pt.length = 23 →
      Walk.val φ σ c.1 = (1 + Walk.val φ σ lam) * Walk.val φ σ ts + Walk.val φ σ lam * eqv 19 (Any.own 8 (vals φ σ pt)) 0 * Walk.val φ σ ks ∧
      Walk.val φ σ c.2 = (1 + Walk.val φ σ lam) * Walk.val φ σ tb + Walk.val φ σ lam * eqv 18 (Any.own 7 (vals φ σ pt)) 0 * Walk.val φ σ kb := by
  refine (spec_prodLoop _).bind fun eb => (v_mul (φ := φ) _ _).bind fun es =>
    (spec_each _ (fun (x : Lc R × Lc R × Lc R) c => Walk.val φ σ c =
      (1 + Walk.val φ σ lam) * Walk.val φ σ x.1 + Walk.val φ σ lam * Walk.val φ σ x.2.2 * Walk.val φ σ x.2.1) _ fun x _ =>
        (v_mul (φ := φ) _ _).bind fun ek => (spec_lerp _ _ _).mono fun c _ h hk => ?_).bind fun v =>
    .pure fun h1 hv hs hb hp => ?_
  · have := congrArg φ h
    rw [map_add, map_mul, map_add] at this
    change Walk.val φ σ c = Walk.val φ σ x.1 + Walk.val φ σ lam * (Walk.val φ σ x.1 + Walk.val φ σ ek) at this
    rw [this, hk]; ring
  · have lo := tab_low (σ := σ) hp
    rw [ownPoint, List.map_append, List.map_append, List.map_append, List.map_append, List.prod_append,
      List.prod_append, prod_compl h1 (Tab.head lo 7 (by norm_num)), prod_compl h1 (Tab.rest lo 12 5 rfl),
      prod_compl h1 (tab_high hp)] at hb
    have b : Walk.val φ σ eb = eqv 18 (Any.own 7 (vals φ σ pt)) 0 := by
      rw [Walk.val, hb, own_zero 7]
      simp only [map_mul, map_prod, map_add, map_one]
      rfl
    have s : Walk.val φ σ es = eqv 19 (Any.own 8 (vals φ σ pt)) 0 := by
      rw [hs, b, val_add, val_one h1, own_zero 7, own_zero 8, prod_range_succ _ 7]
      change _ * (vals φ σ pt 7 + 1) = _
      ring
    simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hv
    obtain ⟨v0, _, h0, ⟨v1, _, h1', rfl, rfl⟩, rfl⟩ := hv
    rw [s] at h0
    rw [b] at h1'
    exact ⟨h0, h1'⟩

theorem extends_at {q : Fin 4} {w l} (h : Extends X φ σ (linkLen q) w l) {pt : List (Lc R)}
    (hp : pt.length = 23) {a} (g : Gives X σ (w (pt.drop 17) ((pt.take 17).take (linkLen q))) a) :
    Walk.val φ σ a * above q (vals φ σ pt) = Inner.Any.linkWeight q l (vals φ σ pt) := by
  have hn := linkLen_le q
  have hl : ((pt.take 17).take (linkLen q)).length = linkLen q := by simp [hp]; omega
  rw [g _ (h _ _ hl) (drop 17 (vals φ σ pt)) (vals φ σ pt)
    ⟨by simp [hp], fun k _ => congrArg φ (evs_drop _ _ k)⟩
    ⟨hl, fun k hk => congrArg φ ((evs_take hk).trans (evs_take (by omega)))⟩]
  rfl

def ending (φ : R →ₐ[K] E) (σ : ℕ → K) (n lr0 : ℕ) (zo : ℕ → E) (c : Closed R) :
    PointClaim E × Leaving E × Leaving E :=
  (⟨drop lr0 (vals φ σ c.pt), drop 17 (vals φ σ c.pt), fun k => if k < n then zo k else vals φ σ c.pt (k - n),
      Walk.val φ σ c.v⟩,
    ⟨0, vals φ σ c.zc, fun k => if k < 19 then Any.own 8 (vals φ σ c.pt) k else if k = 19 then 0 else Walk.val φ σ c.lam,
      Walk.val φ σ c.sig⟩,
    ⟨0, vals φ σ c.zc, fun k => if k < 18 then Any.own 7 (vals φ σ c.pt) k else if k = 18 then 0 else
      if k = 19 then 1 else Walk.val φ σ c.lam, Walk.val φ σ c.block⟩)

variable [Fintype E]

theorem t_closing (H : Steps X σ) (L : Laws X lb) (F : FitsR X C (B.pull y)) (hy : φ y = B.Y)
    (n lr0 : ℕ) (eval : ℕ → List (Lc R) → List (Lc R) → M R (Lc R))
    (h0 : ∀ q ps pj, Spec X σ (eval q ps pj) fun _ => True) (a : Fin 4 → Link R) (p1w : List (Lc R))
    (count : Lc R) (Z : Zerocheck R) :
    SpecT X σ (closing X.O C eval (a 0) (a 1) (a 2) (a 3) p1w count Z) fun m c m' =>
      c.zo = Z.zo ∧ c.pt.length = 23 ∧ c.zc.length = 20 ∧
      ∀ (l : Fin 4 → Inner.Link E) (q : ℕ → E) z rt zo zt zy, ZOk φ σ C n Z z rt zo zt zy →
        (∀ i, (a i).base = linkBase i ∧ (a i).logLen = linkLen i) →
        (∀ i : Fin 4, Extends X φ σ (linkLen i) (eval i) (l i)) → Has φ σ p1w 17 q → Holds X σ count B.s →
        Runs X (Inner.Any.closing B n lr0 l q (φ z) rt zo zt zy (vec 4 (vals φ σ Z.f)) (Walk.val φ σ Z.cb)
          fun i => vals φ σ Z.moved i) (closingSteps X φ) m (ending φ σ n lr0 zo c) m' := by
  refine monoT (bindT (liftT (spec_lagFixed L F _)) fun lag => bindT (t_chals H 6) fun al =>
    bindT (t_chals H 4) fun lw => bindT (liftT (spec_rowsNew F lag al _ _ _)) fun rw =>
    bindT (liftT (v_dot (φ := φ) al _)) fun x => bindT (liftT (v_dot (φ := φ) lw _)) fun x' =>
    bindT (t_plain (φ := φ) H _ 23) fun s => bindT (t_readE H) fun v =>
    bindT (liftT (v_start L F hy eval h0 a _ _ _ _ _ _ _ _)) fun S =>
    bindT (t_plain (φ := φ) H _ 20) fun t => bindT (t_readEs H 4) fun ms =>
    bindT (liftT (spec_lastTest L F _ _ _ _ _ _ _ _ _)) fun _ => bindT (t_chal H) fun lam =>
    bindT (liftT (v_values (φ := φ) _ _ _ _ _ _)) fun w => pureT _) ?_
  rintro - m _ _ ⟨lag, _, ⟨hlag, rfl⟩, al, m1, ⟨lal, dal⟩, lw, m2, ⟨llw, dlw⟩, rw, _, ⟨⟨hrw, hA⟩, rfl⟩,
    x, _, ⟨⟨-, hx⟩, rfl⟩, x', _, ⟨⟨-, hx'⟩, rfl⟩, s, m3, ⟨ls, rs⟩, v, m4, rv, S, _, ⟨hS, rfl⟩,
    t, m5, ⟨lt, rt'⟩, ms, m6, ⟨lms, rms⟩, _, _, ⟨hlast, rfl⟩, lam, m8, dlam,
    w, _, ⟨hval, rfl⟩, rfl, rfl⟩
  refine ⟨rfl, ls, lt, fun l q z rt zo zt zy hZ b0 e0 hq hc => ?_⟩
  let D : Drawn R := ⟨(B.pull y).lag z, evs σ al, evs σ Z.rt, evs σ Z.zt, evs σ Z.zy⟩
  have A := hA D (hlag z hZ.what) (tab_self _ lal) (tab_self _ hZ.rt.1) (tab_self _ hZ.zt.1)
    (tab_self _ hZ.zy.1)
  obtain ⟨T, G, ⟨s', c1, c2, c3, hse⟩, e, ge, hcl⟩ := hS D A ls hq.1 b0
  obtain rfl := holds_unique L hc c1
  rw [hZ.zo.1] at c3 hse
  rw [eqv_ext hZ.zo.2] at hse
  have len : (al ++ lw).length = 10 := by simp [lal, llw]
  let a8 := vals φ σ (al ++ lw)
  have lo : ∀ k < 6, vals φ σ al k = a8 k := fun k hk => (vals_left (by omega)).symm
  have hi : ∀ k, vals φ σ lw k = a8 (6 + k) := fun k => by rw [← lal]; exact (vals_right _ _ k).symm
  have same : Same (D.map φ) ⟨B.lag (φ z), a8, rt, zt, zy⟩ :=
    ⟨fun k _ => Bool8.map_lag φ B y z k, fun k hk => lo k (by omega), hZ.rt.2, hZ.zt.2, hZ.zy.2⟩
  refine (dal.append dlw).runs len ?_
  rw [point_vec len]
  have start : Walk.val φ σ (sum X.O [x, x']) = a8 0 * vals φ σ Z.f 0 + a8 1 * vals φ σ Z.f 1 +
      a8 2 * vals φ σ Z.f 2 + a8 3 * vals φ σ Z.f 3 + a8 4 * Walk.val φ σ Z.cb + a8 5 * vals φ σ Z.moved 4 +
      ∑ i : Fin 4, a8 (6 + i) * vals φ σ Z.moved i := by
    have f4 : ∀ k < 4, vals φ σ (Z.f ++ [Z.cb, nth Z.moved 4]) k = vals φ σ Z.f k :=
      fun k hk => vals_left (by rw [hZ.f]; exact hk)
    have f5 : ∀ k, vals φ σ (Z.f ++ [Z.cb, nth Z.moved 4]) (4 + k) = vals φ σ [Z.cb, nth Z.moved 4] k :=
      fun k => by rw [← hZ.f]; exact vals_right _ _ k
    have f6 : ∑ i ∈ range 4, vals φ σ lw i * vals φ σ (Z.moved.take 4) i =
        ∑ i : Fin 4, a8 (6 + i) * vals φ σ Z.moved i := by
      rw [sum_range]
      exact sum_congr rfl fun i _ => by
        rw [hi, show vals φ σ (Z.moved.take 4) i = vals φ σ Z.moved i from congrArg φ (evs_take i.2)]
    rw [val_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hx, hx', lal, llw, f6]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    rw [f4 0 (by norm_num), f4 1 (by norm_num), f4 2 (by norm_num), f4 3 (by norm_num), f5 0, f5 1,
      lo 0 (by norm_num), lo 1 (by norm_num), lo 2 (by norm_num), lo 3 (by norm_num), lo 4 (by norm_num),
      lo 5 (by norm_num)]
    rfl
  rw [start] at rs
  refine runs_bind rs (rv.runs rfl (runs_chk ⟨c2, c3⟩ ?_))
  rw [sum_congr rfl fun i _ => by rw [extends_at (e0 i) ls (ge i), hi], hse, hrw.2.1, lo 5 (by norm_num),
    rr_congr same, kr_congr same, sampleWeight_congr hq.2] at hcl
  rw [hcl] at rt'
  refine runs_bind rt' (rms.runs lms (runs_chk ?_ (dlam.runs rfl (runs_ret ?_))))
  · have := congrArg φ (hlast D _ _ A T G (tab_self _ lt))
    rw [map_lastSum hy, lastSum_congr same] at this
    change Walk.val φ σ t.1 = lastSum B _ (vals φ σ t.2) (vals φ σ s.2) (Walk.val φ σ v) (Walk.val φ σ S.se) (vals φ σ ms 0)
      (vals φ σ ms 1) (vals φ σ ms 2) (vals φ σ ms 3) at this
    rw [hse] at this
    exact this
  · obtain ⟨h1, h2⟩ := hval ls
    simp only [ending, h1, h2]
    rfl

end Aggregate.Iop.Fidelity.BoolHalf.Any
