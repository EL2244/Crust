import Aggregate.Circuit.Proof.Fidelity.BoolClosed
import Aggregate.Circuit.Proof.Fidelity.BoolWrow
import Aggregate.Circuit.Proof.Fidelity.BoolZero
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.Fidelity.Tree

variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K} {lb : R → ℕ → R} {C : Cn R} {B : Bool8 K E} {y : R}

theorem holds_unique (L : Laws X lb) {a : Lc R} {m n : ℕ} (h : Holds X σ a m) (h' : Holds X σ a n) :
    m = n := L.wdInj h.1 h'.1 ((algebraMap K R).injective (h.2.symm.trans h'.2))

theorem tab_self (l : List (Lc R)) {n : ℕ} (h : l.length = n) : Tab σ l n (evs σ l) := ⟨h, fun _ _ => rfl⟩

theorem tab_low {pt : List (Lc R)} (h : pt.length = 19) : Tab σ (pt.take 13) 13 (evs σ pt) :=
  ⟨by simp [h], fun _ hi => evs_take hi⟩

theorem tab_high {pt : List (Lc R)} (h : pt.length = 19) : Tab σ (pt.drop 13) 6 (drop 13 (evs σ pt)) :=
  ⟨by simp [h], fun i _ => evs_drop _ _ i⟩

def Gives (X : Model K R) (σ : ℕ → K) (p : M R (Lc R)) (e : Lc R) : Prop := ∀ Ψ, Spec X σ p Ψ → Ψ e

noncomputable def above (logLen : ℕ) (p : ℕ → E) : E :=
  ∏ k ∈ Ico logLen 13, if (7168 : ℕ).testBit k then p k else 1 + p k

theorem v_start (L : Laws X lb) (F : FitsR X C (B.pull y)) (hy : φ y = B.Y)
    (ev0 ev1 : List (Lc R) → List (Lc R) → M R (Lc R))
    (h0 : ∀ ps pj, Spec X σ (ev0 ps pj) fun _ => True) (h1 : ∀ ps pj, Spec X σ (ev1 ps pj) fun _ => True)
    (l0 l1 : Link R) (p1w lw : List (Lc R)) (count : Lc R) (rw : Rows R) (zo pt : List (Lc R))
    (claim v : Lc R) :
    Spec X σ (closingStart X.O C ev0 ev1 l0 l1 p1w lw count rw zo pt claim v) fun S =>
      ∀ D, Agree σ (B.pull y) rw D → pt.length = 19 → p1w.length = 13 → l0.base = 7168 →
        l1.base = 7168 → l0.logLen = 10 → l1.logLen = 9 → Slots σ S.tk D ∧
        (∃ s, Holds X σ count s ∧ 1 ≤ s ∧ s ≤ 2 ^ zo.length ∧
          Walk.val φ σ S.sel = ∑ j ∈ range s, eqv zo.length (vals φ σ zo) j) ∧
        Walk.val φ σ S.e0 = eqv 19 (vals φ σ pt) 0 ∧ Walk.val φ σ S.se = Walk.val φ σ S.sel * Walk.val φ σ S.e0 ∧
        ∃ a b, Gives X σ (ev0 (pt.drop 13) ((pt.take 13).take 10)) a ∧
          Gives X σ (ev1 (pt.drop 13) ((pt.take 13).take 9)) b ∧
          Walk.val φ σ S.claim = Walk.val φ σ claim + (B.rr (D.map φ) (vals φ σ pt) +
            (vals φ σ lw 0 * (Walk.val φ σ a * above 10 (vals φ σ pt)) +
              vals φ σ lw 1 * (Walk.val φ σ b * above 9 (vals φ σ pt)) +
              vals φ σ rw.al 5 * B.sampleWeight (vals φ σ p1w) (vals φ σ pt))) * Walk.val φ σ v +
            Walk.val φ σ S.se * B.kr (D.map φ) := by
  refine (spec_linkWeight _ _ _ _ _ _ (spec_self (h0 _ _))).bind fun w0 =>
    (spec_linkWeight _ _ _ _ _ _ (spec_self (h1 _ _))).bind fun w1 =>
    (spec_bindWeight L F _ _ _ _).bind fun w2 => spec_flush.bind fun _ =>
    (spec_signerSelector L _ _).bind fun sel => (spec_slotTables (B := B.pull y) _).bind fun tk =>
    (spec_closed L F _ _ _ _).bind fun k => (spec_prodLoop _).bind fun e0 =>
    (v_mul (φ := φ) _ _).bind fun se => (v_mul (φ := φ) _ _).bind fun a =>
    (v_mul (φ := φ) _ _).bind fun b => .pure ?_
  rintro o hb ha hse he0 hk htk ⟨s, s1, s2, s3, s4⟩ - hw2 ⟨e1, g1, hw1⟩ ⟨e0', g0, hw0⟩ D A hp hq
    b0 b1 n0 n1
  have up : ∀ n, φ (∏ k ∈ Ico n 13, if (7168 : ℕ).testBit k then evs σ pt k else 1 + evs σ pt k) =
      above n (vals φ σ pt) := fun n => by
    rw [map_prod]; exact prod_congr rfl fun k _ => by split_ifs <;> simp [vals, Walk.val, evs]
  rw [n0] at g0 hw0; rw [n1] at g1 hw1
  have k1 := hk D _ A (htk D A) (tab_low hp) (tab_high hp)
  refine ⟨htk D A, ⟨s, s1, s2, s3, ?_⟩, ?_, hse, e0', e1, g0, g1, ?_⟩
  · show φ (ev σ sel) = _
    rw [s4, map_sum]; simp only [Inner.map_eqv]; rfl
  · show φ (ev σ e0) = _
    rw [he0, prod_evs, List.length_map, hp, map_prod, eqv]
    refine prod_congr rfl fun k hk => ?_
    have : k < pt.length := by simpa [hp] using hk
    rw [evs_getElem (by simpa using this), List.getElem_map, ev_add, ev_one o, map_add, map_one,
      ← evs_getElem this, add_comm]
    simp [vals, Walk.val, evs]
  · show Walk.val φ σ (sum X.O [claim, a, b]) = _
    have x0 := congrArg φ (hw0 _ b0 (by norm_num) (tab_low hp))
    have x1 := congrArg φ (hw1 _ b1 (by norm_num) (tab_low hp))
    have x2 := congrArg φ (hw2 _ _ (tab_low hp) (tab_high hp) (tab_self _ hq))
    have x3 := congrArg φ k1.1
    have x4 := congrArg φ k1.2
    rw [map_mul, map_mul, up] at x0 x1
    rw [map_mul, Bool8.map_sampleWeight] at x2
    rw [Bool8.map_rr hy] at x3
    rw [Bool8.map_kr hy] at x4
    rw [val_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb, val_add, val_sum,
      add_zero]
    rw [← add_assoc, ← add_assoc (Walk.val φ σ w0)]
    exact congrArg₂ (· + ·) (congrArg _ (congrArg (· * _) (congrArg₂ (· + ·) x3
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) x0 x1) x2)))) (congrArg _ x4)

theorem v_last (L : Laws X lb) (F : FitsR X C (B.pull y)) (hy : φ y = B.Y) (rw : Rows R)
    (tk : List (Lc R) × List (Lc R)) (pub : Option (List (Lc R))) (zc : List (Lc R))
    (claim v tv kv sel e0 se : Lc R) :
    Spec X σ (lastTest X.O C rw tk pub zc claim v tv kv sel e0 se) fun mv =>
      mv.isSome = pub.isNone ∧ ∀ D, Agree σ (B.pull y) rw D → Slots σ tk D → zc.length = 20 →
      (∀ x ∈ mv, Walk.val φ σ claim = B.wrow (D.map φ) (vals φ σ zc) * (Walk.val φ σ v * Walk.val φ σ tv +
        Walk.val φ σ e0 * (Walk.val φ σ sel * Walk.val φ σ kv + Walk.val φ σ x))) ∧
      ∀ ws ∈ pub, ws.length = 27 → ∃ w : ℕ → BitVec 64, (∀ i < 27, Holds X σ (ws.getD i []) (w i).toNat) ∧
        Walk.val φ σ claim = B.wrow (D.map φ) (vals φ σ zc) * (Walk.val φ σ v * Walk.val φ σ tv +
          Walk.val φ σ se * (Walk.val φ σ kv + Inner.msgAt w (vals φ σ zc))) := by
  have wr : Spec X σ (wRow X.O C rw tk zc) fun c => ∀ D, Agree σ (B.pull y) rw D → Slots σ tk D →
      zc.length = 20 → Walk.val φ σ c = B.wrow (D.map φ) (vals φ σ zc) :=
    (spec_wRow L F rw tk zc).mono fun c _ h D A T hl => by
      rw [Walk.val, h D _ A T (tab_self _ hl), Bool8.map_wrow hy]; rfl
  cases pub with
  | none =>
    refine spec_hintE.bind fun mv => wr.bind fun w => (v_mul (φ := φ) _ _).bind fun k =>
      (v_mul (φ := φ) _ _).bind fun a => (v_mul (φ := φ) _ _).bind fun b =>
      (v_assertMul (φ := φ) _ _ _).bind fun _ => .pure ?_
    intro _ h hb ha hk hw _
    refine ⟨rfl, fun D A T hl => ⟨?_, by simp⟩⟩
    rintro x ⟨⟩
    rw [← h, hw D A T hl, val_add, ha, hb, val_add, hk]
  | some ws =>
    refine wr.bind fun w => (spec_msgAt L _ _).bind fun msg => (v_mul (φ := φ) _ _).bind fun a =>
      (v_mul (φ := φ) _ _).bind fun b => (v_assertMul (φ := φ) _ _ _).bind fun _ => .pure ?_
    intro _ h hb ha hm hw
    refine ⟨rfl, fun D A T hl => ⟨by simp, ?_⟩⟩
    rintro _ ⟨⟩ h27
    obtain ⟨u, hu, e⟩ := hm h27 hl
    refine ⟨u, hu, ?_⟩
    rw [← h, hw D A T hl, val_add, ha, hb, val_add, show Walk.val φ σ msg = _ from
      (congrArg φ e).trans (map_msgAt φ _ _)]
    rfl

theorem v_value (e0 kv tv lam : Lc R) : Spec X σ (do
    let ek ← mul X.O e0 kv
    let a ← mul X.O (add X.O lam (one X.O)) tv
    let b ← mul X.O lam ek
    flush X.O
    pure (add X.O a b)) fun c => Walk.val φ σ c =
      (1 + Walk.val φ σ lam) * Walk.val φ σ tv + Walk.val φ σ lam * Walk.val φ σ e0 * Walk.val φ σ kv :=
  (v_mul (φ := φ) _ _).bind fun _ => (v_mul (φ := φ) _ _).bind fun _ =>
    (v_mul (φ := φ) _ _).bind fun _ => spec_flush.bind fun _ => .pure fun o _ hb ha hk => by
      rw [val_add, ha, hb, hk, val_add, val_one o]; ring

theorem msgAt_words {w w' : ℕ → BitVec 64} (h : ∀ i < 27, w i = w' i) (q : ℕ → E) :
    Inner.msgAt w q = Inner.msgAt w' q :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem one_message {n s : ℕ} (hs : s ≤ 2 ^ n) {msg : ℕ → ℕ → BitVec 64} {w : ℕ → BitVec 64}
    (h : ∀ j, ∀ i < 27, msg j i = if j < s then w i else 0) (zo q : ℕ → E) :
    ∑ j ∈ range (2 ^ n), eqv n zo j * Inner.msgAt (msg j) q =
      (∑ j ∈ range s, eqv n zo j) * Inner.msgAt w q := by
  rw [sum_mul, ← sum_subset (range_subset_range.2 hs) fun j _ hj => ?_]
  · exact sum_congr rfl fun j hj => by
      rw [msgAt_words fun i hi => (h j i hi).trans (if_pos (mem_range.1 hj))]
  · rw [msgAt_words (w' := fun _ => 0) fun i hi => (h j i hi).trans (if_neg (by simpa using hj))]
    simp [Inner.msgAt]

def Extends (X : Model K R) (φ : R →ₐ[K] E) (σ : ℕ → K) (logLen : ℕ)
    (w : List (Lc R) → List (Lc R) → M R (Lc R)) (l : Inner.Link E) : Prop :=
  ∀ ps pj, pj.length = logLen → Spec X σ (w ps pj) fun r => ∀ s j, Has φ σ ps 6 s →
    Has φ σ pj logLen j → Walk.val φ σ r =
      ∑ b ∈ range 64, ∑ x ∈ range (2 ^ logLen), eqv 6 s b * eqv logLen j x * l.wt b x

theorem Extends.at {n : ℕ} {w l} (h : Extends X φ σ n w l) (hn : n ≤ 13) {pt : List (Lc R)}
    (hp : pt.length = 19) {a} (g : Gives X σ (w (pt.drop 13) ((pt.take 13).take n)) a) :
    Walk.val φ σ a * above n (vals φ σ pt) = Bool8.linkWeight n l (vals φ σ pt) := by
  have hl : ((pt.take 13).take n).length = n := by simp [hp]; omega
  rw [g _ (h _ _ hl) (drop 13 (vals φ σ pt)) (vals φ σ pt)
    ⟨by simp [hp], fun k _ => congrArg φ (evs_drop _ _ k)⟩
    ⟨hl, fun k hk => congrArg φ ((evs_take hk).trans (evs_take (by omega)))⟩]
  rfl

def Messages (X : Model K R) (φ : R →ₐ[K] E) (σ : ℕ → K) (B : Bool8 K E) (n : ℕ)
    (pub : Option (List (Lc R))) (c : Closed R) : Prop :=
  (∀ x ∈ c.mv, Walk.val φ σ x =
    ∑ j ∈ range (2 ^ n), eqv n (vals φ σ c.zo) j * Inner.msgAt (B.msg j) (vals φ σ c.zc)) ∧
  ∀ ws ∈ pub, ws.length = 27 ∧ ∃ w : ℕ → BitVec 64, (∀ i < 27, Holds X σ (ws.getD i []) (w i).toNat) ∧
    ∀ j, ∀ i < 27, B.msg j i = if j < B.s then w i else 0

variable [Fintype E]

theorem t_closing (H : Steps X σ) (L : Laws X lb) (F : FitsR X C (B.pull y)) (hy : φ y = B.Y)
    (n lr0 : ℕ) (ev0 ev1 : List (Lc R) → List (Lc R) → M R (Lc R))
    (h0 : ∀ ps pj, Spec X σ (ev0 ps pj) fun _ => True) (h1 : ∀ ps pj, Spec X σ (ev1 ps pj) fun _ => True)
    (l0 l1 : Link R) (p1w : List (Lc R)) (count : Lc R) (pub : Option (List (Lc R))) (Z : Zerocheck R) :
    SpecT X σ (closing X.O C ev0 ev1 l0 l1 p1w count pub Z) fun m c m' =>
      c.zo = Z.zo ∧ c.pt.length = 19 ∧ c.zc.length = 20 ∧ c.mv.isSome = pub.isNone ∧
      ∀ (l₀ l₁ : Inner.Link E) (q : ℕ → E) z rt zo zt zy, ZOk φ σ C n Z z rt zo zt zy →
        l0.base = 7168 → l1.base = 7168 → l0.logLen = 10 → l1.logLen = 9 →
        Extends X φ σ 10 ev0 l₀ → Extends X φ σ 9 ev1 l₁ → Has φ σ p1w 13 q → Holds X σ count B.s →
        Messages X φ σ B n pub c →
        Runs X (B.closing n lr0 l₀ l₁ q (φ z) rt zo zt zy (vec 4 (vals φ σ Z.f)) (Walk.val φ σ Z.cb)
          fun i => vals φ σ Z.moved i) (closingSteps X φ) m
          (⟨drop lr0 (vals φ σ c.pt), drop 13 (vals φ σ c.pt),
            fun k => if k < n then zo k else vals φ σ c.pt (k - n), Walk.val φ σ c.v⟩,
          ⟨0, vals φ σ c.zc, fun k => if k < 6 then vals φ σ c.pt (13 + k) else
            if k < 19 then vals φ σ c.pt (k - 6) else Walk.val φ σ c.lam, Walk.val φ σ c.value⟩) m' := by
  refine monoT (bindT (liftT (spec_lagFixed L F _)) fun lag => bindT (t_chals H 6) fun al =>
    bindT (t_chals H 2) fun lw => bindT (liftT (spec_rowsNew F lag al _ _ _)) fun rw =>
    bindT (liftT (v_dot (φ := φ) al _)) fun x => bindT (liftT (v_dot (φ := φ) lw _)) fun x' =>
    bindT (t_plain (φ := φ) H _ 19) fun s => bindT (t_readE H) fun v =>
    bindT (liftT (v_start L F hy ev0 ev1 h0 h1 _ _ _ _ _ _ _ _ _ _)) fun S =>
    bindT (t_plain (φ := φ) H _ 20) fun t => bindT (t_readE H) fun tv => bindT (t_readE H) fun kv =>
    bindT (liftT (v_last L F hy _ _ _ _ _ _ _ _ _ _ _)) fun mv => bindT (t_chal H) fun lam =>
    bindT (liftT (v_value (φ := φ) _ _ _ _)) fun value => pureT _) ?_
  rintro - m _ _ ⟨lag, _, ⟨hlag, rfl⟩, al, m1, ⟨lal, dal⟩, lw, m2, ⟨llw, dlw⟩, rw, _, ⟨⟨hrw, hA⟩, rfl⟩,
    x, _, ⟨⟨-, hx⟩, rfl⟩, x', _, ⟨⟨-, hx'⟩, rfl⟩, s, m3, ⟨ls, rs⟩, v, m4, rv, S, _, ⟨hS, rfl⟩,
    t, m5, ⟨lt, rt'⟩, tv, m6, rtv, kv, m7, rkv, mv, _, ⟨⟨some', hmv⟩, rfl⟩, lam, m8, dlam,
    value, _, ⟨hval, rfl⟩, rfl, rfl⟩
  refine ⟨rfl, ls, lt, some', fun l₀ l₁ q z rt zo zt zy hZ b0 b1 n0 n1 e0 e1 hq hc hM => ?_⟩
  let D : Drawn R := ⟨(B.pull y).lag z, evs σ al, evs σ Z.rt, evs σ Z.zt, evs σ Z.zy⟩
  have A := hA D (hlag z hZ.what) (tab_self _ lal) (tab_self _ hZ.rt.1) (tab_self _ hZ.zt.1)
    (tab_self _ hZ.zy.1)
  obtain ⟨T, ⟨s', c1, c2, c3, hsel⟩, he0, hse, a, b, ga, gb, hcl⟩ := hS D A ls hq.1 b0 b1 n0 n1
  obtain rfl := holds_unique L hc c1
  rw [hZ.zo.1] at c3 hsel
  rw [eqv_ext hZ.zo.2] at hsel
  have len : (al ++ lw).length = 8 := by simp [lal, llw]
  let a8 := vals φ σ (al ++ lw)
  have lo : ∀ k < 6, vals φ σ al k = a8 k := fun k hk => (vals_left (by omega)).symm
  have hi : ∀ k, vals φ σ lw k = a8 (6 + k) := fun k => by rw [← lal]; exact (vals_right _ _ k).symm
  have same : (D.map φ).Same ⟨B.lag (φ z), a8, rt, zt, zy⟩ :=
    ⟨fun k _ => Bool8.map_lag φ B y z k, fun k hk => lo k (by omega), hZ.rt.2, hZ.zt.2, hZ.zy.2⟩
  refine (dal.append dlw).runs len ?_
  rw [point_vec len]
  have start : Walk.val φ σ (sum X.O [x, x']) = a8 0 * vals φ σ Z.f 0 + a8 1 * vals φ σ Z.f 1 +
      a8 2 * vals φ σ Z.f 2 + a8 3 * vals φ σ Z.f 3 + a8 4 * Walk.val φ σ Z.cb + a8 5 * vals φ σ Z.moved 2 +
      (a8 6 * vals φ σ Z.moved 0 + a8 7 * vals φ σ Z.moved 1) := by
    have f4 : ∀ k < 4, vals φ σ (Z.f ++ [Z.cb, nth Z.moved 2]) k = vals φ σ Z.f k :=
      fun k hk => vals_left (by rw [hZ.f]; exact hk)
    have f5 : ∀ k, vals φ σ (Z.f ++ [Z.cb, nth Z.moved 2]) (4 + k) = vals φ σ [Z.cb, nth Z.moved 2] k :=
      fun k => by rw [← hZ.f]; exact vals_right _ _ k
    have f6 : ∀ k < 2, vals φ σ (Z.moved.take 2) k = vals φ σ Z.moved k :=
      fun k hk => congrArg φ (evs_take hk)
    rw [val_sum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hx, hx', lal, llw,
      sum_range_succ, sum_range_zero, zero_add]
    rw [f4 0 (by norm_num), f4 1 (by norm_num), f4 2 (by norm_num), f4 3 (by norm_num), f5 0, f5 1,
      f6 0 (by norm_num), f6 1 (by norm_num), lo 0 (by norm_num), lo 1 (by norm_num),
      lo 2 (by norm_num), lo 3 (by norm_num), lo 4 (by norm_num), lo 5 (by norm_num), hi 0, hi 1]
    rfl
  rw [start] at rs
  refine runs_bind rs (rv.runs rfl (runs_chk ⟨c2, c3⟩ ?_))
  rw [e0.at (by norm_num) ls ga, e1.at (by norm_num) ls gb, hse, hsel, he0, hrw.2.1, lo 5 (by norm_num),
    hi 0, hi 1, B.rr_congr same fun _ _ => rfl, B.kr_congr same,
    B.sampleWeight_congr hq.2 fun _ _ => rfl] at hcl
  rw [hcl] at rt'
  refine runs_bind rt' ((rtv.append rkv).runs rfl (runs_chk ?_ (dlam.runs rfl (runs_ret ?_))))
  · obtain ⟨y1, y2⟩ := hmv D A T lt
    rw [B.wrow_congr same fun _ _ => rfl] at y1 y2
    cases pub with
    | none =>
      obtain ⟨u, rfl⟩ := Option.isSome_iff_exists.1 some'
      have := y1 u rfl
      rw [he0, hsel, hM.1 u rfl, eqv_ext hZ.zo.2] at this
      exact this
    | some ws =>
      obtain ⟨h27, w, hw, hmsg⟩ := hM.2 ws rfl
      obtain ⟨w', hw', this⟩ := y2 ws rfl h27
      rw [msgAt_words (w' := w) (fun i hi => BitVec.eq_of_toNat_eq
        (holds_unique L (hw' i hi) (hw i hi))), hse, he0, hsel] at this
      refine this.trans ?_
      have one := one_message c3 hmsg zo (vals φ σ t.2)
      show _ = B.wrow _ (vals φ σ t.2) * (Walk.val φ σ v * Walk.val φ σ tv + eqv 19 (vals φ σ s.2) 0 *
        ((∑ j ∈ range B.s, eqv n zo j) * Walk.val φ σ kv +
          ∑ j ∈ range (2 ^ n), eqv n zo j * Inner.msgAt (B.msg j) (vals φ σ t.2)))
      rw [one]; exact congrArg _ (by ring)
  · rw [hval, he0]; rfl

end Aggregate.Iop.Fidelity.BoolHalf
