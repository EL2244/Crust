import Refine.GlazeLasting.Proof.Check.Run
/-! # The column test on one partner -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Glaze (F Runs)
open Trees (Verifier IsVerifier)
open Moulin (secret_deref secret_deref_mut secret_new)

/-- The key on a cover gains digit times difference. -/
def gained (V : Verifier) (M : Cols) (d : List ZQ) : Cols := M + V.digit * fun c : Fin 31 => if c.val < 22 then 0 else d[c.val - 22]!
theorem takeCover_at (V : Verifier) {K : List Cols} {p} (h : p < K.length) (d) : (V.takeCover K p d)[p]! = gained V K[p]! d := by
  simp [Trees.Verifier.takeCover, gained, h]
theorem gained_take (V M) (d : List ZQ) : gained V M (d.take 9) = gained V M d := by
  unfold gained; congr 2; funext c
  have := c.2
  split
  · rfl
  · simp [List.getElem?_take, show c.val - 22 < 9 by omega]
theorem complete_take (v : List ZQ) (t) : Code.complete (v.take 22) t = Code.complete v t := by simp [Code.complete, Code.last, List.take_take]

theorem column_loop (data : alloc.vec.Vec zq.Zq) (hd : data.val.length = 62) (e : Usize) (he : e.val < 2) {row M} (hr : IsCols row M) :
    check.Session.covers_loop0_loop0 ⟨0#usize, params.COLUMNS⟩ data e row ⦃ r => r.val.length = 62 ∧
      (∀ c : Fin 31, IsZ r.val[c.val * 2 + e.val]! (M c)) ∧ ∀ i, i % 2 ≠ e.val → r.val[i]! = data.val[i]! ⦄ := by
  have := columns_val
  unfold check.Session.covers_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => r.val.length = 62 ∧ (∀ c : Fin 31, c.val < k → IsZ r.val[c.val * 2 + e.val]! (M c)) ∧
    ∀ i, i % 2 ≠ e.val → r.val[i]! = data.val[i]!) _ _ _ _ (by simp) ⟨hd, nofun, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' y hi n ⟨h1, h2, h3⟩
    simp only [check.Session.covers_loop0_loop0.body, n, bind_tc_ok, uncurry_apply_pair, secret_deref_mut]
    step as ⟨z, hz⟩
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    have e1 : j1.val = i.val * 2 + e.val := by omega
    simp only [vec_mut' y j1 (by omega), bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, by simp [h1], fun c hc => ?_, fun k hk => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with a | a
      · simpa [List.getElem?_set_ne (show j1.val ≠ c.val * 2 + e.val by omega)] using h2 c a
      · have := hr.get c
        rw [a, getElem!_pos row.val _ (by simp; omega), ← hz] at this
        simpa [a, ← e1, h1, show j1.val < 62 by omega] using this
    · simpa [List.getElem?_set_ne (show j1.val ≠ k by omega)] using h3 k hk
  · rintro it it' y n ⟨h1, h2, h3⟩
    simp only [check.Session.covers_loop0_loop0.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, fun c => h2 c (by omega), h3⟩

variable [Ext] [Arith.Laws] [Streams.Laws] [Code.Laws] [Trees.Laws] [Store.Laws] [B : Session.Base]
theorem covers_spec {s σ L l} (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) (ad : σ.admitted l = .ok ()) (k g : Usize) (hk : k.val + 1 < σ.size)
    (hg : g.val < σ.plan.groups) (kk : k.val < s.keys.val.length) {K} (hK : IsTable s.keys.val[k.val].keys K) (lK : K.length = σ.plan.places)
    (d : Slice zq.Zq) {D} (hd : AreZ d.val D) (ld : D.length = 18) : check.Session.covers s L k g d ⦃ r =>
      IsTable r.keys ((List.range 2).map fun e => gained (l.verifier σ.pairs.set[σ.others[k.val]!]!) K[σ.plan.cover g.val e]! (D.drop (9 * e))) ⦄ := by
  obtain ⟨lo, lt, a, b, ej, -, -⟩ := partner_of h hl on ad hk
  have := columns_val
  have := hd.length
  have most := h.fine.plan.2.2.2.1
  unfold check.Session.covers
  step as ⟨n, hn⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (zclone _)) fun v hv => ?_
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (?_ : _ ⦃ r => r.1 = s ∧ r.2.val.length = 62 ∧ ∀ e < 2, ∀ c : Fin 31, IsZ r.2.val[c.val * 2 + e]! (K[σ.plan.cover g.val e]! c) ⦄) ?_
  · unfold check.Session.covers_loop0
    refine two_turns _ (fun i (r : alloc.vec.Vec zq.Zq) => r.val.length = 62 ∧ ∀ e < i, ∀ c : Fin 31, IsZ r.val[c.val * 2 + e]! (K[σ.plan.cover g.val e]! c)) _ _
      ⟨by simp [hv.1]; omega, nofun⟩ ?_ ?_
    · rintro e it it' y he n ⟨h1, h2⟩
      simp only [check.Session.covers_loop0.body, n, bind_tc_ok, uncurry_apply_pair, vec_at s.keys k kk]
      refine spec_bind (B.cover _ g e (h.plan ▸ h.fine.plan) (by omega) he) fun i hi => ?_
      rw [h.plan] at hi
      refine spec_bind (Code.Laws.row _ K i hK (by rw [lK, hi]; exact cover_lt hg he)) fun row hr => spec_bind (column_loop y h1 e he hr) ?_
      rintro y1 ⟨g1, g2, g3⟩
      refine spec_bind (cols_wipe _) fun _ _ => (spec_ok _).2 ⟨_, rfl, g1, fun j hj c => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with a | rfl
      · rw [g3 _ (by omega)]; exact h2 j a c
      · exact hi ▸ g2 c
    · rintro it it' y n h
      simp only [check.Session.covers_loop0.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, rfl, h⟩
  rintro ⟨_, data⟩ ⟨rfl, h1, h2⟩
  simp only [uncurry_apply_pair]
  unfold check.Session.covers_loop1
  refine two_turns _ (fun i (r : columns.Keys) => IsTable r.keys ((List.range 2).map fun e => if e < i then
    gained (l.verifier σ.pairs.set[σ.others[k.val]!]!) K[σ.plan.cover g.val e]! (D.drop (9 * e)) else K[σ.plan.cover g.val e]!)) _ _
    ⟨rfl, h1, fun c r hr => ?_⟩ ?_ ?_
  · have hr' : r < 2 := by simpa using hr
    rw [range_at _ hr']; simpa using h2 r hr' c
  · rintro e it it' y he n t
    simp only [check.Session.covers_loop1.body, n, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (B.partners h) fun p hp => ?_
    have kp : k.val < p.val.length := by rw [← nats_length, hp, Sess.partners, List.length_map]; omega
    have ep := (nats_at hp kp).trans ej
    simp only [vec_at p k kp, bind_tc_ok]
    refine spec_bind (toward_spec hl _ (ep ▸ a) (ep ▸ b)) ?_
    rintro ⟨_, q⟩ ⟨-, hq⟩
    rw [ep] at hq
    simp only [uncurry_apply_pair]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have e2 : i2.val = 9 * e.val := by rw [hi2, hi1]
    have e5 : i5.val = 9 * e.val + 9 := by rw [hi5, hi4, hi3]; omega
    step as ⟨u, hu, hu'⟩
    have au : AreZ u.val ((D.drop (9 * e.val)).take 9) := by rw [hu, List.slice, e2, e5, Nat.add_sub_cancel_left]; exact (hd.drop _).take _
    refine spec_bind (Trees.Laws.takeCover q _ y _ e u _ hq t au (by simpa using he) (by simp; omega)) fun y1 h1 => (spec_ok _).2 ⟨_, rfl, h1.congr ?_⟩
    have : e.val = 0 ∨ e.val = 1 := by omega
    have set (V : Verifier) (K p d) : V.takeCover K p d = K.set p (gained V K[p]! d) := rfl
    rw [set, gained_take]
    rcases this with c | c <;> simp [c, List.range_succ]
  · rintro it it' y n t
    simp only [check.Session.covers_loop1.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, t.congr (by simp [List.range_succ])⟩

theorem expected_spec {q V} (hq : IsVerifier q V) (cv : columns.Keys) {M : ℕ → Cols} (hM : IsTable cv.keys ((List.range 2).map M)) (xi sent : Slice zq.Zq) {x y}
    (hx : AreZ xi.val x) (hy : AreZ sent.val y) {C : Call} {n} (lc : C.lasting.length = n) (five : n ≤ 5) (lx : x.length = 2 * n) (ly : y.length = n + 62)
    (keys : Slice (Std.Array zq.Zq 31#usize)) {w T K} (hk : AreCols keys.val (C.each w T K)) :
    check.expected q cv xi sent keys ⦃ r =>
      let t e := V.expected (Code.complete (y.drop (n + 18 + 22 * e)) (∑ l ∈ range n, (x.drop (n * e))[l]! * y[l]!)) (C.opening (x.drop (n * e)) w T K (M e))
      AreCols r.val [t 0, t 1] ⦄ := by
  have lk : (Slice.len keys).val = n := by simpa [lc] using hk.length_eq
  have := hx.length
  have := hy.length
  unfold check.expected check.expected_loop
  refine two_turns _ (fun i (r : Std.Array _ 2#usize) => ∀ e < i, IsCols r.val[e]!
    (V.expected (Code.complete (y.drop (n + 18 + 22 * e)) (∑ l ∈ range n, (x.drop (n * e))[l]! * y[l]!)) (C.opening (x.drop (n * e)) w T K (M e)))) _ _ nofun ?_ ?_
  · rintro e it it' m he nx h
    have mul : n * (e.val + 1) ≤ n * 2 := Nat.mul_le_mul_left _ he
    have mul' := Nat.mul_succ n e.val
    simp only [check.expected_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    generalize Slice.len keys = ln at lk ⊢
    subst lk
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e2 : i2.val = i.val + C.lasting.length := by rw [hi2, hi1, hi, lc, Nat.mul_succ]
    step as ⟨f, hf, hf'⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    have e7 : i7.val = 22 * e.val := by rw [hi7, hi6]
    step as ⟨a, ha⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    have ea : a.val = ln.val + 18 + 22 * e.val := by omega
    step as ⟨u, hu, hu'⟩
    step as ⟨o, ho, ho'⟩
    have af : AreZ f.val ((x.drop i.val).take ln.val) := by rw [hf, List.slice, e2, lc, Nat.add_sub_cancel_left]; exact (hx.drop _).take _
    have ao : AreZ o.val (y.take ln.val) := by rw [ho, List.slice_zero_j]; exact hy.take _
    have au : AreZ u.val ((y.drop a.val).take 22) := by rw [hu, List.slice, hi9, hi8, Nat.add_sub_cancel_left]; exact (hy.drop _).take _
    have lf : f.length = ln.val := by omega
    refine spec_bind (Arith.Laws.dot f o af ao (by omega) (by omega)) fun z hz => ?_
    refine spec_bind (Code.Laws.complete u _ z _ au (by simp; omega) hz) fun r hr => ?_
    refine spec_bind (Code.Laws.row _ _ e hM (by simpa using he)) fun c hc => ?_
    rw [range_at _ he] at hc
    refine spec_bind (opening_spec hc f hx hf e2 (by rw [hi2, hi1]; omega) keys hk) fun a1 ha1 => spec_bind (Trees.Laws.expected q V r _ a1 _ hq hr ha1) fun a2 ha2 => ?_
    step as ⟨a3, ha3⟩
    refine ⟨_, rfl, ha3 ▸ set_cols he h (ha2.congr ?_)⟩
    rw [complete_take, ea, hi, lf]
    refine congrArg (fun t => V.expected (Code.complete _ t) _) (sum_congr rfl fun l hl => ?_)
    have := mem_range.1 hl
    simp [List.getElem?_take, this]
  · rintro it it' m nx h
    simp only [check.expected_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, two_cols h⟩

theorem opened_spec (big : 2 ^ 61 ≤ Usize.max) {s σ L l c C} (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) (ad : σ.admitted l = .ok ())
    (hc : CallIs σ.plan c C) (k : Usize) (hk : k.val + 1 < σ.size) (kk : k.val < s.keys.val.length) {K} (hK : IsTable s.keys.val[k.val].keys K)
    (lK : K.length = σ.plan.places) (sent : Slice zq.Zq) {y} (hy : AreZ sent.val y) (ly : y.length = σ.plan.lanes + 62) (hash : Slice U8) :
    Runs (check.Session.opened s L c k sent hash) (fails σ l C σ.others[k.val]! K y (bytes hash.val)) fun r b => r.val = 0 ↔ b = false := by
  obtain ⟨lo, lt, a, b, -, -, lv⟩ := partner_of h hl on ad hk
  have small := h.fine.plan.small.1
  have el : s.plan.lanes.val = σ.plan.lanes := by rw [← h.plan]; rfl
  have := hy.length
  unfold check.Session.opened fails
  refine .step (spec_mono (B.others h) fun v hv => ?_)
  obtain ⟨o, j, i1, i2, eo, ej⟩ := partner_at h hv k (by omega) lt
  obtain ⟨w, i3, hw⟩ := weight_at h o (eo ▸ lt)
  rw [eo] at hw
  simp only [i1, i2, i3, bind_tc_ok, vec_at s.keys k kk]
  refine .step (spec_mono (Streams.Laws.own h.pairs) fun me hme => .step (spec_mono gaps_spec fun i hi => .step ?_))
  step as ⟨i', hi'⟩
  refine .step ?_
  step as ⟨cut, hcut⟩
  have ec : cut.val = σ.plan.lanes + 18 := by omega
  refine .step (spec_mono (toward_spec hl _ (ej ▸ a) (ej ▸ b)) ?_)
  rintro ⟨_, q⟩ ⟨-, hq⟩
  rw [ej] at hq
  simp only [uncurry_apply_pair]
  refine .step ?_
  step as ⟨u, hu, hu'⟩
  have au : AreZ u.val (y.take (σ.plan.lanes + 18)) := by rw [hu, List.slice_zero_j, ec]; exact hy.take _
  have sec := second_spec big c.context j me u au (by simp; omega) s.plan.lanes (by omega)
  rw [hme, ej, el, hc.cx] at sec
  refine .bind sec fun xi X _ ⟨hxi, lxi⟩ => .some ?_
  step as ⟨d, hd, hd'⟩
  have ad' : AreZ d.val ((y.drop σ.plan.lanes).take 18) := by rw [hd, List.slice, ec, el, Nat.add_sub_cancel_left]; exact (hy.drop _).take _
  refine spec_bind (covers_spec h hl on ad k c.group hk (hc.numbers.1 ▸ hc.numbers.2.1) kk hK lK d ad' (by simp; omega)) fun cv hcv => ?_
  refine both_spec hc h.fine.plan hw hq.keys lv hK lK fun ks hks => ?_
  refine spec_bind (expected_spec hq cv hcv _ sent (deref_z hxi) hy hc.lasting.2.1 small lxi ly _ (deref_cols hks)) fun due hdue => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (Trees.Laws.hash _ j me due.to_slice _ (by simp) (by rw [to_slice_val]; exact hdue) (by simp)) fun x hx => ?_
  refine spec_bind (Trees.Laws.differ x hash) fun r hr => spec_bind (lanes_wipe _) fun _ _ => (spec_ok _).2 ?_
  have gain (e) (he : e < 2) V M : gained V M (((y.drop σ.plan.lanes).take 18).drop (9 * e)) = gained V M (y.drop (σ.plan.lanes + 9 * e)) := by
    rw [← gained_take, ← gained_take V M (y.drop _), List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]
  rw [hr, hx, to_slice_val, hc.cx, ej, hme, hc.numbers.1, decide_eq_false_iff_not, not_not]
  simp only [gain 0 (by omega), gain 1 (by omega), takeCover_at _ (lK ▸ cover_lt hc.numbers.2.1 (show 0 < 2 by omega)),
    takeCover_at _ (lK ▸ cover_lt hc.numbers.2.1 (show 1 < 2 by omega))]
end Refine.GlazeLasting.Check
