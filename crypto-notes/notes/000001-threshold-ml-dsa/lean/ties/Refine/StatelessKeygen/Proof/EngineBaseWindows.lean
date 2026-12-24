import Rust.NunatakStatelessKeygen.Funs.Engine
import Refine.StatelessKeygen.Proof.EngineBaseCover
/-! # Windows -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii)
open Refine.Nunatak (Rule)

open ControlFlow
open Refine.Nunatak (slice_read)

theorem parties_three (w : engine.Window) : ∃ a b d : Usize, w.parties.index_usize 0#usize = ok a ∧
    w.parties.index_usize 1#usize = ok b ∧ w.parties.index_usize 2#usize = ok d ∧ (toWindow w).parties = [a.val, b.val, d.val] := by
  obtain ⟨a, b, d, e⟩ := List.length_eq_three.1 (show w.parties.val.length = 3 from w.parties.property)
  have get (i : Usize) (h : i.val < 3) : w.parties.index_usize i = ok w.parties.val[i.val]! := by
    obtain ⟨y, ey, hy⟩ := spec_imp_exists (Mldsa.read_spec w.parties i h)
    rw [ey, hy]
  exact ⟨a, b, d, by rw [get _ (by simp), e]; rfl, by rw [get _ (by simp), e]; rfl, by rw [get _ (by simp), e]; rfl,
    by simp [toWindow, nats, e]⟩
@[step] theorem has_spec (w : engine.Window) (p : Usize) :
    engine.Window.has w p ⦃ r => r = true ↔ p.val ∈ (toWindow w).parties ⦄ := by
  obtain ⟨a, b, d, e0, e1, e2, e⟩ := parties_three w
  unfold engine.Window.has
  simp only [e0, e1, e2, e, bind_tc_ok]
  split_ifs <;> refine (spec_ok _).2 ?_ <;> simp_all [UScalar.eq_equiv, eq_comm]
@[step] theorem window_distinct_spec (w : engine.Window) :
    engine.Window.distinct w ⦃ r => r = true ↔ (toWindow w).parties.Nodup ∧ ∀ i ∈ (toWindow w).parties, i < 4 ⦄ := by
  have h4 := parties
  obtain ⟨a, b, d, e0, e1, e2, e⟩ := parties_three w
  unfold engine.Window.distinct
  simp only [e0, e1, e2, e, bind_tc_ok]
  split_ifs <;> refine (spec_ok _).2 ?_ <;>
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.lt_equiv, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, forall_eq_or_imp, forall_eq, Bool.false_eq_true, false_iff, not_false_eq_true, and_true, not_or] at * <;>
    omega
theorem next_segment_total (sizes : Slice Usize) (s : Usize) : engine.next_segment sizes s ⦃ r =>
    (s.val ≤ sizes.val.length → r.val ≤ sizes.val.length) ∧ ((∀ x ∈ sizes.val, x.val ≠ 0) → r = s) ⦄ := by
  have big := sizes.property
  unfold engine.next_segment engine.next_segment_loop
  refine loop.spec_decr_nat (fun x => sizes.val.length - x.val) (fun x => (s.val ≤ sizes.val.length → x.val ≤ sizes.val.length) ∧
    ((∀ x ∈ sizes.val, x.val ≠ 0) → x = s)) _ _ _ ?_ ⟨id, fun _ => rfl⟩
  rintro x ⟨h1, h2⟩
  simp only [engine.next_segment_loop.body]
  refine branch_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨h1, h2⟩
  have c' : x.val < sizes.val.length := by scalar_tac
  step as ⟨y, ey⟩
  refine branch_spec (fun z => ?_) fun z => (spec_ok _).2 ⟨h1, h2⟩
  step as ⟨x', ex⟩
  exact ⟨fun _ => by omega, fun all => absurd (by rw [z]; rfl) (all y (ey ▸ List.getElem_mem c')), by omega⟩
/-- The test of one window. -/
theorem window_test (w : engine.Window) (it : Span) (sizes : Slice Usize) (s a : Usize) (good : Bool) :
    (if good then
      let i := Slice.len sizes
      if s < i then do
        let (r, b) ← if w.segment = s then
            if w.lo = a then do
              let b1 : Bool ← if w.lo < w.hi then engine.Window.distinct w else ok false
              ok (it, b1)
            else ok (it, false)
          else ok (it, false)
        ok (r, w, b)
      else ok (it, w, false)
    else ok (it, w, false)) ⦃ r => r.1 = it ∧ r.2.1 = w ∧ (r.2.2 = true ↔ good = true ∧ s.val < sizes.val.length ∧
      w.segment.val = s.val ∧ w.lo.val = a.val ∧ (toWindow w).Sound) ⦄ := by
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (window_distinct_spec w)
  have so : (toWindow w).Sound ↔ w.lo.val < w.hi.val ∧ b = true := by rw [hb]; rfl
  rw [eb, so]
  dsimp only
  split_ifs <;> (try simp only [bind_tc_ok]) <;> refine (spec_ok _).2 ⟨rfl, rfl, ?_⟩ <;>
    simp_all [UScalar.eq_equiv, UScalar.lt_equiv]
theorem covers_both (ws : Slice engine.Window) (sizes : Slice Usize) : engine.covers ws sizes ⦃ r =>
    nats sizes.val = [5635, 5635] → (r = true ↔ Scans 5635 0 0 (ws.val.map toWindow)) ⦄ := by
  have big := sizes.property
  unfold engine.covers
  step with next_segment_total as ⟨s0, s1, s2⟩
  unfold engine.covers_loop
  let P : Prop := nats sizes.val = [5635, 5635]
  have nz (h : P) : ∀ x ∈ sizes.val, x.val = 5635 := fun x hx => by
    have : x.val ∈ nats sizes.val := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [h] at this; simpa using this
  have two (h : P) : sizes.val.length = 2 := by simpa using congrArg List.length h
  refine spec_bind (index_loop _ (fun k (x : Usize × Usize × Bool) => P →
      ((x.2.2 = true ∧ Scans 5635 x.1.val x.2.1.val ((ws.val.map toWindow).drop k)) ↔ Scans 5635 0 0 (ws.val.map toWindow)))
    (fun y => P → ((y.2 = true ∧ y.1.val = 2) ↔ Scans 5635 0 0 (ws.val.map toWindow))) _ _ _ (by simp)
    (fun h => by rw [s2 fun x hx => by rw [nz h x hx]; omega]; simp) ?_ ?_) ?_
  · rintro k it it' ⟨s, a, good⟩ hk e hI
    have hk' : k.val < ws.val.length := by simpa using hk
    simp only [engine.covers_loop.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    have dr : (ws.val.map toWindow).drop k.val = toWindow w :: (ws.val.map toWindow).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hk'), List.getElem_map, ew]
    refine spec_bind (window_test w it' sizes s a good) ?_
    rintro ⟨_, _, b⟩ ⟨rfl, rfl, hb⟩
    dsimp only at hb hI
    refine branch_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, fun h => ?_⟩
    · obtain ⟨g, lt, e1, e2, so⟩ := hb.1 c
      step as ⟨n, en⟩
      have en' (h : P) : n.val = 5635 := nz h n (en ▸ List.getElem_mem lt)
      refine branch_spec (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, fun h => ?_⟩
      · step as ⟨s', es⟩
        step with next_segment_total as ⟨t, t1, t2⟩
        refine ⟨_, rfl, fun h => ?_⟩
        rw [← hI h, dr, t2 fun x hx => by rw [nz h x hx]; omega]
        simp only [Scans, es]
        rw [if_pos (show (toWindow _).hi = 5635 by rw [← en' h, ← d]; rfl)]
        exact ⟨fun x => ⟨g, two h ▸ lt, e1, e2, so, x.2⟩, fun x => ⟨trivial, x.2.2.2.2.2⟩⟩
      · rw [← hI h, dr]
        simp only [Scans]
        rw [if_neg (show (toWindow _).hi ≠ 5635 from fun x => d (UScalar.eq_of_val_eq (by rw [en' h]; exact x)))]
        exact ⟨fun x => ⟨g, two h ▸ lt, e1, e2, so, x.2⟩, fun x => ⟨trivial, x.2.2.2.2.2⟩⟩
    · rw [← hI h, dr]
      simp only [Scans]
      exact ⟨fun x => absurd x.1 (by simp), fun x => absurd (hb.2 ⟨x.1, two h ▸ x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1⟩) c⟩
  · rintro it it' ⟨s, a, good⟩ e hI
    simp only [engine.covers_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun h => ?_⟩
    rw [← hI h, List.drop_of_length_le (by simp)]
    rfl
  · rintro ⟨s, good⟩ hy
    refine branch_spec (fun c => (spec_ok _).2 fun h => ?_) fun c => (spec_ok _).2 fun h => ?_
    · rw [← hy h]
      have := two h
      simp only [decide_eq_true_eq, UScalar.eq_equiv]
      exact ⟨fun x => ⟨c, by scalar_tac⟩, fun x => by have := x.2; scalar_tac⟩
    · rw [← hy h]
      exact ⟨fun x => absurd x (by simp), fun x => absurd x.1 c⟩
/-- covers returns on all sizes. -/
theorem covers_total (ws : Slice engine.Window) (sizes : Slice Usize) : engine.covers ws sizes ⦃ _ => True ⦄ :=
  spec_mono (covers_both ws sizes) fun _ _ => trivial
@[step] theorem covers_spec (ws : Slice engine.Window) (sizes : Slice Usize) (hs : nats sizes.val = [5635, 5635]) :
    engine.covers ws sizes ⦃ r => r = true ↔ Cover (ws.val.map toWindow) ⦄ :=
  spec_mono (covers_both ws sizes) fun _ h => by rw [cover_iff]; exact h hs
theorem saturating_val (x y : Usize) : (core.num.Usize.saturating_add x y).val = min (x.val + y.val) Usize.max := by
  have e : UScalar.max .Usize = Usize.max := by simp [UScalar.max, Usize.max, Usize.numBits]
  have := usize_mk_val (min (x.val + y.val) Usize.max) (min_le_right ..)
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, e, min_comm Usize.max]
  exact this
@[step] theorem claims_of_spec (ws : Slice engine.Window) (h : Usize) :
    engine.claims_of ws h ⦃ r => r.val = min (claimCount (ws.val.map toWindow) h.val) Usize.max ⦄ := by
  unfold engine.claims_of engine.claims_of_loop
  refine index_loop _ (fun k (n : Usize) => n.val = min (claimCount ((ws.val.map toWindow).take k) h.val) Usize.max) _ _ _ _
    (by simp) (by simp [claimCount_eq]) ?_ ?_
  · intro k it it' n hk e hn
    have hk' : k.val < ws.val.length := by simpa using hk
    obtain ⟨w, at', ew⟩ := spec_imp_exists (Slice.index_usize_spec ws k hk')
    simp only [engine.claims_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, at']
    have tk : (ws.val.map toWindow).take (k.val + 1) = (ws.val.map toWindow).take k.val ++ [toWindow w] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk'), List.getElem_map, ew]; rfl
    have next : claimCount ((ws.val.map toWindow).take (k.val + 1)) h.val = claimCount ((ws.val.map toWindow).take k.val) h.val +
        if h.val ∈ (toWindow w).parties then w.hi.val - w.lo.val else 0 := by
      rw [tk, claimCount_eq, claimCount_eq, List.filter_append, List.map_append, List.sum_append]
      split_ifs with c
      · rw [List.filter_cons_of_pos (by simpa using c)]; simp [toWindow]
      · rw [List.filter_cons_of_neg (by simpa using c)]; simp
    step as ⟨b, hb⟩
    refine branch_spec (fun c => branch_spec (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, ?_⟩) fun c => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · step as ⟨i, ei⟩
      simp only [lift, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [saturating_val, next, if_pos (hb.1 c), hn, ei]; omega
    · rw [next, if_pos (hb.1 c), hn, show w.hi.val - w.lo.val = 0 by scalar_tac, Nat.add_zero]
    · rw [next, if_neg (mt hb.2 c), hn, Nat.add_zero]
  · intro it it' n e hn
    simp only [engine.claims_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hn, List.take_of_length_le (by simp)]⟩
theorem levels_spec (ws : Slice engine.Window) (h : Usize) (hn : claimCount (ws.val.map toWindow) h.val ≤ 2 ^ 30) :
    engine.levels ws h ⦃ r => r.val = max 1 (Nat.clog 2 (claimCount (ws.val.map toWindow) h.val)) ⦄ := by
  have big := usize_big
  unfold engine.levels
  step as ⟨n, en⟩
  rw [min_eq_left (by omega)] at en
  rw [← en] at hn ⊢
  have top : Nat.clog 2 n.val ≤ 30 := Nat.clog_le_of_le_pow hn
  unfold engine.levels_loop
  refine loop.spec_decr_nat (fun c => 40 - c.val) (fun c => 1 ≤ c.val ∧ c.val ≤ max 1 (Nat.clog 2 n.val)) _ _ _ ?_
    ⟨by simp, by simp⟩
  rintro c ⟨h1, h2⟩
  simp only [engine.levels_loop.body]
  rw [if_pos (by scalar_tac)]
  have bits : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step with Usize.ShiftLeft_spec 1#usize c (by omega) as ⟨i, ei⟩
  have ei' : i.val = 2 ^ c.val := by
    have : 2 ^ c.val < Usize.size := by
      rw [Usize.size, Usize.numBits, UScalarTy.numBits]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    rw [ei, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt this]
  refine branch_spec (fun d => ?_) fun d => (spec_ok _).2 ?_
  · have : c.val < Nat.clog 2 n.val := (Nat.lt_clog_iff_pow_lt (by omega)).2 (by rw [← ei']; scalar_tac)
    step as ⟨c', ec⟩
    omega
  · have : Nat.clog 2 n.val ≤ c.val := Nat.clog_le_of_le_pow (by rw [← ei']; scalar_tac)
    omega
/-- Window c of the cut among the parties a. -/
def cutAt (a : List ℕ) (c : ℕ) : Window :=
  ⟨0, 5635 * c / a.length, 5635 * (c + 1) / a.length, [a[c]!, a[(c + 1) % a.length]!, a[(c + 2) % a.length]!]⟩
theorem cut_loop (active sizes : Slice Usize) (hs : nats sizes.val = [5635]) (k s : Usize) (hk : k.val = active.val.length)
    (h3 : 3 ≤ k.val) (h4 : k.val ≤ 4) (h0 : s.val = 0) :
    engine.windows_for_loop0_loop0 ⟨0#usize, k⟩ active sizes (alloc.vec.Vec.new _) k s ⦃ r =>
      r.val.map toWindow = (List.range k.val).map (cutAt (nats active.val)) ∧ ∀ w ∈ r.val, ∀ i ∈ w.parties.val, i ∈ active.val ⦄ := by
  have big := usize_big
  have ls : sizes.val.length = 1 := by simpa using congrArg List.length hs
  have s0 : (sizes.val[0]!).val = 5635 := by
    obtain ⟨x, e⟩ := List.length_eq_one_iff.1 ls
    rw [e] at hs ⊢; simpa [nats] using hs
  have get (i : ℕ) (hi : i < k.val) : (nats active.val)[i]! = (active.val[i]!).val ∧ active.val[i]! ∈ active.val := by
    rw [getElem!_pos active.val i (by omega), getElem!_pos _ i (by simp; omega)]
    exact ⟨by simp [nats], List.getElem_mem _⟩
  unfold engine.windows_for_loop0_loop0
  refine index_loop _ (fun c (r : alloc.vec.Vec engine.Window) => r.val.map toWindow = (List.range c).map (cutAt (nats active.val)) ∧
    ∀ w ∈ r.val, ∀ i ∈ w.parties.val, i ∈ active.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' o hc e ⟨h1, h2⟩
    have lo : o.val.length = c.val := by simpa using congrArg List.length h1
    simp only [engine.windows_for_loop0_loop0.body, e, bind_tc_ok]
    step with slice_read sizes s (by omega) as ⟨n, en⟩
    rw [h0] at en
    have en' : n.val = 5635 := en ▸ s0
    step as ⟨a, ea⟩
    step as ⟨lo', elo⟩
    step with slice_read sizes s (by omega) as ⟨m, em⟩
    rw [h0] at em
    have em' : m.val = 5635 := em ▸ s0
    step as ⟨c1, ec1⟩
    step as ⟨b, eb⟩
    step as ⟨hi', ehi⟩
    have lt : lo'.val < hi'.val := by
      rw [elo, ehi, ea, eb, en', em', ec1]
      have : k.val = 3 ∨ k.val = 4 := by omega
      rcases this with x | x <;> rw [x] <;> omega
    rw [if_pos (by scalar_tac)]
    step with slice_read active c (by omega) as ⟨p0, e0⟩
    step as ⟨i1, ei1⟩
    step as ⟨j1, ej1⟩
    have b1 : j1.val < k.val := by rw [ej1]; exact Nat.mod_lt _ (by omega)
    step with slice_read active j1 (by omega) as ⟨p1, e1⟩
    step as ⟨i2, ei2⟩
    step as ⟨j2, ej2⟩
    have b2 : j2.val < k.val := by rw [ej2]; exact Nat.mod_lt _ (by omega)
    step with slice_read active j2 (by omega) as ⟨p2, e2⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_, fun w hw i hi => ?_⟩
    · rw [eo, List.map_append, h1, List.range_succ, List.map_append]
      refine congrArg (_ ++ ·) (congrArg (· :: []) ?_)
      simp only [toWindow, cutAt, nats_length, ← hk, ← ei1, ← ei2, ← ej1, ← ej2, (get _ hc).1, (get _ b1).1, (get _ b2).1,
        ← e0, ← e1, ← e2, h0, elo, ehi, ea, eb, en', em', ec1]
      simp [nats, ei1]
    · rw [eo] at hw
      rcases List.mem_append.1 hw with x | x
      · exact h2 w x i hi
      · rw [List.mem_singleton.1 x] at hi
        have : i = p0 ∨ i = p1 ∨ i = p2 := by simpa using hi
        rcases this with rfl | rfl | rfl
        exacts [e0 ▸ (get _ hc).2, e1 ▸ (get _ b1).2, e2 ▸ (get _ b2).2]
  · intro it it' o e h
    simp only [engine.windows_for_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem cut_facts (a : List ℕ) (ha : ∀ i ∈ a, i < 4) (hn : a.Nodup) (h : a.length = 3 ∨ a.length = 4) :
    let ws := (List.range a.length).map (cutAt a)
    (∀ w ∈ ws, w.Fits) ∧ Fit 0 ws ∧ ws.flatMap Window.places = List.range 5635 := by
  have join (x y z : ℕ) (h1 : x ≤ y) (h2 : y ≤ z) (l : List ℕ) :
      List.range' x (y - x) ++ (List.range' y (z - y) ++ l) = List.range' x (z - x) ++ l := by
    rw [← List.append_assoc, show z - x = (y - x) + (z - y) by omega, ← List.range'_append_1, show x + (y - x) = y by omega]
  rcases h with h | h
  · obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_or] at ha hn
    refine ⟨?_, ?_, ?_⟩
    · simp [List.range_succ, cutAt, Window.Fits, Window.Sound]; omega
    · simp [List.range_succ, cutAt, Fit, Window.Sound]; omega
    · rw [List.range_eq_range' (n := 5635), show List.range [x, y, z].length = [0, 1, 2] from rfl]
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, cutAt,
        Window.places]
      rw [join _ _ _ (by omega) (by omega), join _ _ _ (by omega) (by omega), List.append_nil]
  · obtain ⟨x, y, z, t, rfl⟩ := List.length_eq_four.1 h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, not_or] at ha hn
    refine ⟨?_, ?_, ?_⟩
    · simp [List.range_succ, cutAt, Window.Fits, Window.Sound]; omega
    · simp [List.range_succ, cutAt, Fit, Window.Sound]; omega
    · rw [List.range_eq_range' (n := 5635), show List.range [x, y, z, t].length = [0, 1, 2, 3] from rfl]
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, cutAt,
        Window.places]
      rw [join _ _ _ (by omega) (by omega), join _ _ _ (by omega) (by omega), join _ _ _ (by omega) (by omega), List.append_nil]
/-- The cut of one segment of 5635 values: windows of round 0 over active parties, which take each place once. -/
theorem windows_for_spec (active sizes : Slice Usize) (hs : nats sizes.val = [5635]) (ha : ∀ i ∈ active.val, i.val < 4)
    (hn : active.val.Nodup) : engine.windows_for active sizes ⦃ r => r.val.length ≤ 4 ∧ GoodWindows r.val ∧
      Fit 0 (r.val.map toWindow) ∧ (∀ w ∈ r.val, ∀ i ∈ w.parties.val, i ∈ active.val) ∧
      (3 ≤ active.val.length → (r.val.map toWindow).flatMap Window.places = List.range 5635) ∧
      (active.val.length < 3 → r.val = []) ⦄ := by
  have h4 := parties
  have ls : sizes.val.length = 1 := by simpa using congrArg List.length hs
  have lt : ∀ i ∈ nats active.val, i < 4 := fun i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    exact ha x hx
  have nd : (nats active.val).Nodup := hn.map fun _ _ => UScalar.eq_of_val_eq
  have le : active.val.length ≤ 4 := by
    simpa using (List.subperm_of_subset nd fun i hi => List.mem_range.2 (lt i hi)).length_le
  unfold engine.windows_for
  refine branch_spec (fun c => (spec_ok _).2 ?_) fun c => ?_
  · have : active.val.length < 3 := by scalar_tac
    exact ⟨by simp, by simp [GoodWindows], by simp [Fit], by simp, by omega, fun _ => rfl⟩
  have c3 : 3 ≤ active.val.length := by scalar_tac
  rw [if_neg (by scalar_tac)]
  unfold engine.windows_for_loop0
  let P (r : alloc.vec.Vec engine.Window) : Prop := r.val.map toWindow = (List.range active.len.val).map (cutAt (nats active.val)) ∧
    ∀ w ∈ r.val, ∀ i ∈ w.parties.val, i ∈ active.val
  refine index_loop _ (fun n r => if n = 0 then r = alloc.vec.Vec.new _ else P r) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro s it it' o hs' e h
    have s0 : s.val = 0 := by scalar_tac
    rw [if_pos s0] at h
    simp only [engine.windows_for_loop0.body, e, bind_tc_ok, h]
    refine spec_bind (cut_loop active sizes hs _ s (by simp) (by simpa using c3) (by simpa using le) s0) fun r hr => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by omega)]; exact hr⟩
  · intro it it' r e h
    rw [if_neg (by scalar_tac)] at h
    simp only [engine.windows_for_loop0.body, e, bind_tc_ok]
    obtain ⟨h1, h2⟩ := h
    obtain ⟨f1, f2, f3⟩ := cut_facts _ lt nd (by simp; omega)
    rw [show (nats active.val).length = active.len.val by simp, ← h1] at f1 f2 f3
    have lr : r.val.length ≤ 4 := by have := congrArg List.length h1; simp at this; omega
    exact (spec_ok _).2 ⟨_, rfl, lr, ⟨by omega, fun w hw => f1 _ (List.mem_map_of_mem hw)⟩, f2, h2, fun _ => f3, by omega⟩

end Refine.StatelessKeygen
