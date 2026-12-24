import Refine.GraupelKeygen.Proof.Program.PlaceRows
/-! # src/placement.rs: twins, and the squared ciphertexts -/
noncomputable section
namespace Refine.GraupelKeygen.Program.Place
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust graupel_keygen moulin_mpc Finset Classical
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog.Pl Layout
open Refine.MoulinUnaided.Prog (LayoutIs placesOf layout_new)

def twinKind (v : ℕ) : placement.Square := if v < 153728 then .Unasked else if v < 159360 then .Held else .Opened
def TwinsAre (n : ℕ) (l : List (Two .U32)) : Prop := twos l = (List.range n).map fun t => (twin t 0, twin t 1)
theorem TwinsAre.len {n l} (h : TwinsAre n l) : l.length = n := by simpa [twos] using congrArg List.length h
theorem TwinsAre.push {n l} (h : TwinsAre n l) {x : Two .U32} {a b : U32} (hx : x.val = [a, b]) (ha : a.val = twin n 0)
    (hb : b.val = twin n 1) : TwinsAre (n + 1) (l ++ [x]) := by
  unfold TwinsAre at h ⊢
  rw [twos_push _ hx, h, ha, hb, List.range_succ, List.map_append]; rfl
theorem TwinsAre.at {n l} (h : TwinsAre n l) {t side : ℕ} (ht : t < n) (hs : side < 2) : l[t]!.val[side]!.val = twin t side := by
  have := congrArg (·[t]?) h
  simp only [twos, List.getElem?_map, List.getElem?_range ht, Option.map_some, List.getElem?_eq_getElem (h.len ▸ ht)] at this
  rw [getElem!_pos l t (h.len ▸ ht)]
  obtain ⟨a, b⟩ := Prod.mk.inj (Option.some.inj this)
  obtain rfl | rfl : side = 0 ∨ side = 1 := by omega
  exacts [a, b]
section
variable {l : Slice placement.Region} {n : ℕ} {st : ℕ → ℕ} (h : Regions l.val n st twinKind) (total : st n = 343680)
include h total
theorem unasked_spec : placement.twin_slots_loop0 ⟨0#usize, l.len⟩ l 0#usize ⦃ u => u.val = 159360 ⦄ := by
  have hl : l.len.val = n := by simpa using h.len
  unfold placement.twin_slots_loop0
  refine index_loop _ (fun i (u : Usize) => u.val = min (st i) 159360) _ _ _ _ (by simp) (by simp [h.zero]) ?_ ?_
  · intro i it it' u hi e hu
    rw [hl] at hi
    have nx := h.next i hi; have sm := h.small (i + 1) hi; have le := st_mono h (show i + 1 ≤ n from hi) le_rfl
    have kind (v : ℕ) (a : st i ≤ v) (b : v < st (i + 1)) : l.val[i.val]!.square = .Opened ↔ 159360 ≤ v := by
      rw [← h.kind i hi v a b, twinKind]; split_ifs <;> simp <;> omega
    simp only [placement.twin_slots_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_at l (h.len ▸ hi)) fun r hr => ?_
    refine spec_bind (Pₘ := fun b => b = true ↔ r.square ≠ .Opened) ?_ fun b hb => ite_spec (fun c => ?_) fun c => ?_
    · exact spec_bind (square_eq _ _) fun b hb => (spec_ok _).2 (by simp [← hb])
    · refine spec_bind (slice_at l (h.len ▸ hi)) fun r' hr' => ?_
      have := hb.1 c; rw [hr] at this
      have : st (i + 1) = st i ∨ st (i + 1) ≤ 159360 := by
        by_cases z : st (i + 1) = st i
        exacts [.inl z, .inr (by have := mt (kind (st (i + 1) - 1) (by omega) (by omega)).2 this; omega)]
      exact spec_bind (add_is (n := min (st (i + 1)) 159360) (by rw [hu, hr']; omega) (by omega)) fun u' hu' =>
        (spec_ok _).2 ⟨_, rfl, hu'⟩
    · have o : l.val[i.val]!.square = .Opened := by rw [← hr]; by_contra x; exact c (hb.2 x)
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      by_cases z : st (i + 1) = st i
      · rw [z, hu]
      · have := (kind (st i) le_rfl (by omega)).1 o; omega
  · intro it it' u e hu
    simp only [placement.twin_slots_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hu, hl, total]; omega⟩
omit h total in
theorem spare_twins {S} (hS : StacksAre S) {t} (ht : Tk t (· < 85674)) {u b : Usize} (hu : u.val = 159360) (hb : b.val = 98304) :
    placement.twin_slots_loop1 ⟨0#usize, b⟩ S t u (alloc.vec.Vec.new _) ⦃ v => TwinsAre 37890 v.val ⦄ := by
  unfold placement.twin_slots_loop1
  refine index_loop _ (fun x (v : alloc.vec.Vec (Two .U32)) => TwinsAre (3 * (x - 85674)) v.val) _ _ _ _ (by simp)
    (by simp [TwinsAre, twos]) ?_ ?_
  · rintro x it it' v hx e h2
    rw [hb] at hx
    simp only [placement.twin_slots_loop1.body, e, bind_tc_ok]
    refine spec_bind (free_spec ht x) fun f hf => ite_spec (fun a => ?_) fun a => ?_
    · have lo : 85674 ≤ x.val := by have := hf.1 a; omega
      refine spec_bind (stacks_masks_at hS hx) fun c hc => ?_
      refine spec_bind (Pₘ := fun v => TwinsAre (3 * (x.val + 1 - 85674)) v.val) ?_ fun v' hv => (spec_ok _).2 ⟨_, rfl, hv⟩
      unfold placement.twin_slots_loop1_loop0
      refine index_loop _ (fun j (v : alloc.vec.Vec (Two .U32)) => TwinsAre (3 * (x - 85674) + j) v.val)
        _ _ _ _ (by simp) (by simpa using h2) ?_ ?_
      · intro j it it' v hj e hv
        rw [hc] at hj
        have len := hv.len
        have tw (side : ℕ) : twin (3 * (x - 85674) + j) side = stack x (j + 3 * side) := by
          rw [twin, if_pos (by omega)]; congr 1 <;> omega
        simp only [placement.twin_slots_loop1_loop0.body, e, bind_tc_ok]
        refine ite_spec (fun q => ?_) fun q => absurd (show v.len.val < u.val by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega) q
        have lim (j' : ℕ) (h : j' < 6) : stack x j' < 2 ^ 31 := by have := stack_lt hx h; omega
        refine spec_bind (stacks_key hS hx (by omega)) fun a ha => spec_bind (to_u32 (ha ▸ lim _ (by omega))) fun a' ha' => ?_
        refine spec_bind (stacks_mask hS hx (by omega)) fun b hb => spec_bind (to_u32 (hb ▸ lim _ (by omega))) fun b' hb' => ?_
        refine spec_bind (push_is v _ (by omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [hv', ← add_assoc]
        exact hv.push rfl (by rw [ha', ha, tw]; rfl) (by rw [hb', hb, tw, add_comm])
      · intro it it' v e hv
        simp only [placement.twin_slots_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [hc, show 3 * (x.val - 85674) + 3 = 3 * (x.val + 1 - 85674) by omega] at hv⟩
    · have lo : x.val < 85674 := by by_contra c; exact a (hf.2 c)
      exact (spec_ok _).2 ⟨_, rfl, by rwa [show x.val + 1 - 85674 = x.val - 85674 by omega]⟩
  · rintro it it' v e h2
    simp only [placement.twin_slots_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hb] at h2⟩
theorem twin_slots_spec {S} (hS : StacksAre S) {t} (ht : Tk t (· < 85674)) {f : Usize} (hf : f.val = 36) :
    placement.twin_slots l S t f ⦃ r => TwinsAre 343680 r.1.val ∧ r.2.val = 38 ⦄ := by
  unfold placement.twin_slots
  refine spec_bind (unasked_spec h total) fun u hu => spec_bind (stacks_count hS) fun c hc => ?_
  refine spec_bind (mul_is (n := 98304) (by rw [hc, slots_val]) (by omega)) fun b hb => ?_
  refine spec_bind (spare_twins hS ht hu hb) fun v hv => spec_bind (total_spec h) fun s hs => ?_
  refine spec_bind (sub_is (n := 305790) (by have := hv.len; simp; omega)) fun r hr => ?_
  refine spec_bind (Pₘ := fun v => TwinsAre 343680 v.val) ?_ fun v' hv' => ?_
  · unfold placement.twin_slots_loop2
    refine index_loop _ (fun j (v : alloc.vec.Vec (Two .U32)) => TwinsAre (37890 + j) v.val) _ _ _ _ (by simp) hv ?_ ?_
    · intro j it it' v hj e hv
      have tw (side : ℕ) : twin (37890 + j) side = 16384 * (36 + 2 * (j / 16384) + side) + j % 16384 := by
        rw [twin, if_neg (by omega), Nat.add_sub_cancel_left]
      simp only [placement.twin_slots_loop2.body, e, bind_tc_ok]
      refine spec_bind (div_is slots_val (by decide)) fun a ha => ?_
      refine spec_bind (mul_is (n := 2 * (j / 16384)) (by rw [ha]; rfl) (by omega)) fun a1 h1 => ?_
      refine spec_bind (add_is (n := 36 + 2 * (j / 16384)) (by rw [h1, hf]) (by omega)) fun a2 h2 => ?_
      refine spec_bind (mul_is (n := 16384 * (36 + 2 * (j / 16384))) (by rw [h2, slots_val]) (by omega)) fun a3 h3 => ?_
      refine spec_bind (rem_is slots_val (by decide)) fun a4 h4 => ?_
      refine spec_bind (add_is (n := twin (37890 + j) 0) (by rw [h3, h4, tw]; rfl) (by rw [tw]; omega)) fun a5 h5 => ?_
      refine spec_bind (to_u32 (by rw [h5, tw]; omega)) fun a6 h6 => ?_
      refine spec_bind (add_is (n := twin (37890 + j) 1) (by rw [h5, slots_val, tw, tw]; omega) (by rw [tw]; omega)) fun a7 h7 => ?_
      refine spec_bind (to_u32 (by rw [h7, tw]; omega)) fun a8 h8 => ?_
      refine spec_bind (push_is v _ (by rw [hv.len]; omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      exact hv' ▸ hv.push rfl (h6.trans h5) (h8.trans h7)
    · intro it it' v e hv
      simp only [placement.twin_slots_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hr] at hv⟩
  refine spec_bind (ceil_is slots_val (by decide)) fun a ha => ?_
  exact spec_bind (mul_is (n := 38) (by rw [ha, hr]; rfl) (by omega)) fun b hb => (spec_ok _).2 ⟨hv', hb⟩
end
/-- The slots that rows and twins take. -/
def Busy (a : ℕ) : Prop := a < 16384 * 72 ∨ a < 16384 * 74 ∧ a % 16384 < 10878
theorem busy_iff (a : ℕ) : (Rowed 257022 a ∨ ∃ t side, side < 2 ∧ 2 * t + side < 687360 ∧ a = twin t side) ↔ Busy a := by
  constructor
  · rintro (c | ⟨t, s, h1, h2, rfl⟩)
    · unfold Rowed at c; unfold Busy; omega
    · unfold Busy twin stack; split_ifs <;> omega
  · intro c
    unfold Busy at c
    by_cases r : Rowed 257022 a
    · exact .inl r
    unfold Rowed at r
    by_cases lo : a < 16384 * 36
    · have six : a / 16384 % 6 < 6 := by omega
      have top : 16384 * (a / 16384 / 6) + a % 16384 < 98304 := by omega
      have e := (eq_stack six).2 ⟨rfl, rfl⟩
      generalize 16384 * (a / 16384 / 6) + a % 16384 = v, a / 16384 % 6 = j at six top e r
      refine .inr ⟨3 * (v - 85674) + j % 3, j / 3, by omega, by omega, ?_⟩
      rw [twin, if_pos (by omega), e]; congr 1 <;> omega
    · refine .inr ⟨37890 + 16384 * ((a / 16384 - 36) / 2) + a % 16384, a / 16384 % 2, by omega, by omega, ?_⟩
      unfold twin; rw [if_neg (by omega)]; omega
theorem take_twins {t} (ht : Tk t (Rowed 257022)) {v : alloc.vec.Vec (Two .U32)} (hv : TwinsAre 343680 v.val) {b : Usize}
    (hb : b.val = 687360) : placement.Placement.new_loop1 ⟨0#usize, b⟩ t v ⦃ t' => Tk t' Busy ⦄ := by
  unfold placement.Placement.new_loop1
  refine index_loop _ (fun i t' => Tk t' fun a => Rowed 257022 a ∨ ∃ t side, side < 2 ∧ 2 * t + side < i ∧ a = twin t side)
    _ _ _ _ (by simp) (ht.congr (by simp)) ?_ ?_
  · intro i it it' u hi e hu
    simp only [placement.Placement.new_loop1.body, e, bind_tc_ok]
    refine spec_bind (div_is (d := 2) rfl (by decide)) fun a ha => spec_bind (vec_at v (by rw [hv.len]; omega)) fun x hx => ?_
    refine spec_bind (rem_is (d := 2) rfl (by decide)) fun s hs => spec_bind (array_at x (by simp; omega)) fun w hw => ?_
    refine spec_bind (to_usize w) fun w' hw' => ?_
    rw [hw, hx, ha, hs, hv.at (by omega) (by omega)] at hw'
    have lt := twin_lt (t := i / 2) (s := i % 2) (by omega) (by omega)
    refine spec_bind (take_spec hu ?_ (by omega)) fun u' hu' => (spec_ok _).2 ⟨_, rfl, hu'.congr fun x => ?_⟩
    · rw [hw']
      rintro (c | ⟨t, s, h1, h2, c⟩)
      · unfold twin at c
        split_ifs at c
        · obtain ⟨e1, e2⟩ := (eq_stack (x := stack (85674 + i / 2 / 3) (i / 2 % 3 + 3 * (i % 2))) (by omega)).1 rfl
          rw [Rowed, e1, e2] at c; omega
        · unfold Rowed at c; omega
      · have := twin_inj (by omega) h1 c; omega
    · rw [hw', or_assoc]
      refine or_congr_right ⟨?_, fun ⟨t, s, h1, h2, c⟩ => ?_⟩
      · rintro (⟨t, s, h1, h2, c⟩ | c)
        exacts [⟨t, s, h1, by omega, c⟩, ⟨_, _, by omega, by omega, c⟩]
      · by_cases q : 2 * t + s < i
        exacts [.inl ⟨t, s, h1, q, c⟩, .inr (by rw [c]; congr 1 <;> omega)]
  · intro it it' u e hu
    simp only [placement.Placement.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (hb ▸ hu).congr busy_iff⟩

/-- Factors v asks for the square of ciphertext j. -/
def Asks (v j : ℕ) : Prop :=
  twinKind v = .Held ∧ twin v 1 / 16384 = j ∨ twinKind v = .Opened ∧ twin v 0 / 16384 = j
def Marked (n : ℕ) (a : Slice Bool) (o : placement.Taken) : Prop := a.val.length = 74 ∧
  (∀ j, a.val[j]! = true ↔ ∃ v < n, Asks v j) ∧ Tk o fun x => ∃ v < n, twinKind v = .Opened ∧ twin v 0 = x
theorem twin_below {v side : ℕ} (hv : v < 343680) (hs : side < 2) : twin v side / 16384 < 74 :=
  by have := twin_lt hv hs; omega
theorem twin_squares_spec {l : Slice placement.Region} {n st} (h : Regions l.val n st (twinKind))
    (total : st n = 343680) {tw : Slice (Two .U32)} (ht : TwinsAre (343680) tw.val) {a o} (h0 : Marked 0 a o) :
    placement.twin_squares l tw a o ⦃ r => Marked (343680) r.1 r.2 ⦄ := by
  have hl : l.len.val = n := by simpa using h.len
  unfold placement.twin_squares placement.twin_squares_loop0
  refine index_loop _ (fun i (x : Slice Bool × placement.Taken × Usize) => Marked (st i) x.1 x.2.1 ∧ x.2.2.val = st i)
    _ _ _ _ (by simp) (by simpa [h.zero] using h0) ?_ ?_
  · rintro i it it' ⟨a, o, v⟩ hi e ⟨h1, h2⟩
    rw [hl] at hi
    have nx := h.next i hi; have le := st_mono h (show i + 1 ≤ n from hi) le_rfl
    simp only [placement.twin_squares_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_at l (h.len ▸ hi)) fun r hr => spec_bind (slice_at l (h.len ▸ hi)) fun r' hr' => ?_
    refine spec_bind (Pₘ := fun x => Marked (st (i + 1)) x.1 x.2.1 ∧ x.2.2.val = st (i + 1)) ?_ fun ⟨_, _, _⟩ hx =>
      (spec_ok _).2 ⟨_, rfl, hx⟩
    unfold placement.twin_squares_loop0_loop0
    refine index_loop _ (fun j (x : Slice Bool × placement.Taken × Usize) => Marked (st i + j) x.1 x.2.1 ∧ x.2.2.val = st i + j)
      _ _ _ _ (by simp) ⟨h1, h2⟩ ?_ ?_
    · rintro j it it' ⟨a, o, v⟩ hj e ⟨⟨m1, m2, m3⟩, h2⟩
      dsimp only at m1 m2 m3 h2
      rw [hr'] at hj
      have kind : twinKind v = r.square := hr ▸ h.kind i hi v (by omega) (by omega)
      have lt : v.val < 343680 := by omega
      rw [← h2] at m2 m3
      have mark (side : Usize) (hs : side.val < 2) {β : Type} {f : Slice Bool → Result β} {P : β → Prop}
          (next : ∀ a', a'.val.length = 74 → (∀ j, a'.val[j]! = true ↔ (∃ v' < v.val, Asks v' j) ∨ twin v side / 16384 = j) →
            f a' ⦃ x => P x ⦄) : (do
            let x ← Slice.index_usize tw v
            let y ← Array.index_usize x side
            let y' ← lift (UScalar.cast .Usize y)
            let c ← y' / layout.SLOTS
            let s ← Slice.update a c true
            f s) ⦃ x => P x ⦄ := by
        refine spec_bind (slice_at tw (ht.len ▸ lt)) fun x hx => spec_bind (array_at x hs) fun y hy => ?_
        refine spec_bind (to_usize y) fun y' hy' => spec_bind (div_is slots_val (by decide)) fun c hc => ?_
        rw [hy', hy, hx, ht.at lt hs] at hc
        have cl : c.val < a.val.length := by rw [hc, m1]; exact twin_below lt hs
        refine spec_bind (Slice.update_spec a c true cl) fun a' ha' => next a' (by simp [ha', m1]) fun j => ?_
        rw [ha', Slice.set_val_eq, bang_set cl, ← m2, ← hc]
        split_ifs with q
        exacts [iff_of_true rfl (.inr q.symm), (or_iff_left (Ne.symm q)).symm]
      simp only [placement.twin_squares_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (square_eq _ _) fun b hb => ?_
      refine spec_bind (Pₘ := fun x => Marked (v + 1) x.1 x.2.1 ∧ x.2.2 = it') (ite_spec (fun c => ?_) fun c => ?_) ?_
      · have q := kind.trans (hb.1 c)
        refine mark 1#usize (by decide) fun a' a1 a2 => (spec_ok _).2 ⟨⟨a1, fun j => ?_, m3.congr fun x => ?_⟩, rfl⟩
        · rw [a2, lt_succ_or]; simp [Asks, q]
        · rw [lt_succ_or]; simp [q]
      · refine spec_bind (square_eq _ _) fun b' hb' => ?_
        refine spec_bind (Pₘ := fun x => Marked (v + 1) x.1 x.2) (ite_spec (fun c' => ?_) fun c' => ?_) fun ⟨_, _⟩ hx =>
          (spec_ok _).2 ⟨hx, rfl⟩
        · have q := kind.trans (hb'.1 c')
          refine mark 0#usize (by decide) fun a' a1 a2 => ?_
          refine spec_bind (slice_at tw (ht.len ▸ lt)) fun x hx => spec_bind (array_at x (by decide)) fun y hy => ?_
          refine spec_bind (to_usize y) fun y' hy' => ?_
          rw [hy, hx, ht.at lt (by decide)] at hy'
          refine spec_bind (take_spec m3 ?_ (by have := twin_below lt (side := 0) (by decide); simp at hy'; omega)) fun o' ho =>
            (spec_ok _).2 ⟨a1, fun j => ?_, ho.congr fun x => ?_⟩
          · rintro ⟨v', h1, -, h3⟩
            have := (twin_inj (by decide) (by decide) (h3.trans hy')).1; omega
          · rw [a2, lt_succ_or]; simp [Asks, q]
          · rw [lt_succ_or, hy']; simp [q, eq_comm]
        · have q1 := mt hb.2 c; have q2 := mt hb'.2 c'
          rw [← kind] at q1 q2
          exact (spec_ok _).2 ⟨m1, fun j => by rw [m2, lt_succ_or]; simp [Asks, q1, q2], m3.congr fun x => by rw [lt_succ_or]; simp [q2]⟩
      · rintro ⟨a', o', _⟩ ⟨hx, rfl⟩
        exact spec_bind (add_is (n := v + 1) rfl (by omega)) fun v' hv' => (spec_ok _).2
          ⟨_, rfl, by rw [← add_assoc, ← h2]; exact ⟨hx, hv'⟩⟩
    · rintro it it' ⟨a, o, v⟩ e hx
      simp only [placement.twin_squares_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [nx, ← hr']⟩
  · rintro it it' ⟨a, o, v⟩ e ⟨h1, -⟩
    simp only [placement.twin_squares_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hl, total] at h1⟩
def Signed (j : ℕ) : Prop := j = 51 ∨ 50 ≤ j ∧ j ≤ 72 ∧ j % 2 = 0
theorem asks_iff (j : ℕ) : (∃ v < 343680, Asks v j) ↔ Signed j := by
  unfold Asks Signed
  constructor
  · rintro ⟨v, hv, ⟨a, b⟩ | ⟨a, b⟩⟩ <;> unfold twinKind at a <;> split_ifs at a <;> rw [twin, if_neg (by omega)] at b <;> omega
  · rintro (rfl | h)
    · exact ⟨153728, by omega, .inl ⟨rfl, by decide⟩⟩
    · refine ⟨37890 + 16384 * ((j - 36) / 2) + 10000, by omega, .inr ⟨?_, ?_⟩⟩
      · rw [twinKind, if_neg (by omega), if_neg (by omega)]
      · rw [twin, if_neg (by omega)]; omega
theorem room_eq {p : ℕ → Prop} {a m : ℕ} (h : ∀ c < 16384, p (a + c) ↔ c < m) : room p a 16384 = 16384 - m := by
  rw [room, ← Nat.card_Ico]
  refine congrArg card (Finset.ext fun c => ?_)
  simp only [mem_filter, mem_range, mem_Ico]
  exact ⟨fun ⟨a, b⟩ => ⟨by rw [h c a] at b; omega, a⟩, fun ⟨a, b⟩ => ⟨b, by rw [h c b]; omega⟩⟩
theorem squared_step : ∀ i < 74, squared.filter (· < i + 1) = squared.filter (· < i) ++
    if i = 51 ∨ i = 73 ∨ 50 ≤ i ∧ i ≤ 72 ∧ i % 2 = 0 then [i] else [] := by decide +kernel
theorem squared_spec {t} (ht : Tk t Busy) {a : Slice Bool} (ha : a.val.length = 74)
    (asked : ∀ j, a.val[j]! = true ↔ Signed j) {need : Usize} (hn : need.val = 347409) :
    placement.squared t a need ⦃ s => nats s.val = squared ⦄ := by
  have hl : a.len.val = 74 := by simpa using ha
  unfold placement.squared
  refine spec_bind (Pₘ := fun x => nats x.1.val = squared.filter (· < 74) ∧ x.2.val = 11012 ∧ x.1.val.length ≤ 74) ?_ ?_
  · unfold placement.squared_loop0
    refine index_loop _ (fun i (x : alloc.vec.Vec Usize × Usize) => nats x.1.val = squared.filter (· < i) ∧
      x.2.val = 5506 * (i - 72) ∧ x.1.val.length ≤ i) _ _ _ _ (by simp) ⟨by simp [nats], by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨s, hv⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      rw [hl] at hi
      simp only [placement.squared_loop0.body, e, bind_tc_ok]
      refine spec_bind (empty_spec ht (by omega)) fun em he => spec_bind (slice_at a (by omega)) fun b hb => ?_
      rw [room_eq (m := if i.val < 72 then 16384 else 10878) fun c hc => by unfold Busy; split_ifs <;> omega] at he
      have he : i.val < 72 ∧ em.val = 0 ∨ 72 ≤ i.val ∧ em.val = 5506 := by split_ifs at he <;> omega
      have st := squared_step i hi
      have yes (c : i.val = 51 ∨ i.val = 73 ∨ 50 ≤ i.val ∧ i.val ≤ 72 ∧ i.val % 2 = 0) : (do
          let s' ← alloc.vec.Vec.push s i
          let h' ← hv + em
          ok (cont (it', s', h')) : Result (ControlFlow _ (alloc.vec.Vec Usize × Usize))) ⦃ r => ∃ x : alloc.vec.Vec Usize × Usize,
            r = cont (it', x) ∧ nats x.1.val = squared.filter (· < i.val + 1) ∧ x.2.val = 5506 * (i.val + 1 - 72) ∧
              x.1.val.length ≤ i + 1 ⦄ := by
        refine spec_bind (push_is s i (by omega)) fun s' hs => spec_bind (add_is rfl (by omega)) fun h' hh => (spec_ok _).2
          ⟨_, rfl, ?_, by dsimp only; omega, by simp [hs]; omega⟩
        rw [st, if_pos c, ← h1, hs]; simp [nats]
      have no (c : ¬ (i.val = 51 ∨ i.val = 73 ∨ 50 ≤ i.val ∧ i.val ≤ 72 ∧ i.val % 2 = 0)) : ∃ x : alloc.vec.Vec Usize × Usize,
          (cont (it', s, hv) : ControlFlow _ (alloc.vec.Vec Usize × Usize)) = cont (it', x) ∧
            nats x.1.val = squared.filter (· < i.val + 1) ∧ x.2.val = 5506 * (i.val + 1 - 72) ∧ x.1.val.length ≤ i + 1 :=
        ⟨_, rfl, by rw [st, if_neg c, List.append_nil]; exact h1, by dsimp only; omega, by dsimp only; omega⟩
      have sq : placement.SQUARED_EMPTY.val = 5461 := by unfold placement.SQUARED_EMPTY; rfl
      refine ite_spec (fun c => yes (by have := (asked i).1 (hb ▸ c); unfold Signed at this; clear yes no; omega)) fun c => ?_
      have c := mt (asked i).2 (hb ▸ c)
      unfold Signed at c
      refine ite_spec (fun c1 => ite_spec (fun c2 => yes ?_) fun c2 => ?_) fun c1 => ?_
      · have : 5461 ≤ em.val := sq ▸ (show placement.SQUARED_EMPTY.val ≤ em.val from c1)
        clear yes no; omega
      · exact absurd (show hv.val < need.val by clear yes no; omega) c2
      · have : ¬ 5461 ≤ em.val := fun q => c1 (show placement.SQUARED_EMPTY.val ≤ em.val from sq ▸ q)
        exact (spec_ok _).2 (no (by clear yes no; omega))
    · rintro it it' ⟨s, hv⟩ e hx
      simp only [placement.squared_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hl] at hx⟩
  rintro ⟨s, hv⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  unfold placement.squared_loop1
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec Usize × Usize × Usize => need.val - x.2.1.val) (fun x => ∃ m,
    nats x.1.val = nats s.val ++ List.range' 74 m ∧ x.2.1.val = hv + 16384 * m ∧ x.2.2.val = 74 + m ∧ m ≤ 21)
    _ _ _ ?_ ⟨0, by simp, rfl, hl, by omega⟩
  rintro ⟨s', h', n⟩ ⟨m, a1, a2, a3, a4⟩
  dsimp only at a1 a2 a3
  have len : s'.val.length = s.val.length + m := by simpa [nats] using congrArg List.length a1
  unfold placement.squared_loop1.body
  refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ?_
  · have c : h'.val < need.val := by scalar_tac
    refine spec_bind (push_is s' n (by omega)) fun s'' hs => spec_bind (add_is (n := n + 1) rfl (by omega)) fun n' hn' => ?_
    refine spec_bind (add_is (n := h' + 16384) (by rw [slots_val]) (by omega)) fun h'' hh => (spec_ok _).2
      ⟨⟨m + 1, ?_, hh.trans (by rw [a2, Nat.mul_succ, add_assoc]), by dsimp only; omega, by omega⟩, by dsimp only; omega⟩
    rw [hs, List.range'_concat, ← List.append_assoc, ← a1]; simp [nats, a3]
  · have c : ¬ h'.val < need.val := by scalar_tac
    show nats s'.val = _
    obtain rfl : m = 21 := by omega
    rw [a1, h1]; decide +kernel
end Refine.GraupelKeygen.Program.Place
