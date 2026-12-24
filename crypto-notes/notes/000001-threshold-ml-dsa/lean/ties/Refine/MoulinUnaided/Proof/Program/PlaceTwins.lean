import Refine.MoulinUnaided.Proof.Program.PlaceSlots
/-! # src/placement.rs: twins -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Pl
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Proof.Placing
open _root_.MoulinUnaided.Box (Trit Tn)
variable {k : Kind}

/-- The number of twins, and the kind of each. -/
def twinCount (k : Kind) : ℕ := k.blind + 11264 * k.blocks
def twinKind (k : Kind) (v : ℕ) : placement.Square :=
  if k = .keygen then (if v < 1408 then .Unasked else .Held) else if v < k.blind then .Unasked else .Opened
theorem twinKind_opened {v : ℕ} (h : v < twinCount k) : twinKind k v = .Opened ↔ k.blind ≤ v := by
  unfold twinKind twinCount at *
  split_ifs with a b c
  · subst a; simp only [Kind.blind, Kind.blocks] at h ⊢; simp; omega
  · subst a; simp only [Kind.blind, Kind.blocks] at h ⊢; simp; omega
  · simpa using c
  · simpa using c
def TwinsAre (k : Kind) (n : ℕ) (l : List (Two .U32)) : Prop := twos l = (List.range n).map fun t => (k.twinAt t 0, k.twinAt t 1)
theorem TwinsAre.len {n l} (h : TwinsAre k n l) : l.length = n := by simpa [twos] using congrArg List.length h
theorem TwinsAre.push {n l} (h : TwinsAre k n l) {x : Two .U32} {a b : U32} (hx : x.val = [a, b]) (ha : a.val = k.twinAt n 0)
    (hb : b.val = k.twinAt n 1) : TwinsAre k (n + 1) (l ++ [x]) := by
  rw [TwinsAre, twos_push _ hx, h, ha, hb, List.range_succ, List.map_append]; rfl
theorem TwinsAre.at {n l} (h : TwinsAre k n l) {t side : ℕ} (ht : t < n) (hs : side < 2) : l[t]!.val[side]!.val = k.twinAt t side := by
  have := congrArg (·[t]?) h
  simp only [twos, List.getElem?_map, List.getElem?_range ht, List.getElem?_eq_getElem (h.len ▸ ht : t < l.length), Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at this
  rw [getElem!_pos l t (h.len ▸ ht)]
  interval_cases side
  exacts [this.1, this.2]
theorem twin_sizes (hk : k.Valid) : twinCount k < 2 ^ 20 ∧ k.twinsAt ≤ 43 ∧ k.spare ≤ k.blind ∧ (k.each = 1 ∨ k.each = k.c) := by
  have := sizes hk
  refine ⟨by unfold twinCount Kind.blind; split <;> omega, by unfold Kind.twinsAt; split_ifs <;> omega, spare_le, ?_⟩
  unfold Kind.each; split_ifs <;> simp
theorem free_width (hk : k.Valid) {w : ℕ} (h1 : k.rowed ≤ w) (h2 : w < k.gaps + 16384 * k.covers) : k.width (k.gap w / 16384) = k.each := by
  have := (gap_facts hk w).2.2.1
  unfold Kind.width Kind.each
  refine if_congr (this.trans ⟨by omega, fun h => ?_⟩) rfl rfl
  have : k.covers = 0 := by unfold Kind.covers; omega
  omega

variable (hk : k.Valid) {l : Slice placement.Region} {n : ℕ} {st : ℕ → ℕ} (h : Regions l.val n st (twinKind k)) (total : st n = twinCount k)
include h in
theorem st_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : st i ≤ st j := by
  induction hij with
  | refl => rfl
  | step _ ih => rw [h.next _ hj]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
include hk h total
theorem unasked_spec : placement.twin_slots_loop0 ⟨0#usize, l.len⟩ l 0#usize ⦃ u => u.val = k.blind ⦄ := by
  have hl : l.len.val = n := by simpa using h.len
  unfold placement.twin_slots_loop0
  refine index_loop _ (fun i (u : Usize) => u.val = min (st i) k.blind) _ _ _ _ (by simp) (by simp [h.zero]) ?_ ?_
  · intro i it it' u hi e hu
    rw [hl] at hi
    have nx := h.next i hi; have sm := h.small (i + 1) hi; have le := st_mono h (show i + 1 ≤ n from hi) le_rfl
    have kind (v : ℕ) (a : st i ≤ v) (b : v < st (i + 1)) : l.val[i.val]!.square = .Opened ↔ k.blind ≤ v := by
      rw [← h.kind i hi v a b, twinKind_opened (by omega)]
    simp only [placement.twin_slots_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_at l (h.len ▸ hi)) fun r hr => ?_
    refine spec_bind (Pₘ := fun b => b = true ↔ r.square ≠ .Opened) ?_ fun b hb => ite_spec (fun c => ?_) fun c => ?_
    · exact spec_bind (square_eq _ _) fun b hb => (spec_ok _).2 (by simp [← hb])
    · refine spec_bind (slice_at l (h.len ▸ hi)) fun r' hr' => ?_
      have := hb.1 c; rw [hr] at this
      have : st (i + 1) = st i ∨ st (i + 1) ≤ k.blind := by
        by_cases z : st (i + 1) = st i
        exacts [.inl z, .inr (by have := mt (kind (st (i + 1) - 1) (by omega) (by omega)).2 this; omega)]
      exact spec_bind (add_is (n := min (st (i + 1)) k.blind) (by rw [hu, hr']; omega) (by omega)) fun u' hu' =>
        (spec_ok _).2 ⟨_, rfl, hu'⟩
    · have o : l.val[i.val]!.square = .Opened := by rw [← hr]; by_contra x; exact c (hb.2 x)
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      by_cases z : st (i + 1) = st i
      · rw [z, hu]
      · have := (kind (st i) le_rfl (by omega)).1 o; omega
  · intro it it' u e hu
    simp only [placement.twin_slots_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hu, hl, total, twinCount]; omega⟩
omit h total in
theorem spare_twins {S} (hS : StacksAre k S) {t} (ht : Tk t (Rowed k)) {u b : Usize} (hu : u.val = k.blind) (hb : b.val = 16384 * k.stacks) :
    placement.twin_slots_loop1 ⟨0#usize, b⟩ S t u (alloc.vec.Vec.new _) ⦃ v => TwinsAre k k.spare v.val ⦄ := by
  have z := sizes hk; have y := twin_sizes hk; have mono := gap_mono hk; have c := c_cases k
  have bl : k.blind < 2 ^ 20 := by have := y.1; unfold twinCount at this; omega
  unfold placement.twin_slots_loop1
  refine index_loop _ (fun x (v : alloc.vec.Vec (Two .U32)) => ∃ m, (∀ i, k.gap (k.rowed + i) < x ↔ i < m) ∧
    TwinsAre k (min k.blind (k.each * m)) v.val) _ _ _ _ (by simp) ⟨0, by simp, by simp [TwinsAre, twos]⟩ ?_ ?_
  · rintro x it it' v hx e ⟨m, h1, h2⟩
    simp only [placement.twin_slots_loop1.body, e, bind_tc_ok]
    refine spec_bind (free_spec ht x) fun f hf => ite_spec (fun a => ?_) fun a => ?_
    · obtain ⟨w, hw⟩ := (not_main_iff hk x).1 fun q => hf.1 a (.inl q)
      have w1 : k.rowed ≤ w := by by_contra q; exact hf.1 a (.inr ⟨w, by omega, hw⟩)
      have w2 := (gap_lt hk w).1 (by omega)
      obtain rfl : w = k.rowed + m := by
        have a1 := mt (h1 (w - k.rowed)).2 (by rw [show k.rowed + (w - k.rowed) = w by omega]; omega)
        have a2 := mt (h1 m).1 (lt_irrefl m)
        have := mono.le_iff_le.1 (show k.gap w ≤ k.gap (k.rowed + m) by omega)
        omega
      have sx : x.val / 16384 < k.stacks := by omega
      have cap : k.each * (m + 1) ≤ k.each * (k.gaps + 16384 * k.covers - k.rowed) := Nat.mul_le_mul_left _ (by omega)
      refine spec_bind (stacks_masks_at hS sx) fun c hc => ?_
      rw [← hw, free_width hk w1 w2] at hc
      refine spec_bind (Pₘ := fun v => TwinsAre k (min k.blind (k.each * (m + 1))) v.val) ?_ fun v' hv =>
        (spec_ok _).2 ⟨_, rfl, m + 1, fun i => ?_, hv⟩
      · unfold placement.twin_slots_loop1_loop0
        refine index_loop _ (fun j (v : alloc.vec.Vec (Two .U32)) => TwinsAre k (min k.blind (k.each * m + j)) v.val)
          _ _ _ _ (by simp) h2 ?_ ?_
        · intro j it it' v hj e hv
          rw [hc] at hj
          have len := hv.len
          simp only [placement.twin_slots_loop1_loop0.body, e, bind_tc_ok]
          refine ite_spec (fun q => ?_) fun q => (spec_ok _).2 ⟨_, rfl, ?_⟩
          · have q : k.each * m + j.val < k.blind := by have : v.val.length < u.val := by scalar_tac
                                                        omega
            have sp : k.each * m + j.val < k.spare := lt_min q (by rw [mul_add] at cap; omega)
            have tw (side : ℕ) : k.twinAt (k.each * m + j) side = k.atPlace x (j + 3 * side) := by
              rw [Kind.twinAt, if_pos sp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, add_zero, hw]
            have lim (j' : ℕ) (h : j' ≤ 6) : k.atPlace x j' < 2 ^ 31 := by have := first_le hk sx; unfold Kind.atPlace; omega
            refine spec_bind (stacks_key hk hS sx (by omega)) fun a ha => spec_bind (to_u32 (ha ▸ lim _ (by omega))) fun a' ha' => ?_
            refine spec_bind (stacks_mask hk hS sx (by omega)) fun b hb => spec_bind (to_u32 (hb ▸ lim _ (by omega))) fun b' hb' => ?_
            refine spec_bind (push_is v _ (by omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_⟩
            rw [min_eq_right q.le] at hv
            rw [hv', ← add_assoc, min_eq_right q]
            exact hv.push rfl (by rw [ha', ha, tw]; rfl) (by rw [hb', hb, tw, add_comm])
          · have q : k.blind ≤ k.each * m + j.val := by have : ¬ v.val.length < u.val := by scalar_tac
                                                        omega
            rwa [min_eq_left (by omega), ← min_eq_left q]
        · intro it it' v e hv
          simp only [placement.twin_slots_loop1_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, by rwa [hc] at hv⟩
      · rw [Nat.lt_succ_iff, ← hw, mono.le_iff_le]; omega
    · refine (spec_ok _).2 ⟨_, rfl, m, fun i => ?_, h2⟩
      rw [← h1]
      refine ⟨fun q => lt_of_le_of_ne (by omega) fun e => a (hf.2 ?_), by omega⟩
      rintro (q | ⟨w, hw, q⟩)
      exacts [(gap_facts hk _).1 (e ▸ q), by have := mono.injective (q.trans e.symm); omega]
  · rintro it it' v e ⟨m, h1, h2⟩
    simp only [placement.twin_slots_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    obtain rfl : m = k.gaps + 16384 * k.covers - k.rowed := by
      have a := h1 m; have a' := h1 (k.gaps + 16384 * k.covers - k.rowed)
      rw [hb, gap_lt hk] at a a'; omega
    exact h2
theorem twin_slots_spec {S} (hS : StacksAre k S) {t} (ht : Tk t (Rowed k)) {f : Usize} (hf : f.val = k.twinsAt) :
    placement.twin_slots l S t f ⦃ r => TwinsAre k (twinCount k) r.1.val ∧ r.2.val = 2 * k.twins ⦄ := by
  have z := sizes hk; have y := twin_sizes hk
  have tc : twinCount k = k.blind + 11264 * k.blocks := rfl
  unfold placement.twin_slots
  refine spec_bind (unasked_spec hk h total) fun u hu => spec_bind (stacks_count hS) fun c hc => ?_
  refine spec_bind (mul_is (n := 16384 * k.stacks) (by rw [hc, slots_val]) (by omega)) fun b hb => ?_
  refine spec_bind (spare_twins hk hS ht hu hb) fun v hv => spec_bind (total_spec h) fun s hs => ?_
  refine spec_bind (sub_is (n := twinCount k - k.spare) (by have := hv.len; simp; omega)) fun r hr => ?_
  refine spec_bind (Pₘ := fun v => TwinsAre k (twinCount k) v.val) ?_ fun v' hv' => ?_
  · unfold placement.twin_slots_loop2
    refine index_loop _ (fun j (v : alloc.vec.Vec (Two .U32)) => TwinsAre k (k.spare + j) v.val) _ _ _ _ (by simp) hv ?_ ?_
    · intro j it it' v hj e hv
      have tw (side : ℕ) : k.twinAt (k.spare + j) side = 16384 * (k.twinsAt + 2 * (j / 16384) + side) + j % 16384 := by
        rw [Kind.twinAt, if_neg (by omega), Nat.add_sub_cancel_left]
      simp only [placement.twin_slots_loop2.body, e, bind_tc_ok]
      refine spec_bind (div_is slots_val (by decide)) fun a ha => ?_
      refine spec_bind (mul_is (n := 2 * (j / 16384)) (by rw [ha]; rfl) (by omega)) fun a1 h1 => ?_
      refine spec_bind (add_is (n := k.twinsAt + 2 * (j / 16384)) (by rw [h1, hf]) (by omega)) fun a2 h2 => ?_
      refine spec_bind (mul_is (n := 16384 * (k.twinsAt + 2 * (j / 16384))) (by rw [h2, slots_val]) (by omega)) fun a3 h3 => ?_
      refine spec_bind (rem_is slots_val (by decide)) fun a4 h4 => ?_
      refine spec_bind (add_is (n := k.twinAt (k.spare + j) 0) (by rw [h3, h4, tw]; rfl) (by rw [tw]; omega)) fun a5 h5 => ?_
      refine spec_bind (to_u32 (by rw [h5, tw]; omega)) fun a6 h6 => ?_
      refine spec_bind (add_is (n := k.twinAt (k.spare + j) 1) (by rw [h5, slots_val, tw, tw]; omega) (by rw [tw]; omega)) fun a7 h7 => ?_
      refine spec_bind (to_u32 (by rw [h7, tw]; omega)) fun a8 h8 => ?_
      refine spec_bind (push_is v _ (by rw [hv.len]; omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      exact hv' ▸ hv.push rfl (h6.trans h5) (h8.trans h7)
    · intro it it' v e hv
      simp only [placement.twin_slots_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hr, show k.spare + (twinCount k - k.spare) = twinCount k by omega] at hv⟩
  refine spec_bind (ceil_is slots_val (by decide)) fun a ha => ?_
  have : a.val = k.twins := by rw [ha, hr, Kind.twins]; congr 1; omega
  exact spec_bind (mul_is (n := 2 * k.twins) (by rw [this]; rfl) (by omega)) fun b hb => (spec_ok _).2 ⟨hv', hb⟩
omit h total in
theorem take_twins {t} (ht : Took k t fun x => ∀ t side, x ≠ .twin t side) {v : alloc.vec.Vec (Two .U32)}
    (hv : TwinsAre k (twinCount k) v.val) {b : Usize} (hb : b.val = 2 * twinCount k) :
    placement.Placement.new_loop1 ⟨0#usize, b⟩ t v ⦃ t' => Tk t' fun a => ¬ k.Empty a ⦄ := by
  unfold placement.Placement.new_loop1
  refine index_loop _ (fun i t' => Took k t' fun x => ∀ t side, x = .twin t side → 2 * t + side < i) _ _ _ _ (by simp)
    (ht.congr (by simp)) ?_ ?_
  · intro i it it' u hi e hu
    simp only [placement.Placement.new_loop1.body, e, bind_tc_ok]
    refine spec_bind (div_is (d := 2) rfl (by decide)) fun a ha => spec_bind (vec_at v (by rw [hv.len]; omega)) fun x hx => ?_
    refine spec_bind (rem_is (d := 2) rfl (by decide)) fun s hs => spec_bind (array_at x (by simp; omega)) fun w hw => ?_
    refine spec_bind (to_usize w) fun w' hw' => ?_
    refine spec_bind (take_site hk hu (s := .twin (i / 2) (i % 2)) ⟨by unfold twinCount at hb; omega, by omega⟩
      (fun q => by have := q _ _ rfl; omega) (by rw [hw', hw, hx, ha, hs, hv.at (by omega) (by omega)]; rfl)) fun u' hu' =>
      (spec_ok _).2 ⟨_, rfl, hu'.congr fun x hx => ⟨?_, fun q => ?_⟩⟩
    · rintro (q | rfl) t s c
      exacts [by have := q t s c; omega, by cases c; omega]
    · by_cases c : x = .twin (i / 2) (i % 2)
      · exact .inr c
      · refine .inl fun t s e => lt_of_le_of_ne (by have := q t s e; omega) fun e' => c ?_
        subst e
        have := hx.2
        congr 1 <;> omega
  · intro it it' u e hu
    simp only [placement.Placement.new_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Tk.congr hu fun a => ?_⟩
    rw [busy_iff hk]
    refine exists_congr fun s => and_congr_right fun hs => and_iff_right ?_
    rintro t side rfl
    have := hs.1; have := hs.2; unfold twinCount at hb; omega
end Refine.MoulinUnaided.Prog.Pl
