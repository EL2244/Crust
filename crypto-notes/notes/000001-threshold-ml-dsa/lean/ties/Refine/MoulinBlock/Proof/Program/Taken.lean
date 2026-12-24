import Refine.MoulinBlock.Proof.Program.Small
/-! # src/placement.rs: what is taken, free slots and opened squares -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Pl
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout _root_.Block.Joined.Placing
variable {t : placement.Taken} {p q : ℕ → Prop}

theorem free_spec (h : Tk t p) (a : Usize) : placement.Taken.free t a ⦃ b => b = true ↔ ¬ p a ⦄ := by
  unfold placement.Taken.free
  dsimp only
  split_ifs with c
  · exact (spec_ok _).2 ⟨fun _ ha => by have := h.lt ha; scalar_tac, fun _ => rfl⟩
  · refine spec_bind (vec_at t (by scalar_tac)) fun b hb => (spec_ok _).2 ?_
    rw [← h.mark, hb]; simp
theorem take_spec (h : Tk t p) {a : Usize} (fresh : ¬ p a) (small : a.val < 2 ^ 31 - 1) :
    placement.Taken.take t a ⦃ t' => Tk t' fun x => p x ∨ x = a ⦄ := by
  unfold placement.Taken.take
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec Bool => (∀ x : ℕ, v.val[x]! = t.val[x]!) ∧ v.val.length = max t.val.length (a + 1)) ?_ ?_
  · refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨fun _ => rfl, by scalar_tac⟩
    have c' : t.val.length ≤ a.val := by scalar_tac
    refine spec_bind (add_is (n := a + 1) rfl (by omega)) fun n hn => ?_
    refine spec_mono (alloc.vec.Vec.resize_spec _ t n false rfl) fun v hv => ?_
    rw [hv, hn, List.resize, if_pos (Nat.zero_le _), List.take_of_length_le (by omega)]
    refine ⟨fun x => ?_, by simp; omega⟩
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
    split_ifs with h1 h2
    · rfl
    · rw [List.getElem?_eq_none (by omega)]; rfl
    · rw [List.getElem?_eq_none (l := t.val) (by omega)]
  · rintro v ⟨h1, h2⟩
    have lt : a.val < v.val.length := by omega
    refine spec_bind (vec_at v lt) fun b hb => ?_
    refine spec_bind (assert_ok (by rw [hb, h1, h.mark]; exact fresh)) fun _ _ => ?_
    refine spec_bind (vec_put v lt) ?_
    rintro ⟨_, back⟩ hk
    refine (spec_ok _).2 ⟨fun x => ?_, fun b hb => ?_⟩
    · rw [hk, bang_set lt, ← h.mark, ← h1]
      split_ifs with e <;> simp [e]
    · rw [hk, List.length_set, h2]
      exact max_le (h.tight b fun x hx => hb x (.inl hx)) (hb a (.inr rfl))
/-- The rising list g names the free numbers from f on. -/
theorem first_spec (h : Tk t p) {f c : Usize} {g : ℕ → ℕ} (mono : StrictMono g) (names : ∀ a, f.val ≤ a ∧ ¬ p a ↔ ∃ i, g i = a)
    (small : ∀ i < c.val, g i + 1 < 2 ^ 31) :
    placement.Taken.first t f c ⦃ r => nats r.1.val = (List.range c.val).map g ∧ Tk r.2 fun x => p x ∨ ∃ i < c.val, g i = x ⦄ := by
  unfold placement.Taken.first placement.Taken.first_loop
  refine loop.spec_decr_nat (fun x : placement.Taken × alloc.vec.Vec U32 × Usize => 2 ^ 31 - x.2.2.val)
    (fun x => ∃ m ≤ c.val, f.val ≤ x.2.2.val ∧ (m < c.val → x.2.2.val ≤ g m) ∧ (∀ i < m, g i < x.2.2.val) ∧
      nats x.2.1.val = (List.range m).map g ∧ Tk x.1 fun x => p x ∨ ∃ i < m, g i = x) _ _ _ ?_
    ⟨0, Nat.zero_le _, le_rfl, fun _ => ((names _).2 ⟨0, rfl⟩).1, by simp, rfl, h.congr (by simp)⟩
  rintro ⟨u, found, a⟩ ⟨m, hm, h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5 ⊢
  have len := nats_len h4
  unfold placement.Taken.first_loop.body
  dsimp only
  split_ifs with lt
  · have lt' : m < c.val := by scalar_tac
    have s := small m lt'; have le := h2 lt'
    refine spec_bind (free_spec h5 a) fun b hb => ?_
    refine spec_bind (Pₘ := fun y => ∃ m' ≤ c.val, (m' < c.val → a.val + 1 ≤ g m') ∧ (∀ i < m', g i < a.val + 1) ∧
      nats y.2.val = (List.range m').map g ∧ Tk y.1 fun x => p x ∨ ∃ i < m', g i = x) ?_ ?_
    · split_ifs with fr
      · obtain ⟨i, hi⟩ := (names a).1 ⟨h1, fun x => hb.1 fr (.inl x)⟩
        have e : g m = a := by
          have : ¬ i < m := fun x => hb.1 fr (.inr ⟨i, x, hi⟩)
          have := mono.monotone (show m ≤ i by omega)
          omega
        refine spec_bind (take_spec h5 (hb.1 fr) (by omega)) fun u' hu => ?_
        refine spec_bind (to_u32 (by omega)) fun w hw => ?_
        have := mono.le_apply (x := m)
        refine spec_bind (push_is found w (by omega)) fun found' hf => (spec_ok _).2
          ⟨m + 1, lt', fun _ => ?_, fun i hi => ?_, hf ▸ nats_push h4 (by omega), hu.congr fun x => ?_⟩
        · have := mono (show m < m + 1 by omega); omega
        · have := mono.monotone (show i ≤ m by omega); omega
        · constructor
          · rintro ((x | ⟨i, hi, x⟩) | rfl)
            exacts [.inl x, .inr ⟨i, by omega, x⟩, .inr ⟨m, by omega, e⟩]
          · rintro (x | ⟨i, hi, x⟩)
            · exact .inl (.inl x)
            · by_cases c : i = m
              · exact .inr (by rw [← x, c, e])
              · exact .inl (.inr ⟨i, by omega, x⟩)
      · refine (spec_ok _).2 ⟨m, hm, fun _ => ?_, fun i hi => (h3 i hi).trans (by omega), h4, h5⟩
        refine lt_of_le_of_ne le fun e => fr (hb.2 ?_)
        rintro (x | ⟨i, hi, x⟩)
        · exact ((names _).2 ⟨m, rfl⟩).2 (e ▸ x)
        · have := h3 i hi; omega
    · rintro ⟨u', found'⟩ ⟨m', a1, a2, a3, a4, a5⟩
      refine spec_bind (add_is (n := a + 1) rfl (by omega)) fun a' ha' => (spec_ok _).2 ⟨⟨m', a1, ?_, ?_, ?_, a4, a5⟩, ?_⟩ <;>
        dsimp only <;> rw [ha']
      exacts [by omega, a2, a3, by omega]
  · have e : m = c.val := by scalar_tac
    exact (spec_ok _).2 (e ▸ ⟨h4, h5⟩)
theorem empty_spec (h : Tk t p) {j : Usize} (hj : j.val < 1000) :
    placement.Taken.empty t j ⦃ n => n.val = room p (16384 * j) 16384 ⦄ := by
  unfold placement.Taken.empty
  refine spec_bind (mul_is (n := 16384 * j) (by rw [slots_val]) (by omega)) fun a ha => ?_
  refine spec_bind (add_is (n := j + 1) rfl (by omega)) fun j' hj' => ?_
  refine spec_bind (mul_is (n := 16384 * j + 16384) (by rw [slots_val, hj']; ring) (by omega)) fun b hb => ?_
  unfold placement.Taken.empty_loop
  refine index_loop _ (fun i (n : Usize) => a.val ≤ i ∧ n.val = room p a (i - a)) _ _ _ _ (by omega) ⟨le_rfl, by simp [room]⟩ ?_ ?_
  · rintro i it it' n hi e ⟨h1, h2⟩
    have e' := room_succ p a (i - a)
    have := room_le p a (i - a)
    rw [show a.val + (i - a) = i by omega, show i.val - a + 1 = i + 1 - a by omega] at e'
    simp only [placement.Taken.empty_loop.body, e, bind_tc_ok]
    refine spec_bind (free_spec h i) fun fr hf => ?_
    split_ifs with c
    · rw [if_neg (hf.1 c)] at e'
      exact spec_bind (add_is (n := n + 1) rfl (by omega)) fun n' hn => (spec_ok _).2 ⟨_, rfl, by omega, by omega⟩
    · rw [if_pos (by by_contra x; exact c (hf.2 x))] at e'
      exact (spec_ok _).2 ⟨_, rfl, by omega, by omega⟩
  · rintro it it' n e ⟨-, h2⟩
    simp only [placement.Taken.empty_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, ha, hb]; simp⟩


variable {sq : Slice Usize} {n : ℕ} {g : ℕ → ℕ} (hs : nats sq.val = (List.range n).map g) (small : ∀ i < n, g i < 656)
  (ht : Tk t p)
include hs small ht
theorem free_slots_spec (mono : ∀ i j, i < j → j < n → g i < g j) {F : ℕ → Prop} (hF : ∀ a, F a ↔ (∃ i < n, g i = a / 16384) ∧ ¬ p a)
    {need : Usize} (enough : need.val ≤ Nat.count F (16384 * 656)) (few : need.val < 2 ^ 30) :
    placement.free_slots t sq need ⦃ v => nats v.val = (List.range need.val).map (Nat.nth F) ⦄ := by
  have hl : sq.len.val = n := by simpa using nats_len hs
  have mono' (i j : ℕ) (h : i ≤ j) (hj : j < n) : g i ≤ g j := h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (mono i j h hj).le
  have gap (i c : ℕ) (hi : i ≤ n) (hc : ∀ j, i ≤ j → j < n → c ≤ 16384 * g j) (le : (if i = 0 then 0 else 16384 * (g (i - 1) + 1)) ≤ c) :
      Nat.count F c = Nat.count F (if i = 0 then 0 else 16384 * (g (i - 1) + 1)) := by
    refine count_same le fun a h1 h2 h => ?_
    obtain ⟨⟨j, hj, e⟩, -⟩ := (hF a).1 h
    by_cases q : i ≤ j
    · have := hc j q hj; omega
    · rw [if_neg (by omega)] at h1; have := mono' j (i - 1) (by omega) (by omega); omega
  unfold placement.free_slots placement.free_slots_loop0
  refine index_loop _ (fun i (v : alloc.vec.Vec U32) => nats v.val =
    (List.range (min need.val (Nat.count F (if i = 0 then 0 else 16384 * (g (i - 1) + 1))))).map (Nat.nth F)) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · intro i it it' v hi e hv
    rw [hl] at hi
    have := small i hi
    rw [← gap i (16384 * g i) hi.le (fun j h1 h2 => by have := mono' i j h1 h2; omega)
      (by split_ifs; omega; have := mono (i - 1) i (by omega) hi; omega)] at hv
    simp only [placement.free_slots_loop0.body, e, bind_tc_ok]
    refine spec_bind (nats_slice_at hs hi) fun a ha => spec_bind (mul_is (n := 16384 * g i) (by rw [ha, slots_val]) (by omega)) fun b hb => ?_
    refine spec_bind (nats_slice_at hs hi) fun a' ha' => spec_bind (add_is (n := g i + 1) (by rw [ha']; rfl) (by omega)) fun c hc => ?_
    refine spec_bind (mul_is (n := 16384 * (g i + 1)) (by rw [hc, slots_val]) (by omega)) fun d hd => ?_
    refine spec_bind (Pₘ := fun v => nats v.val = (List.range (min need.val (Nat.count F d))).map (Nat.nth F)) ?_ fun v' hv' =>
      (spec_ok _).2 ⟨_, rfl, by rwa [if_neg (by omega), Nat.add_sub_cancel, ← hd]⟩
    unfold placement.free_slots_loop0_loop0
    refine index_loop _ (fun x (v : alloc.vec.Vec U32) => b.val ≤ x ∧
      nats v.val = (List.range (min need.val (Nat.count F x))).map (Nat.nth F)) _ _ _ _ (by omega) ⟨le_rfl, hb ▸ hv⟩ ?_ ?_
    · rintro x it it' v hx e ⟨lo, hv⟩
      have fx : F x ↔ ¬ p x := (hF x).trans (and_iff_right ⟨i, hi, by omega⟩)
      have len := nats_len hv
      simp only [placement.free_slots_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (free_spec ht x) fun f hf => ite_spec (fun c => ite_spec (fun c' => ?_) fun c' => ?_) fun c => ?_
      · have c' : v.val.length < need.val := by scalar_tac
        have fx := fx.2 (hf.1 c)
        refine spec_bind (to_u32 (by omega)) fun w hw => spec_bind (push_is v w (by omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
        rw [min_eq_right (by omega)] at hv
        rw [hv', Nat.count_succ, if_pos fx, min_eq_right (by omega)]
        exact nats_push hv (by rw [Nat.nth_count fx, hw])
      · have c' : ¬ v.val.length < need.val := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
        rw [hv, min_eq_left (by omega), min_eq_left (by have := Nat.count_succ F x; omega)]
      · exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [Nat.count_succ, if_neg (mt fx.1 (mt hf.2 c))]; exact hv⟩
    · rintro it it' v e ⟨-, hv⟩
      simp only [placement.free_slots_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  · intro it it' v e hv
    simp only [placement.free_slots_loop0.body, e, bind_tc_ok]
    rw [hl, ← gap n (16384 * 656) le_rfl (fun j h1 h2 => by omega) (by split_ifs; omega; have := small (n - 1) (by omega); omega),
      min_eq_left enough] at hv
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem opened_spec (cts : ℕ) {first : Usize} (hf : first.val + n ≤ 728) : placement.opened_squares t sq first ⦃ r =>
    RunsAre cts first n (Shown cts first n g p) (16384 * (cts + first + n)) r.val ⦄ := by
  have hl : sq.len.val = n := by simpa using nats_len hs
  have low (y : ℕ) (h : Shown cts first n g p y) : 16384 * (cts + first) ≤ y := by obtain ⟨i, -, c, -, -, rfl⟩ := h; omega
  unfold placement.opened_squares placement.opened_squares_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec _) => r.val.length ≤ 16385 * i ∧
    RunsAre cts first n (Shown cts first n g p) (16384 * (cts + first + i)) r.val) _ _ _ _ (by simp)
    ⟨by simp, by simp, by simp [placesOf], fun y => by simpa [placesOf] using low y⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h0, hr⟩
    rw [hl] at hi
    have := small i hi
    have here (c : ℕ) (hc : c < 16384) : Shown cts first n g p (16384 * (cts + first + i) + c) ↔ p (16384 * g i + c) := by
      refine ⟨fun ⟨i', _, c', _, h, e⟩ => ?_, fun h => ⟨i, hi, c, hc, h, rfl⟩⟩
      obtain ⟨rfl, rfl⟩ : i.val = i' ∧ c = c' := by omega
      exact h
    simp only [placement.opened_squares_loop0.body, e, bind_tc_ok]
    refine spec_bind (nats_slice_at hs hi) fun a ha => spec_bind (mul_is (n := 16384 * g i) (by rw [ha, slots_val]) (by omega)) fun b hb => ?_
    refine spec_bind (add_is (n := 16385) (by rw [slots_val]; rfl) (by decide)) fun lim hlim => ?_
    refine spec_bind (Pₘ := fun r => r.val.length ≤ 16385 * (i + 1) ∧
      RunsAre cts first n (Shown cts first n g p) (16384 * (cts + first + (i + 1))) r.val) ?_ fun r' h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold placement.opened_squares_loop0_loop0
    refine index_loop _ (fun c (x : alloc.vec.Vec _ × Usize) => x.1.val.length ≤ 16385 * i + c ∧ ∃ w,
      RunsAre cts first n (Shown cts first n g p) (16384 * (cts + first + i) + w) x.1.val ∧
      (x.2.val = 16384 ∧ (w = c ∧ c ≤ 16384 ∨ w = 16384 ∧ c = 16385) ∨ x.2.val = w ∧ w < c ∧ c ≤ 16384 ∧ ∀ c', w ≤ c' → c' < c → p (16384 * g i + c')))
      _ _ _ _ (by simp) ⟨h0, 0, hr, .inl ⟨slots_val, .inl ⟨rfl, by simp⟩⟩⟩ ?_ ?_
    · rintro c it it' ⟨r, s⟩ hc e ⟨l0, w, ⟨r1, r2, r3⟩, hw⟩
      dsimp only at l0 r1 r2 r3 hw
      have sl (x : Usize) : x = layout.SLOTS ↔ x.val = 16384 := by rw [UScalar.eq_equiv, slots_val]
      simp only [placement.opened_squares_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (Pₘ := fun o => o = true ↔ c.val < 16384 ∧ p (16384 * g i + c)) (ite_spec (fun q => ?_) fun q => ?_) fun o ho => ?_
      · have q : c.val < 16384 := slots_val ▸ q
        refine spec_bind (add_is (n := 16384 * g i + c) (by rw [hb]) (by omega)) fun x hx => spec_bind (free_spec ht x) fun f hf =>
          (spec_ok _).2 ?_
        simp [hf, hx, q]
      · have q : ¬ c.val < 16384 := slots_val ▸ q
        exact (spec_ok _).2 (by simp [q])
      refine spec_bind (Pₘ := fun s' => s'.val = if o = true ∧ s.val = 16384 then c.val else s.val)
        (ite_spec (fun q => ite_spec (fun q' => ?_) fun q' => ?_) fun q => ?_) fun s' hs' => ite_spec (fun q => ?_) fun q => ?_
      · exact (spec_ok _).2 (if_pos ⟨q, (sl s).1 q'⟩).symm
      · exact (spec_ok _).2 (if_neg fun h => q' ((sl s).2 h.2)).symm
      · exact (spec_ok _).2 (if_neg fun h => q h.1).symm
      · obtain ⟨o1, o2⟩ := ho.1 q
        refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, w, ⟨r1, r2, r3⟩, .inr ?_⟩
        rcases hw with ⟨a, b⟩ | ⟨a, b, -, d⟩
        · rw [if_pos ⟨q, a⟩] at hs'
          exact ⟨by dsimp only; omega, by omega, by omega, fun c' _ _ => (show c' = c by omega) ▸ o2⟩
        · rw [if_neg (by omega)] at hs'
          refine ⟨by dsimp only; omega, by omega, by omega, fun c' h1 h2 => ?_⟩
          by_cases e : c' = c
          exacts [e ▸ o2, d c' h1 (by omega)]
      rw [if_neg fun h => q h.1] at hs'
      have closed := mt ho.2 q
      obtain ⟨w', hw'⟩ : ∃ w', w' = c.val + 1 ∧ c.val + 1 ≤ 16384 ∨ w' = 16384 ∧ c.val + 1 = 16385 :=
        if z : c.val < 16384 then ⟨_, .inl ⟨rfl, z⟩⟩ else ⟨_, .inr ⟨rfl, by omega⟩⟩
      have past (y : ℕ) (h : Shown cts first n g p y) (h1 : 16384 * (cts + first + i) + c.val ≤ y) :
          16384 * (cts + first + i) + w' ≤ y := by
        by_contra h2
        obtain rfl : y = 16384 * (cts + first + i) + c := by omega
        exact closed ⟨by omega, (here c (by omega)).1 h⟩
      refine ite_spec (fun q' => ?_) fun q' => ?_
      · have q' : s'.val ≠ 16384 := fun h => by simp [(sl s').2 h] at q'
        obtain ⟨a, b, c', d⟩ := hw.resolve_left (by omega)
        refine spec_bind (add_is (n := first + i) rfl (by omega)) fun j hj => spec_bind (push_is r _ (by omega)) fun r' hr' =>
          (spec_ok _).2 ⟨_, rfl, by simp [hr']; omega, w', ?_, .inl ⟨slots_val, hw'⟩⟩
        have pl : placesOf cts r'.val = placesOf cts r.val ++ List.range' (16384 * (cts + first + i) + w) (c - w) := by
          rw [hr', placesOf, List.flatMap_append, List.flatMap_singleton, hj, hs', a, add_assoc cts]; rfl
        refine ⟨fun x hx => ?_, ?_, fun y => ?_⟩
        · rw [hr', List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          exacts [r1 x hx, ⟨⟨i, hi, hj⟩, by dsimp only; omega, c'⟩]
        · rw [pl, List.pairwise_append]
          exact ⟨r2, List.pairwise_lt_range', fun x hx y hy => by have := ((r3 x).1 hx).2; have := List.mem_range'_1.1 hy; omega⟩
        · rw [pl, List.mem_append, r3, List.mem_range'_1]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, by omega⟩
            · obtain ⟨c'', rfl⟩ : ∃ c'', y = 16384 * (cts + first + i) + c'' := ⟨y - 16384 * (cts + first + i), by omega⟩
              exact ⟨(here c'' (by omega)).2 (d c'' (by omega) (by omega)), by omega⟩
          · rintro ⟨h1, h2⟩
            have := mt (past y h1) (by omega)
            by_cases lt : y < 16384 * (cts + first + i) + w
            exacts [.inl ⟨h1, lt⟩, .inr ⟨by omega, by omega⟩]
      · have q' : s'.val = 16384 := slots_val ▸ (by simpa using q')
        obtain ⟨a, b⟩ := hw.resolve_right (by omega)
        refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, w', ⟨r1, r2, fun y => ?_⟩, .inl ⟨q', hw'⟩⟩
        rw [r3]
        exact and_congr_right fun h => ⟨by omega, fun h2 => by have := mt (past y h) (by omega); omega⟩
    · rintro it it' ⟨r, s⟩ e ⟨l0, w, hr, hw⟩
      simp only [placement.opened_squares_loop0_loop0.body, e, bind_tc_ok]
      obtain rfl : w = 16384 := by omega
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only at l0; omega, hr⟩
  · rintro it it' r e ⟨-, hr⟩
    simp only [placement.opened_squares_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ hr⟩
end Refine.MoulinBlock.Prog.Pl
