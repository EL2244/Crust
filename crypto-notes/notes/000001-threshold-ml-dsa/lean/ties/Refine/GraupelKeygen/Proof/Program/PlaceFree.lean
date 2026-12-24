import Refine.GraupelKeygen.Proof.Program.PlaceTaken
/-! # src/placement.rs: free slots and opened squares -/
noncomputable section
namespace Refine.GraupelKeygen.Program.Place
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust graupel_keygen moulin_mpc Finset Classical
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog.Pl Layout
open Refine.MoulinUnaided.Prog (LayoutIs placesOf layout_new)

theorem count_same {p : ℕ → Prop} {b c : ℕ} (h : b ≤ c) (none : ∀ a, b ≤ a → a < c → ¬ p a) : Nat.count p c = Nat.count p b := by
  induction h with
  | refl => rfl
  | step h ih => rw [Nat.count_succ, if_neg (none _ h (by omega)), ih fun a h1 h2 => none a h1 (by omega)]; rfl
variable {sq : Slice Usize} {n : ℕ} {g : ℕ → ℕ} (hs : nats sq.val = (List.range n).map g) (small : ∀ i < n, g i < 176)
  {t : placement.Taken} {p : ℕ → Prop} (ht : Tk t p)
include hs small ht
theorem free_slots_spec (mono : ∀ i j, i < j → j < n → g i < g j) {F : ℕ → Prop} (hF : ∀ a, F a ↔ (∃ i < n, g i = a / 16384) ∧ ¬ p a)
    {need : Usize} (enough : need.val ≤ Nat.count F (16384 * 176)) (few : need.val < 2 ^ 30) :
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
    rw [hl, ← gap n (16384 * 176) le_rfl (fun j h1 h2 => by omega) (by split_ifs; omega; have := small (n - 1) (by omega); omega),
      min_eq_left enough] at hv
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
/-- The places of pairs that open. -/
def Shown (cts first n : ℕ) (g : ℕ → ℕ) (p : ℕ → Prop) (y : ℕ) : Prop :=
  ∃ i < n, ∃ c < 16384, p (16384 * g i + c) ∧ y = 16384 * (cts + first + i) + c
def RunsAre (cts first n : ℕ) (S : ℕ → Prop) (Y : ℕ) (l : List (Usize × core.ops.range.Range Usize)) : Prop :=
  (∀ x ∈ l, (∃ i < n, x.1.val = first + i) ∧ x.2.start.val < x.2.end.val ∧ x.2.end.val ≤ 16384) ∧
    (placesOf cts l).Pairwise (· < ·) ∧ ∀ y, y ∈ placesOf cts l ↔ S y ∧ y < Y
theorem opened_spec (cts : ℕ) {first : Usize} (hf : first.val + n ≤ 192) : placement.opened_squares t sq first ⦃ r =>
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
omit hs small in
theorem free_squares_spec {l : Slice placement.Region} {st kind} (h : Regions l.val n st kind) {v : Slice U32} {f : ℕ → ℕ}
    (hv : nats v.val = (List.range (st n)).map f) (fresh : ∀ i < st n, ¬ p (f i) ∧ f i < 2 ^ 31)
    (inj : ∀ i < st n, ∀ j < st n, f i = f j → i = j) :
    placement.free_squares l v t ⦃ o => Tk o fun x => p x ∨ ∃ i < st n, kind i = .Opened ∧ f i = x ⦄ := by
  have hl : l.len.val = n := by simpa using h.len
  have mono (i : ℕ) (hi : i ≤ n) : st i ≤ st n := by
    induction hi using Nat.decreasingInduction with
    | self => rfl
    | of_succ i hi ih => exact le_trans (by rw [h.next i hi]; omega) ih
  unfold placement.free_squares placement.free_squares_loop0
  refine index_loop _ (fun i (x : placement.Taken × Usize) => Tk x.1 (fun a => p a ∨ ∃ j < st i, kind j = .Opened ∧ f j = a) ∧
    x.2.val = st i) _ _ _ _ (by simp) ⟨ht.congr (by simp [h.zero]), h.zero.symm⟩ ?_ ?_
  · rintro i it it' ⟨o, x⟩ hi e ⟨h1, h2⟩
    rw [hl] at hi
    have nx := h.next i hi; have le := mono (i + 1) hi; have := h.small n le_rfl
    simp only [placement.free_squares_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_at l (h.len ▸ hi)) fun r hr => spec_bind (slice_at l (h.len ▸ hi)) fun r' hr' => ?_
    refine spec_bind (Pₘ := fun x => Tk x.1 (fun a => p a ∨ ∃ j < st (i + 1), kind j = .Opened ∧ f j = a) ∧ x.2.val = st (i + 1)) ?_
      fun ⟨_, _⟩ hx => (spec_ok _).2 ⟨_, rfl, hx⟩
    unfold placement.free_squares_loop0_loop0
    refine index_loop _ (fun j (x : placement.Taken × Usize) =>
      Tk x.1 (fun a => p a ∨ ∃ j' < st i + j, kind j' = .Opened ∧ f j' = a) ∧ x.2.val = st i + j) _ _ _ _ (by simp) ⟨h1, h2⟩ ?_ ?_
    · rintro j it it' ⟨o, x⟩ hj e ⟨m, h2⟩
      dsimp only at m h2
      rw [hr'] at hj
      have q : kind x = r.square := hr ▸ h.kind i hi x (by omega) (by omega)
      have lt : x.val < st n := by omega
      rw [← h2] at m
      simp only [placement.free_squares_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (square_eq _ _) fun b hb => ?_
      refine spec_bind (Pₘ := fun o => Tk o fun a => p a ∨ ∃ j' < x.val + 1, kind j' = .Opened ∧ f j' = a)
        (ite_spec (fun c => ?_) fun c => (spec_ok _).2 (m.congr fun a => ?_)) fun o' ho => ?_
      · refine spec_bind (nats_slice_at hv lt) fun w hw => spec_bind (to_usize w) fun w' hw' => ?_
        rw [hw] at hw'
        refine spec_mono (take_spec m ?_ (hw' ▸ (fresh x lt).2)) fun o' ho => ho.congr fun a => ?_
        · rintro (c | ⟨j', h1, -, c⟩)
          exacts [(fresh x lt).1 (hw' ▸ c), by have := inj j' (by omega) x lt (c.trans hw'); omega]
        · rw [lt_succ_or, hw', or_assoc]; simp [q, hb.1 c, eq_comm]
      · rw [lt_succ_or]; simp [q, mt hb.2 c]
      · exact spec_bind (add_is (n := x + 1) rfl (by omega)) fun x' hx' => (spec_ok _).2
          ⟨_, rfl, by rw [← add_assoc, ← h2]; exact ⟨ho, hx'⟩⟩
    · rintro it it' ⟨o, x⟩ e hx
      simp only [placement.free_squares_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [nx, ← hr']⟩
  · rintro it it' ⟨o, x⟩ e ⟨h1, -⟩
    simp only [placement.free_squares_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ h1⟩
end Refine.GraupelKeygen.Program.Place
