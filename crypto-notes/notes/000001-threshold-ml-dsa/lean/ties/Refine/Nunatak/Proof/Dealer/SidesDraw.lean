import Refine.Nunatak.Proof.Dealer.SidesIndex
import Refine.Nunatak.Proof.Total.Join
/-! # The draws of seeds A and B, and the bytes of planes -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt maskAt prodAt)
open nunatak.adder (Planes Draw Shares)

theorem le_bit (x j t : ℕ) (hj : j < 8) (ht : t < 8) : bit ((le 8 x).getD j 0).val t = bit x (8 * j + t) := by
  have e (n x : ℕ) : ∀ j < n, ((le n x).getD j 0).val = x / 256 ^ j % 256 := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      intro j hj
      rw [le_succ]
      cases j with
      | zero => simp
      | succ j => rw [List.getD_cons_succ, ih _ j (by omega), Nat.div_div_eq_div_mul, pow_succ']
  rw [e 8 x j hj, show 256 = 2 ^ 8 from rfl, bit_mod _ ht, ← pow_mul]
  simp only [bit, Nat.div_div_eq_div_mul, pow_add]
theorem wb_bit (l : List U64) (c : ℕ) (h : c < 64 * l.length) : bitIn (wb l) c = bit (l[c / 64]!).val (c % 64) := by
  induction l generalizing c with
  | nil => simp at h
  | cons a l ih =>
    have e : wb (a :: l) = le 8 a.val ++ wb l := rfl
    unfold bitIn at *
    rw [e]
    by_cases x : c < 64
    · rw [List.getD_append _ _ _ _ (by rw [le_length]; omega), le_bit _ _ _ (by omega) (Nat.mod_lt _ (by norm_num)),
        Nat.div_eq_of_lt x, Nat.mod_eq_of_lt x, Nat.div_add_mod]
      rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt x)
      rw [List.getD_append_right _ _ _ _ (by rw [le_length]; omega), le_length, show (d + 64) / 8 - 8 = d / 8 by omega,
        show (d + 64) % 8 = d % 8 by omega, ih d (by simp only [List.length_cons] at h; omega),
        show (d + 64) / 64 = d / 64 + 1 by omega, show (d + 64) % 64 = d % 64 by omega]
      rfl
theorem bitIn_left {x y : Bytes} {c : ℕ} (h : c < 8 * x.length) : bitIn (x ++ y) c = bitIn x c := by
  unfold bitIn; rw [List.getD_append _ _ _ _ (by omega)]
theorem bitIn_right (x y : Bytes) (c : ℕ) : bitIn (x ++ y) (8 * x.length + c) = bitIn y c := by
  unfold bitIn
  rw [List.getD_append_right _ _ _ _ (by omega), show (8 * x.length + c) / 8 - x.length = c / 8 by omega,
    show (8 * x.length + c) % 8 = c % 8 by omega]
theorem bitIn_read (f : ℕ → Fin 256) {n c : ℕ} (h : c < 8 * n) : bitIn (Mldsa.read f 0 n) c = bit (f (c / 8)).val (c % 8) := by
  have : c / 8 < n := by omega
  simp [bitIn, Mldsa.read, List.getD_eq_getElem?_getD, this]
/-- Bit c of plane first + j lies at place 64 words j + c of the bytes of the planes. -/
theorem plane_bit {P : Planes} {n words first count j c : ℕ} (h : Shaped P n words) (hn : first + count ≤ n) (hj : j < count)
    (hc : c < 64 * words) : bitIn (planeBytes P first count) (64 * words * j + c) = bitAt P (first + j) c := by
  have l : (first + count) * words ≤ n * words := Nat.mul_le_mul_right _ hn
  have a : j * words + c / 64 < count * words := place_lt hj (by omega)
  have e : (64 * words * j + c) / 64 = j * words + c / 64 := by
    rw [mul_assoc, Nat.mul_add_div (by norm_num), mul_comm words]
  have e' : (64 * words * j + c) % 64 = c % 64 := by rw [mul_assoc, Nat.mul_add_mod]
  rw [add_mul] at l
  refine (wb_bit _ _ ?_).trans ?_
  · rw [List.length_take, List.length_drop, h.1, h.2, min_eq_left (by omega)]; omega
  · rw [e, e', bitAt, h.1, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos a,
      List.getElem?_drop, add_mul, add_assoc]
/-- Planes laid one group after another: bit c of the P-th plane of the bytes. -/
theorem groups_bit {x y : Bytes} {words a P c : ℕ} (h : x.length = 8 * a * words) :
    bitIn (x ++ y) (64 * words * (a + P) + c) = bitIn y (64 * words * P + c) := by
  rw [← bitIn_right x y, h]; congr 1; ring
theorem groups_left {x y : Bytes} {words a P c : ℕ} (h : x.length = 8 * a * words) (hP : P < a) (hc : c < 64 * words) :
    bitIn (x ++ y) (64 * words * P + c) = bitIn x (64 * words * P + c) := by
  refine bitIn_left ?_
  have : (P + 1) * words ≤ a * words := Nat.mul_le_mul_right _ hP
  rw [h]; nlinarith

/-- The side of the crate. -/
def rs : Side → nunatak.adder.Side | .nonce => .Nonce | .commit => .Commit
theorem rs_shape (side : Side) : (shape (rs side)).n = side.n ∧ (shape (rs side)).b = side.b := by cases side <;> exact ⟨rfl, rfl⟩
theorem coords_eq (side : Side) : side.coords = 64 * itemWords side := by cases side <;> rfl
/-- The bytes of the dealt planes. -/
theorem dealt_bit {side : Side} {words : ℕ} {d : nunatak.adder.Dealt} (h : DealtOk (rs side) words d) (l : Slot side.n) {P c : ℕ}
    (hP : dealtPlane side l = some P) (hc : c < 64 * words) :
    bitIn (dealtBytes (rs side) d) (64 * words * P + c) = dealtAt d c l := by
  obtain ⟨h₁, h₂, h₃, -⟩ := h
  obtain ⟨en, eb⟩ := rs_shape side
  have b := shape_bounds (rs side)
  unfold dealtBytes
  rw [en] at h₁; rw [eb] at h₃; rw [en, eb] at b ⊢
  have l₁ := planeBytes_length (first := 1) (count := side.n - 1) h₁ (by omega)
  have l₂ := planeBytes_length (first := 0) (count := 4) h₂ (by omega)
  rw [List.append_assoc]
  cases l with
  | carry i =>
    have := i.2
    simp only [dealtPlane, Option.ite_none_right_eq_some, Option.some.injEq] at hP
    obtain ⟨x, rfl⟩ := hP
    rw [groups_left l₁ (by omega) hc, plane_bit h₁ (by omega) (by omega) hc, show 1 + (i.val - 1) = i.val by omega]; rfl
  | first j =>
    obtain rfl := Option.some.inj hP
    rw [groups_bit l₁, groups_left l₂ j.2 hc, plane_bit h₂ (by omega) j.2 hc, zero_add]; rfl
  | mask i => cases hP
  | prod i =>
    simp only [dealtPlane, Option.ite_none_right_eq_some, Option.some.injEq] at hP
    obtain ⟨x, rfl⟩ := hP
    rw [show side.n + 3 + (i.val - 3) = side.n - 1 + (4 + (i.val - 3)) by omega, groups_bit l₁, groups_bit l₂,
      plane_bit h₃ (by omega) (by omega) hc, show 3 + (i.val - 3) = i.val by omega]; rfl
theorem drawn_bit (side : Side) (f : ℕ → Fin 256) {P c k : ℕ} (h : 64 * itemWords side * P + c < 8 * k) :
    bitIn (Mldsa.read f 0 k) (64 * itemWords side * P + c) = bit (f ((P * side.coords + c) / 8)).val (c % 8) := by
  rw [bitIn_read f h, coords_eq, mul_comm P]
  congr 1
  rw [show 64 * itemWords side * P = 8 * (8 * itemWords side * P) by ring, Nat.mul_add_mod]
theorem itemWords_pos (side : Side) : 0 < itemWords side ∧ itemWords side ≤ 24 := by cases side <;> decide
theorem split_add (side : Side) {j c : ℕ} (hj : j < 64) (hc : c < side.coords) :
    split side (j * side.coords + c) = (toCap j, ⟨c, hc⟩) := by
  have : 0 < side.coords := by omega
  simp only [split, Prod.mk.injEq, Fin.mk.injEq]
  rw [mul_comm, Nat.mul_add_div this, Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  exact ⟨rfl, rfl⟩
/-- Joined planes read by item and coordinate. -/
theorem join_bits (l : alloc.vec.Vec Planes) (side : Side) (n items : ℕ) (hl : l.val.length = items) (pos : 0 < items)
    (few : items ≤ 64) (hn : 0 < n) (hn' : n ≤ 64) (hit : ∀ Q ∈ l.val, Shaped Q n (itemWords side)) :
    nunatak.engine.join l.deref ⦃ out => Shaped out n (itemWords side * items) ∧
      (∀ a, (∀ Q ∈ l.val, Blank Q a) → Blank out a) ∧ ∀ j, ∀ Q ∈ l.val[j]?, ∀ c < side.coords, ∀ p < n,
        bitAt out p (j * side.coords + c) = bitAt Q p c ⦄ := by
  obtain ⟨w0, w1⟩ := itemWords_pos side
  have small : n * (items * itemWords side) ≤ Usize.max :=
    le_trans (Nat.mul_le_mul hn' (Nat.mul_le_mul few w1)) (by scalar_tac)
  refine spec_mono (join_spec l.deref n (itemWords side) (by rw [deref_val]; omega) w0 hn (by rw [deref_val]; exact hit)
    (by rw [deref_val, hl]; exact small)) fun out ⟨sh, h⟩ => ?_
  rw [deref_val, hl] at sh h
  refine ⟨mul_comm items _ ▸ sh, fun a ha => blank_of_wd fun p hp w hw => ?_, fun j Q hQ c hc p hp => ?_⟩
  · by_cases x : p < n
    · rw [sh.1] at hw
      have d : w / itemWords side < items := by rwa [Nat.div_lt_iff_lt_mul w0]
      have m := List.getElem_mem (hl ▸ d : w / itemWords side < l.val.length)
      rw [← Nat.div_add_mod' w (itemWords side), h _ d _ (List.getElem?_eq_getElem (hl ▸ d)) p x _ (Nat.mod_lt _ w0)]
      exact (ha _ m).wd hp (by rw [(hit _ m).1]; exact Nat.mod_lt _ w0)
    · exact wd_beyond sh (by omega) w
  · rw [coords_eq] at hc ⊢
    rw [bitAt_wd, bitAt_wd, show j * (64 * itemWords side) + c = 64 * (j * itemWords side) + c by ring,
      Nat.mul_add_div (by norm_num), Nat.mul_add_mod, h j (hl ▸ (List.getElem?_eq_some_iff.1 hQ).1) Q hQ p hp _ (by omega)]
theorem by_item (side : Side) {items : ℕ} (few : items ≤ 64) {Q : ℕ → Prop}
    (h : ∀ j < items, ∀ c, c < side.coords → Q (j * side.coords + c)) : ∀ c < 64 * (itemWords side * items), Q c := by
  intro c hc
  have p : 0 < side.coords := by cases side <;> decide
  rw [← mul_assoc, ← coords_eq, mul_comm] at hc
  rw [← Nat.div_add_mod' c side.coords]
  exact h _ (by rwa [Nat.div_lt_iff_lt_mul p]) _ (Nat.mod_lt _ p)

variable [nunatak.Ext] {k : Arr 32#usize} {sid : Arr 64#usize} {s : Sid} {seed : Seeds}
theorem draw_stream_spec (K : Keyed k sid s seed) (side : Side) (n : U32) (i : Fin Engine.cap) (e : n.val = i.val) :
    nunatak.engine.draw_stream k sid (rs side) n ⦃ st => ∃ f, Mldsa.Gives st f 0 ∧
      Drawn side (planeA side) ((seed s).halves side i) f ∧ Drawn side (planeB side) ((seed s).halvesB side i) f ⦄ := by
  have := K.seed.halves s side i k sid
  cases side <;> simp only [nunatak.engine.draw_stream, rs, Std.lift, bind_tc_ok] <;> exact this _ n rfl K.named (by decide) e
omit [nunatak.Ext] in
theorem side_eq (side : Side) :
    nunatak.adder.Side.Insts.CoreCmpPartialEqSide.eq (rs side) .Nonce = ok (decide (side = .nonce)) := by
  cases side <;> simp [nunatak.adder.Side.Insts.CoreCmpPartialEqSide.eq, rs, read_discriminant,
    nunatak.adder.Side.read_discriminant]
omit [nunatak.Ext] in
theorem words_spec (side : Side) : (if decide (side = .nonce) = true then nunatak.engine.NONCE_WORDS
    else nunatak.engine.COMMIT_WORDS) ⦃ w => w.val = itemWords side ⦄ := by
  have a := nonce_len_val; have b := commit_len_val
  cases side
  · simp only [decide_true, if_true, nunatak.engine.NONCE_WORDS]
    step as ⟨w, ew⟩; rw [ew, a]; rfl
  · simp only [reduceCtorEq, decide_false, Bool.false_eq_true, if_false, nunatak.engine.COMMIT_WORDS]
    step as ⟨w, ew⟩; rw [ew, b]; rfl
omit [nunatak.Ext] in
theorem drawn_first {side : Side} {d : Draw} {f h} (ok : DrawOk (rs side) (itemWords side) d) {k : ℕ}
    (hk : k = 8 * (dealtCount (rs side) + ((shape (rs side)).b - 3)) * itemWords side)
    (e : planeBytes d.carry 1 ((shape (rs side)).n - 1) ++ planeBytes d.product 0 4 ++ planeBytes d.mask 3 ((shape (rs side)).b - 3) ++
      planeBytes d.masked 3 ((shape (rs side)).b - 3) = Mldsa.read f 0 k) (D : Drawn side (planeA side) h f)
    (c : Fin side.coords) (l : Slot side.n) (hl : (planeA side l).isSome) : seedA d c.val l = h c l := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := ok
  obtain ⟨en, eb⟩ := rs_shape side
  have b := shape_bounds (rs side)
  have hc : c.val < 64 * itemWords side := coords_eq side ▸ c.2
  unfold dealtCount at hk
  rw [en] at h₁; rw [eb] at h₃ h₄; rw [en, eb] at b e hk
  have l₁ := planeBytes_length (first := 1) (count := side.n - 1) h₁ (by omega)
  have l₂ := planeBytes_length (first := 0) (count := 4) h₂ (by omega)
  have l₃ := planeBytes_length (first := 3) (count := side.b - 3) h₃ (by omega)
  have lt : P < side.n - 1 + 4 + (side.b - 3) + (side.b - 3) → 64 * itemWords side * P + c.val < 8 * k := fun x => by
    have : (P + 1) * itemWords side ≤ _ := Nat.mul_le_mul_right _ x
    rw [hk]; nlinarith
  rw [D c l P hP, List.append_assoc, List.append_assoc] at *
  cases l with
  | carry i =>
    have := i.2
    simp only [planeA, dealtPlane, Option.ite_none_right_eq_some, Option.some.injEq] at hP
    obtain ⟨x, rfl⟩ := hP
    rw [← drawn_bit side f (lt (by omega)), ← e, groups_left l₁ (by omega) hc, plane_bit h₁ (by omega) (by omega) hc,
      show 1 + (i.val - 1) = i.val by omega]; rfl
  | first j =>
    obtain rfl := Option.some.inj hP
    rw [← drawn_bit side f (lt (by omega)), ← e, groups_bit l₁, groups_left l₂ j.2 hc, plane_bit h₂ (by omega) j.2 hc, zero_add]
    rfl
  | mask i =>
    simp only [planeA, Option.ite_none_right_eq_some, Option.some.injEq] at hP
    obtain ⟨x, rfl⟩ := hP
    rw [← drawn_bit side f (lt (by omega)), ← e, show side.n + 3 + (i.val - 3) = side.n - 1 + (4 + (i.val - 3)) by omega,
      groups_bit l₁, groups_bit l₂, groups_left l₃ (by omega) hc, plane_bit h₃ (by omega) (by omega) hc,
      show 3 + (i.val - 3) = i.val by omega]; rfl
  | prod i =>
    simp only [planeA, Option.ite_none_right_eq_some, Option.some.injEq] at hP
    obtain ⟨x, rfl⟩ := hP
    rw [← drawn_bit side f (lt (by omega)), ← e,
      show side.n + side.b + (i.val - 3) = side.n - 1 + (4 + (side.b - 3 + (i.val - 3))) by omega, groups_bit l₁, groups_bit l₂,
      groups_bit l₃, plane_bit h₄ (by omega) (by omega) hc, show 3 + (i.val - 3) = i.val by omega]; rfl
/-- Seed A's draws for all items of a side are its halves, at the slots with a plane. -/
theorem first_draws_spec (K : Keyed k sid s seed) (side : Side) (items : Usize) (pos : 0 < items.val) (few : items.val ≤ 64) :
    nunatak.engine.first_draws k sid (rs side) items ⦃ d => DrawOk (rs side) (itemWords side * items.val) d ∧
      ∀ c < 64 * (itemWords side * items.val), ∀ l, (planeA side l).isSome →
        seedA d c l = flat side ((seed s).halves side) c l ⦄ := by
  obtain ⟨w0, w1⟩ := itemWords_pos side
  have b := shape_bounds (rs side)
  let I (i : ℕ) (u : alloc.vec.Vec Planes × alloc.vec.Vec Planes × alloc.vec.Vec Planes × alloc.vec.Vec Planes) : Prop :=
    ∃ ds : List Draw, ds.length = i ∧ u.1.val = ds.map (·.carry) ∧ u.2.1.val = ds.map (·.product) ∧
      u.2.2.1.val = ds.map (·.mask) ∧ u.2.2.2.val = ds.map (·.masked) ∧ ∀ j, ∀ d ∈ ds[j]?, DrawOk (rs side) (itemWords side) d ∧
        ∀ (c : Fin side.coords) l, (planeA side l).isSome → seedA d c.val l = (seed s).halves side (toCap j) c l
  have loop (w : Usize) (ew : w.val = itemWords side) : nunatak.engine.first_draws_loop ⟨0#usize, items⟩ k sid (rs side) w
      (.new _) (.new _) (.new _) (.new _) ⦃ u => I items.val u ⦄ := by
    unfold nunatak.engine.first_draws_loop
    refine index_loop (fun y : Span × _ => nunatak.engine.first_draws_loop.body k sid (rs side) w y.1 y.2.1 y.2.2.1 y.2.2.2.1
      y.2.2.2.2) I _ _ _ _ (by simp) ⟨[], rfl, rfl, rfl, rfl, rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨u₁, u₂, u₃, u₄⟩ hi en ⟨ds, l, e₁, e₂, e₃, e₄, h⟩
      dsimp only at e₁ e₂ e₃ e₄
      simp only [nunatak.engine.first_draws_loop.body, en, bind_tc_ok]
      step with cast32 i (by omega) as ⟨n, en'⟩
      step with draw_stream_spec K side n (toCap i.val) (by rw [en', toCap_val (by omega)]) as ⟨f, st, g, DA, _⟩
      step with draw_first_spec (rs side) w st f 0 (by omega) g as ⟨d, st', ok, _, _, _, e⟩
      have m : ds.length < Usize.max := by scalar_tac
      have m₁ : u₁.val.length < Usize.max := by rw [e₁, List.length_map]; exact m
      step as ⟨v₁, a₁⟩
      have m₂ : u₂.val.length < Usize.max := by rw [e₂, List.length_map]; exact m
      step as ⟨v₂, a₂⟩
      have m₃ : u₃.val.length < Usize.max := by rw [e₃, List.length_map]; exact m
      step as ⟨v₃, a₃⟩
      have m₄ : u₄.val.length < Usize.max := by rw [e₄, List.length_map]; exact m
      step as ⟨v₄, a₄⟩
      refine ⟨_, rfl, ds ++ [d], by simp [l], by simp [a₁, e₁], by simp [a₂, e₂], by simp [a₃, e₃], by simp [a₄, e₄],
        fun j x hx => ?_⟩
      by_cases y : j < ds.length
      · exact h j x (by rwa [Option.mem_def, List.getElem?_append_left y] at hx)
      · have z := (List.getElem?_eq_some_iff.1 hx).1
        obtain rfl : j = i.val := by simp at z; omega
        obtain rfl : d = x := by simpa [← l] using hx
        rw [ew] at ok e
        exact ⟨ok, drawn_first ok rfl e DA⟩
    · rintro it it' ⟨u₁, u₂, u₃, u₄⟩ en h
      simp only [nunatak.engine.first_draws_loop.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h⟩
  unfold nunatak.engine.first_draws
  rw [side_eq, bind_tc_ok]
  step with words_spec side as ⟨w, ew⟩
  obtain ⟨⟨u₁, u₂, u₃, u₄⟩, run, ds, l, e₁, e₂, e₃, e₄, h⟩ := spec_imp_exists (loop w ew)
  dsimp only at e₁ e₂ e₃ e₄
  simp only [run, bind_tc_ok]
  have all {d} (x : d ∈ ds) : DrawOk (rs side) (itemWords side) d := by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem x; exact (h j d hj).1
  step with join_bits u₁ side (shape (rs side)).n items.val (by simp [e₁, l]) pos few (by omega) (by omega)
    (by rw [e₁]; exact List.forall_mem_map.2 fun _ x => (all x).1) as ⟨p₁, s₁, z₁, b₁⟩
  step with join_bits u₂ side 4 items.val (by simp [e₂, l]) pos few (by omega) (by omega)
    (by rw [e₂]; exact List.forall_mem_map.2 fun _ x => (all x).2.1) as ⟨p₂, s₂, _, b₂⟩
  step with join_bits u₃ side (shape (rs side)).b items.val (by simp [e₃, l]) pos few (by omega) (by omega)
    (by rw [e₃]; exact List.forall_mem_map.2 fun _ x => (all x).2.2.1) as ⟨p₃, s₃, _, b₃⟩
  step with join_bits u₄ side (shape (rs side)).b items.val (by simp [e₄, l]) pos few (by omega) (by omega)
    (by rw [e₄]; exact List.forall_mem_map.2 fun _ x => (all x).2.2.2.1) as ⟨p₄, s₄, _, b₄⟩
  refine ⟨⟨s₁, s₂, s₃, s₄, z₁ 1 (by rw [e₁]; exact List.forall_mem_map.2 fun _ x => (all x).2.2.2.2)⟩,
    by_item side few fun j hj c hc x hx => ?_⟩
  obtain ⟨en, eb⟩ := rs_shape side
  have lj : j < ds.length := l ▸ hj
  rw [flat, split_add side (by omega) hc, ← (h j _ (List.getElem?_eq_getElem lj)).2 ⟨c, hc⟩ x hx]
  cases x with
  | carry i => exact b₁ j _ (by simp [e₁, lj]) c hc i.val (i.2.trans_eq en.symm)
  | first i => exact b₂ j _ (by simp [e₂, lj]) c hc i.val i.2
  | mask i => exact b₃ j _ (by simp [e₃, lj]) c hc i.val (by simp [planeA] at hx; omega)
  | prod i => exact b₄ j _ (by simp [e₄, lj]) c hc i.val (by simp [planeA] at hx; omega)
/-- Seed B's masks for all items of a side. -/
theorem second_masks_spec (K : Keyed k sid s seed) (side : Side) (items : Usize) (pos : 0 < items.val) (few : items.val ≤ 64) :
    nunatak.engine.second_masks k sid (rs side) items ⦃ m => Shaped m (shape (rs side)).b (itemWords side * items.val) ∧
      ∀ c < 64 * (itemWords side * items.val), ∀ l, (planeB side l).isSome →
        seedB m c l = flat side ((seed s).halvesB side) c l ⦄ := by
  obtain ⟨w0, w1⟩ := itemWords_pos side
  have b := shape_bounds (rs side)
  obtain ⟨en, eb⟩ := rs_shape side
  let I (i : ℕ) (u : alloc.vec.Vec Planes) : Prop := u.val.length = i ∧ ∀ j, ∀ m ∈ u.val[j]?,
    Shaped m (shape (rs side)).b (itemWords side) ∧ ∀ (c : Fin side.coords) (i : Fin side.n), 3 ≤ i.val → i.val < side.b →
      bitAt m i.val c.val = (seed s).halvesB side (toCap j) c (.mask i)
  have loop (w : Usize) (ew : w.val = itemWords side) :
      nunatak.engine.second_masks_loop ⟨0#usize, items⟩ k sid (rs side) w (.new _) ⦃ u => I items.val u ⦄ := by
    unfold nunatak.engine.second_masks_loop
    refine index_loop (fun y : Span × _ => nunatak.engine.second_masks_loop.body k sid (rs side) w y.1 y.2) I _ _ _ _
      (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' u hi en' ⟨l, h⟩
      simp only [nunatak.engine.second_masks_loop.body, en', bind_tc_ok]
      step with cast32 i (by omega) as ⟨n, en''⟩
      step with draw_stream_spec K side n (toCap i.val) (by rw [en'', toCap_val (by omega)]) as ⟨f, st, g, _, DB⟩
      step with draw_second_spec (rs side) w st f 0 (by omega) g as ⟨d, st', ok, _, _, e⟩
      step as ⟨v, a⟩
      refine ⟨_, rfl, by simp [a, l], fun j x hx => ?_⟩
      rw [a] at hx
      by_cases y : j < u.val.length
      · exact h j x (by rwa [Option.mem_def, List.getElem?_append_left y] at hx)
      · have z := (List.getElem?_eq_some_iff.1 hx).1
        obtain rfl : j = i.val := by simp at z; omega
        obtain rfl : d = x := by simpa [← l] using hx
        rw [ew] at ok e
        refine ⟨ok, fun c t h₁ h₂ => ?_⟩
        have hc : c.val < 64 * itemWords side := coords_eq side ▸ c.2
        have : (t.val - 3 + 1) * itemWords side ≤ ((shape (rs side)).b - 3) * itemWords side := Nat.mul_le_mul_right _ (by omega)
        rw [DB c (.mask t) (t.val - 3) (by simp [planeB, h₁, h₂]),
          ← drawn_bit side f (k := 8 * ((shape (rs side)).b - 3) * itemWords side) (by nlinarith), ← e,
          plane_bit ok (by omega) (by omega) hc, show 3 + (t.val - 3) = t.val by omega]
    · rintro it it' u en' h
      simp only [nunatak.engine.second_masks_loop.body, en', bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h⟩
  unfold nunatak.engine.second_masks
  rw [side_eq, bind_tc_ok]
  step with words_spec side as ⟨w, ew⟩
  step with loop w ew as ⟨u, l, h⟩
  refine spec_mono (join_bits u side (shape (rs side)).b items.val l pos few (by omega) (by omega) fun Q x => by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem x; exact (h j Q hj).1) fun m ⟨sh, _, bits⟩ =>
      ⟨sh, by_item side few fun j hj c hc x hx => ?_⟩
  have lj : j < u.val.length := l ▸ hj
  cases x with
  | mask i =>
    have : 3 ≤ i.val ∧ i.val < side.b := by simpa [planeB] using hx
    rw [flat, split_add side (by omega) hc, ← (h j _ (List.getElem?_eq_getElem lj)).2 ⟨c, hc⟩ i this.1 this.2]
    exact bits j _ (List.getElem?_eq_getElem lj) c hc i.val (by omega)
  | _ => cases hx

end Refine.Nunatak.Engine
