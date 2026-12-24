import Refine.FrazilRobust.Proof.Coordinator.Passed
/-! # The calls for sums -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem rank_spec (U : U32) (j : Usize) (h : j.val ∈ rising U.val) : coordinator.after.rank U j ⦃ i => i.val = rankIn U.val j.val ⦄ := by
  unfold coordinator.after.rank
  step with bit_spec j (mem_rising.1 h).1 as ⟨i, hi⟩
  have := Nat.two_pow_pos j.val
  step as ⟨i1, hi1⟩
  simp only [Std.lift, bind_tc_ok]
  step with ones_spec as ⟨n, hn, _⟩
  rw [wide_cast, hn, rankIn_eq h, UScalar.val_and, hi1, hi]
theorem showings_spec (G : Ground g t) (hr : IsCourse r c) (hc : HasPassed g c) (U : U32) (hU : U.val &&& c.tale.signers = U.val) (more : Slice U8)
    (hm : more.val.length ≤ 32) : coordinator.after.Coordinator.showings r U more ⦃ l => owned l.val = c.showings U.val (bytes more.val) ∧
      Fills U.val (owned l.val) ⦄ := by
  unfold coordinator.after.Coordinator.showings coordinator.after.Coordinator.showings_loop
  have M := G.max; have z := hc.1.1.sizes; have S := G.sizes; have Q := hr.reads; have o := hc.1.opened_le; have p := hc.2.1
  step with members_spec U as ⟨all, hall⟩
  step with opened_spec hr (by omega) as ⟨n, hn⟩
  simp only [Std.lift, bind_tc_ok]
  have cn := small_cast (x := n) (by omega)
  step as ⟨i, hi⟩
  have la : all.val.length = (rising U.val).length := by simp [← hall]
  have l32 := rising_le U.val
  refine over_loop (rising U.val) _ (fun k (out : alloc.vec.Vec (alloc.vec.Vec U8)) => owned out.val = k.map (fun j =>
    nameBytes 8 c.coin ++ le 1 (c.opened - 1) ++ c.voices[rankIn c.tale.signers j]!.accept ++ bytes more.val) ∧ ∀ x ∈ owned out.val, x.length < 2 ^ 44)
    _ _ _ (by simpa) (by simp [owned]) ?_ ?_
  · rintro k it it' out hk e ⟨h1, h2⟩
    have lo : out.val.length = (List.take k.val (rising U.val)).length := by simpa [owned] using congrArg List.length h1
    simp only [coordinator.after.Coordinator.showings_loop.body, e, Std.lift, bind_tc_ok]
    step as ⟨j, hj⟩
    obtain ⟨_, e1, -, -, m⟩ := member_at hall U.hBounds k.val (by omega)
    rw [← hj] at e1 m
    have ms := signer_of hU m
    step with rank_spec r.story.signers j (Q.signers ▸ ms) as ⟨i2, hi2⟩
    rw [Q.signers] at hi2
    have lt := hc.1.rank_lt ms
    have lv := Q.voices.length_eq
    step as ⟨s, hs⟩
    have a := voice_accept (rel_at Q.voices i2.val (by omega))
    rw [← hs, hi2] at a
    have a32 := (hc.2.2.2 _ (mem_getElem! lt)).1
    rw [← a, bytes_length] at a32
    step with body_spec G.words as ⟨v, hv, lv'⟩
    · simp [deref_val]; omega
    have lk := List.length_take_le' k.val (rising U.val)
    step as ⟨out', ho⟩
    have hv' : bytes v.val = nameBytes 8 c.coin ++ le 1 (c.opened - 1) ++ c.voices[rankIn c.tale.signers j.val]!.accept ++ bytes more.val := by
      rw [hv, Q.coin, deref_val, a, ← hn, ← cn, ← hi, le_one]; simp
    refine ⟨_, rfl, by rw [ho, List.map_append, ← h1, ← e1]; simp [owned, hv'], fun x hx => ?_⟩
    rw [ho, owned, List.map_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h2 x hx
    · simp [deref_val] at hx lv'; rw [hx, bytes_length]; omega
  · rintro it it' out e ⟨h1, h2⟩
    simp only [coordinator.after.Coordinator.showings_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, .inr (by rw [h1]; simp [card]), h2⟩
omit X in
theorem lanes_kind : letter.LANES.val = 13 ∧ letter.LIST.val = 8 ∧ letter.PLACES.val = 14 ∧ letter.SKETCH.val = 16 ∧ letter.PAIR.val = 17 := by
  simp [letter.LANES, letter.LIST, letter.PLACES, letter.SKETCH, letter.PAIR]
theorem lanes_with_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 56) (hr : IsCourse r c) (hc : HasPassed g c) (U : U32)
    (hU : U.val &&& c.tale.signers = U.val) (places : alloc.vec.Vec (alloc.vec.Vec U32)) {y} (e : places.val.map (nats ·.val) = y)
    (hy : y = [] ∨ y.length = g.profile.n.val ∧ ∀ j ∈ rising U.val, Bounded 1280 q y[j]!) (b : Blame) {z} (eb : blamed b = z)
    (hz : z.any < 2 ^ g.profile.n.val) :
    coordinator.after.Coordinator.lanes_with C r U places b ⦃ Gave' g t B R (O.lanesWith g c U.val y z) ⦄ := by
  unfold coordinator.after.Coordinator.lanes_with Office.lanesWith
  have G := h.ground
  step with d_spec G hr as ⟨d, hd⟩
  simp only [Std.lift, bind_tc_ok]
  step with draw_spec h (by omega) as ⟨late, C1, hl, h1⟩
  rw [to_slice_val, hd] at hl h1
  simp only [ct.open, bind_tc_ok]
  step with showings_spec G hr hc U hU late.to_slice (by simp) as ⟨l, e1, f1⟩
  step with no_sums_spec as ⟨sums, hs⟩
  rw [h1.n] at hs
  rw [to_slice_val, hl] at e1
  have k := send_spec' (w := .lanes c ⟨(O.draw c.tale.d).2, .replicate g.profile.n.val [], y, z⟩) h1 (by omega)
    (.After r (.Lanes ⟨late, sums, places, b⟩)) U letter.LANES l.deref
    ⟨hr, by simp [hs, RedF], by rw [hl, hs, empty_sums, e, eb]⟩
    ⟨hc, ⟨draw_length .., by simp, hz, hy⟩, hU, fun s m => List.eq_of_mem_replicate m, nofun⟩ (lt_of_sub hU hc.1.1.signers_lt)
    (by rw [lanes_kind.1]; simp [Answered]) (by rwa [deref_val])
  rwa [deref_val, e1, lanes_kind.1] at k
omit X in
theorem put_first_spec (W : Words64) (v : alloc.vec.Vec (U8 × alloc.vec.Vec U8)) (kind : U8) (b : alloc.vec.Vec U8) (h : v.val.length < 2 ^ 62) :
    coordinator.after.put_first v kind b ⦃ u => u.val = (kind, b) :: v.val ⦄ := by
  unfold coordinator.after.put_first
  have M := usize_max W
  simp only [Std.lift, bind_tc_ok]
  step with append_spec as ⟨u, w, hu, _⟩
  · rw [single_val]; simp; omega
  rw [hu, single_val]; rfl
omit X in
theorem light_modify {L : List (List Part)} (h : Light a L) (j : ℕ) (x : Part) (hx : x.1 < 128 ∧ x.2.length < 2 ^ 44) : Light (a + 1) (L.modify j (x :: ·)) := by
  intro l m
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have k := h _ (List.getElem_mem (show i < L.length by simpa using hi))
  rw [List.getElem_modify]
  split
  · exact ⟨by simp; omega, fun y u => (List.mem_cons.1 u).elim (· ▸ hx) (k.2 y)⟩
  · exact ⟨by omega, k.2⟩
theorem firsts_spec (W : Words64) {n U : ℕ} (hU : U < 2 ^ n) (all : alloc.vec.Vec Usize) (hall : nats all.val = rising U) (l : alloc.vec.Vec (alloc.vec.Vec U8))
    (hl : l.val.length = (rising U).length) (f : ∀ x ∈ owned l.val, x.length < 2 ^ 44) (v) (hv : Light a (partsOf v)) (ha : a < 2 ^ 59) (hn : v.val.length = n) :
    coordinator.after.Coordinator.lanes_loop ⟨0#usize, all.len⟩ v all l ⦃ u =>
      partsOf u = ((rising U).zip (owned l.val)).foldl (fun l a => l.modify a.1 ((13, a.2) :: ·)) (partsOf v) ∧ Light (a + 32) (partsOf u) ∧
      u.val.length = n ⦄ := by
  unfold coordinator.after.Coordinator.lanes_loop
  have la : all.val.length = (rising U).length := by simp [← hall]
  have l32 := rising_le U
  refine over_loop ((rising U).zip (owned l.val)) _ (fun k u => partsOf u = k.foldl (fun l a => l.modify a.1 ((13, a.2) :: ·)) (partsOf v) ∧
    Light (a + k.length) (partsOf u) ∧ u.val.length = n) _ _ _ (by simp [owned, la, hl]) ⟨rfl, hv, hn⟩ ?_ ?_
  · rintro k it it' u hk e ⟨h1, h2, h3⟩
    have hk' : k.val < (rising U).length := by simp at hk; omega
    simp only [coordinator.after.Coordinator.lanes_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    obtain ⟨_, e1, lt, -, -⟩ := member_at hall hU k.val (by omega)
    rw [← hj] at e1 lt
    step as ⟨x, back, hx, hb⟩
    step as ⟨y, hy⟩
    rw [vec_clone, bind_tc_ok]
    have lx := (h2 (partsIn x.val) (hx ▸ List.mem_map_of_mem (List.getElem_mem _))).1
    have lk := List.length_take_le' k.val ((rising U).zip (owned l.val))
    step with put_first_spec W x _ y (by simp [partsIn] at lx lk ⊢; omega) as ⟨w, hw⟩
    have ey : (owned l.val)[k.val]'(by simp [owned]; omega) = bytes y.val := by simp [owned, hy]
    have eu : partsOf (back w) = (partsOf u).modify j.val ((13, bytes y.val) :: ·) := by
      rw [hb, partsOf, alloc.vec.Vec.set_val_eq, List.map_set, modify_set _ _ (by simpa using h3 ▸ lt)]
      simp [hw, partsOf, partsIn, lanes_kind.1, hx]
    refine ⟨_, rfl, by rw [List.foldl_concat, ← h1, eu, List.getElem_zip, ey, e1], ?_, by simpa [hb] using h3⟩
    rw [eu, List.length_append]
    exact light_modify h2 _ _ ⟨by simp, f _ (ey ▸ List.getElem_mem _)⟩
  · rintro it it' u e ⟨h1, h2, h3⟩
    simp only [coordinator.after.Coordinator.lanes_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, h2.mono (by simp; omega), h3⟩
theorem lanes_spec (h : St g t B R a none C O []) (ha : a < 2 ^ 55) (hr : IsCourse r c) (hc : HasPassed g c) :
    coordinator.after.Coordinator.lanes C r ⦃ Gave' g t B R (O.lanes g c) ⦄ := by
  unfold coordinator.after.Coordinator.lanes Office.lanes
  have G := h.ground; have z := hc.1.1.sizes; have Q := hr.reads; have sg := Q.signers
  step with torn_spec hr (by omega) as ⟨i, hi⟩
  have none' : ∀ b, blamed b = {} → coordinator.after.Coordinator.lanes_with C r r.story.signers (.new _) b ⦃
      Gave' g t B R (O.lanesWith g c c.tale.signers [] {}) ⦄ := fun b hb =>
    sg ▸ lanes_with_spec h (by omega) hr hc r.story.signers (by rw [sg, Nat.and_self]) _ rfl (.inl rfl) b hb (by simp)
  split
  swap
  · rw [bind_tc_ok, if_neg (by scalar_tac)]
    dsimp only
    step with default_spec as ⟨b, hb⟩
    exact none' b hb
  rw [if_pos (by scalar_tac), bind_assoc]
  refine spec_bind (start_spec h (by omega) r.mu r.story.signers (by rw [sg]; exact hc.1.1.tale.1.signers.1)) fun ⟨x, C1⟩ hx => ?_
  rw [uncurry'_pair, Q.mu, sg] at hx
  rcases x with _ | ⟨r1, entry⟩ <;> rcases e : O.start g c.mu c.tale.signers with _ | y <;> simp only [e] at hx <;> try contradiction
  · subst hx
    simp only [bind_tc_ok]
    step with default_spec as ⟨b, hb⟩
    exact none' b hb
  obtain ⟨k1, k2, k3, h1, k4, k5⟩ := hx
  simp only [bind_tc_ok]
  step with d_spec G hr as ⟨d, hd⟩
  simp only [Std.lift, bind_tc_ok]
  step with draw_spec h1 (by omega) as ⟨late, C2, hl, h2⟩
  rw [to_slice_val, hd] at hl h2
  simp only [ct.open, bind_tc_ok]
  step with members_spec as ⟨all, hall⟩
  step with no_sums_spec as ⟨sums, hs⟩
  rw [h2.n] at hs
  step with showings_spec G hr hc r.story.signers (by rw [sg, Nat.and_self]) late.to_slice (by simp) as ⟨l, e1, f1⟩
  rw [to_slice_val, hl, sg] at e1
  rw [sg] at hall
  have ll : l.val.length = (rising c.tale.signers).length := by simpa [owned, Course.showings] using congrArg List.length e1
  step with firsts_spec G.words hc.1.1.signers_lt all hall l ll f1.2 C2.owed (h2.fields.owed ▸ h2.inv.owed) (by omega)
    (by simpa [← h2.fields.owed] using h2.inv.holders.2.1) as ⟨v, v1, v2, v3⟩
  step with default_spec as ⟨b, hb⟩
  rw [e1, h2.fields.owed] at v1
  have h3 := (h2.owing v v1 (by simpa [← v1] using v3) (v1 ▸ v2) (by omega)).toside k1 k4 (.new _)
  have k := send_spec' (w := .lanes c ⟨(y.1.draw c.tale.d).2, .replicate g.profile.n.val [], [], {}⟩) h3 (by omega)
    (.After r (.Lanes ⟨late, sums, .new _, b⟩)) r.story.signers letter.LIST (Array.make 1#usize [entry]).to_slice
    ⟨hr, by simp [hs, RedF], by rw [hl, hs, empty_sums, hb]; rfl⟩
    ⟨hc, ⟨draw_length .., by simp, by simp, .inl rfl⟩, by rw [sg, Nat.and_self], fun s m => List.eq_of_mem_replicate m, fun _ => rfl⟩
    (sg ▸ hc.1.1.signers_lt) (by rw [lanes_kind.2.1]; simp [Answered]) ⟨.inl (by simp [owned]), by simp [owned, ← bytes_length, k2]; omega⟩
  rw [lanes_kind.2.1, sg, show owned (Array.make 1#usize [entry]).to_slice.val = [y.2.2] by simp [owned, k2]] at k
  exact k

end Refine.FrazilRobust.Proof.Bureau
