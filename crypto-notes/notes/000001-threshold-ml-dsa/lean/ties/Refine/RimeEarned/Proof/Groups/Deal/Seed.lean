import Refine.RimeEarned.Proof.Groups.Deal.Link
import Refine.RimeEarned.Proof.Groups.Deal.Adds
/-! # The seeds, the parts and the link keys of a deal -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Deal Signed
namespace Deal
omit [rime_earned.Ext] in
theorem mapM_opt {α β : Type} (z : β) (f : α → Option β) (l : List α) :
    l.mapM f = if ∀ a ∈ l, (f a).isSome then some (l.map fun a => (f a).getD z) else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.mapM_cons, ih]
    rcases e : f a with _ | b
    · simp [e]
    · by_cases c : ∀ a ∈ l, (f a).isSome
      · rw [if_pos c, if_pos (by simpa [e] using c)]; simp [e]
      · rw [if_neg c, if_neg fun q => c fun a m => q a (by simp [m])]; rfl
theorem draw_spec (N : Usize) (key : Array U8 64#usize) (a : U8) (G : U32) :
    groups.deal.draw N key a G ⦃ r => bytes r.val = draw (bytes key.val) a.val G.val N.val ⦄ := by
  unfold groups.deal.draw
  simp only [lift, bind_tc_ok]
  refine spec_bind (hx_spec _ "deal-draw" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => ?_
  refine spec_bind (h0.part _ (by simp)) fun x1 h1 => spec_bind (h1.part _ (by simp)) fun x2 h2 => ?_
  refine spec_bind (h2.part _ (by simp)) fun x3 h3 => spec_mono (h3.secret N) fun r hr => ?_
  rw [hr, draw, le_one, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, u32_to_le]; rfl
/-- The pair keys of party i. -/
def pairs (key : Bytes) (i j : ℕ) : Bytes := draw key 2 (2 ^ i ||| 2 ^ j) 32
theorem seeded_spec {c} (h : IsClass c ρ) (key : Array U8 64#usize) (i : Usize) (hi : i.val < ρ.N) : groups.deal.seeded c key i
    ⦃ v => HasBody v (seeded ρ (bytes key.val) i.val) (pairs (bytes key.val) i.val) fun _ => 0 ⦄ := by
  have n := h.three.nums
  unfold groups.deal.seeded groups.store.Body.blank groups.copies.Seeds.blank
  simp only [wipe.Wiped.new, bind_assoc, bind_tc_ok]
  refine spec_bind (class_n h) fun n0 h0 => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v lv => spec_bind (class_seeds h) fun n1 h1 => ?_
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun w lw => spec_bind (class_l h) fun l hl => spec_bind (copies _ (fun _ => rfl) _ _) fun s hs => ?_
  refine spec_bind (class_n h) fun n2 h2 => spec_bind (class_h h) fun hh eh => spec_bind (holders_spec h.three n2 hh i h2 eh hi) fun g hg => ?_
  have lg : g.val.length = seeds ρ := by rw [← holding_length h.three hi, ← hg]; simp [nats]
  refine spec_bind (one_shl i (by omega)) fun b hb => spec_bind (draw_spec _ key _ b) fun o ho => ?_
  have l0 : groups.deal.seeded_loop0 ⟨0#usize, g.len⟩ key w g ⦃ r => r.val.map (bytes ·.val) =
      (holding ρ (2 ^ i.val)).map fun G => draw (bytes key.val) 1 G 32 ⦄ := by
    unfold groups.deal.seeded_loop0
    refine spec_mono (fill_list (σ := alloc.vec.Vec (Array U8 32#usize)) (·.val) _
      (fun x u => bytes u.val = draw (bytes key.val) 1 (g.val[x]!).val 32) _ _ w (by simp) (by simp; omega) ?_ ?_) fun r ⟨a1, a2, _⟩ => ?_
    · intro x it it' y _ hx en ly _ _
      have hx : x.val < g.val.length := by simpa using hx
      unfold groups.deal.seeded_loop0.body
      simp only [en, bind_tc_ok, lift, Array.to_slice_mut, whole_index]
      refine spec_bind (vec_write y x (by omega)) fun ⟨a, back⟩ ⟨_, hback⟩ => spec_bind (vec_index g x hx) fun G hG => ?_
      refine spec_bind (draw_spec _ key _ G) fun u hu => spec_bind (copy_into a (arr_bytes hu) (arr_length hu)) fun t ht =>
        (spec_ok _).2 ⟨_, _, hG ▸ ht, hback _, rfl⟩
    · intro it it' y en
      unfold groups.deal.seeded_loop0.body
      simp [en]
    · rw [← hg]
      refine ext_get (by simp [nats]; omega) fun j hj => ?_
      have hj : j < r.val.length := by simpa using hj
      have := a2 j (by simp) (by simp; omega)
      have jg : j < g.val.length := by omega
      simpa [nats, hj, jg] using this
  refine spec_bind l0 fun w1 hw1 => spec_bind (class_n h) fun n3 h3 => ?_
  have l1 : groups.deal.seeded_loop1 ⟨0#usize, n3⟩ key i v ⦃ r => r.val.length = ρ.N ∧
      ∀ j < ρ.N, j ≠ i.val → bytes (r.val[j]!).val = pairs (bytes key.val) i.val j ⦄ := by
    unfold groups.deal.seeded_loop1
    refine index_loop _ (fun k (r : alloc.vec.Vec (Array U8 32#usize)) => r.val.length = ρ.N ∧
      ∀ j < k, j ≠ i.val → bytes (r.val[j]!).val = pairs (bytes key.val) i.val j) _ _ _ _ (by simp) ⟨by omega, by simp⟩ ?_ ?_
    · rintro j it it' y hj en ⟨a1, a2⟩
      unfold groups.deal.seeded_loop1.body
      simp only [en, bind_tc_ok, lift, Array.to_slice_mut, whole_index]
      show (if (j != i) = true then _ else _) ⦃ _ ⦄
      split_ifs with c
      · refine spec_bind (vec_write y j (by omega)) fun ⟨a, back⟩ ⟨_, hback⟩ => spec_bind (one_shl i (by omega)) fun b1 e1 => ?_
        refine spec_bind (one_shl j (by omega)) fun b2 e2 => spec_bind (draw_spec _ key _ _) fun u hu => ?_
        refine spec_bind (copy_into a (arr_bytes hu) (arr_length hu)) fun t ht => (spec_ok _).2 ⟨_, rfl, by simpa [hback] using a1, fun l hl ne => ?_⟩
        rw [hback, get_set _ _ _ _ (by omega)]
        split_ifs with q
        · rw [ht, UScalar.val_or, e1, e2, q]; rfl
        · exact a2 l (by omega) ne
      · have c : j.val = i.val := by simpa [UScalar.eq_equiv] using c
        exact (spec_ok _).2 ⟨_, rfl, a1, fun l hl ne => a2 l (by omega) ne⟩
    · rintro it it' y en a
      unfold groups.deal.seeded_loop1.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h3 ▸ a⟩
  refine spec_bind l1 fun w2 hw2 => (spec_ok _).2 ⟨hw2, by rw [ho, hb]; rfl, hw1, ⟨by simp [hs, hl], fun p hp => ?_⟩, fun _ _ => by norm_num⟩
  have := cell_replicate 0#u32 7 p hp
  rw [← hl, ← hs] at this
  exact congrArg (fun u : U32 => (u.val : ℤ)) this
theorem add_part_spec {x i k} {b : groups.store.Body} (h : Knows x i b.seeds k) (key : Array U8 64#usize) (s : Slice SignedPoly) {y B}
    (hs : Holds 15 s.val y) (hy : Within 3840 B y) (hB : B ≤ 2 ^ 21) : groups.deal.add_part x key i b s ⦃ good r =>
      let z := k.part (draw (bytes key.val) 3 (2 ^ k.i) 64)
      (good = true ↔ z.isSome) ∧ Holds 15 r.val (y + z.getD 0) ∧ Within 3840 (B + 2 ^ 15) (y + z.getD 0) ⦄ := by
  have := @usize_big
  have n := h.source.cls.three.nums
  have := h.party
  have ls : s.val.length = 15 := hs.1
  unfold groups.deal.add_part
  refine spec_bind (one_shl i (by omega)) fun b1 e1 => spec_bind (draw_spec _ key _ b1) fun w hw => spec_bind (part_call h w) fun o ho => ?_
  rw [hw, e1, h.party.1] at ho
  generalize hz : k.part _ = z at ho
  have hz : k.part (draw (bytes key.val) 3 (2 ^ k.i) 64) = z := hz
  simp only [hz]
  rcases ho with @⟨v, z, h1, h2⟩ | _
  swap
  · exact (spec_ok _).2 ⟨by simp, by simpa using hs, fun p hp => by have := hy p hp; simp; omega⟩
  have lv : v.val.length = 15 := h1.1
  step as ⟨e, he⟩
  have he : e.val = 3840 := by simpa [ls] using he
  have run : groups.deal.add_part_loop ⟨0#usize, e⟩ s v ⦃ r => Holds 15 r.val (y + z) ⦄ := by
    unfold groups.deal.add_part_loop
    refine grid_loop (σ := Slice SignedPoly × alloc.vec.Vec SignedPoly) (·.1.val) _ (fun p (u : I32) => u.val = y p + z p)
      (fun _ t => t.2 = v) _ _ _ (by rw [he, ls]) rfl ?_ ?_
    · rintro p it it' ⟨t, v'⟩ hp en hl hc hv
      dsimp only at hl hc hv
      have a1 : (cell s.val p.val).val = y p.val := hs.2 _ (by omega)
      have b1 : (cell v.val p.val).val = z p.val := h1.2 _ (by omega)
      have := abs_le.1 (hy p.val (by omega))
      have := abs_le.1 (h2 p.val (by omega))
      unfold groups.deal.add_part_loop.body
      simp only [en, bind_tc_ok, lift, hv]
      step as ⟨i1, g1⟩; step as ⟨i2, g2⟩
      refine read_cell t p i1 i2 g1 g2 (by omega) ?_
      step as ⟨i3, g3⟩
      refine spec_bind (vec_index v i3 (by omega)) fun a ha => ?_
      step as ⟨i4, g4⟩
      refine spec_bind (array_index a i4 (by show _ < 256; omega)) fun i5 g5 => ?_
      have g5 : i5.val = z p.val := by rw [← b1, g5, ha, g3, g4]; rfl
      step as ⟨i7, g7⟩; step as ⟨i8, g8⟩
      step as ⟨a2, back, ha2, hback⟩
      step as ⟨a3, ha3⟩
      refine ⟨(back a3, v), _, i8, ?_, g8, by rw [hback, ha3, ha2, Slice.set_val_eq, ← g7, getElem!_pos], rfl, rfl⟩
      rw [add32 _ _ (by rw [hc, a1, g5, abs_lt]; omega), hc, a1, g5]
    · rintro it it' ⟨t, v'⟩ en hl a1 -
      unfold groups.deal.add_part_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hl.trans ls, fun p hp => a1 p (by omega)⟩
  refine spec_bind run fun r hr => (spec_ok _).2 ⟨by simp, hr, fun p hp => ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (hy p hp) (h2 p hp))
variable {x : groups.describe.Description} {d : Description}
theorem true_ask_spec (C : Laws φ) (h : IsDesc x d) (i : Usize) (hi : i.val < d.ρ.N) (b : Slice U8) :
    groups.deal.true_ask x i b ⦃ r => r = true ↔ d.TrueAsk φ i.val (bytes b.val) ⦄ := by
  have := @usize_big
  have ke := kem_val; have := signature_val
  have n := h.cls.three.nums
  unfold groups.deal.true_ask Description.TrueAsk
  step as ⟨e, he⟩
  split_ifs with c
  swap
  · refine (spec_ok _).2 ⟨nofun, fun q => (c ?_).elim⟩
    simpa [UScalar.eq_equiv, he, ke, signature_val] using q.1
  have c : (bytes b.val).length = 1568 + 4627 := by simpa [UScalar.eq_equiv, he, ke, signature_val] using c
  refine spec_bind (slice_to rfl _ (by omega)) fun s hs => ?_
  rw [ke] at hs
  refine spec_bind (C.valid s (by show s.val.length = _; rw [length_of hs, List.length_take]; omega)) fun v hv => ?_
  rw [hs] at hv
  split_ifs with g
  swap
  · exact (spec_ok _).2 ⟨nofun, fun q => (g (hv ▸ q.2.1)).elim⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (identity_spec h i hi) fun s1 e1 => spec_bind (slice_to rfl _ (by omega)) fun s2 e2 => ?_
  refine spec_bind (asked_spec C h.did i (by omega) e2 (by rw [List.length_take]; omega)) fun a ha => ?_
  refine spec_bind (slice_from rfl _ (by omega)) fun s4 e4 => spec_mono (C.verify _ _ _ _) fun r hr => ?_
  rw [hr, e1, context_bytes, Array.val_to_slice, ha, e4, ke, and_iff_right c, and_iff_right (hv ▸ g)]
theorem link_keys_spec (C : Laws φ) (h : IsDesc x d) (asks : Slice (alloc.vec.Vec U8)) (hl : asks.val.length = d.ρ.N) :
    groups.deal.link_keys x asks ⦃ (Gives (fun r _ => owned r.val = (owned asks.val).map (·.take 1568)) ·
      (need (∀ i < d.ρ.N, d.TrueAsk φ i (owned asks.val)[i]!) .malformed)) ⦄ := by
  have := @usize_big
  have ke := kem_val
  have n := h.cls.three.nums
  have run : groups.deal.link_keys_loop ⟨0#usize, asks.len⟩ x asks (alloc.vec.Vec.new _) true ⦃ r good =>
      (good = true ↔ ∀ i < d.ρ.N, d.TrueAsk φ i (owned asks.val)[i]!) ∧ (good = true → owned r.val = (owned asks.val).map (·.take 1568)) ⦄ := by
    unfold groups.deal.link_keys_loop
    refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8) × Bool) => (z.2 = true ↔ ∀ i < k, d.TrueAsk φ i (owned asks.val)[i]!) ∧
      (z.2 = true → owned z.1.val = ((owned asks.val).take k).map (·.take 1568))) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
    · rintro i it it' ⟨o, good⟩ hi en ⟨a1, a2⟩
      have hi : i.val < d.ρ.N := by simpa [hl] using hi
      have at' : bytes (asks.val[i.val]!).val = (owned asks.val)[i.val]! := by rw [getElem!_pos _ _ (by omega), owned_get]
      dsimp only at a1 a2
      unfold groups.deal.link_keys_loop.body
      simp only [en, bind_tc_ok]
      have test : (if good = true then (do let v ← Slice.index_usize asks i; groups.deal.true_ask x i v.deref) else ok false)
          ⦃ g => g = true ↔ good = true ∧ d.TrueAsk φ i.val (owned asks.val)[i.val]! ⦄ := by
        split_ifs with c
        · exact spec_bind (slice_index asks i (by omega)) fun v hv => spec_mono (true_ask_spec C h i hi _) fun g hg => by
            rw [hg, deref_val, hv, at', and_iff_right c]
        · simp [c]
      refine spec_bind test fun g hg => ?_
      have next : g = true ↔ ∀ j < i.val + 1, d.TrueAsk φ j (owned asks.val)[j]! := by
        rw [hg, a1, Nat.forall_lt_succ_right]
      split_ifs with c
      · obtain ⟨c1, c2⟩ := hg.1 c
        have lo : o.val.length = i.val := by
          have := congrArg List.length (a2 c1)
          simp [owned] at this; omega
        refine spec_bind (slice_index asks i (by omega)) fun v hv => ?_
        have lv : v.val.length = 1568 + 4627 := by rw [← c2.1, ← at', hv, bytes_length]
        step as ⟨s, hs, _⟩
        step as ⟨w, hw⟩
        step as ⟨o', ho⟩
        refine ⟨_, rfl, by simpa using next.1 c, fun _ => ?_⟩
        rw [ho, take_succ_get _ _ (by simp [owned]; omega), List.map_append, ← a2 c1, ← at', ← hv]
        simp [owned, hw, hs, ke, bytes_take]
      · exact (spec_ok _).2 ⟨_, rfl, ⟨nofun, fun q => (c (next.2 q)).elim⟩, nofun⟩
    · rintro it it' ⟨o, good⟩ en ⟨a1, a2⟩
      unfold groups.deal.link_keys_loop.body
      simp only [en, bind_tc_ok]
      rw [List.take_of_length_le (by simp [owned])] at a2
      exact (spec_ok _).2 ⟨_, rfl, by simpa [hl] using a1, a2⟩
  unfold groups.deal.link_keys
  refine spec_bind run fun ⟨r, good⟩ ⟨a1, a2⟩ => ?_
  exact gate_last a1 rfl fun q => a2 (a1.2 q)
end Deal
end Refine.RimeEarned.Groups
