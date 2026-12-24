import Refine.MoulinBlock.Proof.Program.Place
import Refine.MoulinBlock.Proof.Program.Access
/-! # src/placement.rs: the slots of rows and of copies -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Pl
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout _root_.Block.Joined.Placing
variable {k : Kind}

/-- The sites that hold a value. -/
def Real (k : Kind) : Site → Prop
  | .row r u j => r.Uses k ∧ k.c * u < r.size ∧ (j < 3 ∨ j < 3 + k.c ∧ k.c * u + (j - 3) < r.size)
  | s => s.Ok k
theorem Real.ok {s : Site} (h : Real k s) : s.Ok k := by
  cases s with
  | row r u j => obtain ⟨a, b, c⟩ := h; exact ⟨a, b, by omega, fun _ => by have := c_cases k; omega⟩
  | _ => exact h
theorem busy_iff (a : ℕ) : ¬ k.Empty a ↔ ∃ s, Real k s ∧ s.at k = a := by
  constructor
  · intro h
    obtain ⟨x, hx, e⟩ : ∃ x, x.Uses k ∧ k.fixed x = some a := by
      by_contra c; exact h fun x hx e => c ⟨x, hx, e⟩
    rw [fixed_eq] at e
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨s, ?_, rfl⟩
    have ok := site_ok hx hs
    rcases x with (_ | _ | _ | _ | _ | _) | _ | (⟨r, u, l⟩ | ⟨r, i⟩ | _ | _ | _ | _ | _ | _) | _ <;> cases hs <;> try exact ok
    · exact ⟨ok.1, ok.2.1, .inl l.isLt⟩
    · exact ⟨ok.1, ok.2.1, .inr ⟨ok.2.2.1, by rw [Nat.add_sub_cancel_left, Nat.div_add_mod]; exact i.isLt⟩⟩
  · rintro ⟨s, hs, rfl⟩
    cases s with
    | row r u j => exact has_row hs.1 hs.2.1 hs.2.2
    | twin t side => exact has_twin hs.1 hs.2
    | copy γ σ x =>
      obtain ⟨b, h1, h2, h3⟩ := hs
      exact fun c => c (.mask (.copy ⟨γ, h3⟩ ⟨σ, h1⟩ ⟨x, h2⟩)) b rfl
/-- The vector marks the slots of the real sites in N. -/
def Took (k : Kind) (t : placement.Taken) (N : Site → Prop) : Prop := Tk t fun a => ∃ s, Real k s ∧ N s ∧ s.at k = a
theorem Took.congr {t} {N N' : Site → Prop} (h : Took k t N) (e : ∀ s, Real k s → (N s ↔ N' s)) : Took k t N' :=
  Tk.congr h fun _ => exists_congr fun s => and_congr_right fun hs => and_congr_left' (e s hs)
theorem at_small (hk : k = .block) {s : Site} (hs : Real k s) : s.at k < 16384 * 656 := by
  have := at_below hs.ok; have := sizes hk; omega
theorem take_site (hk : k = .block) {t} {N : Site → Prop} (h : Took k t N) {s : Site} (hs : Real k s) (new : ¬ N s) {a : Usize}
    (ha : a.val = s.at k) : placement.Taken.take t a ⦃ t' => Took k t' fun x => N x ∨ x = s ⦄ := by
  refine spec_mono (take_spec h ?_ (by have := at_small hk hs; omega)) fun t' h' => h'.congr fun x => ?_
  · rintro ⟨s', h1, h2, e⟩
    exact new (at_injective h1.ok hs.ok (e.trans ha) ▸ h2)
  · constructor
    · rintro (⟨s', h1, h2, e⟩ | rfl)
      exacts [⟨s', h1, .inl h2, e⟩, ⟨s, hs, .inr rfl, ha.symm⟩]
    · rintro ⟨s', h1, h2 | rfl, e⟩
      exacts [.inl ⟨s', h1, h2, e⟩, .inr (e.symm.trans ha.symm)]

section Rows
variable [moulin_unaided.Ext] (hk : k = .block) {S : mac.Placed} {n w : ℕ} {ρ : ℕ → RowId} (h : Sited k S n w ρ) {r i : Usize}
  (hr : r.val < n) (hi : i.val < w) {t : placement.Taken} {N : Site → Prop} (ht : Took k t N)
include hk h hr
section
include hi ht
theorem take_keys (body : Span × placement.Taken → Result (ControlFlow (Span × placement.Taken) placement.Taken))
    (hb : ∀ it t, body (it, t) = placement.take_rows_loop0_loop0_loop0.body S r i it t)
    (new : ∀ l < 3, ¬ N (.row (ρ r) (i / k.c) l)) :
    loop body (⟨0#usize, mac.KEYS⟩, t) ⦃ t' => Took k t' fun x => N x ∨ ∃ l < 3, x = .row (ρ r) (i / k.c) l ⦄ := by
  obtain ⟨us, sz⟩ := h.uses r hr
  have lt : k.c * (i.val / k.c) < (ρ r).size := (Nat.mul_div_le _ _).trans_lt (sz ▸ hi)
  refine index_loop _ (fun l t' => Took k t' fun x => N x ∨ ∃ l' < l, x = .row (ρ r) (i / k.c) l') _ _ _ _ (by simp)
    (ht.congr (by simp)) ?_ ?_
  · intro l it it' u hl e hu
    rw [keys_val] at hl
    simp only [hb, placement.take_rows_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (key_beside_spec hk h hr hi hl) fun a ha => spec_bind (to_usize a) fun a' ha' => ?_
    refine spec_bind (take_site hk hu (s := .row (ρ r) (i / k.c) l) ⟨us, lt, .inl hl⟩ ?_ ?_) fun u' hu' =>
      (spec_ok _).2 ⟨_, rfl, hu'.congr fun x _ => ?_⟩
    · rintro (c | ⟨l', h1, c⟩)
      exacts [new l hl c, by cases c; omega]
    · rw [ha', ha]
      show k.atPlace (k.rowAt (ρ r) (i / k.c % (ρ r).size)) l = _
      rw [Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (sz ▸ hi))]; rfl
    · constructor
      · rintro ((c | ⟨l', h1, c⟩) | c)
        exacts [.inl c, .inr ⟨l', by omega, c⟩, .inr ⟨l, by omega, c⟩]
      · rintro (c | ⟨l', h1, c⟩)
        · exact .inl (.inl c)
        · by_cases e : l' = l.val
          exacts [.inr (e ▸ c), .inl (.inr ⟨l', by omega, c⟩)]
  · intro it it' u e hu
    simp only [hb, placement.take_rows_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, keys_val ▸ hu⟩
end
/-- The sites of row ρ that the masks below i bring. -/
def Before (k : Kind) (ρ : RowId) (i : ℕ) (x : Site) : Prop :=
  ∃ u j, x = .row ρ u j ∧ (j < 3 ∧ k.c * u < i ∨ 3 ≤ j ∧ j < 3 + k.c ∧ k.c * u + (j - 3) < i)
include ht in
theorem take_row {m : Usize} (hm : m.val = w) (new : ∀ u j, ¬ N (.row (ρ r) u j)) :
    placement.take_rows_loop0_loop0 ⟨0#usize, m⟩ t S r ⦃ t' => Took k t' fun x => N x ∨ ∃ u j, x = .row (ρ r) u j ⦄ := by
  obtain ⟨us, sz⟩ := h.uses r hr
  have c := c_cases k
  unfold placement.take_rows_loop0_loop0
  refine index_loop _ (fun i t' => Took k t' fun x => N x ∨ Before k (ρ r) i x) _ _ _ _ (by simp)
    (ht.congr (by simp [Before])) ?_ ?_
  · intro i it it' u hi e hu
    rw [hm] at hi
    have d := Nat.div_add_mod i k.c
    have dm := Nat.mod_lt i (show 0 < k.c by omega)
    simp only [placement.take_rows_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (mask_spec hk h hr hi) fun a ha => spec_bind (to_usize a) fun a' ha' => ?_
    refine spec_bind (take_site hk hu (s := .row (ρ r) (i / k.c) (3 + i % k.c)) ⟨us, by omega, .inr (by omega)⟩ ?_ ?_) fun u' hu' => ?_
    · rintro (c | ⟨_, _, c, d⟩)
      exacts [new _ _ c, by cases c; omega]
    · rw [ha', ha]
      show k.atPlace (k.rowAt (ρ r) (i % (ρ r).size / k.c)) (3 + i % (ρ r).size % k.c) = _
      rw [Nat.mod_eq_of_lt (sz ▸ hi)]; rfl
    have fresh (z : i.val % k.c = 0) : ∀ l < 3, ¬ ((N (.row (ρ r) (i / k.c) l) ∨ Before k (ρ r) i (.row (ρ r) (i / k.c) l)) ∨
        Site.row (ρ r) (i / k.c) l = .row (ρ r) (i / k.c) (3 + i % k.c)) := by
      rintro l hl ((c | ⟨_, _, c, d⟩) | c)
      exacts [new _ _ c, by cases c; omega, by cases c; omega]
    have next (K : Prop) (hK : K ↔ i.val % k.c = 0) (x : Site) :
        ((N x ∨ Before k (ρ r) i x) ∨ x = .row (ρ r) (i / k.c) (3 + i % k.c)) ∨ (K ∧ ∃ l < 3, x = .row (ρ r) (i / k.c) l) ↔
          N x ∨ Before k (ρ r) (i + 1) x := by
      constructor
      · rintro (((c | ⟨u, j, rfl, d⟩) | rfl) | ⟨z, l, hl, rfl⟩)
        exacts [.inl c, .inr ⟨u, j, rfl, by omega⟩, .inr ⟨_, _, rfl, by omega⟩, .inr ⟨_, _, rfl, by omega⟩]
      · rintro (c' | ⟨u, j, rfl, d'⟩)
        · exact .inl (.inl (.inl c'))
        by_cases b : j < 3 ∧ k.c * u < i ∨ 3 ≤ j ∧ j < 3 + k.c ∧ k.c * u + (j - 3) < i
        · exact .inl (.inl (.inr ⟨u, j, rfl, b⟩))
        have := step_cases c d' b
        obtain ⟨rfl, ⟨a, b⟩ | rfl⟩ := this
        exacts [.inr ⟨hK.2 b, j, a, rfl⟩, .inl (.inr rfl)]
    refine ite_spec (fun z => ?_) fun z => ?_
    · have z : i.val % k.c = 0 := by rw [z]; simp
      refine spec_bind (take_keys hk h hr hi hu' _ (fun _ _ => rfl) (fresh z)) fun v hv => (spec_ok _).2 ⟨_, rfl, hv.congr fun x _ => ?_⟩
      simpa using next True (by simpa using z) x
    have pos : 0 < i.val := by have : i.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e); omega
    refine spec_bind (place_spec hk h hr hi) fun p hp => ?_
    refine spec_bind (sub_is (n := i - 1) (by simp; omega)) fun i' hi' => ?_
    refine spec_bind (place_spec hk h hr (by omega)) fun p' hp' => ?_
    have same : p = p' ↔ i.val % k.c ≠ 0 := by
      rw [UScalar.eq_equiv, hp, hp', hi']
      constructor
      · exact fun e => (same_place c pos).1 (row_inj us (by omega) us ((Nat.mul_div_le _ _).trans_lt (by omega)) e).2
      · exact fun e => by rw [(same_place c pos).2 e]
    refine ite_spec (fun z => ?_) fun z => ?_
    · have z : i.val % k.c = 0 := by by_contra y; simp [same.2 y] at z
      refine spec_bind (take_keys hk h hr hi hu' _ (fun _ _ => rfl) (fresh z)) fun v hv => (spec_ok _).2 ⟨_, rfl, hv.congr fun x _ => ?_⟩
      simpa using next True (by simpa using z) x
    · have z : i.val % k.c ≠ 0 := same.1 (UScalar.eq_of_val_eq (by simpa using z))
      exact (spec_ok _).2 ⟨_, rfl, hu'.congr fun x _ => by simpa using next False (by simpa using z) x⟩
  · intro it it' u e hu
    simp only [placement.take_rows_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hu.congr fun x hx => or_congr_right ⟨fun ⟨u, j, c, _⟩ => ⟨u, j, c⟩, ?_⟩⟩
    rintro ⟨u, j, rfl⟩
    obtain ⟨-, a, b⟩ := hx
    exact ⟨u, j, rfl, by omega⟩
omit hr
include ht in
theorem take_rows_spec (new : ∀ r < n, ∀ u j, ¬ N (.row (ρ r) u j)) :
    placement.take_rows t S ⦃ t' => Took k t' fun x => N x ∨ ∃ r < n, ∃ u j, x = .row (ρ r) u j ⦄ := by
  unfold placement.take_rows mac.Placed.impl.rows placement.take_rows_loop0
  rw [bind_tc_ok]
  refine index_loop _ (fun r t' => Took k t' fun x => N x ∨ ∃ r' < r, ∃ u j, x = .row (ρ r') u j) _ _ _ _ (by simp)
    (ht.congr (by simp)) ?_ ?_
  · intro r it it' u hr e hu
    rw [h.rows] at hr
    simp only [placement.take_rows_loop0.body, e, bind_tc_ok]
    refine spec_bind (of_eq (a := S.masks) rfl) fun m hm => ?_
    refine spec_bind (take_row hk h hr hu (hm ▸ h.masks) ?_) fun v hv => (spec_ok _).2 ⟨_, rfl, hv.congr fun x _ => ?_⟩
    · rintro a b (c | ⟨r', h1, _, _, c⟩)
      · exact new r hr a b c
      · have := h.apart r hr r' (by omega) (Site.row.inj c).1; omega
    · constructor
      · rintro ((c | ⟨r', h1, c⟩) | c)
        exacts [.inl c, .inr ⟨r', by omega, c⟩, .inr ⟨r, by omega, c⟩]
      · rintro (c | ⟨r', h1, c⟩)
        · exact .inl (.inl c)
        · by_cases e : r' = r.val
          exacts [.inr (e ▸ c), .inl (.inr ⟨r', by omega, c⟩)]
  · intro it it' u e hu
    simp only [placement.take_rows_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.rows ▸ hu⟩
end Rows
theorem take_sets [moulin_unaided.Ext] (hk : k = .block) {l : alloc.vec.Vec mac.Placed} (h : Sites k (954) l.val) :
    placement.Placement.new_loop0 ⟨0#usize, l.len⟩ l (alloc.vec.Vec.new Bool) ⦃ t => Took k t fun x => ∃ r u j, x = .row r u j ⦄ := by
  have hl : l.len.val = 954 := by simpa using h.1
  unfold placement.Placement.new_loop0
  refine index_loop _ (fun s t => Took k t fun x => ∃ r u j, x = .row r u j ∧ (setNo r).1 < s) _ _ _ _ (by simp)
    (Tk.none.congr (by simp)) ?_ ?_
  · intro s it it' t hs e ht
    rw [hl] at hs
    simp only [placement.Placement.new_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ (h.1 ▸ hs)) fun P hP => ?_
    refine spec_bind (take_rows_spec hk (hP ▸ (h.2 s hs).1) ht ?_) fun v hv => (spec_ok _).2 ⟨_, rfl, hv.congr fun x hx => ?_⟩
    · rintro r - u j ⟨_, _, _, c, d⟩
      cases c; rw [setNo_at hs] at d; omega
    · constructor
      · rintro (⟨r, u, j, c, d⟩ | ⟨r, -, u, j, c⟩)
        exacts [⟨r, u, j, c, by omega⟩, ⟨_, u, j, c, by rw [setNo_at hs]; omega⟩]
      · rintro ⟨r, u, j, rfl, d⟩
        by_cases c : (setNo r).1 = s.val
        · obtain ⟨-, a, b⟩ := row_in_set hk hx.1
          rw [c] at a b
          exact .inr ⟨_, a, u, j, by rw [b]⟩
        · exact .inl ⟨r, u, j, rfl, by omega⟩
  · intro it it' t e ht
    simp only [placement.Placement.new_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ht.congr fun x hx => ⟨fun ⟨r, u, j, c, _⟩ => ⟨r, u, j, c⟩, ?_⟩⟩
    rintro ⟨r, u, j, rfl⟩
    exact ⟨r, u, j, rfl, hl ▸ (row_in_set hk hx.1).1⟩

/-! ## Copies -/
/-- The mask that a slot of the copies serves. -/
def maskOfSpot (x : ℕ) : ℕ := 3 * (x % 16384 % 1363) + x / 16384 % 3
def spotOfMask (an : ℕ) : ℕ := copySpot (an / 2816) (an % 2816)
theorem copySpot_lt {a n : ℕ} (ha : a < 238) (hn : n < 2816) : copySpot a n < 16384 * 12 := by unfold copySpot; omega
theorem mask_spot (an : ℕ) : maskOfSpot (spotOfMask an) = an % 2816 := by
  have := Nat.mod_lt an (show 0 < 2816 by decide); have := Nat.mod_lt (an / 2816 + 3) (show 0 < 12 by decide)
  unfold maskOfSpot spotOfMask copySpot
  generalize an % 2816 = n at *; generalize (an / 2816 + 3) % 12 = s at *; generalize (an / 2816 + 3) / 12 / 6 = g
  have low : 1363 * s + n / 3 < 16384 := by omega
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt low, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (show n / 3 < 1363 by omega),
    Nat.mul_add_div (by decide), Nat.div_eq_of_lt low]
  omega
variable [moulin_unaided.Ext]
theorem copy_iff (hk : k = .block) (x : ℕ) : (copyAt k x).elim U32.max (·.2.2.val) =
    if ∃ an < 238 * 2816, spotOfMask an = x then maskOfSpot x else U32.max := by
  split_ifs with c
  · obtain ⟨an, lt, rfl⟩ := c
    rw [mask_spot, spotOfMask, copyAt_spot hk (by omega) (Nat.mod_lt _ (by decide))]
    exact Nat.mod_mod _ _
  · rcases e : copyAt k x with _ | ⟨γ, σ, y⟩
    · rfl
    obtain ⟨-, h⟩ := copyAt_some e
    have := γ.2; have := σ.2; have := y.2
    obtain ⟨a, ha, a1, a2⟩ : ∃ a < 238, (a + 3) / 12 / 6 = γ.val ∧ (a + 3) % 12 = σ.val :=
      ⟨72 * γ.val + 12 + σ.val - 3, by omega, by omega, by omega⟩
    refine absurd ⟨2816 * a + y.val, by omega, ?_⟩ c
    rw [← h, spotOfMask, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt y.isLt, show (2816 * a + y.val) / 2816 = a by omega, copySpot, a1, a2]
theorem met_spec (hk : k = .block) {l : Slice mac.Placed} (h : Sites k 954 l.val) {n g c : Usize}
    (hn : n.val = 238) (hg : g.val = 6) (hc : c.val = 12) : placement.met l n g c ⦃ m =>
      nats m.val = (List.range (16384 * 12)).map fun a => (copyAt k a).elim U32.max (·.2.2.val) ⦄ := by
  unfold placement.met
  refine spec_bind (mul_is (n := 16384 * 12) (by rw [slots_val, hc]) (by decide)) fun c hc => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun m hm => ?_
  refine spec_bind (mul_is (n := 238 * 2816) (by rw [hn, coordinates_val]) (by omega)) fun b hb => ?_
  unfold placement.met_loop
  refine index_loop _ (fun i (m : alloc.vec.Vec U32) => nats m.val = (List.range (16384 * 12)).map fun x =>
    if ∃ an < i, spotOfMask an = x then maskOfSpot x else U32.max) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine nats_of (by rw [hm.1, List.length_replicate, hc]) fun x hx => ?_
    rw [hm.1, getElem!_pos _ _ (by rwa [List.length_replicate, hc]), List.getElem_replicate, unmet_val]; simp
  · intro an it it' m hi e h1
    rw [hb] at hi
    have ha : an.val / 2816 < 238 := by omega
    have lt : 1 + 3 * (an.val / 2816) < 954 := by omega
    simp only [placement.met_loop.body, e, bind_tc_ok]
    refine spec_bind (div_is coordinates_val (by decide)) fun a ea => spec_bind (rem_is coordinates_val (by decide)) fun x ex => ?_
    refine spec_bind (mul_is (n := 3 * (an / 2816)) (by rw [ea]; rfl) (by omega)) fun s es => ?_
    refine spec_bind (add_is (n := 1 + 3 * (an / 2816)) (by rw [es]; rfl) (by omega)) fun s' es' => ?_
    refine spec_bind (slice_at l (by rw [h.1, es']; exact lt)) fun P hP => ?_
    have site := (h.2 _ lt).1
    rw [show setAt (1 + 3 * (an.val / 2816)) = _ from at_try ha (j := 0) (by decide), ← es', ← hP] at site
    refine spec_bind (copy_slot_spec hk ha site hg (by omega)) fun y ey => ?_
    replace ey : y.val = spotOfMask an := by rw [ey, ex]; rfl
    have ylt : y.val < 16384 * 12 := ey ▸ copySpot_lt ha (Nat.mod_lt _ (by decide))
    refine spec_bind (nats_vec_at h1 ylt) fun old eold => ?_
    refine spec_bind (Pₘ := fun r => r = it') (ite_spec (fun _ => (spec_ok _).2 rfl) fun c => ?_) ?_
    · refine spec_bind (nats_vec_at h1 ylt) fun old' eold' => spec_bind (to_u32 (by omega)) fun w ew => ?_
      refine spec_bind (assert_ok (UScalar.eq_of_val_eq ?_)) fun _ _ => (spec_ok _).2 rfl
      split_ifs at eold eold'
      · rw [eold', ew, ey, mask_spot, ex]
      · exact absurd (UScalar.eq_of_val_eq (eold.trans unmet_val.symm)) c
    rintro _ rfl
    refine spec_bind (vec_put m (nats_len h1 ▸ ylt)) ?_
    rintro ⟨_, back⟩ hb
    refine spec_bind (to_u32 (by omega)) fun w ew => (spec_ok _).2 ⟨_, rfl, ?_⟩
    refine nats_of (by rw [hb, List.length_set, nats_len h1]) fun x' hx => ?_
    rw [hb, bang_set (nats_len h1 ▸ ylt)]
    by_cases c : x' = y.val
    · rw [if_pos c, if_pos ⟨an, by omega, by omega⟩, c, ey, mask_spot, ew, ex]
    · rw [if_neg c, nats_at h1 hx]
      refine if_congr (exists_congr fun a' => ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩) rfl rfl
      have : a' ≠ an.val := fun e => c (by rw [ey, ← e, h.2])
      omega
  · intro it it' m e h1
    simp only [placement.met_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, nats_congr h1 fun x _ => by rw [copy_iff hk, hb]⟩
omit [moulin_unaided.Ext] in
theorem take_copies_spec (hk : k = .block) {t} (ht : Took k t fun x => ∃ r u j, x = .row r u j) {m : Slice U32}
    (hm : nats m.val = (List.range (16384 * 12)).map fun a => (copyAt k a).elim U32.max (·.2.2.val)) {c : Usize} (hc : c.val = k.copies) :
    placement.take_copies t m c ⦃ r => (r.1.val.length = 16384 * 12 ∧ ∀ a < 16384 * 12, (copyAt k a).isSome →
      r.1.val[a]!.val = ((List.range a).filterMap (copyAt k)).length) ∧ Took k r.2 fun x => ∀ t side, x ≠ .twin t side ⦄ := by
  have z := sizes hk
  have hl : m.len.val = 16384 * 12 := by simpa using nats_len hm
  unfold placement.take_copies
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  unfold placement.take_copies_loop
  refine index_loop _ (fun i (x : placement.Taken × alloc.vec.Vec U32 × U32) =>
    Took k x.1 (fun s => (∃ r u j, s = .row r u j) ∨ ∃ γ σ y, s = .copy γ σ y ∧ s.at k < 16384 * k.copies + i) ∧
    x.2.1.val.length = 16384 * 12 ∧ (∀ a < i, (copyAt k a).isSome → x.2.1.val[a]!.val = ((List.range a).filterMap (copyAt k)).length) ∧
    x.2.2.val = ((List.range i).filterMap (copyAt k)).length) _ _ _ _ (by simp)
    ⟨ht.congr fun s _ => ⟨.inl, ?_⟩, by rw [hv.1, List.length_replicate, hl], by simp, rfl⟩ ?_ ?_
  · rintro (h | ⟨γ, σ, y, rfl, h⟩)
    exacts [h, by simp only [Site.at] at h; simp at h; omega]
  · rintro a it it' ⟨u, num, n⟩ ha e ⟨a1, a2, a3, a4⟩
    rw [hl] at ha
    dsimp only at a1 a2 a3 a4
    have le : n.val ≤ a.val := a4 ▸ (List.length_filterMap_le _ _).trans (by simp)
    simp only [placement.take_copies_loop.body, e, bind_tc_ok]
    refine spec_bind (nats_slice_at hm ha) fun x ex => ?_
    have real {γ σ y : ℕ} (h : Real k (.copy γ σ y)) (e : Site.at k (.copy γ σ y) = 16384 * k.copies + a) : (copyAt k a).isSome := by
      obtain ⟨-, h1, h2, h3⟩ := h
      rw [copyAt_eq hk (γ := ⟨γ, h3⟩) (σ := ⟨σ, h1⟩) (x := ⟨y, h2⟩) (by simp only [Site.at] at e ⊢; omega)]
      rfl
    refine ite_spec (fun c' => ?_) fun c' => ?_
    · obtain ⟨y, hy⟩ : ∃ y, copyAt k a = some y := by
        rcases e : copyAt k a with _ | y
        · rw [e] at ex; exact absurd (UScalar.eq_of_val_eq (ex.trans unmet_val.symm)) (by simpa using c')
        · exact ⟨y, rfl⟩
      obtain ⟨us, at'⟩ := copyAt_some hy
      have sat : Site.at k (.copy y.1 y.2.1 y.2.2) = 16384 * k.copies + a := by simp only [Site.at]; omega
      refine spec_bind (mul_is (n := 16384 * k.copies) (by rw [hc, slots_val]) (by omega)) fun b eb => ?_
      refine spec_bind (add_is (n := 16384 * k.copies + a) (by rw [eb]) (by omega)) fun b' eb' => ?_
      refine spec_bind (take_site hk a1 (s := .copy y.1 y.2.1 y.2.2) (site_ok (x := .mask (.copy y.1 y.2.1 y.2.2)) us rfl) ?_ (eb'.trans sat.symm))
        fun u' hu => ?_
      · rintro (⟨_, _, _, h⟩ | ⟨_, _, _, -, h⟩)
        exacts [(by cases h), by omega]
      refine spec_bind (vec_put num (a2 ▸ ha)) ?_
      rintro ⟨_, back⟩ hb
      refine spec_bind (U32.add_spec (by scalar_tac)) fun n' en => (spec_ok _).2
        ⟨_, rfl, hu.congr fun s hs => ?_, by rw [hb, List.length_set, a2], fun a' h1 h2 => ?_, ?_⟩
      · constructor
        · rintro ((h | ⟨γ, σ, y', rfl, h⟩) | rfl)
          exacts [.inl h, .inr ⟨γ, σ, y', rfl, by omega⟩, .inr ⟨_, _, _, rfl, by omega⟩]
        · rintro (h | ⟨γ, σ, y', rfl, h⟩)
          · exact .inl (.inl h)
          by_cases c : Site.at k (.copy γ σ y') = 16384 * k.copies + a
          · exact .inr (at_injective hs (site_ok (x := .mask (.copy y.1 y.2.1 y.2.2)) us rfl) (c.trans sat.symm))
          · exact .inl (.inr ⟨γ, σ, y', rfl, by omega⟩)
      · rw [hb, bang_set (a2 ▸ ha)]
        split_ifs with c
        exacts [c ▸ a4, a3 a' (by omega) h2]
      · rw [List.range_succ, List.filterMap_append, List.length_append, ← a4, en]; simp [hy]
    · have hy : copyAt k a = none := by
        rcases e : copyAt k a with _ | y
        · rfl
        · rw [e] at ex
          have : x.val = U32.max := by rw [← unmet_val]; simpa using c'
          have := y.2.2.isLt
          simp only [Option.elim] at ex; scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, a1.congr fun s hs => or_congr_right ⟨?_, ?_⟩, a2, fun a' h1 h2 => a3 a' ?_ h2, ?_⟩
      · rintro ⟨γ, σ, y, rfl, h⟩; exact ⟨γ, σ, y, rfl, by omega⟩
      · rintro ⟨γ, σ, y, rfl, h⟩
        refine ⟨γ, σ, y, rfl, lt_of_le_of_ne (by omega) fun c => ?_⟩
        have := real hs c; rw [hy] at this; cases this
      · have : a' ≠ a.val := fun c => by rw [c, hy] at h2; cases h2
        omega
      · rw [List.range_succ, List.filterMap_append, List.length_append, ← a4]; simp [hy]
  · rintro it it' ⟨u, num, n⟩ e ⟨a1, a2, a3, -⟩
    simp only [placement.take_copies_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨a2, hl ▸ a3⟩, a1.congr fun s hs => ?_⟩
    cases s with
    | row r u j => simp
    | twin t side => simp
    | copy γ σ y =>
      refine ⟨fun _ => by simp, fun _ => .inr ⟨γ, σ, y, rfl, ?_⟩⟩
      obtain ⟨b, h1, h2, h3⟩ := hs
      rw [hl]; simp only [Site.at]; omega
end Refine.MoulinBlock.Prog.Pl
