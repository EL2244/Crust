import Refine.MoulinUnaided.Proof.Program.Sets
import Refine.MoulinUnaided.Proof.Program.Taken
/-! # src/placement.rs: the places of rows -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Pl
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Proof.Placing
open _root_.MoulinUnaided.Box (Trit Tn)
variable {k : Kind}

def SetIs (k : Kind) (s : ℕ) (x : placement.Set) : Prop := x.rows.val = (setAt k s).1 ∧ x.masks.val = (setAt k s).2.1 ∧
  match x.at with
  | .Next => s < nfixed k ∧ least k s = 0
  | .Grid i => s < nfixed k ∧ i.val < 32 ∧ least k s = gridAt i
  | .Spare => nfixed k ≤ s
structure SetsAre (k : Kind) (l : List placement.Set) : Prop where
  len : l.length = nsets k
  each : ∀ s < nsets k, SetIs k s l[s]!

theorem key_rows : placement.KEY_ROWS ⦃ n => n.val = 982 ⦄ := by
  unfold placement.KEY_ROWS placement.KEY_VECTOR; exact div_is (d := 3) rfl (by decide)
theorem test_row_masks : placement.TEST_ROW_MASKS ⦃ n => n.val = 3201 ⦄ := by
  unfold placement.TEST_ROW_MASKS moulin_core.dist.COORDINATES placement.SLOTS_OF_U placement.GRAM
  refine spec_bind (add_is (n := 3072) rfl (by decide)) fun a ha => ?_
  refine spec_bind (add_is (n := 3200) (by rw [ha]; rfl) (by decide)) fun b hb => ?_
  exact add_is (by rw [hb]; rfl) (by decide)
theorem attempt_places : placement.ATTEMPT_PLACES ⦃ n => n.val = 1363 ⦄ := by
  unfold placement.ATTEMPT_PLACES moulin_core.dist.CELLS placement.DIGIT_ROWS
  refine spec_bind test_row_masks fun a ha => ?_
  refine spec_bind (div_is masks_val (by decide)) fun b hb => ?_
  refine spec_bind (div_is masks_val (by decide)) fun c hc => ?_
  refine spec_bind (add_is (n := 1107) (by rw [hb, hc, ha]; rfl) (by decide)) fun d hd => ?_
  exact add_is (by rw [hd]; rfl) (by decide)
theorem grid_spec {i : Usize} (hi : i.val < 32) : placement.grid i ⦃ g => g.val = gridAt i ⦄ := by
  unfold placement.grid gridAt
  refine spec_bind key_rows fun a ha => ?_
  refine spec_bind (mul_is (n := 2946) (by rw [ha]; rfl) (by decide)) fun b hb => ?_
  refine spec_bind attempt_places fun c hc => ?_
  refine spec_bind (ceil_is hc (by decide)) fun d hd => ?_
  refine spec_bind (add_is (n := i + 3) (by rw [hd, hb]; omega) (by omega)) fun run hr => ?_
  refine spec_bind attempt_places fun c' hc' => ?_
  refine spec_bind (div_is hc' (by decide)) fun runs hs => ?_
  rw [slots_val] at hs
  refine spec_bind (div_is (d := 12) hs (by decide)) fun e he => ?_
  refine spec_bind (mul_is (n := 16384 * ((i + 3) / 12)) (by rw [slots_val, he, hr]) (by omega)) fun f hf => ?_
  refine spec_bind (rem_is (d := 12) hs (by decide)) fun g hg => ?_
  refine spec_bind attempt_places fun c'' hc'' => ?_
  refine spec_bind (mul_is (n := 1363 * ((i + 3) % 12)) (by rw [hc'', hg, hr]) (by omega)) fun h hh => ?_
  exact add_is (by rw [hf, hh]) (by omega)
theorem cnt_lt (hk : k.Valid) {s : ℕ} (hs : s < nsets k) : cnt k s < 2 ^ 20 := by
  obtain ⟨-, -, -, h4, h5⟩ := set_rows hk hs
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (span_facts h4).2.1) h5
theorem places_for_spec (hk : k.Valid) {s : ℕ} (hs : s < nsets k) {x} (h : SetIs k s x) {m : Usize} (hm : m.val = k.c) :
    placement.places_for x m ⦃ n => n.val = cnt k s ⦄ := by
  have := cnt_lt hk hs; have := c_cases k
  unfold placement.places_for
  refine spec_bind (ceil_is hm (by omega)) fun a ha => ?_
  exact mul_is (by rw [ha, h.1, h.2.1]; rfl) (by omega)
/-- The lists hold the places of the sets that meet q, and are empty for the others. -/
def PlacesAre (k : Kind) (n : ℕ) (q : ℕ → Prop) (l : List (alloc.vec.Vec U32)) : Prop :=
  l.length = n ∧ ∀ s < n, (q s → nats l[s]!.val = (List.range (cnt k s)).map (placeAt k s)) ∧ (¬ q s → l[s]!.val = [])

variable (hk : k.Valid) {needs : placement.Needs} (hm : needs.masks.val = k.c) (hs : SetsAre k needs.sets.val)
include hk hm hs
theorem fixed_places_spec : placement.fixed_places needs (alloc.vec.Vec.new Bool) ⦃ r =>
    PlacesAre k (nsets k) (· < nfixed k) r.1.1.val ∧ r.1.2.val = endOf k (nsets k) ∧ Tk r.2 (Main k) ⦄ := by
  have f := fixed_lt hk
  have hl : needs.sets.len.val = nsets k := by simpa using hs.len
  unfold placement.fixed_places
  refine spec_bind (Pₘ := fun r => PlacesAre k (nsets k) (· < nfixed k) r.2.1.val ∧ r.2.2.val = endOf k (nsets k) ∧ Tk r.1 (Main k)) ?_
    fun ⟨_, _, _⟩ h => (spec_ok _).2 h
  unfold placement.fixed_places_loop
  refine index_loop _ (fun i (x : placement.Taken × alloc.vec.Vec (alloc.vec.Vec U32) × Usize) =>
    PlacesAre k i (· < nfixed k) x.2.1.val ∧ x.2.2.val = endOf k i ∧ endOf k i < 2 ^ 20 ∧ ∃ p, Tk x.1 p ∧ (∀ v, p v → v < endOf k i) ∧
      ∀ v, p v ↔ ∃ s < nfixed k, s < i ∧ start k s ≤ v ∧ v < start k s + cnt k s) _ _ _ _ (by simp)
    ⟨⟨rfl, by simp⟩, rfl, by simp [endOf], _, Tk.none, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨t, pl, next⟩ hi e ⟨h1, h2, h3, p, h4, h5, h6⟩
    rw [hl] at hi
    dsimp only at h1 h2 h4
    simp only [placement.fixed_places_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ (hs.len ▸ hi)) fun x hx => ?_
    have sx : SetIs k i x := hx ▸ hs.each i hi
    refine spec_bind (Pₘ := fun y => y.1.val = (if i.val < nfixed k then least k i else 0) ∧
      y.2.val = if i.val < nfixed k then cnt k i else 0) ?_ ?_
    · have a := sx.2.2
      split <;> rename_i c <;> rw [c] at a
      · exact spec_bind (places_for_spec hk hi sx hm) fun n hn => (spec_ok _).2 (by rw [if_pos a.1, if_pos a.1, a.2]; exact ⟨rfl, hn⟩)
      · refine spec_bind (grid_spec a.2.1) fun g hg => spec_bind (places_for_spec hk hi sx hm) fun n hn => (spec_ok _).2 ?_
        rw [if_pos a.1, if_pos a.1, a.2.2]; exact ⟨hg, hn⟩
      · exact (spec_ok _).2 (by rw [if_neg (by exact not_lt.2 a), if_neg (by exact not_lt.2 a)]; exact ⟨rfl, rfl⟩)
    rintro ⟨lo, c⟩ ⟨y1, y2⟩
    dsimp only at y1 y2
    refine spec_bind (Pₘ := fun a => a.val = max next.val lo.val) (by split_ifs <;> exact (spec_ok _).2 (by scalar_tac)) fun a ha => ?_
    have st : (i.val < nfixed k → a.val = start k i) ∧ a.val + c.val = endOf k (i + 1) ∧ endOf k (i + 1) < 2 ^ 20 := by
      by_cases c : i.val < nfixed k
      · have := fixed_step hk c; rw [if_pos c] at y1 y2; omega
      · have := end_step hk (not_lt.1 c); rw [if_neg c] at y1 y2; omega
    refine spec_bind (first_spec h4 (g := (a.val + ·)) (fun _ _ h => by simpa using h) (fun v => ⟨fun h => ⟨v - a, by omega⟩, ?_⟩)
      fun j hj => by omega) ?_
    · rintro ⟨j, rfl⟩; exact ⟨by omega, fun h => by have := h5 _ h; omega⟩
    rintro ⟨v, t'⟩ ⟨r1, r2⟩
    refine spec_bind (push_is pl v (by rw [h1.1]; omega)) fun pl' hp => ?_
    refine spec_bind (add_is st.2.1 (by omega)) fun n' hn => (spec_ok _).2
      ⟨_, rfl, ⟨by simp [hp, h1.1], fun s lt => ?_⟩, hn, st.2.2, _, r2, ?_, fun x => ?_⟩
    · rw [hp, bang_push, h1.1]
      split_ifs with c
      · subst c
        refine ⟨fun c' => ?_, fun c' => ?_⟩
        · rw [if_pos c'] at y2
          exact y2 ▸ nats_congr r1 fun j _ => by rw [placeAt, if_pos c', st.1 c']
        · rw [if_neg c'] at y2; exact List.length_eq_zero_iff.1 (y2 ▸ nats_len r1)
      · exact h1.2 s (by omega)
    · rintro x (h | ⟨j, hj, rfl⟩)
      · have := h5 x h; omega
      · omega
    · rw [h6]
      constructor
      · rintro (⟨s, a1, a2, a3⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨s, a1, by omega, a3⟩
        · have c : i.val < nfixed k := by by_contra c; rw [if_neg c] at y2; omega
          rw [if_pos c] at y2
          exact ⟨i, c, by omega, by have := st.1 c; omega⟩
      · rintro ⟨s, a1, a2, a3⟩
        by_cases c : s = i.val
        · subst c; rw [if_pos a1] at y2; have := st.1 a1
          exact .inr ⟨x - a, by omega, by omega⟩
        · exact .inl ⟨s, a1, by omega, a3⟩
  · rintro it it' ⟨t, pl, next⟩ e ⟨h1, h2, -, p, h4, -, h6⟩
    rw [hl] at h1 h2 h6
    simp only [placement.fixed_places_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, h4.congr fun v => ?_⟩
    rw [h6, main_iff_fixed hk]
    exact exists_congr fun s => and_congr_right fun h => and_iff_right (by omega)

theorem spare_places {t pl} {fixed : Usize} (h1 : PlacesAre k (nsets k) (· < nfixed k) pl.val) (h2 : Tk t (Main k))
    (hf : fixed.val = k.full + 1) : placement.place_loop0 ⟨0#usize, needs.sets.len⟩ needs.masks needs.sets t 0#usize pl fixed ⦃ r =>
      Tk r.1 (Rowed k) ∧ PlacesAre k (nsets k) (fun _ => True) r.2.val ⦄ := by
  have f := fixed_lt hk; have z := sizes hk; have mono := gap_mono hk
  have hl : needs.sets.len.val = nsets k := by simpa using hs.len
  have le (s : ℕ) (h : s ≤ nsets k) : gapsTo k s ≤ k.rowed := by
    unfold gapsTo Kind.rowed; generalize 2946 / k.c = y; split_ifs <;> omega
  have small (w : ℕ) (h : w < k.rowed) : k.gap w < 2 ^ 20 := by have := (gap_lt hk w).2 (by omega); omega
  unfold placement.place_loop0
  refine index_loop _ (fun i (x : placement.Taken × Usize × alloc.vec.Vec (alloc.vec.Vec U32)) =>
    PlacesAre k (nsets k) (fun s => s < nfixed k ∨ s < i) x.2.2.val ∧ Tk x.1 (fun v => Main k v ∨ ∃ w < gapsTo k i, k.gap w = v) ∧
      x.2.1.val = if gapsTo k i = 0 then 0 else k.gap (gapsTo k i - 1) + 1) _ _ _ _ (by simp)
    ⟨⟨h1.1, fun s lt => by simpa using h1.2 s lt⟩, h2.congr (by simp [gapsTo]), by simp [gapsTo]⟩ ?_ ?_
  · rintro i it it' ⟨t, sp, pl⟩ hi e ⟨a1, a2, a3⟩
    rw [hl] at hi
    dsimp only at a1 a2 a3
    simp only [placement.place_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ (hs.len ▸ hi)) fun x hx => ?_
    have sx : SetIs k i x := hx ▸ hs.each i hi
    refine spec_bind (vec_at _ (a1.1 ▸ hi)) fun v hv => ?_
    refine spec_bind (alloc.vec.Vec.is_empty_spec _ v) fun b hb => ?_
    by_cases c : i.val < nfixed k
    · have := (fixed_step hk c).2.2.1
      have lv := nats_len (hv ▸ (a1.2 i hi).1 (.inl c))
      rw [if_neg (by rw [hb, List.isEmpty_iff]; rintro e; rw [e] at lv; simp at lv; omega)]
      have g : gapsTo k (i + 1) = gapsTo k i := by rw [gapsTo, gapsTo, if_pos (by omega), if_pos (by omega)]
      refine (spec_ok _).2 ⟨_, rfl, ⟨a1.1, fun s lt => ?_⟩, g ▸ a2, g ▸ a3⟩
      exact ⟨fun h => (a1.2 s lt).1 (by omega), fun h => (a1.2 s lt).2 (by omega)⟩
    rw [if_pos (by rw [hb, List.isEmpty_iff, hv]; exact (a1.2 i hi).2 (by omega))]
    obtain ⟨g1, g2⟩ := gaps_step (k := k) (not_lt.1 c)
    have g3 := le (i + 1) hi
    refine spec_bind (places_for_spec hk hi sx hm) fun n hn => ?_
    refine spec_bind (first_spec a2 (g := fun j => k.gap (gapsTo k i + j)) (fun _ _ h => mono (by omega)) (fun a => ⟨fun h => ?_, ?_⟩)
      fun j hj => by have := small (gapsTo k i + j) (by omega); omega) ?_
    · obtain ⟨w, rfl⟩ := (not_main_iff hk a).1 fun m => h.2 (.inl m)
      have : ¬ w < gapsTo k i := fun m => h.2 (.inr ⟨w, m, rfl⟩)
      exact ⟨w - gapsTo k i, congrArg _ (by omega)⟩
    · rintro ⟨j, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [a3]; split_ifs with c
        exacts [Nat.zero_le _, mono (by omega)]
      · rintro (m | ⟨w, hw, m⟩)
        exacts [(gap_facts hk _).1 m, by have := mono.injective m; omega]
    rintro ⟨u, t'⟩ ⟨r1, r2⟩
    dsimp only at r1 r2
    rw [hn] at r1 r2
    refine spec_bind (vec_put pl (a1.1 ▸ hi)) ?_
    rintro ⟨_, back⟩ hb
    have at_i : (back u).val[i.val]! = u := by rw [hb, bang_set (a1.1 ▸ hi), if_pos rfl]
    have len : (back u).val.length = nsets k := by rw [hb, List.length_set, a1.1]
    refine spec_bind (vec_at _ (len ▸ hi)) fun u1 e1 => spec_bind (vec_at _ (len ▸ hi)) fun u2 e2 => ?_
    rw [at_i] at e1 e2; subst e1 e2
    refine spec_bind (sub_is (n := cnt k i - 1) (by have := nats_len r1; simp; omega)) fun l hl' => ?_
    refine spec_bind (nats_vec_at r1 (by omega)) fun w hw => spec_bind (to_usize w) fun w' hw' => ?_
    have last : w'.val = k.gap (gapsTo k (i + 1) - 1) := by rw [hw', hw, hl']; exact congrArg _ (by omega)
    have := small (gapsTo k (i + 1) - 1) (by omega)
    refine spec_bind (add_is (n := w' + 1) rfl (by omega)) fun sp' hsp => ?_
    have post : PlacesAre k (nsets k) (fun s => s < nfixed k ∨ s < i + 1) (back u2).val ∧
        Tk t' (fun v => Main k v ∨ ∃ w < gapsTo k (i + 1), k.gap w = v) ∧
        sp'.val = if gapsTo k (i + 1) = 0 then 0 else k.gap (gapsTo k (i + 1) - 1) + 1 := by
      refine ⟨⟨len, fun s lt => ?_⟩, r2.congr fun v => ?_, by rw [if_neg (by omega), hsp, last]⟩
      · rw [hb, bang_set (a1.1 ▸ hi)]
        split_ifs with c1
        · subst c1; exact ⟨fun _ => nats_congr r1 fun j _ => by rw [placeAt, if_neg c], fun h => by omega⟩
        · exact ⟨fun h => (a1.2 s lt).1 (by omega), fun h => (a1.2 s lt).2 (by omega)⟩
      · constructor
        · rintro ((m | ⟨w, hw, m⟩) | ⟨j, hj, m⟩)
          exacts [.inl m, .inr ⟨w, by omega, m⟩, .inr ⟨_, by omega, m⟩]
        · rintro (m | ⟨w, hw, m⟩)
          · exact .inl (.inl m)
          · by_cases c : w < gapsTo k i
            exacts [.inl (.inr ⟨w, c, m⟩), .inr ⟨w - gapsTo k i, by omega, m ▸ congrArg _ (by omega)⟩]
    refine ite_spec (fun _ => (spec_ok _).2 ⟨_, rfl, post⟩) fun one => ?_
    have tag : i.val = nfixed k := by
      by_contra c'
      have := sx.2.1
      rw [setAt, if_neg c', if_pos (by omega)] at this
      exact one (UScalar.eq_of_val_eq this)
    have full : k.full + 1 ≤ k.stacks := Nat.le_add_right _ _
    refine spec_bind (mul_is (n := 16384 * (k.full + 1)) (by rw [hf, slots_val]) (by omega)) fun lim hlim => ?_
    refine spec_bind (assert_ok ?_) fun _ _ => (spec_ok _).2 ⟨_, rfl, post⟩
    have := (gap_facts hk (gapsTo k (i + 1) - 1)).2.2.1.2 (by
      have := c_cases k
      have : 0 < 2946 / k.c := Nat.div_pos (by omega) (by omega)
      rw [gapsTo, if_neg (by omega)]; omega)
    scalar_tac
  · rintro it it' ⟨t, sp, pl⟩ e ⟨a1, a2, -⟩
    rw [hl] at a1 a2
    rw [gaps_last hk] at a2
    simp only [placement.place_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a2, a1.1, fun s lt => ⟨fun _ => (a1.2 s lt).1 (.inr lt), fun h => absurd trivial h⟩⟩

/-- The list holds each set at its places, with no tie yet. -/
def Sites (k : Kind) (n : ℕ) (l : List mac.Placed) : Prop := l.length = n ∧ ∀ s < n,
  Sited k l[s]! (setAt k s).1 (setAt k s).2.1 (setAt k s).2.2 ∧ ∀ a ∈ l[s]!.carried.val, a.val = U32.max
theorem place_sets : placement.place needs ⦃ r => Sites k (nsets k) r.1.val ∧ StacksAre k r.2.1 ∧ Tk r.2.2 (Rowed k) ⦄ := by
  have f := fixed_lt hk; have z := sizes hk
  have hl : needs.sets.len.val = nsets k := by simpa using hs.len
  unfold placement.place
  refine spec_bind (fixed_places_spec hk hm hs) ?_
  rintro ⟨⟨pl, last⟩, t⟩ ⟨a1, a2, a3⟩
  refine spec_bind (ceil_is slots_val (by decide)) fun fixed hf => ?_
  rw [show last.val = _ from a2, end_last hk] at hf
  refine spec_bind (spare_places hk hm hs a1 a3 hf) ?_
  rintro ⟨t', pl'⟩ ⟨b1, b2⟩
  refine spec_bind (ceil_is slots_val (by decide)) fun n hn => ?_
  have hn : n.val = k.stacks := by
    obtain ⟨up, v, hv, low⟩ := rowed_ends hk
    have := b1.tight _ up; have := b1.lt hv
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hn
    dsimp only at *
    omega
  refine spec_bind (Pₘ := fun m => nats m.val = (List.range k.stacks).map k.width) ?_ fun m hm' => ?_
  · unfold placement.place_loop1
    refine index_loop _ (fun i (m : alloc.vec.Vec Usize) => nats m.val = (List.range i).map k.width) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' m hi e h
      simp only [placement.place_loop1.body, e, bind_tc_ok]
      refine ite_spec (fun c => ?_) (fun c => ?_) <;> refine spec_bind (push_is m _ (by rw [nats_len h]; omega)) fun m' e' =>
        (spec_ok _).2 ⟨_, rfl, e' ▸ nats_push h ?_⟩
      · rw [hm, Kind.width, if_pos (by scalar_tac)]
      · rw [Kind.width, if_neg (by scalar_tac)]; rfl
    · intro it it' m e h
      simp only [placement.place_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
  refine spec_bind (stacks_new hk (by simpa using hm')) fun S hS => ?_
  refine spec_bind (Pₘ := fun l => Sites k (nsets k) l.val) ?_ fun l h => (spec_ok _).2 ⟨h, hS, b1⟩
  unfold placement.place_loop2
  refine index_loop _ (fun i (l : alloc.vec.Vec mac.Placed) => Sites k i l.val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · intro i it it' l hi e h
    rw [hl] at hi
    obtain ⟨r1, r2, -, r4, r5⟩ := set_rows hk hi
    simp only [placement.place_loop2.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ (b2.1 ▸ hi)) fun v hv => ?_
    refine spec_bind (of_eq (clone_vec (fun _ => rfl) v)) fun v' e' => ?_
    refine spec_bind (vec_at _ (hs.len ▸ hi)) fun x hx => spec_bind (vec_at _ (hs.len ▸ hi)) fun x' hx' => ?_
    have p := (b2.2 i hi).1 trivial
    rw [← hv, ← e'] at p
    refine spec_bind (placed_new hk hS r1 r2 r4 r5 (nats_congr p fun j hj => (rowAt_place hk hi hj).symm)
      (hx ▸ (hs.each i hi).1) (hx' ▸ (hs.each i hi).2.1)) fun P hP => ?_
    refine spec_bind (push_is l P (by rw [h.1]; omega)) fun l' hl' => (spec_ok _).2 ⟨_, rfl, by simp [hl', h.1], fun s lt => ?_⟩
    rw [hl', bang_push, h.1]
    split_ifs with c
    exacts [c ▸ hP, h.2 s (by omega)]
  · intro it it' l e h
    simp only [placement.place_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ h⟩
end Refine.MoulinUnaided.Prog.Pl
