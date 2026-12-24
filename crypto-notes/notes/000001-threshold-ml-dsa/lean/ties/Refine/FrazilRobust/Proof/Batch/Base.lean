import Refine.FrazilRobust.Statement.Batch
import Refine.FrazilRobust.Proof.Calls
import Refine.SeedEngineFirm.Proof.Base
/-! # Cells, loops, constants and sources -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.Frazil.Proof
variable {σ α T : Type}

/-! ## Cells -/
theorem sat (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  exact e
theorem vat (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  exact e
theorem vix (v : alloc.vec.Vec T) (i : Usize) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = v.index_usize i :=
  alloc.vec.Vec.index_slice_index ..
theorem vmx (v : alloc.vec.Vec T) (i : Usize) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = v.index_mut_usize i :=
  alloc.vec.Vec.index_mut_slice_index ..
theorem vmut (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_mut_usize i = ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  exact e
theorem smut (v : Slice T) (i : Usize) (h : i.val < v.val.length) : v.index_mut_usize i = ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (Slice.index_mut_usize_spec v i h)
  exact e
theorem nats_get {ty} (l : List (UScalar ty)) (i : ℕ) : (nats l)[i]! = (l[i]!).val := SeedEngine.Proof.Gr.nats_at l i
theorem nats_at {ty} {l : List (UScalar ty)} {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by rw [nats_get, getElem!_pos l i h]
theorem huge (W : Words64) : Usize.max = 2 ^ 64 - 1 := SeedEngine.Proof.Take.usize_max W
theorem word_wide (W : Words64) {n : ℕ} (h : n < 2 ^ 64) : (word n).val = n := usize_mk_val n (by rw [huge W]; omega)
theorem set_of {x : U32} {n : ℕ} (h : x.val = n) : Script.set n = x := by
  subst h; obtain ⟨n⟩ := x
  exact congrArg UScalar.mk (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _))
/-- The part of a slice from a on, the part up to b, and the part between. -/
theorem from_spec (s : Slice T) (a : Usize) (h : a.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨a⟩ s ⦃ r => r.val = s.val.drop a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ s h) fun _ h => h.1
theorem upto_spec (s : Slice T) (b : Usize) (h : b.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨b⟩ s ⦃ r => r.val = s.val.take b.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ s h) fun _ h => by simpa [List.slice] using h.1
theorem part_spec (s : Slice T) (a b : Usize) (h : a.val ≤ b.val) (h' : b.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ s ⦃ r => r.val = (s.val.drop a.val).take (b.val - a.val) ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ s h h') fun _ h => h.1
theorem zeros_spec (inst : core.clone.Clone T) (x : T) (hc : inst.clone x = ok x) (n : Usize) :
    alloc.vec.from_elem inst x n ⦃ r => r.val = List.replicate n.val x ⦄ :=
  spec_mono (alloc.vec.from_elem_spec inst x n hc) fun _ h => h.1

/-! ## Loops -/
/-- Turn i appends g i to a list that the state shows. -/
theorem cat_loop (view : σ → List α) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (g : ℕ → List α) (J : ℕ → σ → Prop)
    (b : Usize) (s : σ) (h0 : J 0 s)
    (hs : ∀ (i : Usize) it it' x, i.val < b.val → nextOf it = ok (some i, it') → view x = view s ++ (List.range i.val).flatMap g → J i.val x →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ view x' = view x ++ g i.val ∧ J (i.val + 1) x' ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => view r = view s ++ (List.range b.val).flatMap g ∧ J b.val r ⦄ := by
  refine index_loop body (fun k x => view x = view s ++ (List.range k).flatMap g ∧ J k x) _ _ b s (by simp) ⟨by simp, h0⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x hi e h1 h2) ?_
    rintro _ ⟨x', rfl, e', h⟩
    exact ⟨_, rfl, by rw [e', h1, List.range_succ, List.flatMap_append]; simp, h⟩
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun r k => ⟨x, k, h⟩
theorem matches_mono {α β : Type} {R R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) (r x) (m : Matches R r x) : Matches R' r x := by
  cases r <;> cases x <;> first | exact m | exact h _ _ m
/-- A loop that works while its last result is no refusal, against a fold. -/
theorem guarded {ι β γ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) γ)) (l : List ι) (g : β → ι → Calling β) (res : σ → Res Unit) (fin : σ → γ)
    (I : ℕ → σ → β → Prop) (n : Usize) (s : σ) (b : β) (hn : n.val = l.length) (h0 : res s = .Ok () ∧ I 0 s b)
    (hs : ∀ (i : Usize) it it' s b (hi : i.val < l.length), nextOf it = ok (some i, it') → res s = .Ok () → I i.val s b →
      Tracks (body (it, s)) (fun y r => ∃ s', y = cont (it', s') ∧ Matches (fun _ => I (i.val + 1) s') (res s') r) (g b l[i.val]))
    (he : ∀ (i : Usize) it it' s e, nextOf it = ok (some i, it') → res s = .Err e → body (it, s) = ok (cont (it', s)))
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done (fin s))) :
    Tracks (loop body (⟨0#usize, n⟩, s)) (fun z r => ∃ s, z = fin s ∧ Matches (fun _ => I l.length s) (res s) r) (l.foldlM g b) :=
  Tracks.fold body l g (fun k s r => Matches (fun _ => I k s) (res s) r) n s b hn (by rw [h0.1]; exact h0.2)
    (fun i it it' s b hi e h => let ⟨_, u, v⟩ := matches_ok' h; hs i it it' s b hi e u v)
    (fun i it it' s a _ e h => by rw [he i it it' s a e (matches_err' h)]; exact (spec_ok _).2 ⟨_, rfl, by rw [matches_err' h]; rfl⟩)
    fun it it' s r e h => by rw [hd it it' s e]; exact (spec_ok _).2 ⟨_, rfl, s, rfl, h⟩
theorem flatMap_range {β : Type} (l : List α) (f : α × ℕ → List β) (g : ℕ → List β) (h : ∀ i (hi : i < l.length), g i = f (l[i], i)) :
    (List.range l.length).flatMap g = l.zipIdx.flatMap f := by
  rw [List.flatMap_def, List.flatMap_def]
  exact congrArg _ (List.ext_getElem (by simp) fun i h1 _ => by simpa using h i (by simpa using h1))
theorem map_range {β : Type} (l : List α) (f : α → β) (g : ℕ → β) (h : ∀ i (hi : i < l.length), g i = f l[i]) :
    (List.range l.length).map g = l.map f := List.ext_getElem (by simp) fun i h1 _ => by simpa using h i (by simpa using h1)
theorem length_flatMap_le {β : Type} (l : List α) (f : α → List β) (n : ℕ) (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih fun b hb => h b (by simp [hb])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add]; omega
theorem length_flatMap_eq {β : Type} (l : List α) (f : α → List β) (n : ℕ) (h : ∀ a ∈ l, (f a).length = n) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, h a (by simp), ih fun b hb => h b (by simp [hb])]; omega

/-! ## Constants -/
theorem widths_spec (a : Usize) (ha : a.val < 2) : Array.index_usize batch.WIDTHS a ⦃ r => r.val = 4 + a.val ⦄ := by
  rw [SeedEngine.Proof.Gr.aget _ a (by simpa using ha), spec_ok]
  obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
  all_goals simp [e, batch.WIDTHS]
theorem first_spec : batch.FIRST ⦃ r => r.val = 13280 ⦄ := by unfold batch.FIRST; step*
theorem described_spec : batch.DESCRIBED ⦃ r => r.val = 30752 ⦄ := by
  unfold batch.DESCRIBED
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with first_spec as ⟨c, hc⟩
  step as ⟨d, hd⟩
  scalar_tac
theorem bits_spec (a i : Usize) (ha : a.val < 2) : batch.bits a i ⦃ r => r.val = liftBits a.val i.val ⦄ := by
  unfold batch.bits liftBits
  step as ⟨x, hx⟩
  step with widths_spec a ha as ⟨w, hw⟩
  by_cases c : i.val < 4 + a.val
  · rw [if_pos (by scalar_tac), if_pos c, bind_tc_ok]
    step as ⟨y, hy⟩
    scalar_tac
  · rw [if_neg (by scalar_tac), if_neg c, bind_tc_ok]
    step as ⟨y, hy⟩
    scalar_tac
theorem liftBits_le (a i : ℕ) (ha : a < 2) : 12 ≤ liftBits a i ∧ liftBits a i ≤ 17 := by unfold liftBits; split <;> omega

/-! ## Sources -/
theorem robust_sizes {p : Profile} (h : Robust p) : 1 ≤ p.f.val ∧ p.f.val ≤ 8 := by
  obtain ⟨x, hx, -⟩ := h.row
  have : rows p.f.val ≠ none := by rw [Option.mem_def.1 hx]; simp
  unfold rows at this
  split at this <;> simp_all
theorem card_le {U n : ℕ} (h : U < 2 ^ n) : card U ≤ n := by
  have := (rising_nodup U).length_le_of_subset (l₂ := List.range n) fun j hj => List.mem_range.2 (rising_lt h hj)
  simpa [card] using this
theorem source_sizes {g s} (hp : Robust g.profile) (h : IsSource g s) : 0 < s.slots.val ∧ s.slots.val ≤ g.profile.slots.val ∧ s.slots.val ≤ 9 ∧
    s.order.attempts.val ≤ 128 ∧ s.order.kits.val ≤ 512 := by
  have := robust_sizes hp
  have := hp.sizes
  have := h.crew
  have := h.made.2
  have := card_le h.crew.1
  have := h.body.1
  unfold InBounds at this
  omega
theorem slot_spec' (s : items.Source) (y : Usize) (h : 0 < s.slots.val) : items.Source.slot s y ⦃ r => r.val = slotOf s y.val ⦄ := by
  unfold items.Source.slot slotOf
  step*
theorem preparers_eq (s : items.Source) : items.Source.preparers s = ok s.birth.preparers := rfl
theorem in_slot_spec' (count κ s : Usize) (hc : count.val ≤ 2 ^ 20) (hk : κ.val ≤ 32) (hs : s.val < κ.val) :
    frazil.items.in_slot count κ s ⦃ r => r.val = inSlotOf count.val κ.val s.val ⦄ := by
  unfold frazil.items.in_slot inSlotOf
  step*
theorem inSlotOf_le {count κ s : ℕ} (h : 0 < κ) : inSlotOf count κ s ≤ count := by
  unfold inSlotOf
  rcases count with _ | count
  · exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
  · refine Nat.div_le_of_le_mul ?_
    nlinarith [Nat.sub_le (count + 1 + κ - 1) s, show count + 1 + κ - 1 = count + κ by omega]
/-- Item y lies among those of its slot. -/
theorem in_its_slot {count κ y : ℕ} (h : 0 < κ) (hy : y < count) : y / κ < inSlotOf count κ (y % κ) := by
  unfold inSlotOf
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le h]
  have := Nat.div_add_mod y κ
  have := Nat.mod_lt y h
  rw [Nat.add_mul, mul_comm]; omega
theorem of_its_slot {count κ s a : ℕ} (hs : s < κ) (h : a < inSlotOf count κ s) : κ * a + s < count := by
  unfold inSlotOf at h
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, mul_comm] at h
  omega
theorem slot_lt {count κ y : ℕ} (h : 0 < κ) (hy : y < count) : y % κ < min κ count :=
  lt_min (Nat.mod_lt y h) ((Nat.mod_le ..).trans_lt hy)

end Refine.FrazilRobust.Proof.Parts
