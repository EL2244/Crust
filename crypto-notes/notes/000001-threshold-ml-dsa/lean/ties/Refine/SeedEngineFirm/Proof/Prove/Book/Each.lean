import Refine.SeedEngineFirm.Proof.Prove.Zero
import Refine.SeedEngineFirm.Proof.Prove.Grid
import Refine.SeedEngineFirm.Proof.Prove.Star
/-! # Loops over the parts of a book -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
variable {α β γ σ : Type} {Rel : α → β → Prop}
/-- The cell of a vector. -/
abbrev cellOf (v : alloc.vec.Vec α) (i : Usize) := alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
theorem cell_eq (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) : cellOf v i = ok v.val[i.val] := by
  obtain ⟨a, e, h⟩ := spec_imp_exists (item_at v i hi)
  rw [← h]; exact e
theorem rel_get {l : List α} {y : List β} (h : List.Forall₂ Rel l y) {i : ℕ} (h1 : i < l.length) (h2 : i < y.length) : Rel l[i] y[i] :=
  (List.forall₂_iff_get.1 h).2 i h1 h2
/-- A loop over the items of a vector. I holds of the items that are done. -/
theorem parts_loop {v : alloc.vec.Vec α} {y : List β} (h : List.Forall₂ Rel v.val y) (body : Span × σ → Result (ControlFlow (Span × σ) γ))
    (I : List α → List β → σ → Prop) (post : γ → Prop) (s : σ) (h0 : I [] [] s)
    (hs : ∀ (i : Usize) it it' s a b u w r, nextOf it = ok (some i, it') → cellOf v i = ok a → Rel a b → y = w ++ b :: r → u.length = w.length →
      I u w s → body (it, s) ⦃ q => ∃ s', q = cont (it', s') ∧ I (u ++ [a]) (w ++ [b]) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I v.val y s → body (it, s) ⦃ q => ∃ z, q = done z ∧ post z ⦄) :
    loop body (⟨0#usize, v.len⟩, s) ⦃ post ⦄ := by
  have l := h.length_eq
  refine index_loop body (fun k s => I (v.val.take k) (y.take k) s) post _ _ s (by simp) (by simpa using h0) ?_ ?_
  · intro i it it' s hi e g
    have h1 : i.val < v.val.length := by simpa using hi
    have h2 : i.val < y.length := l ▸ h1
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    exact hs i it it' s _ _ _ _ (y.drop (i.val + 1)) e (cell_eq v i h1) (rel_get h h1 h2) (by simp) (by simp [l]) g
  · intro it it' s e g
    rw [vec_len_val, List.take_length, l, List.take_length] at g
    exact hd it it' s e g
/-- A loop that replaces each item of a vector. -/
theorem place_loop {v : alloc.vec.Vec α} {y : List β} (h : List.Forall₂ Rel v.val y)
    (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) (new : List β) (hl : new.length = y.length)
    (hs : ∀ (i : Usize) it it' x a back (hi : i.val < y.length), nextOf it = ok (some i, it') →
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) x i = ok (a, back) → Rel a y[i.val] →
      body (it, x) ⦃ q => ∃ c, q = cont (it', back c) ∧ Rel c new[i.val] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ q => q = done x ⦄) :
    loop body (⟨0#usize, v.len⟩, v) ⦃ r => List.Forall₂ Rel r.val new ⦄ := by
  have l := h.length_eq
  refine index_loop body (fun k x => List.Forall₂ Rel x.val (new.take k ++ y.drop k)) _ _ _ v (by simp) (by simpa using h) ?_ ?_
  · intro i it it' x hi e g
    have h2 : i.val < y.length := by simpa [l] using hi
    have lx : x.val.length = y.length := by rw [g.length_eq]; simp; omega
    obtain ⟨⟨a, back⟩, e1, ea, eb⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec x i (by simpa [lx] using h2))
    rw [← alloc.vec.Vec.index_mut_slice_index] at e1
    have ha := rel_get g (i := i.val) (by omega) (by simp; omega)
    rw [List.getElem_append_right (by simp)] at ha
    refine spec_mono (hs i it it' x a back h2 e e1 (by rw [ea]; simpa [show min i.val new.length = i.val by omega] using ha)) ?_
    rintro _ ⟨c, rfl, hc⟩
    refine ⟨_, rfl, ?_⟩
    have : new.take (i.val + 1) ++ y.drop (i.val + 1) = (new.take i.val ++ y.drop i.val).set i.val new[i.val] := by
      rw [List.set_append_right _ _ (by simp), List.take_succ_eq_append_getElem (by omega), List.drop_eq_getElem_cons h2]
      simp [show min i.val new.length = i.val by omega, -List.getElem_cons_drop, -List.take_append_getElem]
    rw [this, eb, alloc.vec.Vec.set_val_eq]
    refine List.forall₂_iff_get.2 ⟨by simpa using g.length_eq, fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_set]
    split
    · exact hc
    · exact rel_get g _ _
  · intro it it' x e g
    rw [vec_len_val, l, List.drop_length, ← hl, List.take_length, List.append_nil] at g
    exact spec_mono (hd it it' x e) fun r h => ⟨x, h, g⟩
/-- A loop that compares the items of two vectors, if all went well before. -/
theorem like_loop {v v' : alloc.vec.Vec α} {y y' : List β} (h : List.Forall₂ Rel v.val y) (h' : List.Forall₂ Rel v'.val y') (f : β → γ)
    (body : Span × Bool → Result (ControlFlow (Span × Bool) Bool)) (good : Bool) (n : Usize) (hn : n.val = if good then y.length else 0)
    (hl : good → y.length = y'.length)
    (hs : ∀ (i : Usize) it it' x a a' b b', nextOf it = ok (some i, it') → cellOf v i = ok a → cellOf v' i = ok a' → Rel a b → Rel a' b' → b ∈ y →
      body (it, x) ⦃ q => ∃ c, q = cont (it', x && c) ∧ (c = true ↔ f b = f b') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ q => q = done x ⦄) :
    loop body (⟨0#usize, n⟩, good) ⦃ r => (r = true ↔ good = true ∧ y.map f = y'.map f) ⦄ := by
  have l := h.length_eq; have l' := h'.length_eq
  refine spec_mono (all_loop body (fun j => (y.map f)[j]? = (y'.map f)[j]?) _ n good (by simp) ?_ hd) fun r hr => ?_
  · intro i it it' x _ hi e
    have g : good = true := by by_contra c; simp [c] at hn; omega
    have h2 : i.val < y.length := by simpa [hn, g] using hi
    have h3 := hl g
    refine spec_mono (hs i it it' x _ _ _ _ e (cell_eq v i (by omega)) (cell_eq v' i (by omega)) (rel_get h _ h2) (rel_get h' _ (by omega))
      (List.getElem_mem _)) ?_
    rintro _ ⟨c, rfl, hc⟩
    exact ⟨_, rfl, by simp [hc, h2, show i.val < y'.length by omega]⟩
  · refine hr.trans (and_congr_right fun g => ⟨fun k => List.ext_getElem? fun j => ?_, fun k j _ _ => by rw [k]⟩)
    by_cases c : j < y.length
    · exact k j (by simp) (by simpa [hn, g] using c)
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by have := hl g; simp; omega)]
theorem rel_inj (e : ∀ a a' b b', Rel a b → Rel a' b' → (a = a' ↔ b = b')) {l y} (h : List.Forall₂ Rel l y) :
    ∀ {l' y'}, List.Forall₂ Rel l' y' → (l = l' ↔ y = y') := by
  induction h with
  | nil => intro _ _ h'; cases h' <;> simp
  | cons h _ ih => intro _ _ h'; cases h' with
    | nil => simp
    | cons k k' => simp [e _ _ _ _ h k, ih k']
theorem le_sum_map (f : β → ℕ) {l : List β} {a} (h : a ∈ l) : f a ≤ (l.map f).sum :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h)
theorem slice_get {s : Slice α} (i : Usize) {a} (h : s.val[i.val]? = some a) : s.index_usize i ⦃ r => r = a ⦄ := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
  exact spec_mono (Slice.index_usize_spec s i hi) fun r er => er.trans e
theorem array_get {N} {s : Array α N} (i : Usize) {a} (h : s.val[i.val]? = some a) : s.index_usize i ⦃ r => r = a ⦄ := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
  exact spec_mono (Array.index_usize_spec s i hi) fun r er => er.trans e
theorem count_at {N} {s : Array Usize N} {l} (h : nats s.val = l) (i : Usize) (hi : i.val < N.val) : s.index_usize i ⦃ r => r.val = l[i.val]! ⦄ :=
  spec_mono (array_at s i hi) fun r e => by rw [e, ← h, Residue.nats_get]
theorem count_set {N} {s : Array Usize N} {l} (h : nats s.val = l) (i c : Usize) (hi : i.val < N.val) :
    s.update i c ⦃ r => nats r.val = l.set i.val c.val ⦄ :=
  spec_mono (Array.update_spec s i c (by simpa using hi)) fun r e => by rw [e, ← h]; simp [nats, List.map_set]

/-! ## Bounds -/
theorem Book.Ok.sum {y : Book} (ok : y.Ok) : y.k.left.length + y.f.left.length + (y.p.lin.length + (y.grids.map (·.lin.length)).sum) +
    (y.p.left.length + (y.grids.map fun g => g.outer * g.inner).sum) + (y.a.lin.length + (y.stars.map (·.lin.length)).sum) +
    (y.a.left.length + (y.stars.map (·.rights.flatten.length)).sum) + y.b.left.length + y.g.left.length + y.shorts + y.stars.length +
    y.grids.length + (y.grids.map fun g => g.left.length + g.right.length).sum +
    (y.stars.map fun s => (s.lefts.map (·.2.2.length)).sum).sum < 2 ^ 32 := by
  have := ok.size
  simp only [Book.sizes, cap, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil] at this
  omega
theorem Book.Ok.star {y : Book} (ok : y.Ok) {s} (h : s ∈ y.stars) :
    s.Ok ∧ s.lin.length + s.rights.flatten.length + (s.lefts.map (·.2.2.length)).sum < cap := by
  have := ok.sum
  have := le_sum_map (·.lin.length) h
  have := le_sum_map (·.rights.flatten.length) h
  have := le_sum_map (fun s => (s.lefts.map (·.2.2.length)).sum) h
  exact ⟨ok.parts.1 s h, by unfold cap; omega⟩
theorem Book.Ok.grid {y : Book} (ok : y.Ok) {g} (h : g ∈ y.grids) :
    g.Ok y.shorts ∧ g.left.length + g.right.length + g.lin.length + y.shorts < cap := by
  have := ok.sum
  have := le_sum_map (·.lin.length) h
  have := le_sum_map (fun g => g.left.length + g.right.length) h
  exact ⟨ok.parts.2.1 g h, by unfold cap; omega⟩
theorem levelsA (W : Words64) : Levels (overTwo 17) lam.Lam.Insts.Seed_engineCheckBig := Slots.levelsL W 2 (by omega) (by omega)
theorem levelsB (W : Words64) : Levels (overTwo 22) lam.Lam.Insts.Seed_engineCheckBig := Slots.levelsL W 2 (by omega) (by omega)

end Refine.SeedEngineFirm.Prove
