import Refine.Freshet.Statement.Prepare.Played
import Refine.Freshet.Witness.Honest.Run
/-! # From the triples of single calls to the steps of the run -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.RangeKeys (Wide Gives sentTo)
variable {α β ε ε' σ τ ι : Type} {g : Group} {u : Inputs}

theorem val_of {r : Result α} {P I k : α → Prop} (h : r ⦃ x => P x ⦄) (f : ∀ x, P x → I x ∧ k x) : Val r I k :=
  let ⟨x, e, p⟩ := spec_imp_exists h; ⟨x, e, f x p⟩
theorem value_of {x : Result (core.result.Result α ε)} {e : ε → ε'} {f : α → β} {I : α → Prop} {s b}
    (h : x ⦃ r => Gives e f I r s ⦄) (hs : s = .ok b) : value x ⦃ a => f a = b ∧ I a ⦄ := by
  refine spec_bind h ?_
  rintro (a | k) h
  · exact (spec_ok _).2 ⟨Except.ok.inj (h.1.symm.trans hs), h.2⟩
  · cases hs.symm.trans h
theorem each_of (ne : u.S ≠ []) {r : ℕ → Result α} {P I : ℕ → α → Prop} {k : (ℕ → α) → Prop} (h : ∀ l ∈ u.S, r l ⦃ x => P l x ⦄)
    (hI : ∀ l ∈ u.S, ∀ a, P l a → I l a) (f : ∀ x, (∀ l ∈ u.S, P l (x l)) → k x) : Each u r I k := by
  obtain ⟨l₀, h₀⟩ := List.exists_mem_of_ne_nil _ ne
  have c := fun l hl => spec_imp_exists (h l hl)
  let x : ℕ → α := fun l => if hl : l ∈ u.S then (c l hl).choose else (c l₀ h₀).choose
  have e : ∀ l ∈ u.S, r l = ok (x l) ∧ P l (x l) := fun l hl => by simpa only [x, dif_pos hl] using (c l hl).choose_spec
  exact ⟨x, fun l hl => ⟨(e l hl).1, hI l hl _ (e l hl).2⟩, f x fun l hl => (e l hl).2⟩
theorem fold_pure {F : σ → ι → Result σ} {f : τ → ι → τ} {a : σ → τ} {I : σ → Prop} {S : List ι}
    (h : ∀ i ∈ S, ∀ x, I x → F x i ⦃ y => a y = f (a x) i ∧ I y ⦄) {x : σ} (hx : I x) :
    S.foldlM F x ⦃ y => a y = S.foldl f (a x) ∧ I y ⦄ := by
  induction S generalizing x with
  | nil => exact (spec_ok _).2 ⟨rfl, hx⟩
  | cons i S ih =>
    rw [List.foldlM_cons, List.foldl_cons]
    exact spec_bind (h i List.mem_cons_self x hx) fun y ⟨e, hy⟩ => e ▸ ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) hy
theorem fold_ok {F : σ → ι → Result σ} {f : τ → ι → Except ε τ} {a : σ → τ} {I : σ → Prop} {S : List ι}
    (h : ∀ i ∈ S, ∀ x z, I x → f (a x) i = .ok z → F x i ⦃ y => a y = z ∧ I y ⦄) {x : σ} {z : τ} (hx : I x)
    (e : S.foldlM f (a x) = .ok z) : S.foldlM F x ⦃ y => a y = z ∧ I y ⦄ := by
  induction S generalizing x with
  | nil => exact (spec_ok _).2 ⟨Except.ok.inj e, hx⟩
  | cons i S ih =>
    rw [List.foldlM_cons] at e ⊢
    obtain ⟨w, e1, e2⟩ := Laying.bind_ok e
    exact spec_bind (h i List.mem_cons_self x w hx e1) fun y ⟨c, hy⟩ =>
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) hy (c ▸ e2)
theorem map_spec {F : ι → Result α} {a : α → β} {f : ι → β} {L : List ι} (h : ∀ k ∈ L, F k ⦃ y => a y = f k ⦄) :
    L.mapM F ⦃ r => r.map a = L.map f ⦄ := by
  induction L with
  | nil => exact (spec_ok _).2 rfl
  | cons k L ih =>
    rw [List.mapM_cons]
    exact spec_bind (h _ List.mem_cons_self) fun _ e => spec_bind (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) fun _ e' =>
      (spec_ok _).2 (by rw [List.map_cons, List.map_cons, e, e'])
theorem map_keeps {F : ι → Result α} {a : α → β} {f : ι → β} {I : α → Prop} {L : List ι} (h : ∀ k ∈ L, F k ⦃ y => a y = f k ∧ I y ⦄) :
    L.mapM F ⦃ r => r.map a = L.map f ∧ ∀ y ∈ r, I y ⦄ := by
  induction L with
  | nil => exact (spec_ok _).2 ⟨rfl, nofun⟩
  | cons k L ih =>
    rw [List.mapM_cons]
    exact spec_bind (h _ List.mem_cons_self) fun _ e => spec_bind (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) fun _ e' =>
      (spec_ok _).2 ⟨by rw [List.map_cons, List.map_cons, e.1, e'.1], List.forall_mem_cons.2 ⟨e.2, e'.2⟩⟩
theorem snd_spec {r : Result (α × β)} {P : β → Prop} (h : r ⦃ x => P x.2 ⦄) : (Prod.snd <$> r) ⦃ y => P y ⦄ := by
  rw [map_eq_pure_bind]; exact spec_bind h fun _ p => (spec_ok _).2 p
theorem step_of {x : Result (core.result.Result α freshet.Abort × σ)} {f : α → β} {a : σ → τ} {I : σ → Prop} {y s b z}
    (h : x ⦃ r w => Steps f a I y r w s ⦄) (e : s = .ok (b, z)) : Freshet.Run.step x ⦃ r => f r.1 = b ∧ a r.2 = z ∧ I r.2 ⦄ := by
  refine spec_bind h ?_
  rintro ⟨r | k, w⟩ h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj (h.1.symm.trans e))
    exact (spec_ok _).2 ⟨h1, h2, h.2⟩
  · cases e.symm.trans h.1

theorem word_val {l : ℕ} (h : l < 2 ^ 20) : (word l).val = l := usize_mk_val _ (by have := usize_big; omega)
theorem vector_val {l : List α} (h : l.length ≤ Usize.max) : (vector l).val = l := by rw [vector, dif_pos h, alloc.vec.Vec.from_val]
theorem texts_owned (ok : g.s.Ok) {x y : ℕ → Bytes} (e : ∀ l ∈ u.S, x l = y l) (h : ∀ l ∈ u.S, (x l).length ≤ Usize.max) :
    owned (texts g u x).val = among g u y := by
  have := usize_big; have := ok.2
  rw [texts, deref_val, vector_val (by rw [List.length_map, among, List.length_map, parties_length]; omega), owned, List.map_map,
    among, among, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp]
  split
  · rw [vector_val (by rw [unbytes_length]; exact h l ‹_›), bytes_unbytes, e l ‹_›]
  · rw [vector_val (by simp)]; rfl
theorem vec_fits (v : alloc.vec.Vec U8) : (bytes v.val).length ≤ Usize.max := by rw [bytes_length]; scalar_tac
theorem bytes_sentTo (qs : alloc.vec.Vec (alloc.vec.Vec U8)) (l : ℕ) : bytes (sentTo qs l).val = (owned qs.val)[l - 1]! := by
  rw [sentTo, deref_val, owned]
  by_cases c : l - 1 < qs.val.length
  · simp [c]
  · rw [getElem!_neg qs.val (l - 1) c, getElem!_neg (List.map _ qs.val) (l - 1) (by simpa using c)]; rfl
theorem short_of {l : List U8} {b : Bytes} (e : bytes l = b) (h : b.length < 2 ^ 61) : Short l := by
  rw [Short, ← bytes_length, e]; exact h

end Refine.Freshet.Prepare.Honest
