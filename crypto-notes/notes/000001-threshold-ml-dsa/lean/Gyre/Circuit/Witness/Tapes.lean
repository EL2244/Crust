import Gyre.Circuit.Proof.Prepares
import Gyre.Circuit.Proof.Signs
import Gyre.Online.Witness.Play
/-! # The circuits end on some tapes and are void on others

So the claims on prepared attempts speak of events that occur. -/
noncomputable section
namespace Gyre.Circuit.Witness
open Common Classical
attribute [local irreducible] List.range

theorem places_all {n m : ℕ} {P : ℕ → Prop} (h : ∀ i < n, P i) (hm : m ≤ n) : ∃ p, places n m P = some p := by
  unfold places
  rw [List.filter_eq_self.2 fun i hi => decide_eq_true (h i (List.mem_range.1 hi))]
  exact ⟨_, if_pos (by rwa [List.length_range])⟩
theorem places_none {n m : ℕ} {P : ℕ → Prop} (h : ∀ i < n, ¬ P i) (hm : 0 < m) : places n m P = none := by
  unfold places
  rw [List.filter_eq_nil_iff.2 fun i hi => by simpa using h i (List.mem_range.1 hi)]
  exact if_neg (by simpa using hm.ne')
/-- The square root of 1 that gives the bit 0. -/
def low : Fq := withBit 1 0
theorem low_sq : low * low = 1 := (withBit_sq 1 (.inl rfl)).trans (mul_one 1)
theorem low_ne : low ≠ 0 := left_ne_zero_of_mul (low_sq ▸ one_ne_zero)
theorem bit_low : bitVal low = 0 := bitVal_withBit (by simp) (.inl rfl)
theorem nth_low {n i : ℕ} (h : i < n) : nth (fun _ : Fin n => low) i = low := nth_lt _ h

theorem fits_low : ∃ h, Fits (seg fun _ => low) h := by
  obtain ⟨p, hp⟩ := places_all (n := 80453) (m := 80450) (P := fun i => (seg fun _ => low).a i * (seg fun _ => low).a i ≠ 0)
    (fun i hi => by rw [show (seg fun _ => low).a i = low from nth_low (by omega), low_sq]; exact one_ne_zero) (by norm_num)
  obtain ⟨p', hp'⟩ := places_all (n := 5635) (m := 5632)
    (P := fun i => (seg fun _ => low).t i * ((seg fun _ => low).t i * (seg fun _ => low).t i) ≠ 0)
    (fun i hi => by rw [show (seg fun _ => low).t i = low from nth_low (by omega), low_sq, mul_one]; exact low_ne) (by norm_num)
  obtain ⟨slot, hs⟩ := places_all (n := 2830) (m := 2816)
    (P := fun k => ¬ IsSquare ((seg fun _ => low).sc k ^ 2 * slotX ((seg fun _ => low).bit p) k)) (fun k hk => by
      rw [show (seg fun _ => low).sc k = low from nth_low (by omega), sq, low_sq, one_mul]
      refine (slotX_iff (V := 0) (by norm_num) fun j _ => ?_).2 (by norm_num [q])
      have := places_lt hp (by norm_num) (23 * k + j)
      rw [Seg.bit, show (seg fun _ => low).a (p (23 * k + j)) = low from nth_low (by omega), bit_low]
      simp [bitAt]) (by norm_num)
  exact ⟨⟨p, p', slot⟩, hp, hp', hs⟩
attribute [local irreducible] prepare finish Circ.run places bitsOf tritsOf opens
/-- Some tape gives a prepared attempt, after exactly ten rounds. -/
theorem ten_rounds (A : Mat) : ∃ (τ : Tape Fq) (r : Ready Fq), (prepare A τ).run.2 = some r ∧ (prepare A τ).run.1.length = 10 := by
  obtain ⟨h, hf⟩ := fits_low
  exact ⟨_, _, by rw [prepare_run A hf], by rw [prepare_run A hf]; rfl⟩
/-- For one value of D, every draw is the hidden part of some tape. -/
theorem every_draw (A : Mat) : ∃ d, ∀ δ : Draw, ∃ τ : Tape Fq,
    (prepare A τ).run.2 = some (δ.ready A d) ∧ (prepare A τ).run.1.length = 10 := by
  obtain ⟨τ, r, h1, h2⟩ := ten_rounds A
  obtain ⟨Φ, hΦ⟩ := prepares A
  exact ⟨r.d, fun δ => ⟨(Φ (τ, δ)).1, by rw [hΦ, h1]; rfl, by rw [hΦ]; exact h2⟩⟩
/-- The zero tape is void. -/
theorem zero_void (A : Mat) : (prepare A 0).run.2 = none := prepare_void A fun ⟨h, hf⟩ => by
  have := hf.bits
  rw [places_none (fun i hi => by simp [seg, nth]) (by norm_num)] at this
  cases this
/-- Under every hash, matrix and key some tape gives a signature, after three more openings. -/
theorem signs_somewhere (H : Bytes → Out) (A : Mat) (k : KeyDraw) (mu : Bytes) : ∃ (τ : Tape Fq) (r : Ready Fq) (σ : Sig),
    (prepare A τ).run.2 = some r ∧ (prepare A τ).run.1.length = 10 ∧
    (finish H A (Common.image A k.key) (modq k.key.1) r mu).run.2 = some σ ∧
    (finish H A (Common.image A k.key) (modq k.key.1) r mu).run.1.length = 3 := by
  obtain ⟨d, hd⟩ := every_draw A
  obtain ⟨x, σ, h⟩ := Online.accepted H A k.key d mu (size_key k).1 (size_key k).2
  rw [attempt_law, PMF.mem_support_map_iff] at h
  obtain ⟨δ, -, h⟩ := h
  obtain ⟨τ, h1, h2⟩ := hd δ
  refine ⟨τ, _, σ, h1, h2, by rw [finish_run, h], ?_⟩
  rw [finish_run]
  unfold outcome at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢
  · rfl
  · cases (Prod.ext_iff.1 h).2
theorem ends_opens {α : Type} {n : ℕ} {g : ℕ → Fq × Fq × Fq} {v : ℕ → Fq} {f : (ℕ → Fq) → Circ Fq (Option α)}
    (h : ∀ o, (∀ i < n, o i = gate (g i)) → (f o).run.2 ≠ none) : (opens n g 0 v >>= f).run.2 ≠ none := by
  rw [run_opens]
  exact h _ fun i hi => seen_gate hi
theorem ends_orVoid {α β : Type} {o : Option α} {f : α → Circ Fq (Option β)} {a : α} (e : o = some a)
    (h : (f a).run.2 ≠ none) : (orVoid o f).run.2 ≠ none := by subst e; exact h
/-- Some tape gives a key. -/
theorem key_somewhere : ∃ (κ : KeyTape Fq) (k : Material Fq), (keyPrepare κ).run.2 = some k := by
  refine ⟨fun _ => low, Option.ne_none_iff_exists'.1 ?_⟩
  obtain ⟨p, hp⟩ := places_all (n := 264) (m := 256) (P := fun i => nth (fun _ : Fin 11544 => low) i * nth (fun _ => low) i ≠ 0)
    (fun i hi => by rw [nth_low (by omega), low_sq]; exact one_ne_zero) (by norm_num)
  obtain ⟨p', hp'⟩ := places_all (n := 5640) (m := 5632) (P := fun i => nth (fun _ : Fin 11544 => low) (264 + i) *
      (nth (fun _ : Fin 11544 => low) (264 + i) * nth (fun _ : Fin 11544 => low) (264 + i)) ≠ 0)
    (fun i hi => by rw [nth_low (by omega), low_sq, mul_one]; exact low_ne) (by norm_num)
  unfold keyPrepare
  refine ends_opens fun o₁ h₁ => ?_
  refine ends_orVoid ((bitsOf_eq (by norm_num) fun i hi => ?_).trans (congrArg _ hp)) ?_
  · rw [h₁ i (by omega), if_pos hi]; simp [gate]
  have hsq (i : ℕ) (hi : i < 5640) : held (o₁ (264 + i)) (nth (fun _ : Fin 11544 => low) (5904 + i)) =
      nth (fun _ : Fin 11544 => low) (264 + i) * nth (fun _ : Fin 11544 => low) (264 + i) := by
    rw [h₁ _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]; exact held_gate _ _ _
  refine ends_opens fun o₂ h₂ => ?_
  refine ends_orVoid ((tritsOf_eq (by norm_num) hsq fun i hi => ?_).trans (congrArg _ hp')) ?_
  · rw [h₂ i hi]; simp only [gate, hsq i hi, sub_zero]
  rw [run_pure]
  exact Option.some_ne_none _
end Gyre.Circuit.Witness
