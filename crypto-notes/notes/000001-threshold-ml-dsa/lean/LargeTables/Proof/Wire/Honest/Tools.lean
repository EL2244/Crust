import LargeTables.Proof.Wire.Honest.Defs
import SeedEngine.Proof.Pads
import Common.LowBits.Proof.Prog

/-! # Honest runs on messages: code with one end, ranks, and sums of points that vanish on C⁺ -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open Common.LowBits (fixed_bind fixed_pure)

section Det
variable {X : Type} {Y : X → Type} {o : (x : X) → Y x} {α β : Type}
/-- The code has one end under the functions o. -/
def Det (o : (x : X) → Y x) (q : Prog X Y α) (a : α) : Prop := fixed o q = PMF.pure a
theorem Det.pure (a : α) : Det o (pure a) a := rfl
theorem Det.call (x : X) : Det o (call x) (o x) := rfl
theorem Det.bind {q : Prog X Y α} {f : α → Prog X Y β} {a b} (h : Det o q a) (h' : Det o (f a) b) : Det o (q >>= f) b := by
  rw [Det, fixed_bind, h, PMF.pure_bind]; exact h'
theorem Det.map {q : Prog X Y α} (f : α → β) {a} (h : Det o q a) : Det o (f <$> q) (f a) := h.bind (.pure _)
theorem Det.cast {q : Prog X Y α} {a b} (h : Det o q a) (e : a = b) : Det o q b := e ▸ h
theorem Det.ite (c : Prop) [Decidable c] {q q' : Prog X Y α} {a a'} (h : Det o q a) (h' : Det o q' a') : Det o (if c then q else q') (if c then a else a') := by
  split <;> assumption
theorem Det.each {n : ℕ} {f : Fin n → Prog X Y α} {a : Fin n → α} (h : ∀ i, Det o (f i) (a i)) : Det o (each n f) a := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih => exact (h 0).bind ((ih fun i => h i.succ).bind (congrArg PMF.pure (Fin.cons_self_tail a)))
theorem Det.mapM {ι : Type} {f : ι → Prog X Y α} {a : ι → α} (h : ∀ i, Det o (f i) (a i)) (l : List ι) : Det o (l.mapM f) (l.map a) := by
  induction l with
  | nil => rw [List.mapM_nil]; rfl
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind (ih.bind (.pure _))
end Det

variable {p : Profile}
theorem rank_lt {S : Finset p.Party} {k : p.Party} (hk : k ∈ S) : #{l ∈ S | l < k} < #S :=
  card_lt_card ⟨filter_subset _ _, fun h => by simpa using h hk⟩
theorem rank_mono {S : Finset p.Party} {a b : p.Party} (ha : a ∈ S) (h : a < b) : #{l ∈ S | l < a} < #{l ∈ S | l < b} :=
  card_lt_card ⟨fun l hl => mem_filter.2 ⟨(mem_filter.1 hl).1, (mem_filter.1 hl).2.trans h⟩, fun k => by simpa using k (mem_filter.2 ⟨ha, h⟩)⟩
theorem card_keepers {S : Finset p.Party} (h : p.f + 1 ≤ #S) : #(keepers S) = p.f + 1 := by
  let r (k : p.Party) := #{l ∈ S | l < k}
  have inj : Set.InjOn r S := fun a ha b hb e => by
    rcases lt_trichotomy a b with c | c | c
    exacts [absurd e (rank_mono ha c).ne, c, absurd e.symm (rank_mono hb c).ne]
  have img : S.image r = range #S := eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx; exact mem_range.2 (rank_lt hk)) (by rw [card_image_of_injOn inj, card_range])
  rw [← card_image_of_injOn (inj.mono (show (keepers S : Set p.Party) ⊆ S from filter_subset _ _)), keepers,
    show {g ∈ S | #{l ∈ S | l < g} ≤ p.f}.image r = (S.image r).filter (· ≤ p.f) from by
      ext x; simp only [mem_image, mem_filter]
      exact ⟨fun ⟨k, ⟨a, b⟩, e⟩ => ⟨⟨k, a, e⟩, e ▸ b⟩, fun ⟨⟨k, a, e⟩, b⟩ => ⟨k, ⟨a, (e ▸ b : r k ≤ p.f)⟩, e⟩⟩, img]
  rw [show (range #S).filter (· ≤ p.f) = range (p.f + 1) by ext; simp; omega, card_range]

/-- Points that vanish on C sum to their value over the others. -/
theorem sum_off {H A : Type} [DecidableEq H] [CommRing A] {π : Points H A} {a v : A} {d : ℕ} {y : H → A} (h : π.Shares a Set.univ d y v) {S C : Finset H} (hd : d < #S)
    (z : ∀ j ∈ C, y j = 0) : ∑ j ∈ S \ C, π.weight a S j * y j = v := by
  rw [← h.interpolate (Set.subset_univ _) hd]
  exact sum_subset sdiff_subset fun j hj n => by rw [z j (by_contra fun c => n (mem_sdiff.2 ⟨hj, c⟩)), mul_zero]
theorem passes_cell (κ : Kit) (x : ℤ) : κ.Passes ((Fin.ofNat 128 (x % 128).toNat).val : ℤ) ↔ κ.Passes x := by
  have : (((Fin.ofNat 128 (x % 128).toNat).val : ℕ) : ℤ) = x % 128 := by simp only [Fin.val_ofNat]; omega
  rw [this, Kit.Passes, Kit.Passes, show ((κ.cell : ℤ) - x % 128 - 5) % 128 = (κ.cell - x - 5) % 128 by omega]

end LargeTables.Wire.Calm
