import Refine.Aggregate.Proof.Frames
import Refine.Flat.Statement.Game
/-! # Functions patched on frames -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common Aggregate.Iop Refine.Aggregate

namespace Framing
variable {In A : Type} {Φ : Framing In}

/-- Frames are one to one as slices. -/
def Inj (Φ : Framing In) : Prop := ∀ z z' : In × ℕ, 8 * z.2 < Φ.width z.1 → 8 * z'.2 < Φ.width z'.1 →
  slice (Φ.frame z.1 z.2) = slice (Φ.frame z'.1 z'.2) → z = z'
/-- Frames are short, and one to one as bytes. -/
def Raw (Φ : Framing In) : Prop := (∀ c j, (Φ.frame c j).length ≤ 2 ^ 31) ∧
  ∀ c c' j j', 8 * j < Φ.width c → 8 * j' < Φ.width c' → Φ.frame c j = Φ.frame c' j' → (c, j) = (c', j')

theorem Raw.inj (h : Φ.Raw) : Φ.Inj := fun _ _ h1 h2 e => h.2 _ _ _ _ h1 h2 (slice_inj (h.1 _ _) (h.1 _ _) e)

theorem source_frame (hi : Φ.Inj) {z : In × ℕ} (h : 8 * z.2 < Φ.width z.1) : Φ.source (slice (Φ.frame z.1 z.2)) = some z := by
  have e : ∃ y : In × ℕ, 8 * y.2 < Φ.width y.1 ∧ slice (Φ.frame y.1 y.2) = slice (Φ.frame z.1 z.2) := ⟨z, h, rfl⟩
  rw [source, dif_pos e, hi _ _ e.choose_spec.1 h e.choose_spec.2]
theorem source_some {x : Slice U8} {z : In × ℕ} (h : Φ.source x = some z) :
    8 * z.2 < Φ.width z.1 ∧ slice (Φ.frame z.1 z.2) = x := by
  unfold source at h
  split_ifs at h with e
  cases h
  exact e.choose_spec
theorem source_none {x : Slice U8} (h : ∀ z : In × ℕ, 8 * z.2 < Φ.width z.1 → slice (Φ.frame z.1 z.2) ≠ x) :
    Φ.source x = none := dif_neg fun ⟨z, h1, h2⟩ => h z h1 h2
theorem of_source_none {x : Slice U8} (h : Φ.source x = none) (z : In × ℕ) (hz : 8 * z.2 < Φ.width z.1) :
    slice (Φ.frame z.1 z.2) ≠ x := fun e => by
  rw [source, dif_pos ⟨z, hz, e⟩] at h
  cases h

theorem block_byte (z : In × ℕ) (v : ℕ → Word) (d : Block) {k : ℕ} (hk : k < 64) :
    (Φ.block z v d).val[k]!.val = if 8 * z.2 + k / 8 < Φ.width z.1
      then (v (8 * z.2 + k / 8)).val / 256 ^ (k % 8) % 256 else d.val[k]!.val := by
  have e : (Φ.block z v d).val = List.ofFn _ := Array.from_val ..
  rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hk, Option.getD_some, apply_ite UScalar.val]
  exact if_congr Iff.rfl (byte_mk _) rfl

theorem frames_patch (hi : Φ.Inj) (H : In → ℕ → Word) (r : Sha) : Φ.Frames (Φ.patch H r) H := by
  intro c w hw
  rw [read, patch, source_frame hi (z := (c, w / 8)) (by dsimp only; omega)]
  refine word_ext fun b hb => ?_
  have e : 8 * (w / 8) + (8 * (w % 8) + b) / 8 = w := by omega
  rw [wordAt_byte _ (by omega) hb, Option.elim_some, block_byte _ _ _ (by omega), if_pos (by dsimp only; omega),
    show (8 * (w % 8) + b) % 8 = b by omega]
  simp only [e]

theorem Inj.apart (hi : Φ.Inj) : Φ.Apart := ⟨hi, frames_patch hi⟩

/-! ## A uniform value, patched into a uniform function, leaves it uniform -/

variable {w : ℕ}
def taken (Φ : Framing In) (G : In → Fin w → Word) (r : Sha) : In → Fin w → Word :=
  fun c i => if i.val < Φ.width c then Φ.read r c i else G c i
def swap (Φ : Framing In) (p : (In → Fin w → Word) × Sha) : (In → Fin w → Word) × Sha :=
  (Φ.taken p.1 p.2, Φ.patch (fun c => padded (p.1 c)) p.2)

theorem swap_swap (hi : Φ.Inj) (hw : ∀ c, Φ.width c ≤ w) : Function.Involutive (Φ.swap (w := w)) := by
  rintro ⟨G, r⟩
  refine Prod.ext (funext fun c => funext fun i => ?_) (funext fun x => ?_)
  · show Φ.taken (Φ.taken G r) (Φ.patch (fun c => padded (G c)) r) c i = G c i
    unfold taken
    split_ifs with h
    · rw [← frames_patch hi _ r c i h, padded, dif_pos i.2]
    · rfl
  · show Φ.patch (fun c => padded (Φ.taken G r c)) (Φ.patch (fun c => padded (G c)) r) x = r x
    unfold patch
    cases e : Φ.source x with
    | none => rfl
    | some z =>
      obtain ⟨-, rfl⟩ := source_some e
      refine block_ext fun k hk => ?_
      simp only [Option.elim_some]
      rw [block_byte _ _ _ hk]
      split_ifs with h
      · rw [padded, dif_pos (h.trans_le (hw _)), taken, if_pos h, read]
        dsimp only
        rw [show (8 * z.2 + k / 8) / 8 = z.2 by omega, show (8 * z.2 + k / 8) % 8 = k / 8 by omega,
          wordAt_byte _ (by omega) (by omega), show 8 * (k / 8) + k % 8 = k by omega]
      · rw [block_byte _ _ _ hk, if_neg h]

theorem patch_unif (hi : Φ.Inj) (hw : ∀ c, Φ.width c ≤ w) [Fintype (Slice U8)] [Fintype Block]
    (i : Fintype (In → Fin w → Word)) (n : Nonempty (In → Fin w → Word)) {Q α : Type} {R : Q → Type} (k : Sha → Prog Q R α) :
    (sample (@unif _ i n) >>= fun G => sample (unif Sha) >>= fun r => k (Φ.patch (fun c => padded (G c)) r)).Same
      (sample (unif Sha) >>= k) := by
  have pair (f : (In → Fin w → Word) → Sha → Prog Q R α) := Prog.Same.sample_pair (@unif _ i n) (unif Sha) f
  simp only [← unif_prod] at pair
  exact (pair fun G r => k (Φ.patch (fun c => padded (G c)) r)).trans <|
    (Prog.Same.sample_unif_equiv (swap_swap hi hw).toPerm fun p => k p.2).trans <|
    (pair fun _ r => k r).symm.trans (Prog.Same.sample_const _ _)

/-! ## Two framings side by side -/

def left (Ψ : Framing (In ⊕ A)) : Framing In := ⟨fun c => Ψ.frame (.inl c), fun c => Ψ.width (.inl c)⟩
def right (Ψ : Framing (In ⊕ A)) : Framing A := ⟨fun c => Ψ.frame (.inr c), fun c => Ψ.width (.inr c)⟩
variable {Ψ : Framing (In ⊕ A)}

theorem Inj.left (h : Ψ.Inj) : Ψ.left.Inj := fun z z' h1 h2 e => by
  have := h (.inl z.1, z.2) (.inl z'.1, z'.2) h1 h2 e
  exact Prod.ext (Sum.inl.inj (Prod.mk.inj this).1) (Prod.mk.inj this).2
theorem Inj.right (h : Ψ.Inj) : Ψ.right.Inj := fun z z' h1 h2 e => by
  have := h (.inr z.1, z.2) (.inr z'.1, z'.2) h1 h2 e
  exact Prod.ext (Sum.inr.inj (Prod.mk.inj this).1) (Prod.mk.inj this).2

theorem patch_sum (h : Ψ.Inj) (H : In → ℕ → Word) (H' : A → ℕ → Word) (r : Sha) :
    Ψ.patch (Sum.elim H H') r = Ψ.right.patch H' (Ψ.left.patch H r) := funext fun x => by
  unfold patch
  cases e : Ψ.source x with
  | none =>
    rw [source_none (Φ := Ψ.right) fun z hz => of_source_none e (.inr z.1, z.2) hz,
      source_none (Φ := Ψ.left) fun z hz => of_source_none e (.inl z.1, z.2) hz]
    rfl
  | some z =>
    obtain ⟨hz, rfl⟩ := source_some e
    obtain ⟨c | a, j⟩ := z
    · rw [source_none (Φ := Ψ.right) fun y hy e' => nomatch h (.inr y.1, y.2) (.inl c, j) hy hz e']
      have e1 := source_frame h.left (z := (c, j)) hz
      show _ = Option.elim (Ψ.left.source (slice (Ψ.left.frame c j))) _ _
      rw [e1]
      rfl
    · have e1 := source_frame h.right (z := (a, j)) hz
      have e2 := source_none (Φ := Ψ.left) fun y hy e' => nomatch h (.inl y.1, y.2) (.inr a, j) hy hz e'
      show _ = Option.elim (Ψ.right.source (slice (Ψ.right.frame a j))) _ _
      rw [e1]
      show _ = Ψ.right.block _ _ (Option.elim (Ψ.left.source (slice (Ψ.frame (.inr a) j))) _ _)
      rw [e2]
      rfl

/-! ## The streams -/

theorem pad_pair : (pad "aggregate/flat-pair").length = 64 := by decide

theorem Raw.withStreams (h : Φ.Raw) (hl : ∀ c j, 0 < Φ.width c → (Φ.frame c j).take 64 ≠ pad "aggregate/flat-pair") :
    Φ.withStreams.Raw := by
  have head (α j) : (Φ.withStreams.frame (.inr α) j).take 64 = pad "aggregate/flat-pair" := by
    simp only [Framing.withStreams, begun_eq, List.append_assoc]
    exact List.take_left' pad_pair
  refine ⟨?_, ?_⟩
  · rintro (c | α) j
    · exact h.1 c j
    · simp only [Framing.withStreams, begun_eq, List.length_append, pad_pair, bytesOf_length, le_length, List.length_ofFn]
      omega
  · rintro (c | α) (c' | α') j j' h1 h2 e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2 c c' j j' h1 h2 e)
      rfl
    · exact absurd ((congrArg (List.take 64) e).trans (head _ _)) (hl c j (Nat.zero_lt_of_lt h1))
    · exact absurd ((congrArg (List.take 64) e.symm).trans (head _ _)) (hl c' j' (Nat.zero_lt_of_lt h2))
    · simp only [Framing.withStreams, begun_eq, List.append_assoc, List.append_cancel_left_eq] at e
      have h1 : 8 * j < 5474 := h1
      have h2 : 8 * j' < 5474 := h2
      obtain ⟨e1, e2⟩ := le_app (by omega) (by omega) e
      subst e1
      obtain rfl := List.ofFn_injective (List.append_cancel_left e2)
      rfl

/-- The framing with no input, and the framing of the streams alone. -/
abbrev empty : Framing Empty := ⟨fun c => c.elim, fun c => c.elim⟩
@[inherit_doc empty]
abbrev streams : Framing (Fin 8 → Fin 256) := empty.withStreams.right

theorem empty_inj : empty.withStreams.Inj :=
  (Raw.withStreams ⟨fun c => c.elim, fun c => c.elim⟩ fun c => c.elim).inj
theorem withStreams_eq (T : (Fin 8 → Fin 256) → Fin 5474 → Word) (H : Sha) :
    Refine.Flat.withStreams T H = streams.patch (fun α => padded (T α)) H := by
  rw [Refine.Flat.withStreams, patch_sum empty_inj]
  congr 1
  funext x
  rw [patch, source_none fun z => z.1.elim]
  rfl
theorem patch_both (h : Φ.withStreams.Inj) (G : In → Fin w → Word) (T : (Fin 8 → Fin 256) → Fin 5474 → Word) (r : Sha) :
    Φ.withStreams.patch (both G T) r = Refine.Flat.withStreams T (Φ.patch (fun c => padded (G c)) r) := by
  rw [withStreams_eq, both, patch_sum h]
  rfl
/-- A function that frames G also frames the streams that it gives. -/
theorem framed (hw : ∀ c, Φ.width c ≤ w) (h : Sha) : ∃ (G : In → Fin w → Word) (T : (Fin 8 → Fin 256) → Fin 5474 → Word),
    Φ.withStreams.Frames h (both G T) := by
  refine ⟨fun c i => Φ.withStreams.read h (.inl c) i, fun α i => Φ.withStreams.read h (.inr α) i, ?_⟩
  rintro (c | α) i hi
  · exact dif_pos (hi.trans_le (hw c))
  · exact dif_pos hi
theorem frames_both {h : Sha} {G : In → Fin w → Word} (hG : Φ.Frames h fun c => padded (G c)) :
    Φ.withStreams.Frames h (both G fun α (i : Fin 5474) => Φ.withStreams.read h (.inr α) i) := by
  rintro (c | α) i hi
  · exact hG c i hi
  · exact dif_pos hi

end Framing
end Refine.Flat
