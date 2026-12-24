import Refine.Nunatak.Proof.RelationsBase
/-! # Writing the words of a part, one word of 64 coordinates at a time -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak _root_.Nunatak.Adder nunatak
open nunatak.adder (Side Planes Shares)
open Classical

/-- The target bits: factor slot s and constant j of coordinate c. -/
def tgtF (rels : ℕ → List (List Bit × Bit)) (c s : ℕ) : Bit := (factorsOf (rels c)).getD s 0
def tgtL (rels : ℕ → List (List Bit × Bit)) (c j : ℕ) : Bit := (constsOf (rels c)).getD j 0

variable (rels : ℕ → List (List Bit × Bit)) (F R words : ℕ)
/-- The words before k hold their targets, and the later words are zero. -/
def Done (k : ℕ) (P : nunatak.adder.Part) : Prop :=
  Shaped P.factors F words ∧ Shaped P.linear R words ∧ ∀ w < words, ∀ t < 64,
    (∀ s, bit (wd P.factors s w).val t = if w < k then tgtF rels (64 * w + t) s else 0) ∧
    ∀ j, bit (wd P.linear j w).val t = if w < k then tgtL rels (64 * w + t) j else 0
/-- Inside word w: the slots dF and the constants dL hold their targets, the others of word w are zero, and the other
words are those of P₀. -/
def InWord (P₀ : nunatak.adder.Part) (w : ℕ) (dF dL : ℕ → Prop) (P : nunatak.adder.Part) : Prop :=
  Shaped P.factors F words ∧ Shaped P.linear R words ∧
  (∀ s w', w' < words → w' ≠ w → wd P.factors s w' = wd P₀.factors s w') ∧
  (∀ j w', w' < words → w' ≠ w → wd P.linear j w' = wd P₀.linear j w') ∧ ∀ t < 64,
    (∀ s, bit (wd P.factors s w).val t = if dF s then tgtF rels (64 * w + t) s else 0) ∧
    ∀ j, bit (wd P.linear j w).val t = if dL j then tgtL rels (64 * w + t) j else 0
variable {rels F R words}
theorem Done.start {P : nunatak.adder.Part} (h1 : Shaped P.factors F words) (h2 : Shaped P.linear R words)
    (z1 : ∀ j : ℕ, (P.factors.data.val[j]!).val = 0) (z2 : ∀ j : ℕ, (P.linear.data.val[j]!).val = 0) :
    Done rels F R words 0 P :=
  ⟨h1, h2, fun w _ t _ => ⟨fun s => by rw [wd, z1, bit_zero, if_neg (by omega)],
    fun j => by rw [wd, z2, bit_zero, if_neg (by omega)]⟩⟩
theorem Done.inWord {k : ℕ} {P : nunatak.adder.Part} (h : Done rels F R words k P) (hk : k < words) :
    InWord rels F R words P k (fun _ => False) (fun _ => False) P := by
  refine ⟨h.1, h.2.1, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun t ht => ⟨fun s => ?_, fun j => ?_⟩⟩
  · rw [(h.2.2 k hk t ht).1 s, if_neg (lt_irrefl k), if_neg id]
  · rw [(h.2.2 k hk t ht).2 j, if_neg (lt_irrefl k), if_neg id]
theorem InWord.done {k : ℕ} {P₀ P : nunatak.adder.Part} (h₀ : Done rels F R words k P₀) (hk : k < words)
    (h : InWord rels F R words P₀ k (fun _ => True) (fun _ => True) P) : Done rels F R words (k + 1) P := by
  obtain ⟨s1, s2, o1, o2, h⟩ := h
  refine ⟨s1, s2, fun w hw t ht => ⟨fun s => ?_, fun j => ?_⟩⟩
  · by_cases e : w = k
    · subst e; rw [(h t ht).1 s, if_pos trivial, if_pos (by omega)]
    · rw [o1 s w hw e, (h₀.2.2 w hw t ht).1 s]; exact if_congr (by omega) rfl rfl
  · by_cases e : w = k
    · subst e; rw [(h t ht).2 j, if_pos trivial, if_pos (by omega)]
    · rw [o2 j w hw e, (h₀.2.2 w hw t ht).2 j]; exact if_congr (by omega) rfl rfl
/-- A write of a factor slot at word w whose bits are the targets. -/
theorem InWord.setF {P₀ P : nunatak.adder.Part} {w : ℕ} {dF dL : ℕ → Prop} (h : InWord rels F R words P₀ w dF dL P)
    (hw : w < words) (p : Usize) (u : U64) (hp : p.val < F) (hu : ∀ t < 64, bit u.val t = tgtF rels (64 * w + t) p.val)
    (wu : Usize) (ew : wu.val = w) :
    adder.Planes.set P.factors p wu u ⦃ Q => InWord rels F R words P₀ w (fun s => dF s ∨ s = p.val) dL
      { P with factors := Q } ⦄ := by
  obtain ⟨s1, s2, o1, o2, h⟩ := h
  refine spec_mono (planes_set_spec s1 p wu u hp (ew ▸ hw)) fun Q ⟨q1, q2⟩ => ⟨q1, s2, fun s w' hw' ne => ?_, o2,
    fun t ht => ⟨fun s => ?_, (h t ht).2⟩⟩
  · rw [q2 s w' hw', if_neg (by rw [ew]; exact fun x => ne x.2), o1 s w' hw' ne]
  · rw [q2 s w (ew ▸ hw)]
    by_cases e : s = p.val
    · rw [if_pos ⟨e, ew.symm⟩, hu t ht, e]; simp
    · rw [if_neg (fun x => e x.1), (h t ht).1 s]; simp [e]
/-- A write of a constant at word w whose bits are the targets. -/
theorem InWord.setL {P₀ P : nunatak.adder.Part} {w : ℕ} {dF dL : ℕ → Prop} (h : InWord rels F R words P₀ w dF dL P)
    (hw : w < words) (p : Usize) (u : U64) (hp : p.val < R) (hu : ∀ t < 64, bit u.val t = tgtL rels (64 * w + t) p.val)
    (wu : Usize) (ew : wu.val = w) :
    adder.Planes.set P.linear p wu u ⦃ Q => InWord rels F R words P₀ w dF (fun j => dL j ∨ j = p.val)
      { P with linear := Q } ⦄ := by
  obtain ⟨s1, s2, o1, o2, h⟩ := h
  refine spec_mono (planes_set_spec s2 p wu u hp (ew ▸ hw)) fun Q ⟨q1, q2⟩ => ⟨s1, q1, o1, fun j w' hw' ne => ?_,
    fun t ht => ⟨(h t ht).1, fun j => ?_⟩⟩
  · rw [q2 j w' hw', if_neg (by rw [ew]; exact fun x => ne x.2), o2 j w' hw' ne]
  · rw [q2 j w (ew ▸ hw)]
    by_cases e : j = p.val
    · rw [if_pos ⟨e, ew.symm⟩, hu t ht, e]; simp
    · rw [if_neg (fun x => e x.1), (h t ht).2 j]; simp [e]
theorem InWord.mono {P₀ P : nunatak.adder.Part} {w : ℕ} {dF dL dF' dL' : ℕ → Prop} (h : InWord rels F R words P₀ w dF dL P)
    (a : ∀ s, dF s ↔ dF' s) (b : ∀ j, dL j ↔ dL' j) : InWord rels F R words P₀ w dF' dL' P := by
  obtain ⟨s1, s2, o1, o2, h⟩ := h
  exact ⟨s1, s2, o1, o2, fun t ht => ⟨fun s => by rw [(h t ht).1 s]; exact if_congr (a s) rfl rfl,
    fun j => by rw [(h t ht).2 j]; exact if_congr (b j) rfl rfl⟩⟩
/-- The slots beyond F and the constants beyond R have zero targets, so they count as done. -/
theorem InWord.all {P₀ P : nunatak.adder.Part} {w : ℕ} (h : InWord rels F R words P₀ w (· < F) (· < R) P)
    (zF : ∀ c s, F ≤ s → tgtF rels c s = 0) (zL : ∀ c j, R ≤ j → tgtL rels c j = 0) :
    InWord rels F R words P₀ w (fun _ => True) (fun _ => True) P := by
  obtain ⟨s1, s2, o1, o2, h⟩ := h
  refine ⟨s1, s2, o1, o2, fun t ht => ⟨fun s => ?_, fun j => ?_⟩⟩
  · rw [(h t ht).1 s, if_pos trivial]; split_ifs with c; · rfl
    · rw [zF _ _ (by omega)]
  · rw [(h t ht).2 j, if_pos trivial]; split_ifs with c; · rfl
    · rw [zL _ _ (by omega)]

end Refine.Nunatak
