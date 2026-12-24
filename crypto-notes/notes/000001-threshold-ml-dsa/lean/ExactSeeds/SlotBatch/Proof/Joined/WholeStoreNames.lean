import ExactSeeds.SlotBatch.Proof.Joined.WholeGround
/-! # The stored keys that labels name -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Store
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Has hiddenKeys)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {C : Finset G.H} {k : ℕ}
  {δ : ℝ} {apart : ℕ} {kid : S.Kid}

theorem answersOf_table {E : SeedEngine.Setting} [E.Chosen] (t : E.Answers) (u : E.Use) : answersOf t.table u = t u := by
  cases u <;> rfl
theorem valuesOf_table (t : (u : Use G) → u.Ans) (u : Use G) : valuesOf (Use.table t) u = t u := by
  cases u <;> rfl

/-- The label of a run names a key of party `i`. -/
def Owns (i : G.H) (u : Use G) : Prop :=
  match u.key with
  | .inl U => i ∉ U.1
  | .inr (.inl a) => i ∈ a ∧ ¬ a.IsDiag
  | .inr (.inr B) => i ∈ B ∧ B ∈ G.family
theorem owns_of_wanted {J : Setup Γ G} {books : List J.Book} {i : G.H} {v : G.Sight} {u : Use G} (h : Use.Wanted books i v u) :
    Owns i u := by
  cases u with
  | seed x U => exact h.1
  | pad r g a => exact ⟨h.1, h.2.1⟩
  | verdict g w a => exact ⟨h.1, h.2.1⟩
  | mac g l w => exact ⟨by rcases h.1 with rfl | rfl <;> simp, by simpa using h.2.1⟩
  | cover r g B => exact ⟨h.1, h.2.1⟩

theorem diag_map {α β : Type} (e : α ≃ β) (a : Sym2 α) : (a.map e).IsDiag ↔ a.IsDiag := by
  induction a using Sym2.ind with | _ x y => simp
theorem mem_map_sym {α β : Type} (e : α ≃ β) (a : Sym2 α) (x : α) : e x ∈ a.map e ↔ x ∈ a := by
  induction a using Sym2.ind with | _ y z => simp
theorem all_map_sym {α β : Type} (e : α ≃ β) (a : Sym2 α) (q : β → Prop) : (∀ j ∈ a.map e, q j) ↔ ∀ j ∈ a, q (e j) := by
  induction a using Sym2.ind with | _ y z => simp

theorem has_run (g : Given Y C k δ apart) {i : G.H} {u : Use G} (h : Owns i u) : Has (G := S.E) (S.holder i) (Y.name kid (.inr u)) := by
  unfold Owns at h
  simp only [Keyring.name]
  split <;> rename_i e <;> rw [e] at h
  · simpa [Has] using h
  · exact ⟨(mem_map_sym _ _ _).2 h.1, fun d => h.2 ((diag_map _ _).1 d)⟩
  · exact ⟨(mem_map' S.holder.toEmbedding).2 h.1, (g.reads.family _).1 h.2⟩
theorem has_batch (g : Given Y C k δ apart) {j : kid.J.E.H} {u : kid.J.E.Use} (h : Has j u.key) :
    Has (G := S.E) (S.holder (kid.J.holder.symm j)) (Y.name kid (.inl u)) := by
  simp only [Keyring.name]
  split <;> rename_i e <;> rw [e] at h
  · exact fun m => h ((mem_map' (kid.J.holder.symm.trans S.holder).toEmbedding).1 m)
  · exact ⟨(mem_map_sym (kid.J.holder.symm.trans S.holder) _ _).2 h.1,
      fun d => h.2 ((diag_map (kid.J.holder.symm.trans S.holder) _).1 d)⟩
  · exact ⟨(mem_map' (kid.J.holder.symm.trans S.holder).toEmbedding).2 h.1, (g.reads.covers _ _).1 h.2⟩

theorem corrupt_keys (g : Given Y C k δ apart) (i : G.H) : S.holder i ∈ S.E.corrupt ↔ i ∈ C := by
  rw [g.keys.sets.2.1]; exact mem_map' S.holder.toEmbedding
theorem corrupt_batch (g : Given Y C k δ apart) (j : kid.J.E.H) :
    S.holder (kid.J.holder.symm j) ∈ S.E.corrupt ↔ j ∈ kid.J.E.corrupt := by
  rw [corrupt_keys g, (g.batches _).sets.2.1]; simp [mem_map_equiv]
theorem secret_iff (g : Given Y C k δ apart) (l : Label kid) : Y.name kid l ∈ hiddenKeys {S.E.plus} ↔ Secret C kid l := by
  rcases l with u | u
  · simp only [Keyring.name, Secret]
    split <;> rename_i e <;> rw [e] <;> simp only [hiddenKeys, mem_filter, mem_univ, true_and, mem_singleton]
    · rename_i U
      rw [Subtype.ext_iff, Subtype.ext_iff, g.keys.sets.2.2, (g.batches _).sets.2.2]
      constructor
      · intro h; ext j
        have := Finset.ext_iff.1 h (S.holder (kid.J.holder.symm j))
        simpa [mem_map_equiv] using this
      · intro h; ext j; dsimp only; rw [h, mem_map_equiv, mem_map_equiv, mem_map_equiv]; simp
    · refine and_congr ?_ (not_congr (diag_map (kid.J.holder.symm.trans S.holder) _))
      exact (all_map_sym (kid.J.holder.symm.trans S.holder) _ _).trans
        (forall₂_congr fun j _ => not_congr (corrupt_batch g j))
    · refine and_congr ?_ (g.reads.covers _ _).symm
      simp only [disjoint_left, mem_map_equiv]
      constructor
      · intro h j m c
        exact h (a := S.holder (kid.J.holder.symm j)) (by simpa using m) ((corrupt_batch g j).2 c)
      · intro h j m c
        exact h m ((corrupt_batch g _).1 (by simpa using c))
  · simp only [Keyring.name, Secret, Quiet]
    split <;> rename_i e <;> rw [e] <;> simp only [hiddenKeys, mem_filter, mem_univ, true_and, mem_singleton]
    · rw [Subtype.ext_iff, Subtype.ext_iff, g.keys.sets.2.2]
      exact map_inj
    · refine and_congr ?_ (not_congr (diag_map _ _))
      exact (all_map_sym _ _ _).trans (forall₂_congr fun j _ => not_congr (corrupt_keys g j))
    · refine and_congr ?_ (g.reads.family _).symm
      rw [g.keys.sets.2.1, disjoint_map]
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Store
