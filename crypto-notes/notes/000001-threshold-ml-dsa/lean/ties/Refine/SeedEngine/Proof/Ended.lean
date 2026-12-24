import Refine.SeedEngine.Proof.Keys
/-! # What the signers read of strings that end with a digest, and of the kind of keys -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine

/-- whole and the cut that follows it, as one step. -/
theorem whole_cut {β} (s : String) (h : Label s) (b : Slice U8) (none' : Result β) (k : Usize → Slice U8 → Result β) (post : β → Prop)
    (torn : bytes b.val ≠ ended s ((bytes b.val).take ((bytes b.val).length - 64)) → none' ⦃ post ⦄)
    (good : ∀ (n : Usize) (u : Slice U8), bytes b.val = ended s ((bytes b.val).take ((bytes b.val).length - 64)) → n.val = u.val.length →
      bytes u.val = (bytes b.val).take ((bytes b.val).length - 64) → k n u ⦃ post ⦄) :
    (do let o ← hash.whole (toStr s) b
        match o with
        | none => none'
        | some n => do
          let u ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) b { «end» := n }
          k n u) ⦃ post ⦄ := by
  step with whole_spec s h b as ⟨o, ho⟩
  rcases o with _ | n
  · exact torn fun e => ho ⟨_, e⟩
  obtain ⟨hn, e⟩ := ho
  have l : (bytes b.val).length - 64 = n.val := by rw [bytes_length]; omega
  step as ⟨u, hu, lu⟩
  refine good n u (l ▸ e) (by simp [hu, List.slice]; omega) ?_
  rw [l, hu, ← bytes_take]; simp [List.slice]
theorem ended_cut (s : String) (x : Common.Bytes) : (ended s x).take ((ended s x).length - 64) = x := by
  rw [ended_length, Nat.add_sub_cancel, ended_take]
theorem sealed_eq (k : keys.Keys) : sealed.Keys.sealed k = ok k.«seal».isSome := by
  unfold sealed.Keys.sealed; cases k.«seal» <;> rfl
theorem family_eq (k : keys.Keys) : keys.Keys.family k = ok k.tag.digest.deref := rfl
theorem family_empty (k : keys.Keys) : core.slice.Slice.is_empty k.tag.digest.deref = ok (decide (k.tag.digest.val = [])) := by
  unfold core.slice.Slice.is_empty
  congr 1
  cases e : k.tag.digest.val <;> simp [Slice.length, e]
/-- Each form of streams of this build is one of the first two. -/
theorem long_named {β} (a : keys.Long) (k : Bool → Bool → Result β) : ∃ x y, (x || y) = true ∧
    (do let x ← keys.Long.Insts.CoreCmpPartialEqLong.eq a .Aes
        let y ← keys.Long.Insts.CoreCmpPartialEqLong.eq a .Keccak
        k x y) = k x y := by
  cases a
  · exact ⟨true, false, rfl, by simp [keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, keys.Long.read_discriminant]⟩
  · exact ⟨false, true, rfl, by simp [keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, keys.Long.read_discriminant]⟩

end Refine.SeedEngine.Proof
