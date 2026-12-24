import Sylvanite.Spec.Code.Hashing
import Sylvanite.Spec.Lemmas.Code.SpongeOverMore
import Sylvanite.Spec.Lemmas.Math.SpongeKeccak
import Sylvanite.Spec.Lemmas.Eqns.Impl.Permuting
/-! The hash layer of the code computes SHAKE256, and every function has a hash layer. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite
open Impl Hash Fips202

/-- The code of src/keccak.rs. -/
@[reducible] def Permuting.keccak : Permuting keccakState where
  toPerm := Perm.keccak_rs
  f1600_spec a := WP.spec_mono (Keccak.f1600_spec a) fun r h => funext fun i => by
    rw [keccakState_eq, ← SpongeOver.state_ext _ (wordsV a.val) (by simp [wordsV]) fun i => by
      rw [← SpongeOver.getD_eq, Xof.wordsV_getD]; rfl, ← h, Xof.wordsV_getD]; rfl
  f1600x4_spec a := WP.spec_mono (Keccak.f1600x4_spec a) fun r h l hl => funext fun i => by
    rw [keccakState_eq, ← SpongeOver.state_ext _ (laneV a.val l) (by simp [laneV]) fun i => by
      rw [← SpongeOver.getD_eq, Xof.laneV_getD _ _ _ i.2]; rfl, ← h l hl, Xof.laneV_getD _ _ _ i.2]; rfl

/-- The code of src/sponge.rs over the code of src/keccak.rs. -/
@[reducible] def Hashing.shake : Hashing shakeBlock where
  toHasher := @Hasher.sponge_rs Perm.keccak_rs
  Absorbing := SpongeOver.Absorbing keccakState
  Squeezing := SpongeOver.Squeezing keccakState
  new_spec := @SpongeOver.new_spec _ .keccak
  absorb_spec := @SpongeOver.absorb_spec _ .keccak
  absorb_word_spec := @SpongeOver.absorb_word_spec _ .keccak
  finish_spec := @SpongeOver.finish_state _ .keccak
  squeeze_spec := by rw [← spongeBlock_keccak]; exact @SpongeOver.squeeze_spec _ .keccak
  block_spec := by rw [← spongeBlock_keccak]; exact @SpongeOver.block_spec _ .keccak
  hash_block_spec := Xof.sponge_hash_block_spec
  hash4_spec := Xof.sponge_hash4_spec
  block4_spec := Xof.sponge_block4_spec

/-- The machine array with entries `f i`. -/
def arrayOf {α : Type} (n : Usize) (f : Fin n.val → α) : Array α n := .make n (List.ofFn f) List.length_ofFn

theorem arrayOf_get {α : Type} [Inhabited α] (n : Usize) (f : Fin n.val → α) (i : ℕ) (h : i < n.val) :
    (arrayOf n f).val[i]! = f ⟨i, h⟩ := by
  simp [arrayOf, Array.make_val, h]

/-- Hash functions that ask `O` and do nothing else. A state is the message so far, a reader is
the rest of the block, and reading past the block panics. -/
@[reducible] def Hasher.oracle (O : List Byte → Block) : Hasher where
  State := List Byte
  Reader := List Byte
  new := .ok []
  absorb m data := .ok (m ++ bytesV data.val)
  absorb_word m w := .ok (m ++ bytesOfLane w.bv)
  finish m := .ok (bytes (List.ofFn (O m)))
  block m := .ok (arrayOf _ fun i => ⟨O m i⟩)
  squeeze r out :=
    if h : out.length ≤ r.length then
      .ok (r.drop out.length, .from ((r.take out.length).map (⟨·⟩)) (by simp [h]))
    else .fail .panic
  hash_block tag a b :=
    .ok (arrayOf _ fun i => ⟨O (hashIn tag.bv (wordsV a.val ++ wordsV b.val)) i⟩)
  hash4 tag m :=
    .ok (arrayOf _ fun l => arrayOf _ fun i => ⟨Hash.hash O (tag.val[l.val]!).bv (laneV m.val l) i⟩)
  block4 tag seed sid ctr :=
    .ok (arrayOf _ fun i => arrayOf _ fun l => if h : i.val < 17 then
      ⟨O (streamIn tag.bv (digestV seed) (sid.val[l.val]!).bv (ctr.val[l.val]!).bv) ⟨i, h⟩⟩ else 0#u64)

/-- Every function has hash functions that compute it. -/
@[reducible] def Hashing.oracle (O : List Byte → Block) : Hashing O where
  toHasher := Hasher.oracle O
  Absorbing := Eq
  Squeezing r m i := r = (bytes (List.ofFn (O m))).drop i
  new_spec := (WP.spec_ok _).2 rfl
  absorb_spec _ _ _ e := (WP.spec_ok _).2 (e ▸ rfl)
  absorb_word_spec _ _ _ e := (WP.spec_ok _).2 (e ▸ rfl)
  finish_spec _ _ e := (WP.spec_ok _).2 (e ▸ rfl)
  squeeze_spec r m i out e hi := by
    subst e
    dsimp only [Hasher.squeeze]
    rw [dif_pos (by rw [List.length_drop, length_bytes, List.length_ofFn]; omega), WP.spec_ok]
    refine ⟨List.drop_drop, ?_⟩
    simp [bytesV, Function.comp_def]
  block_spec _ _ e := (WP.spec_ok _).2 (funext fun i => by
    subst e; exact congrArg UScalar.bv (arrayOf_get _ _ _ i.2))
  hash_block_spec _ _ _ := (WP.spec_ok _).2 (funext fun i => congrArg UScalar.bv (arrayOf_get _ _ _ i.2))
  hash4_spec _ _ := (WP.spec_ok _).2 fun l hl => funext fun i => by
    rw [arrayOf_get _ _ _ hl]; exact congrArg UScalar.bv (arrayOf_get _ _ _ i.2)
  block4_spec _ _ _ _ := (WP.spec_ok _).2 fun l hl i => by
    rw [arrayOf_get _ _ _ (show i.val < 25 by omega), arrayOf_get _ _ _ hl, dif_pos i.2]

/-- Applies `f` and does nothing else. -/
@[reducible] def Perm.oracle (f : KState → KState) : Perm where
  f1600 a := .ok (arrayOf _ fun i => ⟨f (stateV a) i⟩)
  f1600x4 a := .ok (arrayOf _ fun i => arrayOf _ fun l => ⟨f (state4V a l) i⟩)

/-- Every function on states has an instance that computes it. -/
@[reducible] def Permuting.oracle (f : KState → KState) : Permuting f where
  toPerm := Perm.oracle f
  f1600_spec _ := (WP.spec_ok _).2 (funext fun i => congrArg UScalar.bv (arrayOf_get _ _ _ i.2))
  f1600x4_spec _ := (WP.spec_ok _).2 fun l hl => funext fun i => by
    rw [state4V, arrayOf_get _ _ _ i.2, arrayOf_get _ _ _ hl]; rfl

/-- The code of src/sponge.rs over any instance that computes `f`. -/
@[reducible] def Hashing.sponge (f : KState → KState) [Permuting f] : Hashing (spongeBlock f) where
  toHasher := Hasher.sponge_rs
  Absorbing := SpongeOver.Absorbing f
  Squeezing := SpongeOver.Squeezing f
  new_spec := SpongeOver.new_spec
  absorb_spec := SpongeOver.absorb_spec
  absorb_word_spec := SpongeOver.absorb_word_spec
  finish_spec := SpongeOver.finish_state
  squeeze_spec := SpongeOver.squeeze_spec
  block_spec := SpongeOver.block_spec
  hash_block_spec := SpongeOver.hash_block_spec
  hash4_spec := SpongeOver.hash4_spec
  block4_spec := SpongeOver.block4_spec

end Sylvanite
