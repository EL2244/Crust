import Sylvanite.Proof.Leak.SpongeSims
import Sylvanite.Spec.Traced.SpongeTr
import Meta.Instrument
import Sylvanite.Proof.Leak.TwinLogic
import Sylvanite.Proof.Leak.Marks
/-! src/sponge.rs over any permutation follows the oracle that it computes, with the traces `spongeTr`. -/
open Aeneas Aeneas.Std sylvanite_core
set_option maxRecDepth 100000

namespace Sylvanite.Leak
open Impl Hash LeakCode Fips202

section total
variable {f : KState → KState} [Permuting f]
attribute [local step] SpongeOver.perm_spec

theorem byte_total (h : sponge.Shake256) (b) (hn : h.n.val < 136) : h.byte b ⦃ h' => h'.n.val < 136 ⦄ := by
  unfold sponge.Shake256.byte
  step* <;> scalar_tac

theorem absorb_total (h : sponge.Shake256) (d : Slice U8) (hn : h.n.val < 136) : h.absorb d ⦃ _ => True ⦄ := by
  unfold sponge.Shake256.absorb sponge.Shake256.absorb_loop
  apply loop.spec_decr_nat (fun p : sponge.Shake256 × Usize => d.length - p.2.val) (fun p => p.1.n.val < 136)
  swap; · exact hn
  rintro ⟨g, i⟩ h1
  unfold sponge.Shake256.absorb_loop.body
  dsimp only at h1 ⊢
  split
  · step as ⟨x⟩
    step with byte_total _ _ h1 as ⟨g1, hg⟩
    step as ⟨j, hj⟩
    exact ⟨hg, by scalar_tac⟩
  · simp

theorem absorb_word_total (h : sponge.Shake256) (w) (hn : h.n.val < 136) : h.absorb_word w ⦃ _ => True ⦄ := by
  unfold sponge.Shake256.absorb_word sponge.Shake256.absorb_word_loop
  apply loop.spec_decr_nat (fun p : sponge.Shake256 × I32 => 8 - p.2.toNat)
    (fun p => 0 ≤ p.2.val ∧ p.1.n.val < 136)
  swap; · exact ⟨by simp, hn⟩
  rintro ⟨g, i⟩ ⟨h0, h1⟩
  unfold sponge.Shake256.absorb_word_loop.body
  dsimp only at h0 h1 ⊢
  split
  · have hi : i.val < 8 := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨x⟩
    step as ⟨b⟩
    step with byte_total _ _ h1 as ⟨g1, hg⟩
    step as ⟨j, hj⟩
    exact ⟨by omega, hg, by scalar_tac⟩
  · simp

theorem finish_total (h : sponge.Shake256) (hn : h.n.val < 136) : h.finish ⦃ _ => True ⦄ := by
  unfold sponge.Shake256.finish
  step*

theorem block_total (h : sponge.Shake256) (hn : h.n.val < 136) : h.block ⦃ _ => True ⦄ := by
  unfold sponge.Shake256.block
  step with finish_total _ hn
  exact WP.spec_mono (Shake.rate_words _) fun _ _ => trivial

theorem read_total (r : sponge.Shake256Reader) (hn : r.n.val < 136) :
    r.byte ⦃ _ r' => r'.n.val = r.n.val + 1 ⦄ := by
  unfold sponge.Shake256Reader.byte
  rw [if_neg (by scalar_tac)]
  step*

theorem squeeze_total (r : sponge.Shake256Reader) (o : Slice U8) (hn : r.n.val + o.length ≤ 136) :
    r.squeeze o ⦃ _ => True ⦄ := by
  unfold sponge.Shake256Reader.squeeze sponge.Shake256Reader.squeeze_loop
  apply loop.spec_decr_nat (fun p : sponge.Shake256Reader × Slice U8 × Usize => o.length - p.2.2.val)
    (fun p => p.2.1.length = o.length ∧ p.1.n.val = r.n.val + p.2.2.val)
  swap; · exact ⟨rfl, by simp⟩
  rintro ⟨g, x, k⟩ ⟨h0, h1⟩
  unfold sponge.Shake256Reader.squeeze_loop.body
  dsimp only at h0 h1 ⊢
  split
  · step with read_total g (by scalar_tac) as ⟨b, g1, hg⟩
    step as ⟨o1, ho⟩
    step as ⟨j, hj⟩
    exact ⟨by simp [ho, h0], by omega, by scalar_tac⟩
  · simp
end total

theorem Simulates.same {X V α : Type} {view : X → V} {f f' : X → Result α} {t t' s} (h : Simulates view f t s)
    (h' : Simulates view f' t' s) {x y a} {P : α → Prop} (e : view x = view y) (hx : f x = .ok a) (hy : f' y ⦃ b => P b ⦄)
    {n n'} (q : Good true n (t x)) (q' : Good true n' (t' y)) : t x = t' y := by
  obtain ⟨_, hy, -⟩ := WP.spec_imp_exists hy
  obtain ⟨b, hb⟩ := h x y a e hx
  obtain ⟨b', hb'⟩ := h' y y _ rfl hy
  rw [q.quiet] at hb; rw [q'.quiet, hb] at hb'
  exact congrArg (·.2.1) (Result.ok_injective hb')

abbrev PermTr := (Array U64 25#usize → Trace) × (Array (Array U64 4#usize) 25#usize → Trace) × Unit
def QuietPerm (d : PermTr) : Prop := (∀ a, Good true 3 (d.1 a)) ∧ (∀ a, Good true 3 (d.2.1 a)) ∧ True

theorem quiet_keccak : QuietPerm Of.sylvanite_core.Perm.keccak_rs.tr :=
  ⟨fun a => (Good.call (good.sylvanite_core.keccak.f1600 a)).mono rfl rfl,
    fun a => (Good.call (good.sylvanite_core.keccak.f1600x4 a)).mono rfl rfl, trivial⟩

/-- Code for `f` whose traces `d` the simulator of Keccak-f reproduces. -/
structure Paced (f : KState → KState) (P : Permuting f) (d : PermTr) : Prop where
  quiet : QuietPerm d
  f1600 : ∀ a a', F Top (P.f1600 a) (d.1 a) (zeroSim.1 a')
  f1600x4 : ∀ a a', F Top (P.f1600x4 a) (d.2.1 a) (zeroSim.2.1 a')

theorem paced_keccak {f} (P : Permuting f) (e : P.toPerm = Perm.keccak_rs) :
    Paced f P Of.sylvanite_core.Perm.keccak_rs.tr :=
  ⟨quiet_keccak, e ▸ Perms.keccak.f1600, e ▸ Perms.keccak.f1600x4⟩
theorem paced_zero {f} (P : Permuting f) : Paced f P zeroTr :=
  ⟨⟨fun _ => quiet_keccak.1 zero₁, fun _ => quiet_keccak.2.1 zero₄, trivial⟩,
    (Perms.any P.toPerm).f1600, (Perms.any P.toPerm).f1600x4⟩

theorem position_val {n} (h : n ≤ 136) : (position n).val = n := by
  have : 136 < 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  simp only [position, UScalar.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
theorem absorbing_n (m) : (absorbing m).n.val = m.length % 136 := position_val (by omega)
theorem len_noughts {α} (x : α) (s) : lenS s = lenS (noughts x s) := by simp [lenS, noughts]

theorem Tw.of_spec {α α' : Type} {R : α → α' → Prop} {m : Result α} {a' t t'} {P : α → Prop} (h : m ⦃ a => P a ⦄)
    (r : ∀ a, P a → R a a') (e : ∀ a, m = .ok a → t = t') :
    Tw (fun _ => true) (fun _ => True) R m t (.ok a') t' := fun _ e' _ => by
  obtain ⟨a, ha, p⟩ := WP.spec_imp_exists h
  exact ⟨a, ha, Result.ok_injective e' ▸ r a p, by rw [e a ha]⟩

theorem array_ext {α} [Inhabited α] {n : Usize} {a : Array α n} {g : Fin n.val → α}
    (h : ∀ i : Fin n.val, a.val[i.val]! = g i) : a = arrayOf n g := by
  apply Std.Array.ext
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, arrayOf_get _ _ _ (by simpa using h1)]
  exact h ⟨i, by simpa using h1⟩

open good.sylvanite_core.sponge in
/-- src/sponge.rs over `P`, and the oracle. -/
noncomputable def Twin.sponge {f P d} (h : Paced f P d) : Twin :=
  let p : Perms := { Perms.keccak with left := P.toPerm, d := d, f1600 := h.f1600, f1600x4 := h.f1600x4 }
  let H := @Hashing.sponge f P
  { φ _ := true
    A _ := True
    left := H.toHasher
    right := Hasher.oracle (spongeBlock f)
    d := @Of.sylvanite_core.Hasher.sponge_rs.tr P.toPerm d
    d' := spongeTr
    RS := SpongeOver.Absorbing f
    RR r s := ∃ m i, i ≤ 136 ∧ SpongeOver.Squeezing f r m i ∧ s = (bytes (List.ofFn (spongeBlock f m))).drop i
    new := .of_spec H.new_spec (fun _ => id) fun _ _ => rfl
    absorb a m x r := .of_spec (H.absorb_spec a m x r) (fun _ => id) fun _ e => congrArg Tr.call <|
      (SpongeSims.absorb p).same (SpongeSims.absorb .keccak) (x := (a, x)) (y := (absorbing m, noughts 0#u8 x))
        (Prod.ext (UScalar.eq_of_val_eq (r.2.trans (absorbing_n m).symm)) (len_noughts ..)) e
        (@absorb_total _ .keccak _ _ (by rw [absorbing_n]; omega))
        (@Shake256.absorb_3 P.toPerm _ _ _ h.quiet) (@Shake256.absorb_3 Perm.keccak_rs _ _ _ quiet_keccak)
    absorb_word a m x r := .of_spec (H.absorb_word_spec a m x r) (fun _ => id) fun _ e => congrArg Tr.call <|
      (SpongeSims.absorb_word p).same (SpongeSims.absorb_word .keccak) (x := (a, x)) (y := (absorbing m, 0#u64))
        (UScalar.eq_of_val_eq (r.2.trans (absorbing_n m).symm)) e
        (@absorb_word_total _ .keccak _ _ (by rw [absorbing_n]; omega))
        (@Shake256.absorb_word_3 P.toPerm _ _ _ h.quiet) (@Shake256.absorb_word_3 Perm.keccak_rs _ _ _ quiet_keccak)
    finish a m r := .of_spec (H.finish_spec a m r) (fun _ s => ⟨m, 0, by omega, s, rfl⟩) fun _ e =>
      congrArg Tr.call <| (SpongeSims.finish p).same (SpongeSims.finish .keccak) (y := absorbing m)
        (UScalar.eq_of_val_eq (r.2.trans (absorbing_n m).symm)) e
        (@finish_total _ .keccak _ (by rw [absorbing_n]; omega))
        (@Shake256.finish_3 P.toPerm _ _ h.quiet) (@Shake256.finish_3 Perm.keccak_rs _ _ quiet_keccak)
    block a m r := .of_spec (H.block_spec a m r)
      (fun _ s => array_ext fun i => U64.bv_eq_imp_eq _ _ (congrFun s i)) fun _ e =>
      congrArg Tr.call <| (SpongeSims.block p).same (SpongeSims.block .keccak) (y := absorbing m)
        (UScalar.eq_of_val_eq (r.2.trans (absorbing_n m).symm)) e
        (@block_total _ .keccak _ (by rw [absorbing_n]; omega))
        (@Shake256.block_3 P.toPerm _ _ h.quiet) (@Shake256.block_3 Perm.keccak_rs _ _ quiet_keccak)
    squeeze := by
      rintro a _ x ⟨m, i, hi, r, rfl⟩
      have l : ((bytes (List.ofFn (spongeBlock f m))).drop i).length = 136 - i := by
        rw [List.length_drop, length_bytes, List.length_ofFn]
      dsimp only [Hasher.squeeze]
      split
      swap; · exact .fail _ _ _ _
      rename_i c; rw [l] at c
      have n : (squeezing ((bytes (List.ofFn (spongeBlock f m))).drop i)).n.val = i := by
        rw [squeezing, l]; exact (position_val (by omega)).trans (by omega)
      refine .of_spec (H.squeeze_spec a m i x r (by omega)) ?_ fun _ e => congrArg Tr.call <|
        (SpongeSims.squeeze p).same (SpongeSims.squeeze .keccak) (x := (a, x)) (y := (squeezing _, noughts 0#u8 x))
          (Prod.ext (UScalar.eq_of_val_eq (r.1.trans n.symm)) (len_noughts ..)) e
          (@squeeze_total _ .keccak _ _ (by rw [n]; simp only [noughts, Slice.length, Slice.from_val, List.length_map]; exact (by omega : i + x.length ≤ 136)))
          (@Shake256Reader.squeeze_3 P.toPerm _ _ _ h.quiet) (@Shake256Reader.squeeze_3 Perm.keccak_rs _ _ _ quiet_keccak)
      rintro ⟨r', o⟩ ⟨s, e⟩
      refine ⟨⟨m, _, by omega, s, List.drop_drop⟩, (Slice.eq_iff _ _).2 ?_⟩
      rw [Slice.from_val, ← e]; simp [bytesV, Function.comp_def]
    hash_block t a b := .of_spec (H.hash_block_spec t a b)
      (fun _ s => array_ext fun i => U64.bv_eq_imp_eq _ _ (congrFun s i)) fun _ e =>
      congrArg Tr.call <| (SpongeSims.hash_block p).same (SpongeSims.hash_block .keccak) (x := (t, a, b))
        (y := (0#u64, noughts 0#u64 a, noughts 0#u64 b)) (Prod.ext (len_noughts ..) (len_noughts ..)) e
        (Hashing.shake.hash_block_spec ..)
        (@hash_block_3 P.toPerm _ _ _ _ h.quiet) (@hash_block_3 Perm.keccak_rs _ _ _ _ quiet_keccak)
    hash4 t a := .of_spec (H.hash4_spec t a)
      (fun _ s => array_ext fun l => array_ext fun i => U64.bv_eq_imp_eq _ _ (congrFun (s l l.2) i)) fun _ e =>
      congrArg Tr.call <| (SpongeSims.hash4 p).same (SpongeSims.hash4 .keccak) (x := (t, a))
        (y := (.repeat _ 0#u64, noughts (.repeat _ 0#u64) a)) (len_noughts ..) e (Hashing.shake.hash4_spec ..)
        (@hash4_3 P.toPerm _ _ _ h.quiet) (@hash4_3 Perm.keccak_rs _ _ _ quiet_keccak)
    block4 t a b c := .of_spec (H.block4_spec t a b c) (fun r s i hi => by
        have g : ∀ x : Array (Array U64 4#usize) 25#usize, x.val[i]? = some x.val[i]! := fun x => by
          rw [getElem!_pos _ i (by simp; omega)]; exact List.getElem?_eq_getElem _
        rw [g, g, arrayOf_get _ _ _ (show i < 25 by omega)]
        refine congrArg some (array_ext fun l => U64.bv_eq_imp_eq _ _ ?_)
        rw [dif_pos hi]; exact s l l.2 ⟨i, hi⟩) fun _ e =>
      congrArg Tr.call <| (SpongeSims.block4 p).same (SpongeSims.block4 .keccak) (x := (t, a, b, c))
        (y := (0#u64, .repeat _ 0#u64, .repeat _ 0#u64, .repeat _ 0#u64)) rfl e (Hashing.shake.block4_spec ..)
        (@block4_3 P.toPerm _ _ _ _ _ h.quiet) (@block4_3 Perm.keccak_rs _ _ _ _ _ quiet_keccak) }

end Sylvanite.Leak
