import Refine.GlazeJoined.Proof.Cap.Work
import Refine.GlazeJoined.Proof.Cap.Lay
import Refine.GlazeProof.Proof.HashSponge
/-! # Leaves and nodes, four at a time -/
noncomputable section
namespace Refine.GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Sponge
open Glaze (cshake label F)

abbrev Level := Std.Array U64 512#usize
theorem V_drop (x : List U64) (a i : ℕ) : V (x.drop a) i = V x (a + i) := by simp [V, List.getElem!_eq_getElem?_getD]
theorem V_join (y s : List U64) (b m : ℕ) (h : b ≤ y.length) : V (y.take b ++ s) m = if m < b then V y m else V s (m - b) := by
  unfold V
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_append, List.length_take_of_le h]
  split_ifs with c <;> simp [List.getElem!_eq_getElem?_getD, c]
/-- The first K digests of y, of n words each, are those of the strings of len words in x. -/
def Hashed (A : State) (x : List U64) (len : ℕ) (y : List U64) (n K : ℕ) : Prop :=
  ∀ q < K, seg y (q * n) n = (List.range n).map (lane (squeezed A (seg x (q * len) len)))
theorem batch_spec {β : Type} (k : tree.Sponges → Level → Result β) (post : β → Prop) (four : tree.Sponges) (A : Std.Array U64 25#usize)
    (x : List U64) (s : Slice U64) (len b : Usize) (y : Level) (g : ℕ) (hn : four.words.val ≤ 8) (hg : g < 16)
    (hs : s.val = x.drop (4 * g * len.val)) (hx : 4 * g * len.val + 4 * len.val ≤ x.length) (hb : b.val = 4 * g * four.words.val)
    (h : Hashed (st A) x len.val y.val four.words.val (4 * g))
    (hk : ∀ f z, f.words = four.words → Hashed (st A) x len.val z.val four.words.val (4 * (g + 1)) → k f z ⦃ post ⦄) :
    (do let (s1, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U64)) y { start := b }
        let (four1, s2) ← tree.Sponges.hash four A s len s1
        k four1 (back s2)) ⦃ post ⦄ := by
  generalize hw : four.words.val = n at *
  have b1 : 4 * g * n ≤ 4 * 15 * n := Nat.mul_le_mul_right _ (by omega)
  have ly : y.val.length = 512 := by simp
  step as ⟨s1, back, e1, e2, e3⟩
  step with hash_spec four A s len s1 (hw ▸ hn) (by rw [Slice.length, hs, List.length_drop]; omega) (by rw [hw, Slice.length, e1, List.length_drop]; omega)
    as ⟨f, o, a1, a2, _, a4⟩
  refine hk f _ a1 fun q hq => ?_
  rw [hw] at a4
  rw [e3, setSlice_end _ _ _ (by omega) (by rw [← List.length_drop, ← e1]; exact a2), hb]
  by_cases c : q < 4 * g
  · have : (q + 1) * n ≤ 4 * g * n := Nat.mul_le_mul_right _ c
    rw [Nat.succ_mul] at this
    rw [← h q c]
    exact List.map_congr_left fun i hi => by rw [V_join _ _ _ _ (by omega), if_pos (by have := List.mem_range.1 hi; omega)]
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 c)
    refine List.map_congr_left fun i hi => ?_
    rw [V_join _ _ _ _ (by omega), Nat.add_mul, if_neg (by omega), show 4 * g * n + l * n + i - 4 * g * n = l * n + i by omega,
      a4 l (by omega) i (List.mem_range.1 hi), hs]
    simp only [seg, V_drop, Nat.add_mul, Nat.add_assoc]

theorem plant_spec (four : tree.Sponges) (A : Std.Array U64 25#usize) (x : Slice U64) (len : Usize) (y : Level) (hn : four.words.val ≤ 8)
    (hx : x.length = 64 * len.val) : tree.plant four A x len y four.words ⦃ f z => f.words = four.words ∧ Hashed (st A) x.val len.val z.val four.words.val 64 ⦄ := by
  unfold tree.plant tree.plant_loop
  have c := coset
  have top : x.length ≤ Usize.max := x.property
  step as ⟨m, hm⟩
  refine index_loop _ (fun g (q : tree.Sponges × Level) => q.1.words = four.words ∧ Hashed (st A) x.val len.val q.2.val four.words.val (4 * g))
    _ _ _ _ (by simp) ⟨rfl, fun q h => by simp at h⟩ ?_ ?_
  · rintro g it it' ⟨f, z⟩ hg e ⟨h1, h2⟩
    dsimp only at h1 h2
    have b : (4 * g.val + 4) * len.val ≤ 64 * len.val := Nat.mul_le_mul_right _ (by omega)
    have b' : 4 * g.val * four.words.val ≤ 64 * 8 := Nat.mul_le_mul (by omega) hn
    rw [Nat.add_mul] at b
    simp only [tree.plant_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    first | (step as ⟨i1, hi1⟩; · (rw [hi]; scalar_tac)) | step as ⟨i1, hi1⟩
    rw [hi] at hi1
    step as ⟨s, hs, _⟩
    step as ⟨i2, hi2⟩
    first | (step as ⟨i3, hi3⟩; · (rw [hi2]; scalar_tac)) | step as ⟨i3, hi3⟩
    exact batch_spec (fun f z => ok (ControlFlow.cont (it', f, z))) _ f A x.val s len i3 z g.val (h1 ▸ hn) (by omega) (hi1 ▸ hs) (le_of_le_of_eq b hx.symm)
      (by rw [hi3, hi2, h1]) (h1 ▸ h2) fun f' z' a b => (spec_ok _).2 ⟨_, rfl, a.trans h1, h1 ▸ b⟩
  · rintro it it' ⟨f, z⟩ e h
    simp only [tree.plant_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, by have := h.2; rwa [hm, c] at this⟩

theorem level_spec (four : tree.Sponges) (A : Std.Array U64 25#usize) (x y : Level) (m : Usize) (hm : m.val ≤ 8) (hn : four.words.val ≤ 8) :
    tree.climb_loop0_loop0 ⟨0#usize, m⟩ four A x y four.words ⦃ f z => f.words = four.words ∧
      Hashed (st A) x.val (2 * four.words.val) z.val four.words.val (4 * m.val) ⦄ := by
  unfold tree.climb_loop0_loop0
  refine index_loop _ (fun g (q : tree.Sponges × Level) => q.1.words = four.words ∧
    Hashed (st A) x.val (2 * four.words.val) q.2.val four.words.val (4 * g)) _ _ _ _ (by simp) ⟨rfl, fun q h => by simp at h⟩ ?_ ?_
  · rintro g it it' ⟨f, z⟩ hg e ⟨h1, h2⟩
    dsimp only at h1 h2
    have b : g.val * four.words.val ≤ 7 * four.words.val := Nat.mul_le_mul_right _ (by omega)
    have m8 : 8 * g.val * four.words.val = 8 * (g.val * four.words.val) := Nat.mul_assoc ..
    have m4 : 4 * g.val * four.words.val = 4 * (g.val * four.words.val) := Nat.mul_assoc ..
    have m2 : 4 * g.val * (2 * four.words.val) = 8 * (g.val * four.words.val) := by ring
    simp only [tree.climb_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    first | (step as ⟨i1, hi1⟩; · (rw [hi]; scalar_tac)) | step as ⟨i1, hi1⟩
    rw [hi] at hi1
    step as ⟨s, hs, _⟩
    step as ⟨len, hl⟩
    step as ⟨i2, hi2⟩
    first | (step as ⟨i3, hi3⟩; · (rw [hi2]; scalar_tac)) | step as ⟨i3, hi3⟩
    rw [← hl] at h2 ⊢
    exact batch_spec (fun f z => ok (ControlFlow.cont (it', f, z))) _ f A x.val s len i3 z g.val (h1 ▸ hn) (by omega)
      (by rw [hs, hi1, hl, m2, m8, Array.val_to_slice]) (by rw [hl, m2]; simp; omega)
      (by rw [hi3, hi2, h1]) (h1 ▸ h2) fun f' z' a b => (spec_ok _).2 ⟨_, rfl, a.trans h1, h1 ▸ b⟩
  · rintro it it' ⟨f, z⟩ e h
    simp only [tree.climb_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The first K digests of y are d. -/
def Lv (y : List U64) (n K : ℕ) (d : ℕ → Bytes) : Prop := ∀ q < K, wordsB (seg y (q * n) n) = d q
theorem climb_spec (S : Sizes) (four : tree.Sponges) (A : Std.Array U64 25#usize) (x y : Level) (hn : four.words.val ≤ 8) (hS : S.hash = 8 * four.words.val)
    (hA : Sits (st A, 0) (cshakeHead [] (label "glaze-joined/tree-node"))) (leaf : ℕ → Bytes) (hx : Lv x.val four.words.val 64 leaf) :
    tree.climb four A x y four.words ⦃ f z _ => f.words = four.words ∧ Lv z.val four.words.val 2 (grown cshake S leaf 5) ⦄ := by
  unfold tree.climb tree.climb_loop0
  have c := coset
  step as ⟨m, hm⟩
  refine loop.spec_decr_nat (fun q => q.2.2.2.val) (fun q => q.1.words = four.words ∧ ∃ h ≤ 5, q.2.2.2.val = 2 ^ (5 - h) ∧
    Lv q.2.1.val four.words.val (2 ^ (6 - h)) (grown cshake S leaf h)) _ _ _ ?_ ⟨rfl, 0, by omega, by dsimp only; omega, hx⟩
  rintro ⟨f, lv, up, n⟩ ⟨h1, h, h5, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold tree.climb_loop0.body
  split
  · have n2 : 2 ≤ n.val := by scalar_tac
    have lt : h < 5 := by by_contra z; rw [show h = 5 by omega] at h2; omega
    have e : n.val ≤ 32 ∧ 2 ^ (6 - h) = 2 * n.val ∧ 2 ^ (6 - (h + 1)) = n.val ∧ 2 ^ (5 - (h + 1)) = n.val / 2 := by rw [h2]; interval_cases h <;> simp
    step as ⟨i, hi⟩
    rw [← h1]
    step with level_spec f A lv up i (by omega) (h1 ▸ hn) as ⟨f', z, a1, a2⟩
    step as ⟨n', hn'⟩
    refine ⟨a1, ⟨h + 1, lt, by omega, fun q hq => ?_⟩, by omega⟩
    rw [h1] at a2 ⊢
    have s : seg lv.val (q * (2 * four.words.val)) (2 * four.words.val) =
        seg lv.val (2 * q * four.words.val) four.words.val ++ seg lv.val ((2 * q + 1) * four.words.val) four.words.val := by
      rw [seg, two_mul four.words.val, List.range_add, List.map_append, List.map_map]
      exact congrArg₂ _ (List.map_congr_left fun _ _ => congrArg _ (by ring)) (List.map_congr_left fun _ _ => congrArg (V lv.val) (by ring))
    rw [a2 q (by omega), squeezed, (hA.fold _).read _ hn, cshake_eq rfl (by decide), s, wordsB, List.flatMap_append, ← wordsB, ← wordsB,
      h3 _ (by omega), h3 _ (by omega), grown, treeNode, short, hS]
  · have : h = 5 := by
      have : n.val < 2 := by scalar_tac
      rw [h2] at this; interval_cases h <;> simp at this ⊢
    subst this
    exact (spec_ok _).2 ⟨h1, h3⟩

theorem digest_spec (x : Slice U64) (h : x.length ≤ 8) : tree.digest x ⦃ d => Padded d (wordsB (seg x.val 0 x.length)) ⦄ := by
  unfold tree.digest tree.digest_loop
  refine index_loop _ (fun k (d : Digest) => bytes d.val = wordsB (seg x.val 0 k) ++ zeros (64 - 8 * k)) _ _ _ _ (by simp)
    (Glaze.Argument.zeros_drop 64#usize 0) ?_ ?_
  · intro w it it' d hw e hd
    have hw' : w.val < x.length := by simpa using hw
    simp only [tree.digest_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨s, back, _, s2, s3⟩
    step with get_V x w hw' as ⟨v, hv⟩
    step as ⟨t, ht⟩
    refine ⟨_, rfl, ?_⟩
    have l : (wordsB (seg x.val 0 w.val)).length = 8 * w.val := by simp [wordsB_length, seg]
    have b : bytes t.val = le 8 (V x.val w.val).toNat := by rw [ht, ← hv]; simpa using u64_to_le v
    have lt : t.val.length = 8 := by simpa using congrArg List.length b
    rw [s3, List.setSlice!, seg_succ, wordsB, List.flatMap_append, ← wordsB, lt, hi, show min 8 (d.val.length - 8 * w.val) = 8 by simp; omega,
      bytes_append, bytes_append, bytes_take, bytes_take, bytes_drop, hd, b, List.take_left' l, List.take_of_length_le (by simp),
      List.drop_append, List.drop_eq_nil_of_le (by omega), l]
    simp [zeros]; omega
  · intro it it' d e hd
    simp only [tree.digest_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨d, rfl, by rw [Padded, wordsB_length]; simpa [seg] using hd⟩

end Refine.GlazeJoined.Tree
