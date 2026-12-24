import Sylvanite.Proof.Impl.ReduceExtDefs
import Sylvanite.Proof.Impl.ReduceExtSlot
import Sylvanite.Proof.Impl.WireBytes
/-! `note` enters the leaf and node queries among the adversary's strings. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Consts

section
variable {q n η B : ℕ} {ι St Msg X : Type} {dom bits : ℕ} {ix : ι ≃ Fin n}

abbrev TLog (q η : ℕ) (ι St Msg X : Type) :=
  Log (Q St Msg (Leaf (ZMod q) ι η) Digest) (Ans St Msg (Leaf (ZMod q) ι η) Digest X)

variable (dom bits ix) in
/-- The entries that the string `b` with digest `a` adds. -/
inductive Adds (b : List Byte) (a : Digest) : TLog q η ι St Msg X → Prop
  | node i x y : i < 2 ^ 32 → b = hashIn (tag (dom + 3) i) (List.ofFn x ++ List.ofFn y) →
      Adds b a [⟨.inl (.node i x y), a⟩]
  | leaf i l : i < 2 ^ 32 → b = hashIn (tag (dom + 2) i) (encLeaf bits ix l) →
      Adds b a [⟨.inl (.leaf i l), a⟩]
  | other : (∀ i < 2 ^ 32, ∀ x y : Digest, b ≠ hashIn (tag (dom + 3) i) (List.ofFn x ++ List.ofFn y)) →
      (∀ i < 2 ^ 32, ∀ l : Leaf (ZMod q) ι η, b ≠ hashIn (tag (dom + 2) i) (encLeaf bits ix l)) →
      Adds b a []

theorem firstNode_node (Λ : TLog q η ι St Msg X) (i x y a j d) :
    firstNode (⟨.inl (.node i x y), a⟩ :: Λ) j d =
      (firstNode Λ j d).or (if i = j ∧ a = d then some (x, y) else none) := by
  simp [firstNode, List.findSome?_append]

theorem firstNode_leaf (Λ : TLog q η ι St Msg X) (i l a j d) :
    firstNode (⟨.inl (.leaf i l), a⟩ :: Λ) j d = firstNode Λ j d := by
  simp [firstNode, List.findSome?_append]

theorem firstLeaf_leaf (Λ : TLog q η ι St Msg X) (i l a j d) :
    firstLeaf (⟨.inl (.leaf i l), a⟩ :: Λ) j d =
      (firstLeaf Λ j d).or (if i = j ∧ a = d then some l else none) := by
  simp [firstLeaf, List.findSome?_append]

theorem firstLeaf_node (Λ : TLog q η ι St Msg X) (i x y a j d) :
    firstLeaf (⟨.inl (.node i x y), a⟩ :: Λ) j d = firstLeaf Λ j d := by
  simp [firstLeaf, List.findSome?_append]

theorem bytesV_inj {a b : List U8} (h : bytesV a = bytesV b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => (UScalar.eq_equiv_bv_eq _ _).2 e) h

theorem key_eq_iff {k k' : List U8} {a b i j : ℕ} {d d' : Digest} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) (e : bytesV k = hashIn (tag a i) (List.ofFn d))
    (e' : bytesV k' = hashIn (tag b j) (List.ofFn d')) : k' = k ↔ a = b ∧ i = j ∧ d = d' := by
  constructor
  · rintro rfl
    have := hashIn_inj (e.symm.trans e')
    exact ⟨(tag_inj ha hb hi hj this.1).1, (tag_inj ha hb hi hj this.1).2, List.ofFn_injective this.2⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact bytesV_inj (e'.trans e.symm)

/-- One table of the index after an entry that is kept unless the key is taken. -/
theorem rel_or {α γ : Type} {R : α → γ → Prop} {o o' : Option α} {g : Option γ} {v w} {p : Prop}
    [Decidable p] (h : Option.Rel R o g) (hv : R v w) (h1 : ¬ p → o' = o) (h2 : p → o' = o.or (some v)) :
    Option.Rel R o' (g.or (if p then some w else none)) := by
  by_cases hp : p
  · rw [h2 hp, if_pos hp]; cases h
    · exact .some ‹_›
    · exact .some hv
  · rw [h1 hp, if_neg hp, Option.or_none]; exact h

theorem keep_spec (t : trie.Trie VecU) (k : alloc.vec.Vec U8) (x : VecU) (h : Trie.Ok t) :
    (do let o ← trie.get t k.deref
        match o with
        | none => trie.set t k x
        | some _ => .ok t) ⦃ r => Trie.Ok r ∧ (∀ y, y ≠ k.val → Trie.look r y = Trie.look t y) ∧
      Trie.look r k.val = (Trie.look t k.val).or (some x) ⦄ := by
  step as ⟨o, ho⟩
  rw [Trie.dval] at ho
  cases o with
  | none =>
    refine WP.spec_mono (Trie.set_spec t k x h) fun r hr => ⟨hr.1, fun y hy => ?_, ?_⟩
    · rw [hr.2, if_neg hy]
    · rw [hr.2, if_pos rfl, ← ho]; rfl
  | some w => exact (WP.spec_ok _).2 ⟨h, fun _ _ => rfl, by rw [← ho]; rfl⟩

variable {t r : trie.Trie VecU} {Λ : TLog q η ι St Msg X} {k : List U8} {x : VecU}

theorem IndexRep.node_add (h : IndexRep dom ix t Λ) (hd : dom + 3 < 2 ^ 32) {i a u w} (hi : i < 2 ^ 32)
    (hk : bytesV k = hashIn (tag (dom + 3) i) (List.ofFn a))
    (hx : wordsV x.val = List.ofFn u ++ List.ofFn w)
    (hr : Trie.Ok r ∧ (∀ y, y ≠ k → Trie.look r y = Trie.look t y) ∧
      Trie.look r k = (Trie.look t k).or (some x)) :
    IndexRep dom ix r (⟨.inl (.node i u w), a⟩ :: Λ) := by
  refine ⟨hr.1, fun j hj d key e => ?_, fun j hj d key e => ?_⟩
  · have := key_eq_iff hd hd hi hj hk e
    rw [firstNode_node]
    refine rel_or (h.node j hj d key e) hx (fun p => hr.2.1 _ fun c => p (this.1 c).2) fun p => ?_
    rw [this.2 ⟨rfl, p⟩, hr.2.2]
  · have := key_eq_iff hd (by omega) hi hj hk e
    rw [firstLeaf_node, hr.2.1 _ fun c => by have := (this.1 c).1; omega]
    exact h.leaf j hj d key e

theorem IndexRep.leaf_add (h : IndexRep dom ix t Λ) (hd : dom + 3 < 2 ^ 32) {i a l} (hi : i < 2 ^ 32)
    (hk : bytesV k = hashIn (tag (dom + 2) i) (List.ofFn a))
    (hx : IsVec q (n + η) x.val (leafF ix l))
    (hr : Trie.Ok r ∧ (∀ y, y ≠ k → Trie.look r y = Trie.look t y) ∧
      Trie.look r k = (Trie.look t k).or (some x)) :
    IndexRep dom ix r (⟨.inl (.leaf i l), a⟩ :: Λ) := by
  refine ⟨hr.1, fun j hj d key e => ?_, fun j hj d key e => ?_⟩
  · have := key_eq_iff (by omega) hd hi hj hk e
    rw [firstNode_leaf, hr.2.1 _ fun c => by have := (this.1 c).1; omega]
    exact h.node j hj d key e
  · have := key_eq_iff (by omega) (by omega) hi hj hk e
    rw [firstLeaf_leaf]
    refine rel_or (h.leaf j hj d key e) hx (fun p => hr.2.1 _ fun c => p (this.1 c).2) fun p => ?_
    rw [this.2 ⟨rfl, p⟩, hr.2.2]

/-- The upper half of a word names the kind of a tag. -/
theorem hi_eq_iff (w : Word) {a : ℕ} (ha : a < 2 ^ 32) :
    w.toNat / 2 ^ 32 = a ↔ ∃ i < 2 ^ 32, w = tag a i := by
  constructor
  · intro e
    refine ⟨w.toNat % 2 ^ 32, Nat.mod_lt _ (by positivity), BitVec.eq_of_toNat_eq ?_⟩
    have := w.isLt
    rw [tag, BitVec.toNat_ofNat]; omega
  · rintro ⟨i, hi, rfl⟩
    rw [tag, BitVec.toNat_ofNat]; omega

theorem leaf_append (l : Leaf (ZMod q) ι η) (i : ℕ) :
    ext0 (Fin.append (fun r => l.1 (ix.symm r)) l.2) i = leafF ix l i := by
  unfold leafF ext0
  by_cases h : i < n
  · rw [if_pos h, dif_pos h, dif_pos (by omega)]
    exact Fin.append_left _ _ ⟨i, h⟩
  · rw [if_neg h]
    by_cases h' : i < n + η
    · rw [dif_pos h', dif_pos (by omega), ← Fin.append_right (fun r => l.1 (ix.symm r)) l.2]
      congr 1; ext; simp; omega
    · rw [dif_neg h', dif_neg (by omega)]

variable [Fact q.Prime] {z : zq.Zq} {p : nizk_decs.Decs}

theorem Decs.dom_lt (p : nizk_decs.Decs) : Decs.dom p + 7 < 2 ^ 32 := by
  have := p.suite.hBounds; have := p.sys.hBounds
  simp only [Decs.dom, UScalarTy.numBits] at *; omega

omit [Fact q.Prime] in
theorem kind_spec (hp : Decs.WF q p B) (kind : U8) (hk : kind.val < 8) {α} (g : U64 → Result α) (post)
    (hg : ∀ x : U64, x.val = Decs.dom p + kind.val → g x ⦃ post ⦄) :
    (do let i ← nizk_decs.dtag p kind 0#usize; let j ← i >>> 32#i32; g j) ⦃ post ⦄ := by
  step with dtag_spec hp kind 0#usize hk (by simp) as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine hg j ?_
  have := Decs.dom_lt p
  rw [hj, Nat.shiftRight_eq_div_pow]
  exact (hi_eq_iff i.bv (by omega)).2 ⟨_, by simp, hi⟩

/-- The leaf half of `content`, on words of the right length and kind. -/
theorem leaf_words (h : Zq.WF z q) (w : Slice U64) (m : Usize) (hm : m.val = n + η) (hb : n + η ≤ 2 ^ 24)
    (hl : w.length = 1 + packedWords z.bits.val m.val) :
    pack.unpack z.bits m z.q w 1#usize ⦃ r =>
      (∀ v, r = some v → ∃ l : Leaf (ZMod q) ι η, (wordsV w.val).drop 1 = encLeaf z.bits.val ix l ∧
        IsVec q (n + η) v.val (leafF ix l)) ∧
      (r = none → ∀ l : Leaf (ZMod q) ι η, (wordsV w.val).drop 1 ≠ encLeaf z.bits.val ix l) ⦄ := by
  refine WP.spec_mono (unpackF_spec h m w 1#usize (by omega) (by rw [hl]; exact Nat.le_add_right _ _)) fun r hr => ?_
  have e1 : (1#usize).val = 1 := rfl
  rw [e1] at hr
  generalize m.val = s at *
  subst hm
  refine ⟨?_, ?_⟩
  · rintro v rfl
    obtain ⟨o, -, h1, -, h3⟩ := rel_some hr
    let l : Leaf (ZMod q) ι η := (fun r => o.1 (Fin.castAdd _ (ix r)), fun j => o.1 (Fin.natAdd _ j))
    have : Fin.append (fun r => l.1 (ix.symm r)) l.2 = o.1 := by
      simp only [l, Equiv.apply_symm_apply]; exact Fin.append_castAdd_natAdd
    refine ⟨l, ?_, h1.congr fun i _ => by rw [← leaf_append, this]⟩
    rw [encLeaf, ← List.ofFn_fin_append, this, h3, List.take_of_length_le]
    simp at hl ⊢; omega
  · rintro rfl l e
    have := rel_none hr
    rw [(parses_secF h.bits_hi.le _ _ (Fin.append (fun r => l.1 (ix.symm r)) l.2) []).2
      ⟨_, rfl, by rw [e, encLeaf, List.ofFn_fin_append, List.append_nil]⟩] at this
    cases this

omit [Fact q.Prime] in
theorem length_encLeaf (l : Leaf (ZMod q) ι η) : (encLeaf bits ix l).length = packedWords bits (n + η) := by
  simp [encLeaf, packF, words]

theorem wordsV_head (w : List U64) (h : 0 < w.length) :
    wordsV w = (w[0]!).bv :: (wordsV w).drop 1 := by
  obtain _ | ⟨a, l⟩ := w
  · simp at h
  · simp [wordsV]

theorem two_digests {l : List Word} (h : l.length = num(digestWords) + num(digestWords)) :
    ∃ x y : Digest, l = List.ofFn x ++ List.ofFn y :=
  ⟨fun i => l[Fin.castAdd num(digestWords) i], fun i => l[Fin.natAdd num(digestWords) i], by
    rw [← List.ofFn_fin_append, Fin.append_castAdd_natAdd (f := fun i : Fin (num(digestWords) + num(digestWords)) => l[i])]
    exact List.ext_getElem (h.trans List.length_ofFn.symm) fun i _ _ => by rw [List.getElem_ofFn]; rfl⟩

theorem leaf_tail (h : Zq.WF z q) (hp : Decs.WF q p B) (w : Slice U64) (m : Usize) (a : U64)
    (hm : m.val = n + η) (hb : n + η ≤ 2 ^ 24) (hl : w.length = 1 + packedWords z.bits.val m.val)
    (ha : a = w.val[0]!) :
    (do let i ← a >>> 32#i32
        let j ← nizk_decs.dtag p tags.N_LEAF 0#usize
        let k ← j >>> 32#i32
        if i = k then pack.unpack z.bits m z.q w 1#usize else .ok none) ⦃ r =>
      (∀ v, r = some v → ∃ i < 2 ^ 32, ∃ l : Leaf (ZMod q) ι η,
        wordsV w.val = tag (Decs.dom p + 2) i :: encLeaf z.bits.val ix l ∧
        IsVec q (n + η) v.val (leafF ix l)) ∧
      (r = none → ∀ i < 2 ^ 32, ∀ l : Leaf (ZMod q) ι η,
        wordsV w.val ≠ tag (Decs.dom p + 2) i :: encLeaf z.bits.val ix l) ⦄ := by
  have hw := wordsV_head w.val (show 0 < w.length by omega)
  have hd := Decs.dom_lt p
  have hk : tags.N_LEAF.val = 2 := by simp [tags.N_LEAF]
  step as ⟨i, hi⟩
  rw [Nat.shiftRight_eq_div_pow] at hi
  refine kind_spec hp _ (by omega) _ _ fun x hx => ?_
  rw [hk] at hx
  have key := hi_eq_iff a.bv (a := Decs.dom p + 2) (by omega)
  split
  · rename_i e
    obtain ⟨j, hj, e'⟩ := key.1 (hi.symm.trans (e ▸ hx))
    refine WP.spec_mono (leaf_words (ix := ix) h w m hm hb hl) fun r hr => ⟨fun v hv => ?_, fun hv j _ l c => ?_⟩
    · obtain ⟨l, h1, h2⟩ := hr.1 v hv
      exact ⟨j, hj, l, by rw [hw, h1, ← ha, e'], h2⟩
    · exact hr.2 hv l (by rw [c]; rfl)
  · rename_i e
    refine (WP.spec_ok _).2 ⟨nofun, fun _ j hj l c => e (UScalar.eq_of_val_eq ?_)⟩
    rw [hw, ← ha] at c
    exact hi.trans ((key.2 ⟨j, hj, (List.cons.inj c).1⟩).trans hx.symm)

theorem content_spec (h : Zq.WF z q) (hp : Decs.WF q p B) (hn : p.nr.val = n) (hη : p.eta.val = η)
    (w : Slice U64) :
    extract.content z p w ⦃ r =>
      (∀ v, r = some v → (∃ i < 2 ^ 32, ∃ x y : Digest,
          wordsV w.val = tag (Decs.dom p + 3) i :: (List.ofFn x ++ List.ofFn y) ∧
          wordsV v.val = List.ofFn x ++ List.ofFn y) ∨
        ∃ i < 2 ^ 32, ∃ l : Leaf (ZMod q) ι η,
          wordsV w.val = tag (Decs.dom p + 2) i :: encLeaf z.bits.val ix l ∧
          IsVec q (n + η) v.val (leafF ix l)) ∧
      (r = none → (∀ i < 2 ^ 32, ∀ x y : Digest,
          wordsV w.val ≠ tag (Decs.dom p + 3) i :: (List.ofFn x ++ List.ofFn y)) ∧
        ∀ i < 2 ^ 32, ∀ l : Leaf (ZMod q) ι η,
          wordsV w.val ≠ tag (Decs.dom p + 2) i :: encLeaf z.bits.val ix l) ⦄ := by
  have hd := Decs.dom_lt p
  have hk : tags.N_NODE.val = 3 := by simp [tags.N_NODE]
  obtain ⟨-, r2, r3⟩ := hp.rows
  have hb := h.bits
  have hu := usize_max_ge
  have hpw : ∀ m : ℕ, m ≤ 2 ^ 13 → m * z.bits.val ≤ 2 ^ 13 * 48 := fun m hm => Nat.mul_le_mul hm hb.2
  have hpl : ∀ m, packedWords z.bits.val m ≤ m := fun _ => packedWords_le (by omega)
  have short : ∀ m : Usize, m.val = p.nr.val + p.eta.val → w.length ≠ 1 + packedWords z.bits.val m.val →
      ∀ i < 2 ^ 32, ∀ l : Leaf (ZMod q) ι η,
        wordsV w.val ≠ tag (Decs.dom p + 2) i :: encLeaf z.bits.val ix l := fun m hm c i _ l e => by
    have := congrArg List.length e
    rw [length_wordsV, List.length_cons, length_encLeaf, ← hn, ← hη, ← hm] at this
    exact c (by simp only [Slice.length]; omega)
  unfold extract.content params.HW
  simp only [bind_tc_ok, mul_lit (a := 2#usize) (b := num(digestWords)#usize) num(2 * digestWords)#usize (by simp),
    add_lit (a := num(2 * digestWords)#usize) (b := 1#usize) num(2 * digestWords + 1)#usize (by simp)]
  split
  · rename_i h13
    have h13 : w.length = num(2 * digestWords + 1) := by scalar_tac
    have hw := wordsV_head w.val (show 0 < w.length by omega)
    step with idx_spec w 0#usize (by simp only [h13]; decide) as ⟨a, ha⟩
    step as ⟨i, hi⟩
    rw [Nat.shiftRight_eq_div_pow] at hi
    refine kind_spec hp _ (by omega) _ _ fun x hx => ?_
    rw [hk] at hx
    have key := hi_eq_iff a.bv (a := Decs.dom p + 3) (by omega)
    have ha : a = w.val[0]! := ha
    split
    · rename_i e
      obtain ⟨j, hj, e'⟩ := key.1 (hi.symm.trans (e ▸ hx))
      step as ⟨s, hs⟩
      step as ⟨v, hv⟩
      have hv' : wordsV v.val = (wordsV w.val).drop 1 := by
        rw [show v.val = s.val from hv ▸ rfl, hs, wordsV, wordsV, List.slice, ← List.map_drop, List.take_of_length_le]
        rw [List.length_drop, show w.val.length = num(2 * digestWords + 1) from h13]
      obtain ⟨x, y, this⟩ := two_digests (l := (wordsV w.val).drop 1)
        (by rw [List.length_drop, length_wordsV, show w.val.length = num(2 * digestWords + 1) from h13])
      refine ⟨?_, nofun⟩
      rintro _ ⟨⟩
      exact .inl ⟨j, hj, _, _, by rw [hw, this, ← ha, e'], hv'.trans this⟩
    · rename_i e
      have nn : ∀ i < 2 ^ 32, ∀ x y : Digest,
          wordsV w.val ≠ tag (Decs.dom p + 3) i :: (List.ofFn x ++ List.ofFn y) := fun j hj _ _ c => by
        rw [hw, ← ha] at c
        exact e (UScalar.eq_of_val_eq (hi.trans ((key.2 ⟨j, hj, (List.cons.inj c).1⟩).trans hx.symm)))
      step as ⟨m, hm⟩
      step with Pack.packed_words_spec z.bits m (by have := hpw m.val (by omega); omega) as ⟨y, hy⟩
      have := hpl m.val
      step as ⟨y1, hy1⟩
      clear key hw
      split
      · exact WP.spec_mono (leaf_tail (ix := ix) h hp w m a (by omega) (by omega) (by scalar_tac) ha)
          fun r hr => ⟨fun v hv => .inr (hr.1 v hv), fun hv => ⟨nn, hr.2 hv⟩⟩
      · exact (WP.spec_ok _).2 ⟨nofun, fun _ => ⟨nn, short m hm (by scalar_tac)⟩⟩
  · rename_i h13
    have nn : ∀ i < 2 ^ 32, ∀ x y : Digest,
        wordsV w.val ≠ tag (Decs.dom p + 3) i :: (List.ofFn x ++ List.ofFn y) := fun j hj _ _ c => by
      have := congrArg List.length c
      simp at this; scalar_tac
    step as ⟨m, hm⟩
    step with Pack.packed_words_spec z.bits m (by have := hpw m.val (by omega); omega) as ⟨y, hy⟩
    have := hpl m.val
    step as ⟨y1, hy1⟩
    split
    · step with idx_spec w 0#usize (by scalar_tac) as ⟨a, ha⟩
      exact WP.spec_mono (leaf_tail (ix := ix) h hp w m a (by omega) (by omega) (by scalar_tac) ha)
        fun r hr => ⟨fun v hv => .inr (hr.1 v hv), fun hv => ⟨nn, hr.2 hv⟩⟩
    · exact (WP.spec_ok _).2 ⟨nofun, fun _ => ⟨nn, short m hm (by scalar_tac)⟩⟩

theorem note_adds (h : Zq.WF z q) (hp : Decs.WF q p B) (hn : p.nr.val = n) (hη : p.eta.val = η)
    (b : Slice U8) (v : Array U64 17#usize) (hi : IndexRep (Decs.dom p) ix t Λ) {Δ}
    (hΔ : Adds (Decs.dom p) z.bits.val ix (bytesV b.val) (digest (blockV v)) Δ) :
    extract.note z p t b v ⦃ r => IndexRep (Decs.dom p) ix r (Δ ++ Λ) ⦄ := by
  have hd := Decs.dom_lt p
  unfold extract.note params.HW
  step with bytes_to_words_spec' b as ⟨o, h1, h2⟩
  cases o with
  | none =>
    cases hΔ with
    | node i x y _ e => obtain ⟨_, ⟨⟩, -⟩ := h2 _ e
    | leaf i l _ e => obtain ⟨_, ⟨⟩, -⟩ := h2 _ e
    | other => exact (WP.spec_ok _).2 hi
  | some w =>
    have hw := h1 w rfl
    dsimp only
    step with content_spec (ix := ix) h hp hn hη w.deref as ⟨o, c1, c2⟩
    rw [Trie.dval] at c1 c2
    cases o with
    | none =>
      cases hΔ with
      | node i x y hi e => exact absurd (bytes_inj (hw.trans e)) ((c2 rfl).1 i hi x y)
      | leaf i l hi e => exact absurd (bytes_inj (hw.trans e)) ((c2 rfl).2 i hi l)
      | other => exact (WP.spec_ok _).2 hi
    | some x =>
      have c := c1 x rfl
      have h0 : 0 < w.length := by
        rcases c with ⟨_, -, _, _, e, -⟩ | ⟨_, -, _, e, -⟩ <;> have := congrArg List.length e <;>
          simp at this <;> scalar_tac
      have hw0 := wordsV_head w.val h0
      dsimp only
      step with vidx_spec w 0#usize h0 as ⟨a, ha⟩
      step as ⟨s, hs⟩
      have es : wordsV s.val = List.ofFn (digest (blockV v)) := by
        have hl := v.property
        rw [hs]
        refine List.ext_getElem (by simp [List.slice, hl]) fun i h1 h2 => ?_
        have : i < v.val.length := by rw [List.length_ofFn] at h2; rw [hl]; exact h2.trans (by decide)
        rw [List.getElem_ofFn]; simp [wordsV, List.slice, digest, blockV, List.getElem?_eq_getElem this]
      step with slot_spec a s (by
        have := congrArg List.length es
        rw [length_wordsV, List.length_ofFn] at this; exact this.le) as ⟨k, hk⟩
      rw [es, show a = w.val[0]! from ha] at hk
      refine WP.spec_mono (keep_spec t k x hi.ok) fun r hr => ?_
      rcases c with ⟨j, hj, u, u', e, ex⟩ | ⟨j, hj, l, e, ex⟩ <;>
        rw [(List.cons.inj (hw0.symm.trans e)).1] at hk <;> rw [e] at hw
      · cases hΔ with
        | node i x y hi' e' =>
          obtain ⟨e1, rfl, rfl⟩ := nodeIn_inj (hw.trans e')
          obtain ⟨-, rfl⟩ := tag_inj (by omega) (by omega) hj hi' e1
          exact hi.node_add (by omega) hj hk ex hr
        | leaf i l hi' e' =>
          have := (tag_inj (by omega) (by omega) hj hi' (hashIn_inj (hw.trans e')).1).1; omega
        | other n1 => exact absurd hw.symm (n1 j hj u u')
      · cases hΔ with
        | node i x y hi' e' =>
          have := (tag_inj (by omega) (by omega) hj hi' (hashIn_inj (hw.trans e')).1).1; omega
        | leaf i l' hi' e' =>
          obtain ⟨e1, e2⟩ := hashIn_inj (hw.trans e')
          obtain ⟨-, rfl⟩ := tag_inj (by omega) (by omega) hj hi' e1
          cases encLeaf_inj h.bits_hi.le ix e2
          exact hi.leaf_add (by omega) hj hk ex hr
        | other _ n2 => exact absurd hw.symm (n2 j hj l)
end

variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {e : ℕ} [NeZero e] {β : ZMod P.q}
  [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))] [Fintype (Kx e β)]
  {c : ClientCfg P (Kx e β)} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k)

omit [NeZero e] in
theorem view_adds (nZ zS b a) :
    Adds (St := ClSt C.hashes) (Msg := TailA.Msg (ZMod P.q) (Kx e β) (c.k + c.l) c.η (c.J₀ + c.J₁))
      (X := Raw c.B) (η := c.η) (C.dom 0x40) c.bits (TailA.rowIx c.nr c.e) b (digest a)
      (Cost.view (Z := C.seeded c k) (bridge h (proofBytes h f)) (C.parts c k nZ zS) b a) := by
  have en : ∀ i < 2 ^ 32, ∀ x y, (bridge h (proofBytes h f)).enc
      ⟨.inl (.inr (.inl (.inl (.node i x y)))), ()⟩ =
      hashIn (tag (C.dom 0x40 + 3) i) (List.ofFn x ++ List.ofFn y) := fun i hi x y =>
    congrArg (Option.getD · _) (if_pos hi)
  have el : ∀ i < 2 ^ 32, ∀ l, (bridge h (proofBytes h f)).enc
      ⟨.inl (.inr (.inl (.inl (.leaf i l)))), ()⟩ =
      hashIn (tag (C.dom 0x40 + 2) i) (encLeaf c.bits (TailA.rowIx c.nr c.e) l) := fun i hi l =>
    congrArg (Option.getD · _) (if_pos hi)
  by_cases h1 : ∃ i < 2 ^ 32, ∃ x y : Digest,
      b = hashIn (tag (C.dom 0x40 + 3) i) (List.ofFn x ++ List.ofFn y)
  · obtain ⟨i, hi, x, y, rfl⟩ := h1
    rw [Cost.view, ← en i hi, Bridge.dec_enc]
    refine Eq.mpr (congrArg _ (if_pos (decide_eq_true hi))) (.node i x y hi (en i hi x y))
  by_cases h2 : ∃ i < 2 ^ 32, ∃ l : Leaf (ZMod P.q) _ c.η,
      b = hashIn (tag (C.dom 0x40 + 2) i) (encLeaf c.bits (TailA.rowIx c.nr c.e) l)
  · obtain ⟨i, hi, l, rfl⟩ := h2
    rw [Cost.view, ← el i hi, Bridge.dec_enc]
    refine Eq.mpr (congrArg _ (if_pos (decide_eq_true hi))) (.leaf i l hi (el i hi l))
  have : Cost.view (Z := C.seeded c k) (bridge h (proofBytes h f)) (C.parts c k nZ zS) b a = [] := by
    unfold Cost.view
    split
    · rename_i q i hd
      have hb := Bridge.dec_eq_some _ hd
      rcases q with q | (q | q) | q
      · rfl
      · cases q with
        | leaf j l => exact if_neg fun c => h2 ⟨j, of_decide_eq_true c, l, hb ▸ el j (of_decide_eq_true c) l⟩
        | node j x y => exact if_neg fun c => h1 ⟨j, of_decide_eq_true c, x, y, hb ▸ en j (of_decide_eq_true c) x y⟩
        | _ => rfl
      · rfl
      · rfl
    · rfl
  rw [this]
  exact .other (fun i hi x y e => h1 ⟨i, hi, x, y, e⟩) fun i hi l e => h2 ⟨i, hi, l, e⟩

theorem note_spec (wf : Ctx.WF cx C) (ha : ClAgrees cx.s c) : NoteSpec cx h f := by
  intro nZ zS t Λ b v hi
  obtain ⟨pw, -, pc⟩ := params_a_of_eq ha wf.rg.zq wf.pa
  have hd := dom_eq wf.num pc.suite pc.sys
  have he : cx.pa.e.val = c.e := (ha.field_eq pc).1.symm.trans ha.e_eq.symm
  have := note_adds (ix := TailA.rowIx c.nr c.e) (t := t) (Λ := Λ) wf.rg.zq pw.decs
    (by rw [pw.nr, pc.nr, he]) pc.η b v (hd ▸ hi) (hd ▸ ha.bits wf.rg.zq ▸ view_adds h f nZ zS _ _)
  rwa [hd] at this

end Sylvanite.Impl
