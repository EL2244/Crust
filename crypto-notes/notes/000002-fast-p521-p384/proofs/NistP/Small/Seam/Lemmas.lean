import NistP.Small.Seam.Sound
import NistP.Small.Words.Ifma
import NistP.Small.Check.Glue
import NistP.Small.Words.Signed
/-! # The parts of the fields, and entries as the formats see them -/
namespace NistP.Small.Seam
open Isa Isa.Sym NistP.Word Isa.Word NistP.Small.Inv NistP.Arith
open NistP.SmallBase.Words.Modulus (Gives)
set_option exponentiation.threshold 700
variable {F : Calls} {p : ℕ}

theorem through_elem {cls place I O f P g L a b} {φ : ZMod p → ZMod p} (h : Refines p I O f P g) (i : linkIn I [(cls a).group (List.range L)]) (o : linkOut O L 1 [(cls b).group (List.range L)])
    (hg : ∀ v, g [v] = [φ v]) (l : ∀ y, (f y).length = L) {e v} (le : e.length = L) (r : (limbFormat p cls place).rep a e v) : (limbFormat p cls place).rep b (f e) (φ v) := by
  have w : Small.words e (List.range L) = e := Cert.Inv.range_map_getD le
  obtain ⟨_, t, q⟩ := through1 h i o (x := e) (.cons ⟨w.symm ▸ r.1, rfl⟩ .nil)
  rw [Cert.Inv.range_map_getD (l e)] at t
  have u : Small.words (f e) (List.range L) = f e := Cert.Inv.range_map_getD (l e)
  simp only [List.map, w, r.2, hg, List.cons.injEq, and_true, Int.cast_one, one_mul] at q
  exact ⟨u ▸ t.1, by rw [← q, ← t.2, u]⟩

/-- Both halves of each word negated. -/
def wordFn : Fn := ⟨1, [.op .xor (.n 0) (.c (-1)) (.c 0), .op .sub (.n 1) (.c (-1)) (.c 0), .cat [⟨.n 1, 32, 32⟩], .op .sub (.n 3) (.c (-1)) (.c 0), .cat [⟨.n 2, 0, 32⟩, ⟨.n 4, 0, 32⟩]], [.n 5]⟩
/-- The same, with the high half taken first. -/
def pairFn : Fn := ⟨1, [.op .xor (.n 0) (.c (-1)) (.c 0), .op .sub (.n 1) (.c (-1)) (.c 0), .cat [⟨.n 0, 32, 32⟩], .op .xor (.n 3) (.c (-1)) (.c 0), .op .sub (.n 4) (.c (-1)) (.c 0),
  .cat [⟨.n 2, 0, 32⟩, ⟨.n 5, 0, 32⟩]], [.n 6]⟩
/-- The word negated. -/
def minusFn : Fn := ⟨1, [.op .xor (.n 0) (.c (-1)) (.c 0), .op .sub (.n 1) (.c (-1)) (.c 0)], [.n 2]⟩
def negOk (f : Fn) (L : ℕ) (w := wordFn) : Bool := sameFn (Trie.nil.set 0 w) 1 f (wrapFn L ((List.range L).map fun j => ⟨0, [j], 1⟩)) && f.body.all fun | .app .. => false | _ => true

theorem word_eval (w : W) : wordFn.eval F [w] = [Avx2.negated w] := by
  simp only [wordFn, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, List.range, List.range.loop, List.map, List.foldl]
  simp only [catEval, catNat, Atom.eval, Avx2.negated, show (-1 : W) = BitVec.allOnes 64 from rfl]
  simp [BitVec.toNat_sub, BitVec.toNat_not, Nat.shiftRight_eq_div_pow, -BitVec.toNat_allOnes]
  have := w.isLt
  refine congrArg (BitVec.ofNat 64) ?_
  rw [show w.toNat ^^^ 18446744073709551615 = 2 ^ 64 - 1 - w.toNat by rw [← BitVec.toNat_not, ← BitVec.xor_allOnes, BitVec.toNat_xor]; rfl]
  omega

theorem pair_eval (w : W) : pairFn.eval F [w] = [Avx2.negated w] := by
  simp only [pairFn, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, List.range, List.range.loop, List.map, List.foldl]
  simp only [catEval, catNat, Atom.eval, Avx2.negated, show (-1 : W) = BitVec.allOnes 64 from rfl]
  simp [BitVec.toNat_sub, BitVec.toNat_not, Nat.shiftRight_eq_div_pow, -BitVec.toNat_allOnes]
  have := w.isLt
  have x (a) (h : a < 2 ^ 64) : a ^^^ 18446744073709551615 = 2 ^ 64 - 1 - a := by
    have := BitVec.toNat_xor (.ofNat 64 a) (.allOnes 64)
    rwa [BitVec.xor_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, eq_comm] at this
  refine congrArg (BitVec.ofNat 64) ?_
  rw [x _ this, x _ (by omega)]
  omega

theorem minus_eval (w : W) : minusFn.eval F [w] = [0 - w] := by
  simp only [minusFn, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, Op.eval, List.range, List.range.loop, List.map, List.foldl]
  simp [show (-1 : W) = BitVec.allOnes 64 from rfl, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]
  exact BitVec.xor_allOnes

theorem eval_noApp {G : Calls} {f : Fn} (h : f.body.all fun | .app .. => false | _ => true) (x : List W) : f.eval F x = f.eval G x := by
  have : ∀ (l : List Stmt) v, (l.all fun | .app .. => false | _ => true) → l.foldl (Stmt.exec F.fn) v = l.foldl (Stmt.exec G.fn) v := fun l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons s l ih => intro v c; simp only [List.all_cons, Bool.and_eq_true] at c; rw [List.foldl_cons, List.foldl_cons, ih _ c.2]; cases s <;> first | rfl | cases c.1
  simp only [Fn.eval, Fn.nodes, this _ _ h]

theorem each_word {f L w} {φ : W → W} (hw : ∀ x, w.eval F [x] = [φ x]) (n : w.body.all fun | .app .. => false | _ => true) (h : negOk f L w = true) {e : List W} (l : e.length = L) : f.eval F e = e.map φ := by
  simp only [negOk, Bool.and_eq_true] at h
  let G : Calls := ⟨fun _ => w.eval F, fun _ _ => True⟩
  rw [eval_noApp (G := G) h.2, sameFn_sound (F := G) (fun i g c x => by rw [Sym.Trie.get_set] at c; split at c <;> cases c; exact eval_noApp n x) h.1, wrap_eval (by simp), List.flatMap_map]
  simp only [Part.value, G, Small.words, List.map, hw, List.range_one, List.getD_cons_zero]
  rw [← List.map_eq_flatMap]; conv_rhs => rw [← Cert.Inv.range_map_getD l, List.map_map]
  rfl

theorem neg_words {f L} (h : negOk f L = true) {e : List W} (l : e.length = L) : f.eval F e = e.map Avx2.negated := each_word word_eval rfl h l
theorem pair_words {f L} (h : negOk f L pairFn = true) {e : List W} (l : e.length = L) : f.eval F e = e.map Avx2.negated := each_word pair_eval rfl h l
theorem minus_words {f L} (h : negOk f L minusFn = true) {e : List W} (l : e.length = L) : f.eval F e = e.map (0 - ·) := each_word minus_eval rfl h l

theorem signed_negated {S : Signed} {e v} (h : (S.format p).rep 0 e v) (b : -2 ^ 63 < S.lo 0 ∧ S.lo 1 ≤ -S.hi 0 ∧ -S.lo 0 ≤ S.hi 1) : (S.format p).rep 1 (e.map (0 - ·)) (-v) := by
  have s (i) (hi : i < S.limbs) : ((e.map (0 - ·)).getD i 0).toInt = -(e.getD i 0).toInt := by
    have := (h.1.2 i hi).1
    have lt : i < e.length := h.1.1 ▸ hi
    have u := BitVec.toInt_lt (x := e.getD i 0)
    rw [show (e.map (0 - ·)).getD i 0 = -e.getD i 0 by simp [lt], BitVec.toInt_neg, Int.bmod_eq_of_le] <;> omega
  refine ⟨⟨by simp [h.1.1], fun i hi => by have := h.1.2 i hi; rw [s i hi]; omega⟩, ?_⟩
  rw [← h.2, ← Int.cast_neg]
  congr 1
  simp only [Signed.value, List.sum_neg, List.map_map]
  exact congrArg _ (List.map_congr_left fun i hi => by rw [s i (List.mem_range.1 hi)]; simp)

theorem neon_negated {e v} (h : neon521.rep 0 e v) : neon521.rep 1 (e.map Avx2.negated) (-v) := by
  have l := h.1.1
  have s (i) (hi : i < 18) : limb29 (e.map Avx2.negated) i = -limb29 e i := by
    have b := abs_le.1 (h.1.2 i hi)
    have m : most29 i ≤ 2 ^ 29 := by unfold most29; split <;> omega
    have lt : i < halves.length := hi
    have a (z : List W) : limb29 z i = (halves[i].2.get (z.getD halves[i].1 0)).toInt := by simp [limb29, Lanes.pick, lt]
    obtain ⟨k, q⟩ := (by decide : ∀ e ∈ halves, e.1 < 9 ∧ (e.2 = Avx2.part 1 0 ∨ e.2 = Avx2.part 1 1)) _ (List.getElem_mem lt)
    rw [a] at b
    rw [a, a, show (e.map Avx2.negated).getD halves[i].1 0 = Avx2.negated (e.getD halves[i].1 0) by simp [l, k]]
    rcases q with q | q <;> rw [q] at b ⊢ <;> exact Avx2.part_negated _ _ _ (by omega)
  refine ⟨⟨by simp [l], fun i hi => by rw [s i hi, abs_neg]; exact h.1.2 i hi⟩, ?_⟩
  rw [← h.2, ← Int.cast_neg]
  congr 1
  simp only [value29, List.sum_neg, List.map_map]
  exact congrArg _ (List.map_congr_left fun i hi => by simp [s i (List.mem_range.1 hi)])

/-! ## Entries and halves -/

variable {D : Dump}

theorem words_words' (t : List W) (a l : List ℕ) (h : ∀ j ∈ l, j < a.length) : Small.words (Small.words t a) l = Small.words t (l.map (a.getD · 0)) := by
  simp only [Small.words, List.map_map]; exact List.map_congr_left fun j hj => by simp [h j hj]

/-- The places that the entries of secret tables have lie in their halves. -/
def inside (D : Dump) (split : Bool) : Bool := [1, 2, 3].all fun i => (places D i).all fun q => (List.range D.form.limbs).all fun j =>
  (if split then lowAt D.form.least D.form.limbs q.2.1 j + D.form.least / 2 else (q.2.1 / D.form.least * D.form.limbs + j) * D.form.least + q.2.1 % D.form.least) < (D.form.half ((D.comb i).at'.getD q.1 0) (size D i q.1) q.2.2).length

theorem mem_places {i m e h} (hm : m < (D.comb i).shape.count) (he : e < size D i m) (hh : h < 2) : (m, e, h) ∈ places D i := by
  simp only [places, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inl ⟨m, hm, e, he, by interval_cases h <;> simp⟩
theorem mem_start {i h} (hi : i ≠ 2) (j : (D.comb i).shape.join = 0) (hh : h < 2) : ((D.comb i).shape.count, 0, h) ∈ places D i := by
  simp only [places, if_neg (not_or.2 ⟨hi, not_not.2 j⟩), List.mem_append]; exact .inr (by interval_cases h <;> simp)

/-- What SCAN is given: half h of table m, if its entries hold the residues l. -/
def Halves (X : Format p) (D : Dump) (split : Bool) : Prop := ∀ i ∈ [1, 2, 3], ∀ m h (t : List W) (l : List ℕ), (∀ e < l.length, (m, e, h) ∈ places D i) → l.length ≤ size D i m →
  (∀ e < l.length, X.rep 0 (entry D split i t (m, e, h)) (l.getD e 0 : ℕ)) → X.is (size D i m) (Small.words t (D.form.half ((D.comb i).at'.getD m 0) (size D i m) h)) l

theorem entry_plain (c : inside D false) {i m e h} (hi : i ∈ [1, 2, 3]) (hq : (m, e, h) ∈ places D i) (t) : entry D false i t (m, e, h) =
    Small.words (Small.words t (D.form.half ((D.comb i).at'.getD m 0) (size D i m) h)) ((List.range D.form.limbs).map fun j => (e / D.form.least * D.form.limbs + j) * D.form.least + e % D.form.least) := by
  simp only [inside, List.all_eq_true, decide_eq_true_eq] at c
  rw [words_words' _ _ _ fun j hj => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj; simpa using c i hi _ hq a ha]
  simp [entry, cells, show i ≠ 0 by simp at hi; omega, Function.comp_def]

theorem halves_limbs {cls place} (c : inside D false) (L : (cls 0).most.length = D.form.limbs) (pl : ∀ k e j, place k e j = (e / D.form.least * D.form.limbs + j) * D.form.least + e % D.form.least) :
    Halves (limbFormat p cls place) D false := fun i hi m h t l hq ll r =>
  ⟨ll, fun e he => by have := r e he; rw [entry_plain c hi (hq e he)] at this; simpa only [limbFormat, L, funext (pl _ e)] using this⟩

/-- Entry e of half a table of halves of words -/
def splitEntry (g L : ℕ) (t : List W) (e : ℕ) : List W := (List.range L).map fun j =>
  .ofNat 64 ((t.getD (lowAt g L e j) 0).toNat / 2 ^ (32 * (e % 2)) % 2 ^ 32 + 2 ^ 32 * ((t.getD (lowAt g L e j + g / 2) 0).toNat / 2 ^ (32 * (e % 2)) % 2 ^ 32))

theorem entry_split (c : inside D true) {i m e h} (hi : i ∈ [1, 2, 3]) (hq : (m, e, h) ∈ places D i) (t) : entry D true i t (m, e, h) =
    splitEntry D.form.least D.form.limbs (Small.words t (D.form.half ((D.comb i).at'.getD m 0) (size D i m) h)) e := by
  simp only [inside, List.all_eq_true, decide_eq_true_eq, if_true, List.mem_range] at c
  have c := c i hi _ hq
  simp only [entry, cells, show i ≠ 0 by simp at hi; omega, if_false, if_true, ne_eq, not_false_eq_true, and_self, joined, splitEntry]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  have a := c j hj
  simp only at a
  generalize D.form.half _ _ _ = H at *
  have b : lowAt D.form.least D.form.limbs e j < H.length := by omega
  simp [Small.words, hj, a, b, List.getElem?_append_left, List.getElem?_append_right]

/-- For formats in which data are tables in groups of g entries, word by word. -/
theorem halves_grouped {X : Format p} {L g} (c : inside D false) (l : D.form.limbs = L) (k : D.form.least = g)
    (is : ∀ k w (t : List ℕ), t.length ≤ k → (∀ e < t.length, X.rep 0 (Small.words w ((List.range L).map fun j => (e / g * L + j) * g + e % g)) (t.getD e 0 : ℕ)) → X.is k w t) : Halves X D false :=
  fun _ hi _ _ t _ hq ll r => is _ _ _ ll fun e he => by have := r e he; rwa [entry_plain c hi (hq e he), l, k] at this

theorem halves_split {X : Format p} {L g} (c : inside D true) (l : D.form.limbs = L) (k : D.form.least = g)
    (is : ∀ k w (t : List ℕ), t.length ≤ k → (∀ e < t.length, X.rep 0 (splitEntry g L w e) (t.getD e 0 : ℕ)) → X.is k w t) : Halves X D true :=
  fun _ hi _ _ t _ hq ll r => is _ _ _ ll fun e he => by have := r e he; rwa [entry_split c hi (hq e he), l, k] at this

def Covers (D : Dump) : Prop := ∀ i < 4, ∀ q ∈ places D i, ∃ c ∈ pieces D i, (source D i c q).isSome
instance : Decidable (Covers D) := by unfold Covers; infer_instance
def coversOk (D : Dump) : Bool := (List.range 4).all fun i => let l := pieces D i; (places D i).all fun q => l.any fun c => (source D i c q).isSome
theorem covers_of (h : coversOk D = true) : Covers D := by simpa [coversOk, Covers] using h

/-- The pieces one after the other, from the tables t to u, each in a memory that holds the residues val at the elements that it reads. -/
def Wrote (X : Format p) (D : Dump) (cin : ℕ) (split : Bool) (i : ℕ) (val : ℕ × ℕ × ℕ → ZMod p) : List (List (List ℕ)) → List W → List W → Prop
  | [], t, u => u = t
  | c :: r, t, u => ∃ x t', x.drop memoryWords = t ∧ Writes X D cin split i c x t' ∧
      (∀ q ∈ places D i, ∀ e, source D i c q = some e → X.rep cin (Small.words x (D.form.element e)) (val q)) ∧ Wrote X D cin split i val r t' u

theorem Wrote.entries {X : Format p} {cin split i val q} (hq : q ∈ places D i) : ∀ {cs t u}, Wrote X D cin split i val cs t u →
    (∃ c ∈ cs, (source D i c q).isSome) ∨ X.rep 0 (entry D split i t q) (val q) → X.rep 0 (entry D split i u q) (val q)
  | [], _, _, h, k => by cases h; simpa using k
  | c :: r, t, u, ⟨x, t', e, w, v, h⟩, k => by
    have w := w q hq
    refine h.entries hq ?_
    split at w <;> rename_i s
    · exact .inr (w _ (v q hq _ s))
    · rcases k with ⟨d, hd, k⟩ | k
      · rcases List.mem_cons.1 hd with rfl | hd
        · simp [s] at k
        · exact .inl ⟨d, hd, k⟩
      · exact .inr (by rwa [w, e])

/-- STATUS: if the calls reach every entry (`Covers`), the pieces of a writer together leave every entry with its residue. -/
theorem Covers.all {X : Format p} {cin split i val t u} (c : Covers D) (hi : i < 4) (h : Wrote X D cin split i val (pieces D i) t u) :
    ∀ q ∈ places D i, X.rep 0 (entry D split i u q) (val q) := fun q hq => h.entries hq (.inl (c i hi q hq))

/-- The format with public halves: data of kind 1000 and more has its entries one after the other (Check/Glue.lean). -/
def flat (X : Format p) (L : ℕ) : Format p where
  le := X.le
  rep := X.rep
  is k l t := if 1000 ≤ k then t.length ≤ k - 1000 ∧ ∀ i < t.length, X.rep 0 (Small.words l (List.range' (L * i) L)) (t.getD i 0 : ℕ) else X.is k l t
  rep_mono := X.rep_mono

theorem chunk_words (t : List W) (L : ℕ) (f : ℕ → ℕ) : ∀ (n e : ℕ), e < n →
    Small.words (Small.words t ((List.range n).flatMap fun e => List.range' (f e) L)) (List.range' (L * e) L) = Small.words t (List.range' (f e) L)
  | n + 1, e, h => by
    have len : (Small.words t ((List.range n).flatMap fun e => List.range' (f e) L)).length = L * n := by simp [Small.words, mul_comm]
    rw [List.range_succ, List.flatMap_append, show ∀ a b, Small.words t (a ++ b) = Small.words t a ++ Small.words t b from fun _ _ => List.map_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [← chunk_words t L f n e h]
      exact List.map_congr_left fun j hj => List.getD_append _ _ _ _ (by
        have := List.mem_range'_1.1 hj; have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega)
    · simp only [Small.words, List.range'_eq_map_range, List.map_map] at len ⊢
      refine List.map_congr_left fun j hj => ?_
      simp only [Function.comp]
      rw [List.getD_append_right _ _ _ _ (by omega), len, Nat.add_sub_cancel_left]
      simp [List.mem_range.1 hj]

/-- STATUS: a public half, as Check/Glue.lean names it, holds l exactly if its entries do; Picks reads these words. -/
theorem flat_half {X : Format p} {key m h} {w : List W} {l : List ℕ} (ll : l.length ≤ D.entries 0 m) :
    (flat X D.form.limbs).is (1000 + D.entries 0 m) (Small.words w (D.publicHalf key m h)) l ↔
      ∀ e < l.length, X.rep 0 (Small.words w (List.range' (D.publicAt key + (D.comb 0).at'.getD m 0 + D.form.entry * e + h * D.form.limbs) D.form.limbs)) (l.getD e 0 : ℕ) := by
  simp only [flat, Nat.le_add_right, if_true, Nat.add_sub_cancel_left, ll, true_and, Dump.publicHalf]
  exact forall₂_congr fun e he => by rw [chunk_words _ _ _ _ e (he.trans_le ll)]

def low (L : Lane) : Bool := (L.ins.all fun | .data k _ => k < 1000 | _ => true) && L.outs.all fun | .data k _ _ => k < 1000 | _ => true

theorem means_flat {X : Format p} {L I f k l} (c : l.all low) (h : Means X I f k l) : Means (flat X L) I f k l := fun x M hM fx vs hv => by
  have c := List.all_eq_true.1 c M hM
  simp only [low, Bool.and_eq_true, List.all_eq_true] at c
  have has {k l d} (lt : k < 1000) : (flat X L).has k l d ↔ X.has k l d := by simp [Format.has, flat, Nat.not_le.2 lt]
  intro ds pre o ho
  have := h x M hM fx vs (List.forall₂_of_length_eq_of_get hv.length_eq fun i a b => by
    have g := hv.get a b
    have := c.1 _ (List.get_mem _ ⟨i, a⟩)
    generalize M.ins.get _ = A at g this
    cases A <;> first | exact (has (of_decide_eq_true this)).1 g | exact g) pre o ho
  have lo := c.2 o ho
  cases o <;> first | exact (has (of_decide_eq_true lo)).2 this | exact this

end NistP.Small.Seam
