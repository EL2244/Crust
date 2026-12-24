import Proof.Shrincs.Layers
import Theorems.Fips205.Addresses
/-! With the table's functions, the FIPS 205 algorithms agree with the recursions of `Twin.lean`. -/
namespace Upgrade.Shrincs.Reference
open ManyKeys Standards Fips205

/-! ### Bytes -/

@[simp] theorem ofStd_toStd (x) : ofStd (toStd x) = x := by simp [ofStd, toStd, Function.comp_def]
@[simp] theorem toStd_ofStd (x) : toStd (ofStd x) = x := by simp [ofStd, toStd, Function.comp_def]
@[simp] theorem length_ofStd (x) : (ofStd x).length = x.length := by simp [ofStd]
@[simp] theorem length_toStd (x) : (toStd x).length = x.length := by simp [toStd]
@[simp] theorem ofStd_append (x y) : ofStd (x ++ y) = ofStd x ++ ofStd y := by simp [ofStd]

theorem getElem_toBytes (x) : ∀ ℓ i (h : i < (toBytes x ℓ).length), (toBytes x ℓ)[i] = fin _ (x / 256 ^ (ℓ - 1 - i))
  | ℓ + 1, 0, _ => rfl
  | ℓ + 1, i + 1, h => (getElem_toBytes x ℓ i (by simpa using h)).trans (by rw [show ℓ + 1 - 1 - (i + 1) = ℓ - 1 - i by omega])
@[simp] theorem ofStd_toByte (x ℓ) : ofStd (toByte x ℓ).toList = toBytes x ℓ :=
  List.ext_getElem (by simp) fun i h _ => by
    simp [ofStd, getElem_toBytes, getElem_toByte, Nat.shiftRight_eq_div_pow, pow_mul]
@[simp] theorem ofStd_string (x) : ofStd (string x).toList = toBytes x 16 := ofStd_toByte ..
@[simp] theorem words_string (x) : words (string x) 0 = x := by simpa [words] using word_zero x []
theorem string_inj {x y} : string x = string y ↔ x = y :=
  ⟨fun e => by rw [← words_string x, e, words_string], congrArg _⟩
theorem string_words (X : 𝔹 16) : string (words X 0) = X := by
  have := toBytes_word (ofStd X.toList) (by simp)
  rw [List.take_of_length_le (by simp), ← ofStd_string] at this
  exact Vector.toList_inj.1 (by simpa only [toStd_ofStd, words] using congrArg toStd this)

theorem words_slice {ℓ s a b} (X : 𝔹 ℓ) (h) (o i) (e : a = 16 * o) (hi : 16 * i + 16 ≤ s) :
    words (slice X a b (s := s) h) i = words X (o + i) := by
  subst e
  simp only [words, word, toList_slice, ofStd, List.map_drop, List.map_take, List.drop_drop, List.drop_take, List.take_take]
  rw [min_eq_left (by omega), mul_add]
theorem eq_string {ℓ a b} (X : 𝔹 ℓ) (h) (o) (e : a = 16 * o) : slice X a b (s := 16) h = string (words X o) := by
  rw [← string_words (slice ..), words_slice X h o 0 e le_rfl, add_zero]
theorem toList_flatten {α m ℓ} (X : Vector (Vector α ℓ) m) : X.flatten.toList = X.toList.flatMap (·.toList) := by
  simp [Vector.toList, Vector.flatten, Array.toList_flatten, List.flatMap, Function.comp_def]
theorem ofStd_flatMap {α} (f : α → List Byte) (x : List α) : ofStd (x.flatMap f) = x.flatMap (ofStd <| f ·) :=
  List.map_flatMap
theorem ofStd_flatten (m) (f : ℕ → Word) :
    ofStd (Vector.ofFn fun i : Fin m => string (f i)).flatten.toList = bytes ((List.range m).map f) := by
  rw [toList_flatten, ofStd_flatMap, Vector.toList_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, bytes]
  simp only [List.flatMap_map, ofStd_string]
theorem words_flatten {m} (f : ℕ → Word) (i) (h : i < m) :
    words (Vector.ofFn fun i : Fin m => string (f i)).flatten i = f i := by
  rw [words, ofStd_flatten, word_bytes]; simp [h]
theorem words_pair (x y) : (fun i : Fin 2 => words (string x ++ string y) i) = ![x, y] := by
  have : ofStd (string x ++ string y).toList = bytes [x, y] :=
    (congrArg ofStd Vector.toList_append).trans (by simp [bytes])
  funext i; rw [words, this, word_bytes]; fin_cases i <;> rfl

theorem slice_toByte (x ℓ a b s h) : slice (toByte x ℓ) a b (s := s) h = toByte (x / 256 ^ (ℓ - b)) s := by
  ext1 i hi
  rw [getElem_slice, getElem_toByte, getElem_toByte, show 256 = 2 ^ 8 from rfl, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_add]
  congr 2; omega

theorem toInt_part (x ℓ a b s r h h') :
    toInt (slice (first r (toByte x ℓ).toList h) a b (s := s) h') = x / 256 ^ (ℓ - b) % 256 ^ s := by
  rw [← toInt_toByte, ← slice_toByte x ℓ a b s ⟨h'.1, h'.2.trans (by simpa using h)⟩]
  congr 1; ext1; simp

theorem fields_address (l t Y x y z) : fields (address l t Y x y z) =
    (l % 2 ^ 32, t % 2 ^ 96, Y % 2 ^ 32, x % 2 ^ 32, y % 2 ^ 32, z % 2 ^ 32) := by
  simp only [fields, Prod.mk.injEq]
  refine ⟨.trans (congrArg toInt ?_) (toInt_toByte l 4), .trans (congrArg toInt ?_) (toInt_toByte t 12),
    .trans (congrArg toInt ?_) (toInt_toByte Y 4), .trans (congrArg toInt ?_) (toInt_toByte x 4),
    .trans (congrArg toInt ?_) (toInt_toByte y 4), .trans (congrArg toInt ?_) (toInt_toByte z 4)⟩ <;>
  simp [← Vector.toList_inj, toList_slice, toList_address, List.take_append, List.drop_append,
    List.take_of_length_le, List.drop_of_length_le]
theorem getElem_strings {m} (X : 𝔹 (m * 16)) (j) (h : j < m) : (strings X)[j] = string (words X j) := by
  rw [strings, Vector.getElem_ofFn, eq_string _ _ j (mul_comm ..)]

theorem fields_small {l t Y x y z} (h : l < 2 ^ 32 ∧ t < 2 ^ 96 ∧ Y < 2 ^ 32 ∧ x < 2 ^ 32 ∧ y < 2 ^ 32 ∧ z < 2 ^ 32) :
    fields (address l t Y x y z) = (l, t, Y, x, y, z) := by
  simp only [fields_address, Nat.mod_eq_of_lt, h]

/-! ### The functions at the addresses in use -/

variable {n tries : ℕ} (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i) (s : 𝔹 16)
  (l : Fin 5) (t : Tree) (k : Pair) (sk : Word)

/-- Reads the fields of the address in the goal. -/
local macro "read_address" : tactic => `(tactic| (
  dsimp only [F, ParameterSet.H, T, PRF, secret]
  rw [fields_small]
  on_goal 2 => simp only [WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF]; omega
  dsimp only
  first | rw [ite_eq_left rfl] | rw [ite_eq_right (by decide)]
  repeat rw [fin_val]))

theorem tweaked_one (τ : Tw) (h : τ.ar = 1) (x) : tweaked H τ (string x) = string (H (.hash τ fun _ => x)) :=
  congrArg (fun x => string (H (.hash τ x))) (funext fun j => by
    rw [show j.val = 0 by have : j.val < τ.ar := j.2; omega, words_string])

theorem F_wots (c j x) (h : c < 35 ∧ j < 2 ^ 32) : (functions H).F s (address l t WOTS_HASH k c j) (string x) =
    string (H (.hash (.wotsTwHash (l, t, k) (fin _ c) (fin _ j)) fun _ => x)) := by
  read_address; exact tweaked_one H _ rfl x
theorem F_fors (i x) (h : i < 2 ^ 32) : (functions H).F s (address 0 t FORS_TREE k 0 i) (string x) =
    string (H (.hash (.forsLeaf t k (fin _ i)) fun _ => x)) := by
  read_address; exact tweaked_one H _ rfl x
theorem H_xmss (z i x y) (h : z < 2 ^ 32 ∧ i < 2 ^ 32) :
    (functions H).H s (address l t TREE 0 z i) (string x ++ string y) = string (xmssHash H l t z i ![x, y]) := by
  read_address; exact congrArg (fun x => string (H (.hash _ x))) (words_pair x y)
theorem H_fors (z i x y) (h : z < 2 ^ 32 ∧ i < 2 ^ 32) :
    (functions H).H s (address 0 t FORS_TREE k z i) (string x ++ string y) = string (forsHash H t k z i ![x, y]) := by
  read_address; exact congrArg (fun x => string (H (.hash _ x))) (words_pair x y)
theorem len_eq : len (P := parameters) = 35 := by decide
theorem height_eq : h' (P := parameters) = 9 := by decide
theorem T_ends (f : ℕ → Word) (ℓ h) (e : ℓ = 35) : (functions H).T ℓ s (address l t WOTS_PK k 0 0)
    (Vector.ofFn fun c => string (f c)).flatten h = string (H (.hash (.wotsTwPk (l, t, k)) (f ·))) := by
  read_address; exact congrArg (fun x => string (H (.hash _ x))) (funext fun c => words_flatten f c (e ▸ c.2))
theorem T_wots (f : ℕ → Word) : compress (P := functions H) s l t k (fun c => string (f c)) =
    string (H (.hash (.wotsTwPk (l, t, k)) (f ·))) := T_ends H s l t k f _ _ len_eq
theorem T_fors (f : ℕ → Word) (h) : (functions H).T 10 s (address 0 t FORS_ROOTS k 0 0)
    (Vector.ofFn fun c => string (f c)).flatten h = string (H (.hash (.forsRoots t k) (f ·))) := by
  read_address; exact congrArg (fun x => string (H (.hash _ x))) (funext fun c => words_flatten f c c.2)
theorem PRF_wots (c) (h : c < 35) : secret (P := functions H) (string sk) s l t k c =
    string (H (.prf sk (.wotsTwPrf (l, t, k) (fin _ c)))) := by
  read_address; rw [words_string]
theorem PRF_fors (i) (h : i < 2 ^ 32) : (functions H).PRF s (string sk) (address 0 t FORS_PRF k 0 i) =
    string (forsSk H sk t k i) := by
  read_address; rw [words_string, forsSk]

/-! ### One-time keys and trees -/

theorem steps_eq (c i x) (hc : c < 35) : ∀ r, i + r ≤ 2 ^ 32 → steps (P := functions H) s l t WOTS_HASH k c i (string x) r =
    string (wotsTwChainIter H x i (i + r) (l, t, k) (fin _ c))
  | 0, _ => by simp [steps, wotsTwChainIter]
  | r + 1, h => by
    let P := functions H
    rw [steps, steps_eq c i x hc r (by omega), F_wots H s l t k c _ _ (by omega)]
    simp only [wotsTwChainIter, Nat.add_sub_cancel_left]
    rw [Nat.add_sub_cancel_left, List.range'_concat, List.foldl_concat, one_mul]

theorem toInt_string (x) : toInt (string x) = x := (toInt_toByte x 16).trans (Nat.mod_eq_of_lt x.2)

theorem msg_eq (y) (c : Fin (len (P := parameters))) :
    (wots_msg (P := functions H) (string y))[c] = wotsTwIndex y c := by
  let P := functions H
  have e₁ : len₁ = 32 := show len₁ (P := parameters) = 32 by decide
  have e₂ : len₂ = 3 := show len₂ (P := parameters) = 3 by decide
  have hc : c.val < 35 := len_eq ▸ c.2
  have digits (i) : digit (string y) i = base2b y 128 4 i := by
    rw [digit, toInt_string, Nat.shiftRight_eq_div_pow, mul_comm (i.val + 1)]; rfl
  have sum : checksum (string y) + digitSum y = 480 := by
    simp only [checksum, digits, digitSum, ← Fin.sum_univ_eq_sum_range]
    rw [← (finCongr e₁).sum_comp, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl (g := fun _ => 15) fun i _ =>
      Nat.sub_add_cancel (Nat.le_of_lt_succ (base2b_lt y 128 4 i.val))).trans ?_
    simp [e₁]
  unfold wotsTwIndex
  split_ifs with h
  · exact ((wots_msg_eq (string y)).1 ⟨c, e₁ ▸ h⟩).trans (digits _)
  · have := (wots_msg_eq (string y)).2 ⟨c - 32, by omega⟩
    simp only [show len₁ + (c - 32) = c by omega, e₂] at this
    rw [Fin.getElem_fin, this, show 480 - digitSum y = checksum (string y) by omega, base2b, show w = 16 from rfl]
    obtain e | e | e : c.val = 32 ∨ c.val = 33 ∨ c.val = 34 := by omega
    all_goals simp only [e]; omega

theorem climb_words {m} (Y x) (auth : Vector (𝔹 16) m) (i leaf) (p : ℕ → Word) (hash) (l t : ℕ)
    (hp : ∀ j (h : j < m), auth[j] = string (p j))
    (hh : ∀ z ≤ m, ∀ j ≤ i, ∀ a b, (functions H).H s (address l t Y x z j) (string a ++ string b) = string (hash z j ![a, b])) :
    ∀ j h, climb (P := functions H) s l t Y x auth i (string leaf) j h = string (merkleRoot hash j 0 i leaf p)
  | 0, _ => rfl
  | j + 1, h => by
    let P := functions H
    rw [climb, climb_words Y x auth i leaf p hash l t hp hh j, merkle_top, hp, zero_add]
    rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ j) with e | e <;> simp only [e, reduceIte, zero_ne_one, one_ne_zero] <;>
      exact hh _ h _ (Nat.div_le_self ..) ..

theorem wots_root (sig y) : wots_pkFromSig (P := functions H) sig (string y) s (address l t WOTS_HASH k 0 0) =
    string (wotsTwPubkeyFromSig H (words sig) y (l, t, k)) := by
  let P := functions H
  have e := T_wots H s l t k fun c => wotsTwChainIter H (words sig c) (wotsTwIndex y c) 15 (l, t, k) (fin _ c)
  rw [wots_pkFromSig_eq, wotsTwPubkeyFromSig]
  refine .trans (congrArg _ (funext fun c => ?_)) (e.trans (congrArg (fun x => string (H (.hash _ x))) (by simp only [fin_val])))
  have := wotsTwIndex_lt y c
  rw [msg_eq, Fin.getElem_fin, getElem_strings, steps_eq H s l t k c _ _ (len_eq ▸ c.2) _ (by show _ + (15 - _) ≤ _; omega),
    show wotsTwIndex y c + _ = 15 by show _ + (15 - _) = _; omega]

theorem xmss_root (SIG y a b c d hk) : xmss_pkFromSig (P := functions H) ⟨k, hk⟩ SIG (string y) s (address l t a b c d) =
    string (xmssPubkeyFromSig H (words SIG) y (l, t, k)) := by
  let P := functions H
  have : wotsTwPubkeyFromSig H (words SIG.getWOTSSig) y (l, t, k) = wotsTwPubkeyFromSig H (words SIG) y (l, t, k) :=
    congrArg (fun x => H (.hash _ x)) (funext fun c : Fin 35 => by
      rw [XMSSSignature.getWOTSSig, words_slice _ _ 0 c rfl (by show _ ≤ len * 16; rw [len_eq]; omega), zero_add])
  rw [xmss_pkFromSig_eq, wots_root, this, xmssPubkeyFromSig]
  have e := height_eq
  refine (climb_words H s TREE 0 _ k _ (fun j => words SIG (35 + j)) (xmssHash H l t) l t (fun j h => ?_)
    (fun z _ j _ a b => H_xmss H s l t _ _ _ _ (by omega)) _ le_rfl).trans
    (congrArg (fun m => string (merkleRoot _ m 0 _ _ _)) e)
  rw [getElem_strings, XMSSSignature.getXMSSAUTH, words_slice _ _ 35 j (by rw [len_eq]; rfl) (by show _ ≤ h' * 16; omega)]

theorem xmssNode_eq : ∀ z i, z ≤ 9 → i < 2 ^ (9 - z) →
    Fips205.xmssNode (P := functions H) (string sk) s l t i z = string (xmssNode H sk l t z i)
  | 0, i, _, h => by
    have e := T_wots H s l t ⟨i, h⟩ fun c => wotsTwLink H sk (l, t, ⟨i, h⟩) (fin _ c) 15
    let P := functions H
    rw [Fips205.xmssNode, wots_pkGen_eq, xmssNode, show fin 512 i = ⟨i, h⟩ from fin_val ⟨i, h⟩]
    refine .trans (congrArg _ (funext fun c => ?_)) (e.trans (congrArg (fun x => string (H (.hash _ x))) (by simp only [fin_val])))
    have hc : c.val < 35 := len_eq ▸ c.2
    rw [PRF_wots H s l t ⟨i, h⟩ sk c hc]
    exact steps_eq H s l t ⟨i, h⟩ c 0 _ hc 15 (by omega)
  | z + 1, i, hz, h => by
    have e : 2 ^ (9 - z) = 2 * 2 ^ (9 - (z + 1)) := by rw [← pow_succ']; congr 1; omega
    have : 2 ^ (9 - (z + 1)) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    let P := functions H
    rw [Fips205.xmssNode, xmssNode_eq z _ (by omega) (by omega), xmssNode_eq z _ (by omega) (by omega), xmssNode]
    exact H_xmss H s l t _ _ _ _ (by omega)

theorem forsIndex_lt (d j) (h : j < 10) : forsIndex d j < 81920 := by
  have := base2b_lt (d / 2 ^ 120) 136 13 j
  unfold forsIndex; omega

theorem forsNode_eq : ∀ z i, z ≤ 13 → i < 10 * 2 ^ (13 - z) →
    Fips205.forsNode (P := functions H) (string sk) s 0 t FORS_TREE k i z = string (forsNode H sk t k z i)
  | 0, i, _, h => by
    let P := functions H
    rw [Fips205.forsNode, PRF_fors H s t k sk i (by omega), F_fors H s t k i _ (by omega), forsNode]
  | z + 1, i, hz, h => by
    have e : 2 ^ (13 - z) = 2 * 2 ^ (13 - (z + 1)) := by rw [← pow_succ']; congr 1; omega
    have : 2 ^ (13 - (z + 1)) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
    let P := functions H
    rw [Fips205.forsNode, forsNode_eq z _ (by omega) (by omega), forsNode_eq z _ (by omega) (by omega), forsNode]
    exact H_fors H s t k _ _ _ _ (by omega)

/-- The parts of a digest. -/
theorem split_eq (d : Digest) (h) : let x := split (P := functions H) (first _ (toByte d 32).toList h)
    (∀ j, leaf (P := functions H) x.1 j = forsIndex d j) ∧ x.2.1.val = digestTree d ∧ x.2.2.val = digestPair d := by
  let P := functions H
  have e₁ : ceilDiv (k * a) 8 = 17 := show ceilDiv (10 * 13) 8 = 17 by decide
  have e₂ : ceilDiv (Fips205.h - Fips205.h / Fips205.d) 8 = 5 := show ceilDiv (45 - 45 / 5) 8 = 5 by decide
  have e₃ : ceilDiv Fips205.h (8 * Fips205.d) = 2 := show ceilDiv 45 (8 * 5) = 2 by decide
  have := d.2
  simp only [split, val_mod, leaf, Fin.getElem_fin, getElem_base_2b, toInt_part, e₁, e₂, e₃]
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [Nat.mod_eq_of_lt (a := d / _) (by omega), Nat.shiftRight_eq_div_pow, mul_comm (j.val + 1)]; rfl
  · show (_ % ((2 ^ (45 - 45 / 5) : ℕ) : ℤ)).toNat = _
    unfold digestTree; omega
  · show (_ % ((2 ^ (45 / 5) : ℕ) : ℤ)).toNat = _
    unfold digestPair; omega

theorem fors_root (SIG md) (d : Digest) (h : ∀ j, leaf (P := functions H) md j = forsIndex d j) :
    fors_pkFromSig (P := functions H) SIG md s (address 0 t FORS_TREE k 0 0) =
      string (forsPubkeyFromSig H (words SIG) d t k) := by
  let P := functions H
  rw [fors_pkFromSig_eq, forsPubkeyFromSig]
  refine .trans ?_ (T_fors H s t k (fun j =>
    merkleRoot (forsHash H t k) 13 0 (forsIndex d j) (H (.hash (.forsLeaf t k (fin _ (forsIndex d j)))
      fun _ => words SIG (14 * j))) fun z => words SIG (14 * j + 1 + z)) (by omega))
  refine congrArg (fun f : Fin 10 → 𝔹 16 => T 10 s _ (Vector.ofFn f).flatten _) (funext fun j => ?_)
  have := forsIndex_lt d j j.2
  rw [h, FORSSignature.getSK, eq_string _ _ (14 * j) (by show j.val * 14 * 16 = _; omega), F_fors H s t k _ _ (by omega)]
  refine climb_words H s (m := 13) FORS_TREE k _ _ _ _ (forsHash H t k) 0 t (fun z hz => ?_)
    (fun z _ j _ a b => H_fors H s t k _ _ _ _ (by omega)) 13 le_rfl
  refine (getElem_strings _ _ hz).trans ?_
  rw [FORSSignature.getAUTH, words_slice _ _ (14 * j + 1) z (by show (j.val * 14 + 1) * 16 = _; omega)
    (by show _ ≤ 13 * 16; omega)]

/-! ### The hypertree -/

section
variable (T : Fin (2 ^ (h (self := parameters) - h' (P := parameters)))) (L : Fin (2 ^ h' (P := parameters)))

theorem tree_lt (j) : treeAt (P := functions H) T j < 2 ^ 36 :=
  (Nat.shiftRight_le ..).trans_lt (T.2.trans_eq (by decide))
theorem tree_succ (j) : treeAt (P := functions H) T (j + 1) = treeAt (P := functions H) T j / 512 := by
  simp only [treeAt_succ (P := functions H), height_eq, Nat.shiftRight_eq_div_pow]
theorem leaf_succ (j) : (leafAt (P := functions H) T L (j + 1)).val = treeAt (P := functions H) T j % 512 := by
  simp only [leafAt, val_mod, height_eq]; omega
theorem leaf_lt : L.val < 512 := L.2.trans_eq (by decide)

theorem layer_root (SIG : HTSignature (P := functions H)) (y j τ hj) (hτ : τ < 2 ^ 36) :
    xmss_pkFromSig (P := functions H) L (SIG.getXMSSSignature (P := functions H) j hj) (string y) s (address j τ 0 0 0 0) =
      string (xmssPubkeyFromSig H (fun i => words SIG (44 * j + i)) y (fin _ j, fin _ τ, fin _ L)) := by
  let P := functions H
  have e : (h' + len) * 16 = 704 := by rw [height_eq, len_eq]
  refine (xmss_root H s ⟨j, hj⟩ ⟨τ, hτ⟩ ⟨L, leaf_lt L⟩ _ y 0 0 0 0 L.2).trans (congrArg _ ?_)
  rw [← fin_val ⟨j, hj⟩, ← fin_val ⟨τ, hτ⟩, ← fin_val ⟨L.val, _⟩]
  exact xmss_congr H (fun i _ => words_slice _ _ _ _ (by rw [mul_assoc]; show j * (_ * 16) = _; rw [e]; omega)
    (by show _ ≤ _ * 16; omega)) ..

theorem candidate_eq (M SIG) : ∀ m j y hj, j + m = 4 → candidate (P := functions H) s M SIG T L j hj = string y →
    candidate (P := functions H) s M SIG T L 4 (by show 4 < 5; omega) = string (hypertreeRootFromSig H m (j + 1)
      (treeAt (P := functions H) T (j + 1)) (leafAt (P := functions H) T L (j + 1)) (fun i => words SIG (44 * (j + 1) + i)) y)
  | 0, _, _, _, rfl, e => e
  | m + 1, j, y, hj, a, e => by
    let P := functions H
    rw [candidate_eq M SIG m (j + 1) _ (by show _ < 5; omega) (by omega) (by
      rw [candidate, e]; exact layer_root H s _ SIG y _ _ _ (tree_lt H T _)), hypertreeRootFromSig,
      tree_succ H T (j + 1), leaf_succ H T L (j + 1)]
    congr 2; funext i; congr 1; omega

theorem ht_root_of (SIG r) {Y y} (e : Y = string y) : ht_verify (P := functions H) Y SIG s T L (string r) =
    decide (hypertreeRootFromSig H 5 0 T L (words SIG) y = r) := by
  let P := functions H
  rw [e, ht_verify_eq, show candidate s _ SIG T L (d - 1) _ = _ from candidate_eq H s T L _ SIG 4 0 _ (by show 0 < 5; omega) rfl
    (layer_root H s L SIG y 0 T _ (tree_lt H T 0)), hypertreeRootFromSig, tree_succ, leaf_succ]
  simp only [mul_zero, zero_add, mul_one]
  exact decide_eq_decide.2 string_inj

theorem layer_sign (y) (j τ) (hj : j < 5) (hτ : τ < 2 ^ 36) :
    ofStd (xmss_sign (P := functions H) (string y) (string sk) L s (address j τ 0 0 0 0)).toList =
      bytes (xmssSign H sk y (fin _ j, fin _ τ, fin _ L)) := by
  let P := functions H
  obtain ⟨l, rfl⟩ : ∃ l : Fin 5, l.val = j := ⟨⟨j, hj⟩, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t : Tree, t.val = τ := ⟨⟨τ, hτ⟩, rfl⟩
  obtain ⟨k, e⟩ : ∃ k : Pair, L.val = k.val := ⟨⟨L, leaf_lt L⟩, rfl⟩
  have a (c : Fin len) : steps s l t WOTS_HASH k c 0 (secret (string sk) s l t k c) (wots_msg (string y))[c] =
      string (wotsTwLink H sk (l, t, k) (fin _ c) (wotsTwIndex y c)) := by
    have := wotsTwIndex_lt y c
    rw [msg_eq, PRF_wots H s l t k sk c (len_eq ▸ c.2), steps_eq H s l t k c _ _ (len_eq ▸ c.2) _ (by omega), zero_add,
      wotsTwLink]
  have b (z : Fin h') : Fips205.xmssNode (string sk) s l t (k / 2 ^ z.val ^^^ 1) z =
      string (xmssNode H sk l t z (k / 2 ^ z.val ^^^ 1)) := by
    have := height_eq
    exact xmssNode_eq H s l t sk _ _ (by omega) (e ▸ this ▸ sibling_lt L z)
  rw [xmss_sign_eq, wots_sign_eq, Vector.toList_cast, Vector.toList_append, ofStd_append, e, fin_val, fin_val, fin_val,
    funext a, funext b, ofStd_flatten _ fun c => wotsTwLink H sk (l, t, k) (fin _ c) (wotsTwIndex y c),
    ofStd_flatten _ fun z => xmssNode H sk l t z (k / 2 ^ z ^^^ 1), len_eq, height_eq, xmssSign, bytes, bytes, bytes,
    List.flatMap_append, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range (n := 35), List.map_map]
  simp only [Function.comp_def, fin_val]

theorem ht_sign_words (y) : ofStd (ht_sign (P := functions H) (string y) (string sk) s T L).toList =
    bytes (hypertreeSign H sk 5 0 T L y) := by
  let P := functions H
  let msg j := words (signedAt (string sk) s (string y) T j) 0
  have all m : ∀ j, j + m ≤ 5 → (List.range' j m).flatMap (fun j => bytes (xmssSign H sk (msg j)
      (fin _ j, fin _ (treeAt T j), fin _ (leafAt T L j)))) = bytes (hypertreeSign H sk m j (treeAt T j) (leafAt T L j) (msg j)) := by
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro j hj
      have : msg (j + 1) = xmssNode H sk (fin _ j) (fin _ (treeAt T j)) 9 0 := by
        have := xmssNode_eq H s ⟨j, by omega⟩ ⟨_, tree_lt H T j⟩ sk 9 0 le_rfl one_pos
        simp only [msg, signedAt, height_eq, this, words_string]
        rw [← fin_val ⟨j, _⟩, ← fin_val ⟨treeAt T j, _⟩]
      rw [List.range'_succ, List.flatMap_cons, ih _ (by omega), hypertreeSign, this, tree_succ, leaf_succ]
      exact List.flatMap_append.symm
  rw [ht_sign_eq, Vector.toList_cast, toList_flatten, ofStd_flatMap, Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map]
  refine .trans ?_ ((all 5 0 le_rfl).trans (by simp only [msg, signedAt, words_string]; rfl))
  rw [← List.range_eq_range', ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  rw [← string_words (signedAt ..)]
  exact layer_sign H s sk _ _ j _ j.2 (tree_lt H T j)

end

/-! ### The scheme -/

theorem root_eq (prf) : words (PublicKey.root (P := functions H) (PrivateKey.PK (P := functions H) (slhDsaKey H sk prf))) 0 =
    xmssNode H sk 4 0 9 0 := by
  let P := functions H
  have := congrArg PublicKey.root (root_keygen (string sk) 0 (string prf))
  rw [height_eq] at this
  exact (congrArg (words · 0) (this.trans (xmssNode_eq H 0 4 0 sk 9 0 le_rfl one_pos))).trans (words_string _)

theorem message_eq (m : Msg n) (r) : ofStd (toByte 0 1 ++ toByte (toStd m.1.1).length 1 ++ toStd m.1.1 ++ signed m r) =
    encodeMessage m.1.1 (toBytes r 16 ++ m.1.2) := by
  have := m.2.1
  simp [signed, encodeMessage, toBytes, Fin.ext_iff]; omega

theorem digest_eq (m : Msg n) (pk : Word × Word) (R h) :
    let d : Digest := H (.hashL R (str .hashL pk m))
    let x := split (P := functions H) ((functions H).H_msg (string R) s (string pk.1)
      (toByte 0 1 ++ toByte (toStd m.1.1).length 1 ++ toStd m.1.1 ++ signed m pk.2) h)
    (∀ j, leaf (P := functions H) x.1 j = forsIndex d j) ∧ x.2.1.val = digestTree d ∧ x.2.2.val = digestPair d := by
  intro d x
  have e (R root : 𝔹 16) (M h r) (b : Str n) (e₁ : words R 0 = r) (e₂ : ofStd (root.toList ++ M) = b.1) :
      (functions H).H_msg R s root M h = first (Fips205.m (P := parameters))
        (toByte (H (.hashL r b) : Digest).val 32).toList (by simp; decide) := by
    obtain ⟨b, _⟩ := b
    subst e₁ e₂; rfl
  simp only [x]
  rw [e _ _ _ h R (str .hashL pk m) (words_string R) (by rw [ofStd_append, message_eq, ofStd_string]; rfl)]
  exact split_eq H _ _

theorem fors_congr {s s' : ℕ → Word} (h : ∀ j < 140, s j = s' j) (d t k) :
    forsPubkeyFromSig H s d t k = forsPubkeyFromSig H s' d t k :=
  congrArg (fun x => H (.hash _ x)) (funext fun j : Fin 10 => by
    have : j.1 < 10 := j.2
    rw [h _ (by omega)]; exact merkle_congr _ _ _ _ _ fun z _ => h _ (by omega))
theorem hypertree_congr : ∀ m l t k {s s' : ℕ → Word} y, (∀ j < 44 * m, s j = s' j) →
    hypertreeRootFromSig H m l t k s y = hypertreeRootFromSig H m l t k s' y
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, _, _, _, _, _, _, h => by
    rw [hypertreeRootFromSig, hypertreeRootFromSig, xmss_congr H fun j _ => h j (by omega)]
    exact hypertree_congr m _ _ _ _ fun j _ => h _ (by omega)

theorem val_digestTree (d) : digestTree d = (fin (2 ^ 36) (digestTree d)).val := (Nat.mod_mod ..).symm
theorem val_digestPair (d) : digestPair d = (fin 512 (digestPair d)).val := (Nat.mod_mod ..).symm

theorem slhDsaVerify_eq (m sig pk) : slhDsaVerify H m sig pk = verifyWords H m sig pk := by
  let P := functions H
  have := m.2.1
  rw [slhDsaVerify, slh_verify, ite_eq_right (by simpa), verifyWords]
  have size : (1 + k * (1 + a) + h + d * len) * Fips205.n = 5776 := by
    rw [len_eq]; show (1 + 10 * (1 + 13) + 45 + 5 * 35) * 16 = _; omega
  by_cases e : sig.length = 5776
  · obtain ⟨SIG, rfl⟩ : ∃ SIG : Signature, sig = ofStd SIG.toList :=
      ⟨first _ (toStd sig) (by simp [size, e]), by simp [size, ← e, List.take_of_length_le]⟩
    simp only [toStd_ofStd, slh_verify_internal_eq, Signature.getR, e, true_and]
    rw [eq_string _ _ 0 (by rfl)]
    obtain ⟨a, b, c⟩ := digest_eq H 0 m pk (words SIG 0) _
    rw [ht_root_of H _ _ _ _ _ ((congrArg₂ (fun t k => fors_pkFromSig _ _ 0 (address 0 t FORS_TREE k 0 0))
      (b.trans (val_digestTree _)) (c.trans (val_digestPair _))).trans (fors_root H 0 _ _ _ _ _ a)), b, c,
      fors_congr H (s := words SIG.getSIG_FORS) (s' := fun j => words SIG (1 + j)) fun j _ =>
        words_slice _ _ 1 j rfl (by show _ ≤ 10 * (1 + 13) * 16; omega),
      hypertree_congr H (s := words SIG.getSIG_HT) (s' := fun j => words SIG (141 + j)) 5 _ _ _ _ fun j _ =>
        words_slice _ _ 141 j (show (1 + 10 * (1 + 13)) * 16 = _ by omega) (by show _ ≤ (45 + 5 * len) * 16; rw [len_eq]; omega)]
    simp only [words]
    exact decide_eq_decide.2 .rfl
  · simp [slh_verify_internal, size, e]

theorem fors_sign_words (md) (d : Digest) (h : ∀ j, leaf (P := functions H) md j = forsIndex d j) :
    ofStd (fors_sign (P := functions H) md (string sk) s (address 0 t FORS_TREE k 0 0)).toList = bytes (forsSign H sk d t k) := by
  let P := functions H
  rw [fors_sign_eq, Vector.toList_cast, toList_flatten, ofStd_flatMap, Vector.toList_ofFn, List.ofFn_eq_map, List.flatMap_map,
    forsSign, bytes, List.flatMap_assoc, ← List.map_coe_finRange_eq_range (n := 10), List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  have := forsIndex_lt d j j.2
  have b (z : Fin a) : Fips205.forsNode (string sk) s 0 t FORS_TREE k (forsIndex d j / 2 ^ z.val ^^^ 1) z =
      string (forsNode H sk t k z (forsIndex d j / 2 ^ z.val ^^^ 1)) := by
    have hz : z.val < 13 := z.2
    refine forsNode_eq H s t k sk _ _ hz.le ?_
    have : forsIndex d j / 2 ^ z.val < 10 * 2 ^ (13 - z.val) := Nat.div_lt_of_lt_mul (by
      rwa [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hz.le])
    have := even_mul (i := 10) hz
    rw [Shrincs.xor_one]; omega
  rw [Vector.toList_append, ofStd_append, h, PRF_fors H s t k sk _ (by omega), ofStd_string, funext b,
    ofStd_flatten _ fun z => forsNode H sk t k z (forsIndex d j / 2 ^ z ^^^ 1)]
  rfl

theorem slhDsaSign_eq {n} (H : ∀ i : (scheme n 1).In, (scheme n 1).Out i) (prf m r) :
    slhDsaSign H sk prf m r = signWords H sk prf m (xmssNode H sk 4 0 9 0, r) := by
  let P := functions H
  have := m.2.1
  have key : slhDsaKey H sk prf = ⟨string sk, string prf, 0, string (xmssNode H sk 4 0 9 0)⟩ := by
    rw [← root_eq H sk prf, string_words]; rfl
  generalize xmssNode H sk 4 0 9 0 = root at *
  have R (h) : (functions H).PRF_msg (string prf) 0 (toByte 0 1 ++ toByte (toStd m.1.1).length 1 ++ toStd m.1.1 ++ signed m r) h =
      string (H (.prfL prf (str .prfL (root, r) m) (0 : Fin 1))) := by
    dsimp only [PRF_msg]
    rw [dite_eq_left one_pos, words_string]
    exact congrArg (fun b => string (H (.prfL prf b _))) (Subtype.ext (message_eq m r))
  simp only [slhDsaSign, slh_sign, key, show ¬ (toStd m.1.1).length > 255 by simpa, slh_sign_internal, signWords,
    reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.elim_some, Id.run_pure, R, address_zero,
    setTreeAddress_address, setTypeAndClear_address, setKeyPairAddress_address]
  obtain ⟨a, b, c⟩ := digest_eq H 0 m (root, r) (H (.prfL prf (str .prfL (root, r) m) (0 : Fin 1))) _
  generalize split _ = x at a b c ⊢
  generalize (H (.hashL _ _) : Digest) = d at a b c ⊢
  rw [congrArg₂ (address 0 · FORS_TREE · 0 0) (b.trans (val_digestTree _)) (c.trans (val_digestPair _)), fors_root H 0 _ _ _ _ d a,
    Vector.toList_cast, Vector.toList_append, Vector.toList_append, ofStd_append, ofStd_append, ht_sign_words, b, c,
    show words (fors_sign ..) = _ from congrArg word (fors_sign_words H 0 _ _ sk _ d a), fors_sign_words H 0 _ _ sk _ d a,
    funext (word_bytes _), ofStd_string]
  simp only [bytes, List.flatMap_append, List.flatMap_cons]

end Upgrade.Shrincs.Reference
