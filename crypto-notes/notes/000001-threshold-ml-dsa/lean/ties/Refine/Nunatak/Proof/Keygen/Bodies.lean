import Refine.Nunatak.Proof.Keygen.Bytes
import Nunatak.Engine.Proof.Check.Basics
/-! # The bytes of levels, bodies and broadcasts -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Engine.Check (least before width least_spec)

/-! ## The counts of the levels -/

theorem least_eq {e m L : ℕ} (a : m ≤ (L + 1) ^ (e + 1)) (b : L ^ (e + 1) < m) : least e m = L + 1 := by
  refine le_antisymm (Nat.sInf_le ⟨by omega, a⟩) (Nat.succ_le_of_lt (lt_of_not_ge fun h => ?_))
  exact absurd ((least_spec e m).2.trans (Nat.pow_le_pow_left h _)) (by omega)
theorem shape_sum (p : Fin 3) : (shape p).sum = if p = 0 then 2112 else 704 := by
  fin_cases p
  exacts [List.sum_replicate 704 3, List.sum_replicate 176 4, List.sum_replicate 176 4]
theorem shape_length (p : Fin 3) : (shape p).length = if p = 0 then 704 else 176 := by
  fin_cases p
  exacts [List.length_replicate (n := 704), List.length_replicate (n := 176), List.length_replicate (n := 176)]
theorem widths_dealer : width 2112 1 = 7 ∧ width 2112 2 = 7 ∧ width 2112 3 = 7 ∧ width 2112 4 = 7 := by
  have a : least 3 2112 = 7 := least_eq (by norm_num) (by norm_num)
  have b : least 2 302 = 7 := least_eq (by norm_num) (by norm_num)
  have c : least 1 44 = 7 := least_eq (by norm_num) (by norm_num)
  have d : least 0 7 = 7 := least_eq (by norm_num) (by norm_num)
  simp [width, before, a, b, c, d]
theorem widths_signer : width 704 1 = 6 ∧ width 704 2 = 5 ∧ width 704 3 = 5 ∧ width 704 4 = 5 := by
  have a : least 3 704 = 6 := least_eq (by norm_num) (by norm_num)
  have b : least 2 118 = 5 := least_eq (by norm_num) (by norm_num)
  have c : least 1 24 = 5 := least_eq (by norm_num) (by norm_num)
  have d : least 0 5 = 5 := least_eq (by norm_num) (by norm_num)
  simp [width, before, a, b, c, d]
/-- The counts of the five levels, as numbers. -/
theorem levelCount_eq (p : Fin 3) : (List.range 5).map (levelCount p) = if p = 0 then [15, 12, 12, 12, 14] else [15, 10, 8, 8, 10] := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := widths_dealer
  obtain ⟨b₁, b₂, b₃, b₄⟩ := widths_signer
  unfold levelCount
  rw [shape_sum]
  split <;> simp [List.range_succ, Engine.Check.count, *]
theorem levelCount_at (p : Fin 3) : levelCount p 0 = 15 ∧ levelCount p 1 = (if p = 0 then 12 else 10) ∧
    levelCount p 2 = (if p = 0 then 12 else 8) ∧ levelCount p 3 = (if p = 0 then 12 else 8) ∧
    levelCount p 4 = (if p = 0 then 14 else 10) := by
  have := levelCount_eq p
  split at this <;> rename_i e <;> simpa [List.range_succ, e] using this
theorem levelCount_le (p : Fin 3) {k : ℕ} (h : k < 5) : levelCount p k ≤ 15 := by
  obtain ⟨a, b, c, d, e⟩ := levelCount_at p
  interval_cases k <;> split_ifs at * <;> omega
theorem levelPlace_succ (p : Fin 3) (k : ℕ) : levelPlace p (k + 1) = levelPlace p k + 33 * levelCount p k := by
  rw [levelPlace, Finset.sum_range_succ, Nat.mul_add]; rfl
@[simp] theorem levelPlace_zero (p : Fin 3) : levelPlace p 0 = 0 := rfl
theorem levelPlace_mono (p : Fin 3) {j k : ℕ} (h : j ≤ k) : levelPlace p j ≤ levelPlace p k :=
  Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.range_mono h))
theorem levelsLength_eq (p : Fin 3) : levelsLength p = if p = 0 then 2145 else 1683 := by
  obtain ⟨a, b, c, d, e⟩ := levelCount_at p
  simp only [levelsLength, levelPlace_succ, levelPlace_zero, a, b, c, d, e]
  split <;> rfl
@[simp] theorem levelsLength_zero : levelsLength 0 = 2145 := levelsLength_eq 0
@[simp] theorem levelsLength_one : levelsLength 1 = 1683 := levelsLength_eq 1
@[simp] theorem levelsLength_two : levelsLength 2 = 1683 := levelsLength_eq 2
theorem levelCount_two : levelCount 2 = levelCount 1 := rfl
theorem levelBytes_two : levelBytes 2 = levelBytes 1 := rfl
theorem levelsBytes_two : levelsBytes 2 = levelsBytes 1 := rfl
theorem readLevels_two : readLevels 2 = readLevels 1 := rfl

/-! ## Levels -/

/-- The first n values of f, in bytes. -/
def valsBytes (n : ℕ) (f : ℕ → FqE) : Bytes := (List.range n).flatMap fun i => fqBytes (f i)
theorem valsBytes_length (n : ℕ) (f : ℕ → FqE) : (valsBytes n f).length = 33 * n := by
  rw [valsBytes, flatMap_length _ _ 33 fun _ => fqBytes_length _, List.length_range]
theorem valsBytes_read {n i : ℕ} (f : ℕ → FqE) (t : Bytes) (h : i < n) :
    fqRead (((valsBytes n f ++ t).drop (33 * i)).take 33) = some (f i) := by
  rw [valsBytes, flatMap_block _ _ 33 (fun _ => fqBytes_length _) t i (by simpa using h), List.take_left' (fqBytes_length _),
    List.getElem_range, fqRead_fqBytes]
@[simp] theorem levelBytes_length (p : Fin 3) (k : ℕ) (v : Vals field) : (levelBytes p k v).length = 33 * levelCount p k :=
  valsBytes_length _ _
theorem levelsBytes_eq (p : Fin 3) (lv : Levels field) : levelsBytes p lv = levelBytes p 0 (lv 0) ++ (levelBytes p 1 (lv 1) ++
    (levelBytes p 2 (lv 2) ++ (levelBytes p 3 (lv 3) ++ levelBytes p 4 (lv 4)))) := by
  simp [levelsBytes, List.finRange_succ]
@[simp] theorem levelsBytes_length (p : Fin 3) (lv : Levels field) : (levelsBytes p lv).length = levelsLength p := by
  simp only [levelsBytes_eq, List.length_append, levelBytes_length, levelsLength, levelPlace_succ, levelPlace_zero]
  omega
/-- Level k stands at its place. -/
theorem levelsBytes_drop (p : Fin 3) (lv : Levels field) (t : Bytes) (k : Fin 5) :
    ∃ rest, (levelsBytes p lv ++ t).drop (levelPlace p k) = levelBytes p k (lv k) ++ rest := by
  rw [levelsBytes_eq]
  simp only [List.append_assoc]
  have d (j : ℕ) (v : Vals field) (y : Bytes) (m : ℕ) : (levelBytes p j v ++ y).drop (33 * levelCount p j + m) = y.drop m := by
    rw [← List.drop_drop, List.drop_left' (levelBytes_length ..)]
  fin_cases k
  · exact ⟨_, rfl⟩
  · apply Exists.intro
    show List.drop (levelPlace p 1) _ = _
    rw [show levelPlace p 1 = 33 * levelCount p 0 + 0 by simp [levelPlace_succ], d]; rfl
  · apply Exists.intro
    show List.drop (levelPlace p 2) _ = _
    rw [show levelPlace p 2 = 33 * levelCount p 0 + (33 * levelCount p 1 + 0) by simp [levelPlace_succ], d, d]; rfl
  · apply Exists.intro
    show List.drop (levelPlace p 3) _ = _
    rw [show levelPlace p 3 = 33 * levelCount p 0 + (33 * levelCount p 1 + (33 * levelCount p 2 + 0)) by
      simp [levelPlace_succ, Nat.add_assoc], d, d, d]; rfl
  · apply Exists.intro
    show List.drop (levelPlace p 4) _ = _
    rw [show levelPlace p 4 = 33 * levelCount p 0 + (33 * levelCount p 1 + (33 * levelCount p 2 + (33 * levelCount p 3 + 0))) by
      simp [levelPlace_succ, Nat.add_assoc], d, d, d, d]; rfl
theorem seq_lt (v : Vals field) {i : ℕ} (h : i < 128) : seq v i = v ⟨i, h⟩ := dif_pos h
/-- The levels hold zeros after their counts, as the honest prover's do. -/
def Trimmed (p : Fin 3) (lv : Levels field) : Prop := ∀ (k : Fin 5) (i : Fin 128), levelCount p k ≤ i.val → lv k i = 0
theorem trimmed_iff {p : Fin 3} {lv : Levels field} : Trimmed p lv ↔ LevelsFit p lv := Iff.rfl
theorem value_levelsBytes (p : Fin 3) (lv : Levels field) (t : Bytes) (k : Fin 5) {i : ℕ} (h : i < levelCount p k) :
    fqRead (((levelsBytes p lv ++ t).drop (levelPlace p k + 33 * i)).take 33) = some (seq (lv k) i) := by
  obtain ⟨rest, e⟩ := levelsBytes_drop p lv t k
  rw [← List.drop_drop, e]
  exact valsBytes_read _ rest h
theorem readLevels_levelsBytes {p : Fin 3} {lv : Levels field} (z : Trimmed p lv) (t : Bytes) :
    readLevels p (levelsBytes p lv ++ t) = some lv := by
  unfold readLevels
  dsimp only
  rw [if_pos fun k hk i hi => by rw [value_levelsBytes p lv t ⟨k, hk⟩ hi]; exact Option.some_ne_none _]
  congr 1
  funext k i
  by_cases h : i.val < levelCount p k
  · exact (if_pos h).trans ((congrArg (·.getD 0) (value_levelsBytes p lv t k h)).trans (seq_lt _ i.2))
  · exact (if_neg h).trans (z k i (by omega)).symm
theorem readLevels_trimmed {p : Fin 3} {x : Bytes} {lv : Levels field} (h : readLevels p x = some lv) : Trimmed p lv := by
  unfold readLevels at h
  dsimp only at h
  split at h
  · cases h; intro k i e; exact if_neg (by omega)
  · cases h
/-- The bytes of level k in the levels x. -/
def levelPart (p : Fin 3) (k : ℕ) (x : Bytes) : Bytes := (x.drop (levelPlace p k)).take (33 * levelCount p k)
theorem levelPart_value (p : Fin 3) (k : ℕ) (x : Bytes) {i : ℕ} (h : i < levelCount p k) :
    ((levelPart p k x).drop (33 * i)).take 33 = (x.drop (levelPlace p k + 33 * i)).take 33 := by
  rw [levelPart, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
theorem levelPart_length {p : Fin 3} {k : ℕ} {x : Bytes} (hk : k < 5) (l : levelsLength p ≤ x.length) :
    (levelPart p k x).length = 33 * levelCount p k := by
  have := levelPlace_mono p (show k + 1 ≤ 5 by omega)
  rw [levelPlace_succ] at this
  simp only [levelPart, List.length_take, List.length_drop, levelsLength] at *
  omega
theorem levelBytes_readLevels {p : Fin 3} {x : Bytes} {lv : Levels field} (h : readLevels p x = some lv) (k : Fin 5) :
    levelBytes p k (lv k) = levelPart p k x := by
  unfold readLevels at h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    rw [levelBytes, levelPart, ← blocks_flatMap]
    refine List.flatMap_congr fun i hi => ?_
    have hi := List.mem_range.1 hi
    have := levelCount_le p k.2
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 (ok k k.2 i hi)
    rw [List.drop_drop, ← fqRead_some he]
    exact congrArg fqBytes ((seq_lt _ (show i < 128 by omega)).trans ((if_pos hi).trans (congrArg (·.getD 0) he)))
  · cases h
theorem levelsBytes_readLevels {p : Fin 3} {x : Bytes} {lv : Levels field} (h : readLevels p x = some lv) :
    levelsBytes p lv = x.take (levelsLength p) := by
  have e (k : Fin 5) := levelBytes_readLevels h k
  have s (k : ℕ) : x.take (levelPlace p (k + 1)) = x.take (levelPlace p k) ++ levelPart p k x := by
    rw [levelPlace_succ, List.take_add]; rfl
  rw [levelsBytes_eq, levelsLength, s, s, s, s, s]
  simp only [levelPlace_zero, List.take_zero, List.nil_append, List.append_assoc]
  exact congrArg₂ _ (e 0) (congrArg₂ _ (e 1) (congrArg₂ _ (e 2) (congrArg₂ _ (e 3) (e 4))))
/-- The crate's message of a level is the bytes of the model's level. -/
theorem message_eq (p : Fin 3) {k : ℕ} (hk : k < 5) (vals : ℕ → FqE) :
    Check.message (R := fqReading) (shape p).sum vals k = levelBytes p k (cut (G := field) vals) := by
  refine List.flatMap_congr fun i hi => ?_
  have := levelCount_le p hk
  have := (List.mem_range.1 hi : i < levelCount p k)
  rw [seq_lt _ (by omega)]; rfl
/-- The levels read exactly when each level's message is readable. -/
theorem readLevels_isSome {p : Fin 3} {x : Bytes} (l : levelsLength p ≤ x.length) :
    (readLevels p x).isSome ↔ ∀ k < 5, Check.Readable (R := fqReading) (shape p).sum k (levelPart p k x) := by
  unfold readLevels
  dsimp only
  split <;> rename_i h
  · exact iff_of_true rfl fun k hk => ⟨levelPart_length hk l, fun i hi => by
      show fqRead (((levelPart p k x).drop (33 * i)).take 33) ≠ none
      rw [levelPart_value p k x hi]; exact h k hk i hi⟩
  · exact iff_of_false (by simp) fun a => h fun k hk i hi => by rw [← levelPart_value p k x hi]; exact (a k hk).2 i hi
/-- The values that the crate reads in a level's message are the model's level. -/
theorem readVals_levelPart {p : Fin 3} {x : Bytes} {lv : Levels field} (h : readLevels p x = some lv) (k : Fin 5) :
    Check.readVals (R := fqReading) (levelPart p k x) = seq (lv k) := by
  funext i
  show (fqRead (((levelPart p k x).drop (33 * i)).take 33)).getD 0 = _
  have := levelCount_le p k.2
  by_cases hi : i < levelCount p k
  · rw [← levelBytes_readLevels h, ← List.append_nil (levelBytes ..)]
    exact congrArg (·.getD 0) (valsBytes_read _ [] hi)
  · rw [← levelBytes_readLevels h, List.drop_of_length_le (by rw [levelBytes_length]; omega)]
    rw [show fqRead (([] : Bytes).take 33) = none from if_neg fun a => by cases a.1]
    unfold seq
    split
    · rename_i lt; exact (readLevels_trimmed h k ⟨i, lt⟩ (by simpa using hi)).symm
    · rfl

/-! ## Openings of t, broadcasts and bodies -/

theorem tBytes_length (y : Vec 6 Fq ⊕ Str32) : (tBytes y).length = if y.isLeft then 4416 else 32 := by
  cases y
  exacts [packQ_length _, str32_length _]
theorem readT_tBytes {value : Bool} {y : Vec 6 Fq ⊕ Str32} (h : y.isLeft = value) (t : Bytes) : readT value (tBytes y ++ t) = y := by
  subst h
  cases y with
  | inl v => rw [Sum.isLeft_inl, readT, if_pos rfl, tBytes, unpackQ_packQ₀ v t (by norm_num)]; rfl
  | inr v => exact congrArg Sum.inr (read32_str32 v t)
theorem readT_true (x : Bytes) : readT true x = (unpackQ (6 * 256) x 0).elim (.inr 0) .inl := rfl
theorem readT_false (x : Bytes) : readT false x = .inr (read32 x) := rfl
@[simp] theorem blocksAt_length (x : Bytes) (a n : ℕ) : (blocksAt x a n).length = n := by simp [blocksAt]
theorem blocksAt_get (x : Bytes) (a : ℕ) {n m : ℕ} (h : m < n) : (blocksAt x a n)[m]? = some (fix 1568 (x.drop (a + 1568 * m))) := by
  simp [blocksAt, h]
theorem keys_length (l : List (Fin 1568 → Fin 256)) : (l.flatMap List.ofFn).length = 1568 * l.length :=
  flatMap_length _ _ 1568 fun _ => List.length_ofFn
theorem blocksAt_keys (p : Bytes) (l : List (Fin 1568 → Fin 256)) (t : Bytes) {a n : ℕ} (ha : p.length = a) (hn : l.length = n) :
    blocksAt (p ++ (l.flatMap List.ofFn ++ t)) a n = l := by
  subst ha hn
  refine List.ext_getElem (blocksAt_length ..) fun m a b => ?_
  simp only [blocksAt, List.getElem_map, List.getElem_range]
  rw [← List.drop_drop, List.drop_left, flatMap_block l _ 1568 (fun _ => List.length_ofFn) t m b, fix_append]
theorem keys_blocksAt {x : Bytes} {a n : ℕ} (h : a + 1568 * n ≤ x.length) :
    (blocksAt x a n).flatMap List.ofFn = (x.drop a).take (1568 * n) := by
  rw [← blocks_flatMap, blocksAt, List.flatMap_map]
  refine List.flatMap_congr fun m hm => ?_
  have := List.mem_range.1 hm
  rw [List.drop_drop]
  exact ofFn_fix_take (by rw [List.length_drop]; omega)
variable {H : Hashes}
@[simp] theorem helloBytes_length (h : Hello (kem H)) : (helloBytes H h).length = 32 + 1568 * h.2.length := by
  rw [helloBytes, List.length_append, str32_length]; exact congrArg _ (keys_length h.2)
@[simp] theorem ctsBytes_length (c : Cts (kem H)) : (ctsBytes H c).length = 1568 * c.length := keys_length c
theorem read_hello (h : Hello (kem H)) {n : ℕ} (hn : h.2.length = n) :
    (read32 (helloBytes H h), blocksAt (helloBytes H h) 32 n) = h := by
  refine Prod.ext (read32_str32 _ _) ?_
  simpa [helloBytes] using blocksAt_keys (str32 h.1) h.2 [] (str32_length _) hn
theorem read_cts (c : Cts (kem H)) {n : ℕ} (hn : c.length = n) : blocksAt (ctsBytes H c) 0 n = c := by
  simpa [ctsBytes] using blocksAt_keys [] c [] rfl hn
theorem hello_read {x : Bytes} {n : ℕ} (l : x.length = 32 + 1568 * n) : helloBytes H (read32 x, blocksAt x 32 n) = x := by
  show str32 (read32 x) ++ (blocksAt x 32 n).flatMap List.ofFn = x
  rw [str32_read32 (by omega), keys_blocksAt l.ge, ← List.take_add, List.take_of_length_le l.le]
theorem cts_read {x : Bytes} {n : ℕ} (l : x.length = 1568 * n) : ctsBytes H (blocksAt x 0 n) = x := by
  show (blocksAt x 0 n).flatMap List.ofFn = x
  rw [keys_blocksAt (by omega), List.drop_zero, List.take_of_length_le l.le]

theorem packDealt_length (o : Dealt) : (packQ o).length = 32384 := packQ_length o
theorem packPair_length (d : ModPair) : (packQ (pairVals d)).length = 8096 := packQ_length _
theorem packT_length (t : Vec 6 Fq) : (packQ t).length = 4416 := packQ_length t
theorem stmtBytes_length (x : Dealt ⊕ ModPair) : (stmtBytes x).length = if x.isLeft then 32384 else 8096 := by
  cases x with
  | inl o => rw [Sum.isLeft_inl, if_pos rfl, stmtBytes, Sum.elim_inl, packDealt_length]
  | inr d => rw [Sum.isLeft_inr, if_neg Bool.false_ne_true, stmtBytes, Sum.elim_inr, packPair_length]
/-- The length of a body, by its kind. -/
theorem bodyBytes_length (b : Body field) : (bodyBytes b).length = match b.kind with
    | .dealt => 34529 | .digests => 384 | .signer => 9843 | .final => 99 | .digestsFinal => 483 | .signerFinal => 9942
    | .rho => 32 | .rhoT v => if v then 4448 else 64 | .t v => if v then 4416 else 32 | .echo => 128 := by
  cases b <;> simp only [bodyBytes, Body.kind, List.length_append, packDealt_length, packPair_length, levelsBytes_length,
    levelsLength_zero, levelsLength_one, chainBytes_length, str64_length, finalBytes_length, rhoBytes_length, tBytes_length]
  split <;> rfl
theorem bodyBytes_small (b : Body field) : bodyBytes b ≠ [] ∧ (bodyBytes b).length < 2 ^ 16 := by
  have := bodyBytes_length b
  rw [← List.length_pos_iff]
  split at this <;> (try split at this) <;> omega
variable {ρ : Roles} {i j : Party}
theorem readBody_digests (h : j ≠ ρ 2) (g) : readBody ρ 2 i j (bodyBytes (.digests g)) = some (.digests g) := by
  simp only [readBody, bodyBytes, if_pos h, readChain_chainBytes']
theorem readBody_dealt (o) {lv} (z : Trimmed 0 lv) :
    readBody ρ 2 (ρ 0) (ρ 2) (bodyBytes (.dealt o lv)) = some (.dealt o lv) := by
  simp only [readBody, bodyBytes, ne_eq, not_true_eq_false, if_false, if_true]
  rw [unpackQ_packQ₀ o _ (by norm_num), List.drop_left' (packDealt_length o), ← List.append_nil (levelsBytes ..),
    readLevels_levelsBytes z]
  rfl
theorem read_signer (δ : Str64) (d : ModPair) {lv} (z : Trimmed 1 lv) (t : Bytes) :
    let x := str64 δ ++ packQ (pairVals d) ++ levelsBytes 1 lv ++ t
    read64 x = δ ∧ unpackQ 2816 x 64 = some (pairVals d) ∧ readLevels 1 (x.drop 8160) = some lv ∧
      x.drop (8160 + levelsLength 1) = t := by
  have l : (str64 δ ++ packQ (pairVals d)).length = 8160 := by rw [List.length_append, str64_length, packPair_length]
  refine ⟨?_, ?_, ?_, List.drop_left' (by rw [List.length_append, l, levelsBytes_length])⟩
  · simp only [List.append_assoc, read64_str64]
  · simp only [List.append_assoc]; exact unpackQ_packQ _ _ _ (str64_length δ) (by norm_num)
  · rw [List.append_assoc, List.drop_left' l, readLevels_levelsBytes z]
theorem readBody_signer (δ d) {lv} (z : Trimmed 1 lv) :
    readBody ρ 2 (ρ 1) (ρ 2) (bodyBytes (.signer δ d lv)) = some (.signer δ d lv) := by
  obtain ⟨a, b, c, -⟩ := read_signer δ d z []
  rw [List.append_nil] at a b c
  simp only [readBody, bodyBytes, ne_eq, not_true_eq_false, if_false, if_neg (ρ.injective.ne (by decide : (1 : Role) ≠ 0))]
  rw [a, b, c]
  exact congrArg (fun d => some (Body.signer δ d lv)) (valsPair_pairVals d)
theorem readBody_final₃ (h : i ≠ ρ 2) (f) : readBody ρ 3 i j (bodyBytes (.final f)) = some (.final f) := by
  simp only [readBody, bodyBytes, if_pos h, readFinal_finalBytes]; rfl
theorem readBody_digestsFinal (g f) :
    readBody ρ 3 (ρ 2) (ρ 0) (bodyBytes (.digestsFinal g f)) = some (.digestsFinal g f) := by
  simp only [readBody, bodyBytes, ne_eq, not_true_eq_false, if_false, if_true, readChain_chainBytes]
  rw [List.drop_left' (chainBytes_length g), readFinal_finalBytes]; rfl
theorem readBody_signerFinal (δ d) {lv} (z : Trimmed 1 lv) (f) :
    readBody ρ 3 (ρ 2) (ρ 1) (bodyBytes (.signerFinal δ d lv f)) = some (.signerFinal δ d lv f) := by
  obtain ⟨a, b, c, e⟩ := read_signer δ d z (finalBytes f)
  simp only [readBody, bodyBytes, ne_eq, not_true_eq_false, if_false, if_neg (ρ.injective.ne (by decide : (1 : Role) ≠ 0))]
  rw [a, b, c, e, readFinal_finalBytes]
  exact congrArg (fun d => some (Body.signerFinal δ d lv f)) (valsPair_pairVals d)
theorem readBody_final₄ (f) : readBody ρ 4 i j (bodyBytes (.final f)) = some (.final f) := by
  simp only [readBody, bodyBytes, readFinal_finalBytes]; rfl
theorem readBody_rho (x) : readBody ρ 5 i j (bodyBytes (.rho x)) = some (.rho x) := by
  simp only [readBody, bodyBytes, fix_rhoBytes']
theorem readBody_rhoT (x) {y : Vec 6 Fq ⊕ Str32} (h : y.isLeft = decide (i = j + 1)) :
    readBody ρ 6 i j (bodyBytes (.rhoT x y)) = some (.rhoT x y) := by
  simp only [readBody, bodyBytes, fix_rhoBytes]
  rw [List.drop_left' (rhoBytes_length x), ← List.append_nil (tBytes y), readT_tBytes h]
theorem readBody_t {y : Vec 6 Fq ⊕ Str32} (h : y.isLeft = decide (i = j + 1)) :
    readBody ρ 7 i j (bodyBytes (.t y)) = some (.t y) := by
  simp only [readBody, bodyBytes]
  rw [← List.append_nil (tBytes y), readT_tBytes h]
theorem readBody_echo (e s) : readBody ρ 8 i j (bodyBytes (.echo e s)) = some (.echo e s) := by
  show some (Body.echo (read64 (str64 e ++ str64 s)) (read64 ((str64 e ++ str64 s).drop 64))) = _
  rw [read64_str64, List.drop_left' (str64_length e), read64_str64']

end Refine.Nunatak.Keygen
