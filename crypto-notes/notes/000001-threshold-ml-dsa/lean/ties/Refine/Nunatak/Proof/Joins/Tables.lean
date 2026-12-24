import Refine.Nunatak.Proof.Joins.Real
import Refine.Nunatak.Proof.Joins.Unique
import Refine.Nunatak.Proof.Joins.Shapes
import Refine.Nunatak.Witness.Outside
/-! # Outside calls that answer from any tables -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open Exchange
open Refine.Nunatak.Witness (fieldArr fieldAt_arr)

/-- A stream of bytes 255. -/
def ones : mldsa.keccak.Stream := ⟨Std.Array.repeat 25#usize (UScalar.ofNatCore (2 ^ 64 - 1) (by decide)), 8#usize, 0#usize, 0#usize⟩
theorem ones_gives : Mldsa.Gives ones (fun _ => 255) 0 := by
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, Mldsa.st ones.state, 0, fun j => ?_, rfl, rfl⟩
  have : Fips204.Keccak.keccakP (ones.rounds).val = id := funext fun A => Fips204.Keccak.keccakP_form (n := 0) (by decide) A
  rw [this, Function.iterate_id]
  have l : j % ones.rate.val < 8 := Nat.mod_lt _ (by decide)
  generalize j % ones.rate.val = m at l
  show (255 : Fin 256) = Fips204.Keccak.readByte (Mldsa.st ones.state) m
  interval_cases m <;> decide +kernel
theorem ones_pointed : Pointed fun _ => 255 := fun i => ⟨i + 32 * 0, 0, rfl, by
  rw [show Mldsa.read (fun _ => 255) (i + 32 * 0) 32 = List.replicate 32 255 from by simp [Mldsa.read]]
  decide +kernel, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem four_digits (b n : ℕ) : Nat.ofDigits b [n % b, n / b % b, n / b / b % b, n / b / b / b] = n := by
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero, Nat.mod_add_div]
theorem exWords (y : GF) : ∃ a : Std.Array U64 4#usize, Nat.ofDigits (2 ^ 64) (nats a.val) = gfCode y := by
  have l : gfCode y < 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := (gfCode_lt y).trans_eq (by norm_num)
  have e : (2 : ℕ) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
  have p : 0 < 2 ^ 64 := by positivity
  generalize 2 ^ 64 = b at l e p
  generalize gfCode y = n at l
  obtain ⟨v, hv⟩ := Witness.exU .U64 [n % b, n / b % b, n / b / b % b, n / b / b / b] (by simp) fun x hx => by
    rw [e]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [Nat.mod_lt _ p, Nat.mod_lt _ p, Nat.mod_lt _ p, by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.mul_assoc]; exact Nat.div_lt_of_lt_mul l]
  exact ⟨.from v.val (by simpa [nats] using congrArg List.length hv), by rw [Witness.af, hv, four_digits]⟩
def wordArr (y : GF) : Std.Array U64 4#usize := (exWords y).choose
theorem gf_wordArr (y : GF) : gf (wordArr y) = y := by rw [gf, wordArr, (exWords y).choose_spec, gfOf_gfCode]
theorem code_large (y : GF) (h : ∀ i, y ≠ gfNode i) : 2 ^ 16 ≤ gfCode y := by
  by_contra l
  have e : gfNode ⟨gfCode y, Nat.lt_of_not_le l⟩ = gfOf (gfCode y) := by simp only [gfNode]
  exact h _ (e.trans (gfOf_gfCode y)).symm
theorem point_large (y : gfField.Point) : 2 ^ 16 ≤ Nat.ofDigits (2 ^ 64) (nats (wordArr y.1).val) := by
  have e : Nat.ofDigits (2 ^ 64) (nats (wordArr y.1).val) = gfCode y.1 := (exWords _).choose_spec
  rw [e]
  exact code_large y.1 y.2
def wordOfWeight (w : Weights gfField) (j : ℕ) : Std.Array U64 4#usize := wordArr (if h : j < relCap then w ⟨j, h⟩ else 0)
theorem gf_weight (w : Weights gfField) (j : Fin relCap) : gf (wordOfWeight w j.val) = w j := (gf_wordArr _).trans (dif_pos j.isLt)
/-- The first n weights of w as words. -/
def wordVec (w : Weights gfField) (n : Usize) : alloc.vec.Vec (Std.Array U64 4#usize) :=
  .from ((List.range n.val).map (wordOfWeight w)) (by simp; scalar_tac)
theorem weighs_vec (w : Weights gfField) (n : Usize) : Weighs w n.val (wordVec w n).val := by
  rw [wordVec, Witness.vf]
  refine ⟨by simp, fun j x hx => ?_⟩
  simp only [List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  obtain rfl : a = j.val := by
    obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 ha
    simpa using e.symm
  exact gf_weight w j
def arr32 (x : B32) : Std.Array U8 32#usize := arr 32#usize (fix _ (b32Bytes x))
def arr64 (x : B64) : Std.Array U8 64#usize := arr 64#usize (fix _ (b64Bytes x))
theorem arr32_bytes (x : B32) : bytes (arr32 x).val = b32Bytes x := (bytes_arr ..).trans (ofFn_fix 32 _ (b32Bytes_length x))
theorem arr64_bytes (x : B64) : bytes (arr64 x).val = b64Bytes x := (bytes_arr ..).trans (ofFn_fix 64 _ (b64Bytes_length x))

/-- The tables of the engine's oracles and of the link's. -/
abbrev Both := ((z : Call gfField etaMac) → z.Reply) × ((y : Wire.Hash) → y.Reply)
variable (T : Both) (p : Plan)
/-- The bytes l and d are the label and the data of an end. -/
def IsEnd (l d : Bytes) (y : Signer × List B64 × List (Body gfField) × Body gfField) : Prop :=
  y.2.1.length = 6 ∧ y.2.2.2.fin = none ∧ NormalRun p (y.2.2.1 ++ [y.2.2.2]) ∧
    (l, d) = exchangeMacInput gfEnc p (levelCount p) (levelCount p) y.1 (y.2.1, y.2.2.1) y.2.2.2 true
/-- The MAC of a batch, from the tables. -/
def tableMac : Mac := fun k l d =>
  if l = lab "dealer" then fix 32 (b32Bytes (T.1 (.mac (toB32 k) (if d.length = oneLen p then .one (oneOf p d) else .two (twoOf p d)))))
  else if h : ∃ i, l = labelOf "body" i then T.2 (.mac (toB32 k) h.choose d)
  else if h : ∃ y, IsEnd p l d y then
    fix 32 (b32Bytes (T.1 (.mac (toB32 k) (.fin h.choose.1 (h.choose.2.1, h.choose.2.2.1 ++ [h.choose.2.2.2])))))
  else 0
def tablePoint (s x : Bytes) : gfField.Point :=
  if h : ∃ y : List B64 × List GF, y.1.length = y.2.length + 1 ∧ x = chainBytes y.1 y.2 then
    (T.1 (.coin (toB64 s) h.choose.1 h.choose.2)).2 else Classical.arbitrary _
def tableDigest (k x : Bytes) : B64 := T.1 (.digest (toB32 k) (toB64 x) (if x.getD 64 0 = 0 then .dealt (dealtOf p (x.drop 65)) else
  let i : Fin 5 := .ofNat 5 ((x.getD 64 0).val - 1); .level i (levelOf (Check.count (dealerSlots p) i) (x.drop 65) 0)))
/-- The calls X with the MAC m, the hashes of the tables, and a hedge that gives its seed under the key n alone. -/
@[reducible] def atop (X : nunatak.Ext) (m : Mac) (n : Bytes) : nunatak.Ext := { X with
  hash_mac := fun k l d => ok (arr 32#usize (m (bytes k.val) (bytes l.val) (bytes d.val)))
  hash_sid := fun x => ok (arr64 (T.1 (.sid ⟨p, toB32 ((bytes x.val).drop (x.val.length - 64)),
    toB32 ((bytes x.val).drop (x.val.length - 32))⟩)))
  hash_oracle_words := fun s d c => ok (wordVec (T.1 (.coin (toB64 (bytes s.val)) [toB64 (bytes d.val)] [])).1 c)
  hash_coin_head := fun s d => ok (fieldArr ((T.1 (.coin (toB64 (bytes s.val)) [toB64 (bytes d.val)] [])).1 ⟨0, by norm_num⟩))
  hash_point_words := fun s x => ok (wordArr (tablePoint T (bytes s.val) (bytes x.val)).1)
  hash_weight_words := fun s c => ok (wordVec (T.1 (.weights (fieldAt (bytes s.val) 0))) c)
  hash_digest := fun k x => ok (arr64 (tableDigest T p (bytes k.val) (bytes x.val)))
  hash_pad_name := fun s x => ok (arr64 (T.2 (.name (toB64 (bytes s.val)) (bytes x.val))))
  hash_hedge := fun seed _ key => ok (if bytes key.val = n then seed else Std.Array.repeat 32#usize 0#u8) }
variable (X : nunatak.Ext) {O : Oracles} (m : Mac) (n : Bytes)
theorem atop_runs (R : @Runs X O) : @Runs (atop T p X m n) { O with mac := m } :=
  @Runs.mk (atop T p X m n) _ (fun _ _ _ => (spec_ok _).2 (bytes_arr _ _)) R.nonce R.attempt R.eta R.masks R.chi R.keyMasks
    R.etaKey R.link
theorem atop_hedge (seed clock key) : @nunatak.hash.hedge (atop T p X m n) seed clock key ⦃ r =>
    bytes r.val = if bytes key.val = n then bytes seed.val else .replicate 32 0 ⦄ := (spec_ok _).2 (by split <;> rfl)
theorem atop_defined (R : @Runs X O) {str : Bytes → Bytes → Bytes → ℕ → Flow}
    (streams : ∀ k s l n, @nunatak.hash.stream X k s l n ⦃ r => Mldsa.Gives r (str (bytes k.val) (bytes s.val) (bytes l.val) n.val) 0 ⦄)
    (points : ∀ k s i n, Pointed (str k s (labelOf "coins" i) n)) (coins : @CoinWords X) : @Defined (atop T p X m n) := by
  refine @defined_of (atop T p X m n) _ (atop_runs T p X m n R) (fun k s l n => ?_) coins (fun s => ?_) (fun s g => ?_)
    (fun _ _ => (spec_ok _).2 (point_large _)) (fun _ _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) fun _ _ _ => ⟨_, rfl⟩
  · exact spec_mono (streams k s l n) fun _ g => ⟨_, g, fun ⟨i, e⟩ => by rw [e]; exact points _ _ i _⟩
  · exact ⟨wordOfWeight (T.1 (.weights (fieldAt (bytes s.val) 0))), fun _ _ => (spec_ok _).2 (Witness.vf _ _)⟩
  · refine ⟨wordOfWeight (T.1 (.coin (toB64 (bytes s.val)) [toB64 (bytes g.val)] [])).1, fun _ _ => (spec_ok _).2 (Witness.vf _ _),
      (spec_ok _).2 ((fieldAt_arr _).trans ?_)⟩
    rw [show g.to_slice.val = g.val by simp]
    exact (gf_weight (T.1 (.coin (toB64 (bytes s.val)) [toB64 (bytes g.val)] [])).1 ⟨0, by norm_num⟩).symm
/-- Calls that give the values of O, streams of bytes 255 and the crate's own first point of a stream. -/
@[reducible] def onesExt (O : Oracles) : nunatak.Ext :=
  { Witness.ext O with hash_stream := fun _ _ _ _ => ok ones, hash_coin_words := nunatak_hash.hash.coin_words }
theorem ones_runs (O : Oracles) : @Runs (onesExt O) O := by
  refine @Runs.mk (onesExt O) O ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k l d; exact (spec_ok _).2 (bytes_arr _ _)
  · intro k s n; exact (spec_ok _).2 (Witness.exNonce _).choose_spec
  · intro k s n; exact (spec_ok _).2 (Witness.exAtt _).choose_spec
  · intro k s n; exact (spec_ok _).2 (Witness.exEta _).choose_spec
  · intro k s n; exact (spec_ok _).2 ⟨(Witness.exTag _).choose_spec, (Witness.exTag _).choose_spec⟩
  · intro k s; exact (spec_ok _).2 (Witness.exChi _).choose_spec
  · intro k s; exact (spec_ok _).2 (Witness.exTags _).choose_spec
  · intro k s n; exact (spec_ok _).2 (Prod.ext (fieldAt_arr _) (fieldAt_arr _))
  · intro k s; exact (spec_ok _).2 (bytes_arr _ _)
theorem ones_coinWords (O : Oracles) : @CoinWords (onesExt O) := coinWords_made bodies (onesExt O)
/-- Calls that meet every law of the engine, with no premise. -/
abbrev tableExt (O : Oracles) (n : Bytes) : nunatak.Ext := atop T p (onesExt O) O.mac n
theorem table_runs (O : Oracles) : @Runs (tableExt T p O n) O := atop_runs T p _ O.mac n (ones_runs O)
theorem table_defined (O : Oracles) : @Defined (tableExt T p O n) :=
  atop_defined T p _ _ n (ones_runs O) (str := fun _ _ _ _ _ => 255) (fun _ _ _ _ => (spec_ok _).2 ones_gives)
    (fun _ _ _ _ => ones_pointed) (ones_coinWords O)
theorem toB64_front (s : B64) (y : Bytes) : toB64 (b64Bytes s ++ y) = s :=
  (bitsFrom_append_left (by rw [b64Bytes_length])).trans (toB64_b64Bytes s)
theorem toB32_front (s : B32) (y : Bytes) : toB32 (b32Bytes s ++ y) = s :=
  (bitsFrom_append_left (by rw [b32Bytes_length])).trans (toB32_b32Bytes s)
theorem digest_parts (s : B64) (c : Fin 256) (y : Bytes) :
    (b64Bytes s ++ c :: y).getD 64 0 = c ∧ (b64Bytes s ++ c :: y).drop 65 = y := by
  have l := b64Bytes_length s
  refine ⟨by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, l], ?_⟩
  rw [List.append_cons]; exact List.drop_left' (by simp [l])
theorem table_answers (tr : Bytes) (ok : p.Ok) : @Tabled (atop T p X (tableMac T p) n) tr p T.1 := by
  letI := atop T p X (tableMac T p) n
  have len (x : Slice U8) : x.val.length = (bytes x.val).length := by simp [bytes]
  refine ⟨{ sid := fun x n₁ n₂ a => (spec_ok _).2 ?_
            first := fun sid d c s g₀ a b _ => (spec_ok _).2 (by rw [a, b, toB64_b64Bytes, toB64_b64Bytes]; exact weighs_vec _ _)
            head := fun sid x s g₀ a b => (spec_ok _).2 ?_
            later := fun sid x s gs cs _ _ l a b => (spec_ok _).2 ?_
            weights := fun seed c _ => (spec_ok _).2 (weighs_vec _ _) },
    fun s => ⟨fun salt x y a l => (spec_ok _).2 ?_, fun salt x i y a l => (spec_ok _).2 ?_⟩,
    fun key => ⟨fun k l x b a c => (spec_ok _).2 ?_, fun k l x b a c => (spec_ok _).2 ?_⟩⟩
  · rw [arr64_bytes, len, a, requestBytes]
    generalize lab "request" ++ tr ++ planBytes p = z
    rw [List.append_assoc, List.drop_left' (l₁ := z) (by simp [b32Bytes_length]), toB32_front, ← List.append_assoc,
      List.drop_left' (by simp [b32Bytes_length]), toB32_b32Bytes]
  · rw [a, b, toB64_b64Bytes, toB64_b64Bytes]
    exact (fieldBytes_fieldAt (bytes_length _)).symm.trans (congrArg fieldBytes (fieldAt_arr _))
  · have h : ∃ y : List B64 × List GF, y.1.length = y.2.length + 1 ∧ chainBytes gs cs = chainBytes y.1 y.2 := ⟨(gs, cs), l, rfl⟩
    obtain ⟨u, v⟩ := chain_inj l h.choose_spec.1 h.choose_spec.2
    refine (gf_wordArr _).trans ?_
    rw [a, b, tablePoint, dif_pos h, ← u, ← v, toB64_b64Bytes]
  · rw [arr64_bytes, a, tableDigest, (digest_parts s 0 y).1, (digest_parts s 0 y).2, if_pos rfl, toB64_front]
  · have c : (Fin.ofNat 256 (i.val + 1)).val - 1 = i.val := by have := i.isLt; simp only [Fin.val_ofNat]; omega
    have d : Fin.ofNat 256 (i.val + 1) ≠ 0 := (by decide : ∀ i : Fin 5, Fin.ofNat 256 (i.val + 1) ≠ 0) i
    rw [arr64_bytes, a, tableDigest, (digest_parts s _ y).1, (digest_parts s _ y).2, if_neg d, toB64_front, c, Fin.ofNat_val_eq_self]
  · refine (bytes_arr 32#usize _).trans ?_
    show List.ofFn (n := 32) (tableMac T p _ _ _) = _
    rw [tableMac, if_pos a, if_pos (len x ▸ c), ofFn_fix 32 _ (b32Bytes_length _), b, toB32_b32Bytes]
  · refine (bytes_arr 32#usize _).trans ?_
    show List.ofFn (n := 32) (tableMac T p _ _ _) = _
    rw [tableMac, if_pos a, if_neg (by rw [← len, c]; exact (twoLen_lt ok).1.ne'), ofFn_fix 32 _ (b32Bytes_length _), b,
      toB32_b32Bytes]
theorem labels_apart (i j : Signer) : labelOf "body" i ≠ lab "dealer" ∧ labelOf "end" i ≠ lab "dealer" ∧
    labelOf "end" i ≠ labelOf "body" j ∧ (labelOf "body" i = labelOf "body" j → i = j) ∧
    (labelOf "end" i = labelOf "end" j → i = j) := by revert i j; decide +kernel
theorem table_body (k : B32) (i : Signer) (x : Bytes) : tableMac T p (b32Bytes k) (labelOf "body" i) x = T.2 (.mac k i x) := by
  have h : ∃ j, labelOf "body" i = labelOf "body" j := ⟨i, rfl⟩
  rw [tableMac, if_neg (labels_apart i i).1, dif_pos h, ← (labels_apart i _).2.2.2.1 h.choose_spec, toB32_b32Bytes]
theorem table_end (C : Codes) (ok : p.Ok) (k : B32) (i gs bs) (b : Body gfField) (l : gs.length = 6) (f : b.fin = none)
    (r : NormalRun p (bs ++ [b])) : let x := exchangeMacInput gfEnc p (levelCount p) (levelCount p) i (gs, bs) b true
    b32Bytes (T.1 (.mac k (.fin i (gs, bs ++ [b])))) = .ofFn (tableMac T p (b32Bytes k) x.1 x.2) := by
  intro x
  have h : ∃ y, IsEnd p x.1 x.2 y := ⟨(i, gs, bs, b), l, f, r, rfl⟩
  obtain ⟨l', f', r', e⟩ := h.choose_spec
  obtain ⟨u, v⟩ := end_inj C ok l l' f f' r r' (congrArg Prod.snd e)
  rw [tableMac, if_neg (show x.1 ≠ _ from (labels_apart i i).2.1),
    dif_neg (show ¬ ∃ j, x.1 = labelOf "body" j from fun ⟨j, y⟩ => (labels_apart i j).2.2.1 y), dif_pos h,
    ← (labels_apart i _).2.2.2.2 (congrArg Prod.fst e), ← u, ← v, toB32_b32Bytes, ofFn_fix 32 _ (b32Bytes_length _)]

end Refine.Nunatak.Engine
