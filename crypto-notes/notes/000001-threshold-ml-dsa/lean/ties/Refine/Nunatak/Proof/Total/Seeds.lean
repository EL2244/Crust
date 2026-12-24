import Refine.Nunatak.Proof.Total.Oracles
import Refine.Nunatak.Proof.Dealer.Bits
/-! # Seeds read off the outside calls -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (bit)

/-- The bytes of the stream of a key, a name, a label and a number. -/
def flowOf (str : Std.Array U8 32#usize → Std.Array U8 64#usize → Slice U8 → U32 → Result mldsa.keccak.Stream)
    (key sid l : Bytes) (n : ℕ) : ℕ → Fin 256 :=
  if h : ∃ f, str (karr key) (sarr sid) (slc l) (u32 n) ⦃ r => Mldsa.Gives r f 0 ∧ (Coined l → Points f) ⦄ then h.choose else 0
/-- The place of the first draw from place i that is no node. -/
def nextAt (f : ℕ → Fin 256) (i : ℕ) : ℕ := if h : ∃ a, PointAt f i a then h.choose else i
theorem nextAt_spec {f} (h : Points f) (i) : PointAt f i (nextAt f i) := by
  unfold nextAt; rw [dif_pos (h i)]; exact (h i).choose_spec
def pointIn (f : ℕ → Fin 256) (a : ℕ) : gfField.Point :=
  if h : ∀ j, elemAt f a ≠ gfField.nd j then ⟨elemAt f a, h⟩ else ⟨_, gf_spare.choose_spec⟩
theorem read_len (f : ℕ → Fin 256) (i n : ℕ) : (Mldsa.read f i n).length = n := by simp [Mldsa.read]
theorem read_split (f : ℕ → Fin 256) (i a b : ℕ) : Mldsa.read f i (a + b) = Mldsa.read f i a ++ Mldsa.read f (i + a) b := by
  simp only [Mldsa.read, List.ofFn_add, Fin.val_castLE, Fin.val_natAdd, add_assoc]
theorem pointIn_val {f i a} (h : PointAt f i a) : (pointIn f a).1 = elemAt f a := by
  obtain ⟨m, -, h, -⟩ := h
  have l := number_lt (Mldsa.read f a 32)
  rw [read_len] at l
  suffices x : ∀ j, elemAt f a ≠ gfField.nd j from congrArg Subtype.val (dif_pos x)
  intro j e
  have e' : gfOf (number (((Mldsa.read f a 32).drop 0).take 32)) = gfOf j.val := e
  rw [List.drop_zero, List.take_of_length_le (read_len ..).le] at e'
  have := gfOf_inj_lt (l.trans_eq (by norm_num)) (j.isLt.trans (by norm_num)) e'
  have := j.isLt
  omega
def places (f : ℕ → Fin 256) : ℕ → ℕ
  | 0 => 0
  | k + 1 => nextAt f (places f k + 32)
theorem places_spec {f} (h : Points f) (k : ℕ) : PointAt f (places f k + 32) (places f (k + 1)) := nextAt_spec h _
/-- A plan with these counts. -/
def counted (a b : ℕ) : Plan := ⟨1, a, [], List.replicate b 0⟩
theorem one_restrict (rq : Request) (x : Bytes) : (oneOf (counted 0 64) x).restrict rq = oneOf rq.plan x := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun t => ?_))))
  simp only [PartOne.restrict, oneOf, tailOf, counted, List.length_replicate, if_pos t.isLt]
/-- The seed that oracles and streams give. -/
def seedFrom (O : Oracles) (F : Bytes → Bytes → Bytes → ℕ → ℕ → Fin 256) (key : Bytes) (s : Sid) : Seed gfField etaMac :=
  let sid := b64Bytes s
  let half (side : Side) (plane : Adder.Slot side.n → Option ℕ) : Halves side := fun i c slot => (plane slot).elim 0 fun P =>
    bit (F key sid (adderLabel side) i ((P * side.coords + c.val) / 8)).val (c.val % 8)
  let word (l : Bytes) := toB32 (Mldsa.read (F key sid l 0) 0 32)
  { nonce := fun j => O.nonce key sid j, attempt := fun j => O.attempt key sid j, eta := fun j => O.eta key sid j
    halves := fun side => half side (planeA side), halvesB := fun side => half side (planeB side)
    salt := word (lab "salt"), proofDealer := fun j => elemAt (F key sid (lab "proof-dealer") 0) (32 * j.val)
    coins := fun i => let f := F key sid (labelOf "coins" i) 0; (elemAt f 0, fun k => pointIn f (places f (k + 1)))
    proof := fun i j => elemAt (F key sid (labelOf "proof" i) 0) (32 * j.val)
    coinKeys := fun i => let f := F key sid (labelOf "coin-keys" i) 0; (elemAt f 0, fun k => elemAt f (32 * (k.val + 1)))
    padOne := oneOf (counted 0 64) (Mldsa.read (F key sid (lab "dealer") 0) 0 (oneLen (counted 0 64)))
    padTwo := fun a b => twoOf (counted a b) (Mldsa.read (F key sid (lab "dealer") 0) 0 (twoLen (counted a b)))
    linkMac := word (lab "link-mac"), requestTag := fun i => word (labelOf "request" i), exchangeMac := word (lab "exchange-mac")
    onlineMac := toB32 (.ofFn (O.link key sid)), batchKey := (O.chi key sid, O.keyMasks key sid)
    attemptKey := fun j => ((O.masks key sid j).1, (O.masks key sid j).2, O.etaKey key sid j) }
def seedOf (X : nunatak.Ext) : Bytes → Sid → Seed gfField etaMac := seedFrom (@oraclesOf X) (flowOf X.hash_stream)

variable [X : nunatak.Ext] (D : Defined)
include D
theorem flow_spec (k sid) (l : Slice U8) (n : U32) : nunatak.hash.stream k sid l n ⦃ r =>
    Mldsa.Gives r (flowOf X.hash_stream (bytes k.val) (bytes sid.val) (bytes l.val) n.val) 0 ∧
      (Coined (bytes l.val) → Points (flowOf X.hash_stream (bytes k.val) (bytes sid.val) (bytes l.val) n.val)) ⦄ := by
  have x : ∃ f, X.hash_stream (karr (bytes k.val)) (sarr (bytes sid.val)) (slc (bytes l.val)) (u32 n.val) ⦃ r =>
      Mldsa.Gives r f 0 ∧ (Coined (bytes l.val) → Points f) ⦄ := by
    rw [karr_bytes, sarr_bytes, slc_bytes, u32_val]
    obtain ⟨r, e, f, hf⟩ := WP.spec_imp_exists (D.stream k sid l n)
    exact ⟨f, by rw [show X.hash_stream k sid l n = ok r from e]; exact (WP.spec_ok _).2 hf⟩
  have y := x.choose_spec
  unfold flowOf
  rw [dif_pos x]
  generalize x.choose = f at y
  rwa [karr_bytes, sarr_bytes, slc_bytes, u32_val] at y
theorem reads_flow {key s l n} {P : (ℕ → Fin 256) → Prop}
    (h : (Coined l → Points (flowOf X.hash_stream key (b64Bytes s) l n)) → P (flowOf X.hash_stream key (b64Bytes s) l n)) :
    Reads key s l n P := by
  rintro k sid l' n' rfl e rfl rfl
  rw [← e] at h
  exact WP.spec_mono (flow_spec D k sid l' n') fun r hr => ⟨_, hr.1, h hr.2⟩
theorem seeded (key : Bytes) : Seeded key (seedOf X key) := by
  have R := runs_of_defined D
  have word {f : ℕ → Fin 256} : Mldsa.read f 0 32 = b32Bytes (toB32 (Mldsa.read f 0 32)) := (b32Bytes_toB32 (read_len ..)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun s side i => reads_flow D fun _ => ⟨fun c slot P h => ?_, fun c slot P h => ?_⟩,
    fun s => reads_flow D fun _ => word, fun s => reads_flow D fun _ _ => rfl,
    fun s i => reads_flow D fun h => ⟨rfl, places _, rfl, fun k => ⟨places_spec (h ⟨i, rfl⟩) k.val, by
      simp only [seedOf, seedFrom]; exact pointIn_val (places_spec (h ⟨i, rfl⟩) k.val)⟩⟩,
    fun s i => reads_flow D fun _ _ => rfl, fun s i => reads_flow D fun _ => ⟨rfl, fun _ => rfl⟩,
    fun s => reads_flow D fun _ rq ok => ⟨?_, ?_⟩, fun s => reads_flow D fun _ => word, fun s i => reads_flow D fun _ => word,
    fun s => reads_flow D fun _ => word⟩
  · rintro k sid n s j rfl e e'; simpa only [e, e', seedOf, seedFrom] using R.nonce k sid n
  · rintro k sid n s j rfl e e'; simpa only [e, e', seedOf, seedFrom] using R.attempt k sid n
  · rintro k sid n s j rfl e e'; simpa only [e, e', seedOf, seedFrom] using R.eta k sid n
  · rintro k sid n s j rfl e e'; simpa only [e, e', seedOf, seedFrom] using R.masks k sid n
  · rintro k sid n s j rfl e e'; simpa only [e, e', seedOf, seedFrom] using R.etaKey k sid n
  · rintro k sid s rfl e
    refine ⟨by simpa only [e, seedOf, seedFrom] using R.chi k sid, by simpa only [e, seedOf, seedFrom] using R.keyMasks k sid,
      WP.spec_mono (R.link k sid) fun r hr => ?_⟩
    rw [hr, e]; exact (b32Bytes_toB32 (List.length_ofFn ..)).symm
  · simp only [seedOf, seedFrom, Option.mem_def.1 h, Option.elim]
  · simp only [seedOf, seedFrom, Option.mem_def.1 h, Option.elim]
  · have l : rq.plan.attempts.length ≤ 64 := ok.2.2.1
    obtain ⟨d, hd⟩ : ∃ d, oneLen (counted 0 64) = oneLen rq.plan + d :=
      Nat.exists_eq_add_of_le (by simp only [oneLen, counted, List.length_replicate]; omega)
    simp only [seedOf, seedFrom, hd, read_split]
    rw [one_restrict, oneOf_append (read_len ..)]
  · have a : (toCount rq.plan.fresh).val = rq.plan.fresh := min_eq_left ok.1
    have b : (toCount rq.plan.attempts.length).val = rq.plan.attempts.length := min_eq_left ok.2.2.1
    have c : twoOf (counted rq.plan.fresh rq.plan.attempts.length) = twoOf rq.plan := by
      funext x; simp only [twoOf, dealtOf, dealtLen, dealerSlots, levelsLen, counted, List.length_replicate]
    have d : twoLen (counted rq.plan.fresh rq.plan.attempts.length) = twoLen rq.plan := by
      simp only [twoLen, dealtLen, dealerSlots, levelsLen, counted, List.length_replicate]
    simp only [seedOf, seedFrom, a, b, c, d, twoOf_restrict]
omit D X in
theorem seedOf_allowed {X₀ X : nunatak.Ext} (a : SameSeeds X₀ X) : seedOf X = seedOf X₀ := by
  obtain ⟨z, b, c, d, e, f, g, h, i⟩ := a
  funext key s
  simp only [seedOf, seedFrom, oraclesOf, nunatak.hash.nonce_piece, nunatak.hash.attempt_piece, nunatak.hash.eta,
    nunatak.hash.eta_key, nunatak.hash.tag_masks, nunatak.hash.chi, nunatak.hash.key_masks, nunatak.hash.online_mac_key,
    z, b, c, d, e, f, g, h, i]

end Refine.Nunatak.Engine
