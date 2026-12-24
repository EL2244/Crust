import Refine.Graupel.Witness.Run
import Refine.Graupel.Proof.Hash
import Refine.GraupelFhe.Witness
/-! # A deployment for each circuit that returns -/
noncomputable section
namespace Refine.Graupel.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result

/-! ## A circuit whose blocks pass the test on noise -/
theorem zeros_pass : BoundsPass (List.replicate 784 0) := by
  refine ⟨List.length_replicate, fun k hk => ?_⟩
  have zero (i : ℕ) : binary64 (number (((List.replicate 784 (0 : Fin 256)).drop (8 * (14 * k + i))).take 8)) = 0 := by
    rw [List.drop_replicate, List.take_replicate, ← List.nil_append (List.replicate _ _), number_zeros]
    simp [binary64, number]
  simp only [zero, mul_zero, Nat.ceil_zero]
  refine ⟨by positivity, by positivity, by positivity, fun _ _ => by positivity, by simp⟩
def zeroBounds : alloc.vec.Vec U8 := vec (List.replicate 784 0) (fits (by rw [List.length_replicate]; omega))
def zeroSlots : alloc.vec.Vec U32 := (slots_of 0).choose
/-- A circuit that encrypts zeros with no noise. -/
def circuit : assembled.Circuit Unit Unit Unit :=
  let w : Slice U32 := Slice.from (List.replicate (4 * (6 * 61440)) 0#u32) (fits (by rw [List.length_replicate]; omega))
  ⟨fun _ _ => ok (), fun _ _ => ok zeroBounds, fun _ _ => ok (Array.repeat _ 0#u8), fun _ _ => ok w,
    fun _ _ _ => ok ((), ()), fun _ _ _ _ => ok ⟨⟨zeroSlots⟩, ⟨zeroSlots⟩⟩, fun _ _ _ => ok ⟨⟨zeroSlots⟩, ⟨zeroSlots⟩⟩⟩
def circuit_returns (σ : Reading) : Returns circuit (fun _ => ()) σ where
  Taken _ _ := True
  Part _ := True
  evaluate := by intros; exact (spec_ok _).2 trivial
  bounds _ _ := ⟨_, fun _ => rfl⟩
  digest _ _ := ⟨_, fun _ => rfl⟩
  nonces _ _ := ⟨_, by simpa only [Slice.from_val] using reduced_zeros 4 61440, fun _ => rfl⟩
  attempt := by intros; exact (spec_ok _).2 ⟨trivial, trivial⟩
  statistic := by intros; exact (spec_ok _).2 ⟨(slots_of 0).choose_spec.reduced, (slots_of 0).choose_spec.reduced⟩
  reject_bit := by intros; exact (spec_ok _).2 ⟨(slots_of 0).choose_spec.reduced, (slots_of 0).choose_spec.reduced⟩

/-- The residues of a block read as pairs. -/
def reading : Reading where
  toFun v i g r a := (v ⟨196608 * i + 24576 * g + 512 * r + a, by omega⟩, v ⟨196608 * i + 24576 * g + 512 * r + 256 + a, by omega⟩)
  invFun α n := let y := α ⟨n / 196608, by omega⟩ ⟨n / 24576 % 8, by omega⟩ ⟨n / 512 % 48, by omega⟩ ⟨n % 256, by omega⟩
    if n.val % 512 < 256 then y.1 else y.2
  left_inv v := funext fun n => by
    dsimp only
    split <;> exact congrArg v (Fin.ext (by dsimp only; omega))
  right_inv α := by
    funext i g r a
    have e (x : ℕ) (h : x < 8 * 8 * 48 * 512) (hx : x / 196608 = i ∧ x / 24576 % 8 = g ∧ x / 512 % 48 = r ∧ x % 256 = a) :
        α ⟨x / 196608, by omega⟩ ⟨x / 24576 % 8, by omega⟩ ⟨x / 512 % 48, by omega⟩ ⟨x % 256, by omega⟩ = α i g r a := by
      obtain ⟨a1, a2, a3, a4⟩ := hx
      simp only [a1, a2, a3, a4]
    dsimp only
    rw [if_pos (by omega), if_neg (by omega), e _ (by omega) (by omega), e _ (by omega) (by omega)]

/-! ## The evaluator, the hash and the tables -/
def keyBytes (pub : Published) : Bytes := (⟨pub.ρ, 0, high pub.t⟩ : PK).encode
theorem keyBytes_length (pub : Published) : (keyBytes pub).length = 1952 := by
  rw [keyBytes, PK.encode_form, bitPack, List.length_append, List.length_ofFn, List.length_ofFn]
/-- The group key, with 0 for the handle and the hash of the table. -/
def group (pub : Published) (T N : ℕ) : key.GroupKey :=
  ⟨arr 64#usize 0, unbyte (.ofNat 256 T), unbyte (.ofNat 256 N), arr 1952#usize (fix _ (keyBytes pub)), arr 64#usize 0⟩
theorem ring_exists : ∃ r, IsRing r := let ⟨r, _, h⟩ := ok_of Ring.new_spec; ⟨r, h⟩
def row' (T : Table) : graupel_fhe.opening.Ciphertext := ⟨⟨(slots_of T.bodiesOk.2.1).choose⟩, ⟨(slots_of T.halvesOk.2.1).choose⟩⟩
@[reducible] def ext (σ : Reading) (O : Table') : Ext := if Oracles Hash.own σ O then Hash.own else (Hash.tables σ O).choose
theorem ext_spec {E : Evaluator} {H : HashInput E → Digest} (std : Hash.StandardHash H) (σ : Reading) (O : Table') :
    Oracles (ext σ O) σ O ∧ Hashes (ext σ O) H ∧ Prfs (ext σ O) Hash.standardPrf ∧
    (ext σ O).hash_key_id = Hash.own.hash_key_id ∧ (ext σ O).hash_report = Hash.own.hash_report := by
  have hH := Hash.computes.2.1 _ _ std
  have hP := Hash.computes.2.2.1
  by_cases h : Oracles Hash.own σ O
  · rw [show ext σ O = Hash.own from if_pos h]
    exact ⟨h, hH, hP, rfl, rfl⟩
  · obtain ⟨a, b, c, d, e, -⟩ := (Hash.tables σ O).choose_spec
    rw [show ext σ O = _ from if_neg h]
    exact ⟨a, b _ _ hH, c _ hP, d, e⟩

/-! ## Shares -/
def pairKeys (p : Secrets) : Bytes := row (((List.finRange 128).take p.N).map p.keys)
theorem pairKeys_length (p : Secrets) : (pairKeys p).length = 32 * min p.N 128 := by simp [pairKeys, row_length]
def store (p : Secrets) : key.KeyShare :=
  ⟨group p.table.toPublished p.T p.N, unbyte (.ofNat 256 (p.id.val + 1)), ⟨(limbs_of 15360 (by norm_num) (coefficient p.share)).choose⟩,
    ⟨vec (pairKeys p) (fits (by rw [pairKeys_length]; omega))⟩, ⟨arr 32#usize (p.keys p.id)⟩, 0#u64, arr 64#usize 0,
    arr 64#usize 0, true⟩

/-! ## The deployment of a circuit -/
section
variable {C B A : Type} (K : assembled.Circuit C B A) (c : Table → C) (σ : Reading)
abbrev evaluatorOf : Evaluator := GraupelFhe.evaluator K c σ near
def hashOf (x : HashInput (evaluatorOf K c σ)) : Digest := match Hash.hashInput x, x with
  | some y, _ => fix 64 (Fips204.Keccak.sha3 64 (Hash.hashBytes y))
  | none, .block β => digestOf K c β
  | none, .sharing pub T N => fix 64 (Fips204.Keccak.sha3 64 (Hash.hashBytes ("graupel/key", [groupBytes (group pub T N)])))
  | none, _ => 0
theorem hashOf_standard : Hash.StandardHash (hashOf K c σ) := fun x y h => by unfold hashOf; rw [h]
variable (R : Returns K c σ)
include R in
theorem engine_exists (T : Table) : ∃ e, (∃ l, IsLock l T ∧ assembled.Assembled.new (c T) l = ok e) ∧
    Nonempty (Law (assembled.Assembled.Insts.GraupelEngineEngine K) e (evaluatorOf K c σ) σ (hashOf K c σ) T) :=
  let ⟨l, hl⟩ := held.2.2.2 T
  let ⟨e, he, h⟩ := ok_of ((assembles K c σ R).choose_spec (hashOf K c σ) (fun _ => rfl) T l hl)
  ⟨e, ⟨l, hl, he⟩, h⟩
def loadOf (T : Table) : table.Table (assembled.Assembled C) :=
  ⟨arr 64#usize 0, (engine_exists K c σ R T).choose, ring_exists.choose, row' T, Array.repeat _ (row' T)⟩
def deploymentOf (T N : ℕ) (sizes : 2 ≤ T ∧ T ≤ N ∧ N ≤ 128) : Deployment where
  T := T
  N := N
  sizes := sizes
  σ := σ
  F := ⟨hashOf K c σ, Hash.standardPrf⟩
  X := ext σ
  oracles O := (ext_spec (hashOf_standard K c σ) σ O).1
  hashes O := (ext_spec (hashOf_standard K c σ) σ O).2.1
  prfs O := (ext_spec (hashOf_standard K c σ) σ O).2.2.1
  I := assembled.Assembled.Insts.GraupelEngineEngine K
  load := loadOf K c σ R
  law T := (engine_exists K c σ R T).choose_spec.2.some
  ring _ := ring_exists.choose_spec
  signing _ := ⟨(slots_of _).choose_spec, (slots_of _).choose_spec⟩
  R x := fix 64 (Fips204.Keccak.sha3 64 (Hash.hashBytes ("graupel/report", [x])))
  reports O x hx := by
    show (ext σ O).hash_report x ⦃ _ ⦄
    rw [(ext_spec (hashOf_standard K c σ) σ O).2.2.2.2]
    exact Hash.report x hx
  file Tb := 255 :: List.ofFn (fix 64 (Fips204.Keccak.sha3 64 (Hash.hashBytes ("graupel/report",
    [le 8 0 ++ bytes (arr 64#usize 0).val ++ groupBytes (group Tb.toPublished T N) ++ bytes (arr 64#usize 0).val]))))
  store := store
  stored O p hT hN hi hA hh := by
    subst hT hN
    refine ⟨⟨⟨?_, ?_, ?_, fun x hx => ?_⟩, ?_, (limbs_of 15360 (by norm_num) _).choose_spec, ?_, fun j hj _ => ?_, bytes_arr _ _, ?_⟩, rfl⟩
    · show (unbyte _).val = p.T
      simp; omega
    · show (unbyte _).val = p.N
      simp; omega
    · exact (bytes_arr _ _).trans (ofFn_fix _ _ (keyBytes_length _))
    · show (ext σ O).hash_key_id x ⦃ d => dig d = p.handle ⦄
      rw [(ext_spec (hashOf_standard K c σ) σ O).2.2.2.1]
      have hl : x.length ≤ 2 ^ 24 := by
        rw [Slice.length, ← bytes_length, hx]; simp [groupBytes]
      refine spec_mono (Hash.computes.2.2.2.2.1 x hl) fun d hd => ?_
      rw [hh, dig, Rust.fixed, hd, hx]; rfl
    · show (unbyte _).val = p.id.val + 1
      have := p.id.2; simp; omega
    · show (store p).pair_keys.val.val.length = 32 * p.N
      rw [← bytes_length, store, bytes_vec, pairKeys_length, min_eq_left sizes.2.2]
    · show bytes (((store p).pair_keys.val.val.drop _).take 32) = List.ofFn (p.keys j)
      rw [bytes_take, bytes_drop, store, bytes_vec]
      refine row_piece _ _ _ ?_
      have : j.val < p.N := hj
      simp [List.getElem?_take, this]
    · simp only [store, if_true, reportBytes]
      rfl
end

theorem joins : Joins := fun K c σ R T N sizes =>
  ⟨near, deploymentOf K c σ R T N sizes, rfl, rfl, rfl, rfl, hashOf_standard _ _ _, rfl, fun _ h => if_pos h, HEq.rfl,
    fun t => let ⟨l, hl, e⟩ := (engine_exists K c σ R t).choose_spec.1; ⟨l, _, hl, e, HEq.rfl⟩⟩

/-! ## The deployment of the circuit that encrypts zeros -/
abbrev J := assembled.Assembled.Insts.GraupelEngineEngine circuit
abbrev evaluator : Evaluator := evaluatorOf circuit (fun _ => ()) reading
abbrev hash : HashInput evaluator → Digest := hashOf circuit (fun _ => ()) reading
abbrev load := loadOf circuit (fun _ => ()) reading (circuit_returns reading)
def deployment : Deployment := deploymentOf circuit (fun _ => ()) reading (circuit_returns reading) 2 3 (by decide)

theorem deploys : Deploys := ⟨deployment, rfl, rfl, hashOf_standard _ _ _, rfl, fun _ h => if_pos h, _, _, circuit, HEq.rfl⟩

/-- The streams of a block as words. -/
theorem exists_words (σ : Reading) (α : Streams) : ∃ v : Slice U16, nats v.val = vals (σ.symm α) := by
  have big := usize_big
  refine ⟨.from (List.ofFn fun n => (⟨BitVec.ofNat 16 (σ.symm α n).val⟩ : U16)) (by rw [List.length_ofFn]; omega), ?_⟩
  simp only [Slice.from_val, nats, vals, List.map_ofFn]
  refine congrArg _ (funext fun n => ?_)
  have : (σ.symm α n).val < 769 := ZMod.val_lt _
  show (BitVec.ofNat 16 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
/-- Each block of the deployment passes. -/
theorem passes (T : Table) (α : Streams) : evaluator.passes (evaluator.eval T α) := by
  let law := deployment.law T
  obtain ⟨v, hv⟩ := exists_words reading α
  obtain ⟨b, -, hb⟩ := ok_of (law.evaluate v α hv)
  have h := law.bounds b _ hb
  change (ok zeroBounds : Result _) ⦃ y => _ ⦄ at h
  rw [spec_ok, zeroBounds, bytes_vec] at h
  exact h.1 zeros_pass
end Refine.Graupel.Witness
