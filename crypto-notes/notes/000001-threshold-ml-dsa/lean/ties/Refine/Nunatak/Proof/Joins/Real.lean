import Refine.Nunatak.Proof.Joins.Seeds
import Refine.Nunatak.Proof.Gf
import Refine.Nunatak.Proof.BodiesExpand
/-! # The crate's bodies meet the laws of the engine -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical

variable {e : B32 ≃ GF}
theorem refused_eq (R : Rule) (f : Flow) (i : ℕ) :
    (⟨R.width, fun f i => R.value f i < R.bound⟩ : Labels.Rule).refused f i = R.refused f i := by
  unfold Labels.Rule.refused Rule.refused
  split <;> rename_i h
  exacts [by rw [dif_pos (show R.Finds f i from h)]; congr, by rw [dif_neg (show ¬ R.Finds f i from h)]]
theorem place_eq (R : Rule) (f : Flow) (i n : ℕ) :
    (⟨R.width, fun f i => R.value f i < R.bound⟩ : Labels.Rule).place f i n = R.place f i n := by
  unfold Labels.Rule.place Rule.place; simp only [refused_eq]
theorem kept_eq (R : Rule) (f : Flow) (i n : ℕ) :
    R.value f ((⟨R.width, fun f i => R.value f i < R.bound⟩ : Labels.Rule).spot f i n) = R.kept f i n := by
  unfold Labels.Rule.spot Rule.kept; rw [place_eq, refused_eq]
theorem input_eq (k : PairKey) (s : Sid) (l : Labels.Label) (n : ℕ) :
    (fun i => Labels.kmac k (Labels.input s l n, i)) = prf (b32Bytes k) (b64Bytes s) (Labels.ascii l.text) n := by
  have : (List.range 4).map (fun i => Fin.ofNat 256 (n / 256 ^ i)) = le 4 n := by
    simp only [le_snoc, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil]; rfl
  funext i
  unfold Labels.kmac Labels.input prf
  rw [this]; rfl
theorem residue_eq (f : Flow) (n : ℕ) : Labels.residue f n = (Rule.modq.kept f 0 n : ℕ) := congrArg Nat.cast (kept_eq .modq f 0 n)
theorem nonceOf_eq (f : Flow) : Labels.nonceOf f = nonceOfFlow f := funext fun c =>
  congrArg₂ (fun a b : ℕ => ((8 * a + (f (b + c.val)).val % 8 : ℕ) : ZMod (8 * q))) (kept_eq .modq f 0 c) (place_eq .modq f 0 1280)
theorem attemptOf_eq (f : Flow) : Labels.attemptOf f = attemptOfFlow f := by
  have p : (Labels.below 342 511).place f 0 1280 = maskRule.place f 0 1280 := place_eq maskRule f 0 1280
  unfold Labels.attemptOf attemptOfFlow
  rw [p]
  exact Prod.ext (funext fun c => congrArg (Fin.ofNat _) (kept_eq maskRule f 0 c))
    (Prod.ext (funext fun c => congrArg (Fin.ofNat _) (kept_eq mask'Rule f _ c))
      (funext fun c => congrArg (fun x => Fin.ofNat 16 (f (x + c.val)).val) (place_eq mask'Rule f _ 1536)))
attribute [local irreducible] prf in
theorem design_eq (h : IsBits e) (k : PairKey) (s : Sid) :
    Labels.design (F := gfField) (M := etaMac) e e Labels.kmac k s = seedOfFlows e prf realOracles (b32Bytes k) s := by
  have : (fun l n i => Labels.kmac k (Labels.input s l n, i)) =
      fun (l : Labels.Label) n => prf (b32Bytes k) (b64Bytes s) (Labels.ascii l.text) n :=
    funext fun l => funext fun n => input_eq k s l n
  unfold Labels.design
  rw [this]
  simp only [seedOfFlows, Labels.seedOf, Seed.mk.injEq, true_and, and_true, nonceOf_eq, attemptOf_eq, residue_eq]
  refine ⟨rfl, rfl, rfl, ?_, rfl, funext fun _ =>
    congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk rfl (Prod.ext (h.elem _ _) (h.elem _ _)))⟩
  have := read_bits (flow "online-mac" (b32Bytes k) (b64Bytes s) 0) 0
  refine Eq.trans (toB32_b32Bytes _).symm (congrArg toB32 (this.symm.trans ?_))
  simp [Mldsa.read, realOracles]

theorem PointAt.word {f : Flow} {i a : ℕ} (h : PointAt f i a) : ∃ m, a = i + 32 * m ∧ WordPoint f i m := by
  obtain ⟨m, rfl, x, y⟩ := h; exact ⟨m, rfl, x, y⟩
theorem words_gf {f : Flow} {a : ℕ} {x : Std.Array U64 4#usize} (h : nats x.val = Refine.Nunatak.wordsAt f a) : gf x = elemAt f a := by
  have r (i n : ℕ) : Mldsa.read f i (8 + n) = Mldsa.read f i 8 ++ Mldsa.read f (i + 8) n := by
    simp only [Mldsa.read, List.ofFn_add, Fin.val_castLE, Fin.val_natAdd, Nat.add_assoc]
  have t : ((Mldsa.read f a 32).drop 0).take 32 = Mldsa.read f a 32 := List.take_of_length_le (by simp [flow_read_length])
  unfold gf elemAt fieldAt
  rw [h, t, show 32 = 8 + (8 + (8 + 8)) from rfl, r, r, r, number_append, number_append, number_append]
  simp only [flow_read_length, Refine.Nunatak.wordsAt, List.ofFn_succ, List.ofFn_zero, Nat.ofDigits_cons, Nat.ofDigits_nil]
  congr 1
theorem weighs_flow {f : Flow} {n : ℕ} {l : List (Std.Array U64 4#usize)}
    (h : l.map (nats ·.val) = (List.range n).map fun k => Refine.Nunatak.wordsAt f (32 * k)) :
    Weighs (fun j => elemAt f (32 * j.val)) n l := by
  have len : l.length = n := by simpa using congrArg List.length h
  refine ⟨len, fun j x hx => words_gf ?_⟩
  have := congrArg (·[j.val]?) h
  have lt : j.val < n := len ▸ (List.getElem?_eq_some_iff.1 hx).1
  simpa [Option.mem_def.1 hx, lt] using this
/-- The bytes of this length that a reader takes to v. -/
def back {α : Type} (n : ℕ) (rd : Bytes → α) (v : α) : Bytes :=
  if h : ∃ y : Bytes, y.length = n ∧ rd y = v then h.choose else []
theorem back_eq {α : Type} {n : ℕ} {rd : Bytes → α} (inj : ∀ x y : Bytes, x.length = n → y.length = n → rd x = rd y → x = y)
    {y : Bytes} (h : y.length = n) : back n rd (rd y) = y := by
  have x : ∃ z : Bytes, z.length = n ∧ rd z = rd y := ⟨y, h, rfl⟩
  rw [back, dif_pos x]; exact inj _ _ x.choose_spec.1 h x.choose_spec.2
/-- The first point of a stream. -/
def firstPoint (f : Flow) : gfField.Point :=
  if h : ∃ a, PointAt f 0 a then ⟨elemAt f h.choose, (elem_node _ _).2 (by obtain ⟨_, -, x, -⟩ := h.choose_spec; exact x)⟩
  else Classical.arbitrary _
def realDigest (k x : Bytes) : Bytes := Mldsa.read (Fips204.Keccak.kmacXof256 k x (ascii "nunatak/digest")) 0 64
/-- The tables that the crate's hashes are, for a plan. fin gives the label and the data of an end. -/
def realTable (tr : Bytes) (p : Plan) (fin : Signer → List B64 × List (Body gfField) → Bytes × Bytes) :
    (z : Call gfField etaMac) → z.Reply
  | .sid rq => toB64 (Fips204.Keccak.sha3 64 (requestBytes tr rq))
  | .coin s gs cs => let f := coinFlow (b64Bytes s) (chainBytes gs cs); (fun j => elemAt f (32 * j.val), firstPoint f)
  | .weights sd => fun j => elemAt (weightFlow (fieldBytes sd)) (32 * j.val)
  | .digest k s (.dealt h) => toB64 (realDigest (b32Bytes k) (b64Bytes s ++ 0 :: back (dealtLen p) (dealtOf p) h))
  | .digest k s (.level i v) => let n := Check.count (dealerSlots p) i
      toB64 (realDigest (b32Bytes k) (b64Bytes s ++ .ofNat 256 (i.val + 1) :: back (32 * n) (levelOf n · 0) v))
  | .mac k (.one x) => toB32 (.ofFn (realOracles.mac (b32Bytes k) (lab "dealer") (back (oneLen p) (oneOf p) x)))
  | .mac k (.two x) => toB32 (.ofFn (realOracles.mac (b32Bytes k) (lab "dealer") (back (twoLen p) (twoOf p) x)))
  | .mac k (.fin i T) => toB32 (.ofFn (realOracles.mac (b32Bytes k) (fin i T).1 (fin i T).2))
  | .mac _ _ => 0
theorem bytes_length {N : Usize} (a : Std.Array U8 N) : (bytes a.val).length = N.val := by simp [bytes]
/-- The number of a stream counts modulo 2^32. -/
theorem prf_mod (k s l n) : prf k s l n = prf k s l (n % 2 ^ 32) := by
  have : le 4 n = le 4 (n % 2 ^ 32) := by
    unfold le
    refine List.map_congr_left fun i hi => Fin.ext ?_
    have : i < 4 := List.mem_range.1 hi
    simp only [Fin.val_ofNat]
    interval_cases i <;> omega
  unfold prf; rw [this]
/-- KMAC's streams under keys and names of the crate's lengths, and ones under others. -/
def sized (k s l : Bytes) (n : ℕ) : Flow := if k.length = 32 ∧ s.length = 64 then prf k s l n else fun _ => 1
theorem one_pointed : Pointed fun _ => 1 := fun i => ⟨i + 32 * 0, 0, rfl, by
  rw [show Mldsa.read (fun _ => 1) (i + 32 * 0) 32 = List.replicate 32 1 from by simp [Mldsa.read]]
  decide +kernel, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem AmpleEngine.sized (A : AmpleEngine) (k s i n) : Pointed (sized k s (labelOf "coins" i) n) := by
  unfold Engine.sized
  split
  · rename_i h; rw [prf_mod]; exact A.keys _ _ _ _ (Nat.mod_lt _ (by norm_num)) h.1 h.2
  · exact one_pointed
theorem seed_sized (k : PairKey) (s : Sid) :
    seedOfFlows e sized realOracles (b32Bytes k) s = seedOfFlows e prf realOracles (b32Bytes k) s := by
  have : (fun (l : Labels.Label) n => sized (b32Bytes k) (b64Bytes s) (Labels.ascii l.text) n) =
      fun (l : Labels.Label) n => prf (b32Bytes k) (b64Bytes s) (Labels.ascii l.text) n :=
    funext fun l => funext fun n => if_pos ⟨b32Bytes_length k, b64Bytes_length s⟩
  unfold seedOfFlows
  rw [this]
variable (B : Bodies) (kem : nunatak.Ext)
include B
theorem coinWords_made : @CoinWords (made kem) := fun st f i a g h => by
  obtain ⟨m, rfl, w⟩ := h.word
  exact spec_mono (((B.2.1 st f i g).coinWords.1 m w)) fun r x => ⟨x.2.1, by rw [Nat.add_assoc, ← Nat.mul_succ]; exact x.2.2⟩
theorem answers_made (A : AmpleEngine) (tr : Bytes) {p : Plan} (ok : p.Ok) (fin) : @Tabled (made kem) tr p (realTable tr p fin) := by
  letI := made kem
  have b64 {x : Bytes} {r : Std.Array U8 64#usize} (h : bytes r.val = x) : bytes r.val = b64Bytes (toB64 x) := by
    rw [← h, b64Bytes_toB64 (bytes_length r)]
  have b32 {x : Bytes} {r : Std.Array U8 32#usize} (h : bytes r.val = x) : bytes r.val = b32Bytes (toB32 x) := by
    rw [← h, b32Bytes_toB32 (bytes_length r)]
  refine ⟨{ sid := fun x n₁ n₂ a => spec_mono (B.1.sid x) fun r y => b64 (a ▸ y)
            first := fun sid d n s g₀ a b _ => spec_mono (B.2.2.1.oracleWords sid d n) fun r y => weighs_flow (by rwa [a, b] at y)
            head := fun sid x s g₀ a b => spec_mono (B.2.2.1.head sid x) fun r y => ?_
            later := fun sid x s gs cs _ _ _ a b => ?_
            weights := fun seed n _ => spec_mono (B.2.2.1.weightWords seed n) fun r y => weighs_flow ?_ },
    fun s => ⟨fun salt x y a l => spec_mono (B.1.digest salt x) fun r z => b64 ?_,
      fun salt x i y a l => spec_mono (B.1.digest salt x) fun r z => b64 ?_⟩,
    fun key => ⟨fun k l x c a n => spec_mono (B.1.mac k l x) fun r z => b32 ?_,
      fun k l x c a n => spec_mono (B.1.mac k l x) fun r z => b32 ?_⟩⟩
  · rw [y, a, b]; exact (fieldBytes_fieldAt (flow_read_length _ _ _)).symm
  · have F : ∃ a, PointAt (coinFlow (b64Bytes s) (chainBytes gs cs)) 0 a :=
      (A.points _ (chainBytes gs cs) (b64Bytes_length s)).elim fun m w => ⟨_, m, rfl, w⟩
    obtain ⟨m, e, w⟩ := F.choose_spec.word
    refine spec_mono (B.2.2.1.pointWords sid x m (by rwa [a, b])) fun r y => ?_
    refine Eq.trans ?_ (congrArg Subtype.val (dif_pos F)).symm
    rw [y.2, a, b]
    show _ = elemAt _ F.choose
    rw [e, Nat.zero_add]; rfl
  · rwa [fieldBytes_fieldAt (bytes_length seed)]
  · rw [z, a, b32Bytes_toB32 (bytes_length salt), back_eq (fun _ _ u v w => (Agree.of_dealt ok w).eq u v) l]; rfl
  · rw [z, a, b32Bytes_toB32 (bytes_length salt), back_eq (rd := (levelOf _ · 0)) (fun _ _ u v w => (Agree.of_level
      ((count_le (dealerSlots_le ok) i.isLt).trans (by norm_num)) w).eq u v) l]; rfl
  · rw [z, a, c, back_eq (fun _ _ u v => oneOf_inj u v ok) (by simpa [bytes] using n)]
  · rw [z, a, c, back_eq (fun _ _ u v => twoOf_inj u v ok) (by simpa [bytes] using n)]
theorem streams_sized : ∀ k s l n, @nunatak.hash.stream (made kem) k s l n ⦃ r =>
    Mldsa.Gives r (sized (bytes k.val) (bytes s.val) (bytes l.val) n.val) 0 ⦄ := fun k s l n => by
  rw [sized, if_pos ⟨bytes_length k, bytes_length s⟩]; exact B.1.stream k s l n
theorem seeded_made (J : Joins) (A : AmpleEngine) (h : IsBits e) (k : PairKey) :
    @Seeded (made kem) (b32Bytes k) (Labels.design (F := gfField) (M := etaMac) e e Labels.kmac k) := by
  rw [show Labels.design (F := gfField) (M := etaMac) e e Labels.kmac k = seedOfFlows e sized realOracles (b32Bytes k) from
    funext fun s => (design_eq h k s).trans (seed_sized k s).symm]
  exact @seeded_of e (made kem) sized realOracles h ((J kem).2 A.plenty) (streams_sized B kem) A.sized _
omit kem in
theorem engineJoins_of (J : Joins) : EngineJoins := ⟨isBits, fun kem => ⟨coinWords_made B kem,
  fun A _ h k => seeded_made B kem J A h k, fun A tr _ ok => ⟨_, answers_made B kem A tr ok fun _ _ => ([], [])⟩⟩⟩
omit B kem in
theorem engineJoins : EngineJoins := engineJoins_of bodies joins

end Refine.Nunatak.Engine
