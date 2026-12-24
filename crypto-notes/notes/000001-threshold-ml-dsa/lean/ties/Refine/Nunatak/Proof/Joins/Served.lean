import Refine.Nunatak.Statement.EngineServed
import Refine.Nunatak.Proof.Joins.Tables
import Refine.Nunatak.Proof.Signer.Codes
/-! # The laws of the calls and of the game are met -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open Exchange

variable {e : B32 ≃ GF}
/-- The records that streams and expansions give. -/
def recordsFrom (e : B32 ≃ GF) (str : Bytes → Bytes → Bytes → ℕ → Flow) (O : Oracles) : Whole.Prf := fun k s =>
  (seedOfFlows e str O (b32Bytes k) s, fun i n j => str (b32Bytes k) (b64Bytes s) (labelOf "pad" i) n.val j.val)
theorem Tabled.dealt [nunatak.Ext] {tr p g} (t : Tabled tr p g) (i : Signer) (k s) :
    if i = 0 then SealsOne p k g else SealsTwo p k g ∧ Digests p s g := by
  split
  exacts [(t.2.2 k).1, ⟨(t.2.2 k).2, t.2.1 s⟩]
/-- Outside calls of the game over any calls X that give streams and expansions. -/
theorem outside_of (h : IsBits e) {X : nunatak.Ext} {O : Oracles} (R : @Runs X O) (D : @Defined X)
    {str : Bytes → Bytes → Bytes → ℕ → Flow}
    (streams : ∀ k s l n, @nunatak.hash.stream X k s l n ⦃ r => Mldsa.Gives r (str (bytes k.val) (bytes s.val) (bytes l.val) n.val) 0 ⦄)
    (points : ∀ k s i n, Pointed (str k s (labelOf "coins" i) n)) : ∃ C : Whole.Outside, C.sign = X ∧ C.O = O ∧
      C.Fw = recordsFrom e str O := by
  have seeded (T p n key) := @seeded_of e (atop T p X (tableMac T p) n) str _ h (atop_runs T p X _ n R) streams points key
  refine ⟨⟨O, recordsFrom e str O, fun k s i n => str k s (labelOf "pad" i) n, fun _ => tableMac, X, fun _ T p n => atop T p X (tableMac T p) n, R,
    fun _ T p n => atop_runs T p X _ n R,
    ⟨D, fun _ T p n => ⟨atop_defined T p X _ n R streams points D.coinWords, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    fun _ T p n => atop_hedge T p X _ n, fun tr T n I own common ok a b => ⟨?_, ?_⟩,
    fun tr T n rq k ok => let t := table_answers T rq.plan X n tr ok; ⟨t.2.1 _, t.2.2 _⟩⟩, rfl, rfl, rfl⟩
  · exact @Serves.mk (atop T I.rq.plan X (tableMac T I.rq.plan) n) _ I
      ⟨a ▸ seeded T _ n _, b ▸ seeded T _ n _, D.coinWords⟩ (table_answers T _ X n tr ok).1
      (@Tabled.dealt (atop T I.rq.plan X (tableMac T I.rq.plan) n) _ _ _ (table_answers T _ X n tr ok) _ _ _)
      (@Runs.mac (atop T I.rq.plan X (tableMac T I.rq.plan) n) _ (atop_runs T _ X _ n R)) (fun _ _ => (spec_ok _).2 (arr64_bytes _))
      (fun k s l m i x y => spec_mono (streams k s l m) fun _ g => by rw [x, y] at g; exact g) (table_end T _ codes ok _)
  · exact ⟨fun x => congrArg (fun s => b64Bytes (T.2 (.name s x))) (toB64_b64Bytes _), table_body T _, fun _ _ _ _ => rfl⟩
def someTables : Both :=
  (fun z => (ν gfField etaMac z).support_nonempty.some, fun y => (Wire.Hash.ν y).support_nonempty.some)
theorem outside_any (O : Oracles) : ∃ C : Whole.Outside, C.O = O := by
  obtain ⟨e, h⟩ := isBits
  exact (outside_of h (table_runs someTables Whole.noPlan [] O) (table_defined someTables Whole.noPlan [] O)
    (str := fun _ _ _ _ _ => 255) (fun _ _ _ _ => (spec_ok _).2 ones_gives) fun _ _ _ _ => ones_pointed).imp fun _ x => x.2.1

theorem words_range {f : Flow} {n : ℕ} {l : List (Std.Array U64 4#usize)}
    (h : l.map (nats ·.val) = (List.range n).map fun k => Refine.Nunatak.wordsAt f (32 * k)) :
    l = (List.range n).map fun k => wordArr (elemAt f (32 * k)) := by
  have len : l.length = n := by simpa using congrArg List.length h
  refine List.ext_getElem (by simpa using len) fun j a b => Gf.gf_injective ?_
  rw [List.getElem_map, List.getElem_range, gf_wordArr]
  refine words_gf ?_
  have := congrArg (·[j]?) h
  simpa [a, len ▸ a] using this
variable (A : AmpleEngine) (kem : nunatak.Ext)
include A
theorem defined_made : @Defined (made kem) := by
  letI := made kem
  refine defined_of ((joins kem).2 A.plenty) (fun k s l n => ?_) (coinWords_made bodies kem) (fun s => ?_) (fun s g => ?_)
    (fun s x => ?_) (fun k x => returns_of (bodies.1.digest k x)) (fun x => returns_of (bodies.1.sid x))
    (fun s x => returns_of (bodies.1.padName s x)) fun s c k => returns_of (bodies.1.hedge s c k)
  · exact spec_mono (streams_sized bodies kem k s l n) fun _ g => ⟨_, g, fun ⟨i, e⟩ => by rw [e]; exact A.sized _ _ i _⟩
  · exact ⟨fun k => wordArr (elemAt (weightFlow (bytes s.val)) (32 * k)),
      fun n _ => spec_mono (bodies.2.2.1.weightWords s n) fun _ => words_range⟩
  · refine ⟨fun k => wordArr (elemAt (coinFlow (bytes s.val) (bytes g.val)) (32 * k)),
      fun n _ => spec_mono (bodies.2.2.1.oracleWords s g n) fun _ => words_range,
      spec_mono (bodies.2.2.1.head s g.to_slice) fun r x => ?_⟩
    rw [x, gf_wordArr, show g.to_slice.val = g.val by simp, Nat.mul_zero, elemAt]
  obtain ⟨m, w⟩ := A.points (bytes s.val) (bytes x.val) (bytes_length s)
  refine spec_mono (bodies.2.2.1.pointWords s x m w) fun r y => ?_
  have := code_large (gf r) (by rw [y.2]; exact (elem_node _ _).2 (by simpa using w.1))
  rwa [Gf.gfCode_gf] at this
omit A in
theorem records_eq (h : IsBits e) : kmacRecords e = recordsFrom e prf realOracles :=
  funext fun k => funext fun s => Prod.ext (design_eq h k s)
    (funext fun i => funext fun n => funext fun j => congrFun (input_eq k s (.pad i) n) j)
theorem served : Served kem := by
  refine ⟨defined_made A kem, fun e h tr p ok => ?_, fun e h => ?_⟩
  · let fin (i : Signer) (T : List B64 × List (Body gfField)) : Bytes × Bytes :=
      (labelOf "end" i, (transcriptBytes gfEnc p (levelCount p) (levelCount p) T).dropLast ++ [1])
    have t := answers_made bodies kem A tr ok fin
    refine ⟨realTable tr p fin, fun
        | .name s x => toB64 (Fips204.Keccak.sha3 64 (b64Bytes s ++ x))
        | .mac k i x => realOracles.mac (b32Bytes k) (labelOf "body" i) x,
      realOracles.mac, fun s x => Fips204.Keccak.sha3 64 (s ++ x), fun k s i n => prf k s (labelOf "pad" i) n, t, ?_⟩
    rintro I own common rfl a b
    refine ⟨?_, fun x => (b64Bytes_toB64 ?_).symm, fun _ _ _ => rfl,
      fun s i n j => (congrFun (input_eq common s (.pad i) n) j).symm⟩
    · exact @Serves.mk (made kem) _ I ⟨a ▸ seeded_made bodies kem joins A h own, b ▸ seeded_made bodies kem joins A h common,
        coinWords_made bodies kem⟩ t.1 (@Tabled.dealt (made kem) _ _ _ t _ _ _) (joins kem).1 bodies.1.padName
        (fun k s l m i x y => spec_mono (bodies.1.stream k s l m) fun _ g => by rw [x, y] at g; exact g)
        fun _ _ _ _ _ _ _ => b32Bytes_toB32 (by simp)
    · simp [Fips204.Keccak.sha3]
  · have : kmacRecords e = recordsFrom e sized realOracles := (records_eq h).trans (funext fun k => funext fun s =>
      Prod.ext (seed_sized k s).symm (funext fun i => funext fun n => funext fun j =>
        (congrFun (if_pos ⟨b32Bytes_length k, b64Bytes_length s⟩ : sized _ _ _ _ = _) _).symm))
    rw [this]
    exact outside_of h ((joins kem).2 A.plenty) (defined_made A kem) (streams_sized bodies kem) A.sized
omit A kem in
theorem engineServed : EngineServed := ⟨outside_any, fun A kem => served A kem⟩

end Refine.Nunatak.Engine
