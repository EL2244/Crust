import Refine.Nunatak.Statement.KeygenBodies
import Refine.Nunatak.Proof.Joins.Real
import Refine.Nunatak.Proof.FqBytes
/-! # The crate's bodies meet the laws of key generation -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Classical
open Fips204.Keccak (kmacXof256 cshake256 sha3)
open Mldsa (read)

def elevenOf (f : Flow) (m : ℕ) : FqE := fqOf fun c => (Rule.modq.kept f 0 (11 * m + c.val) : Fq)
theorem eleven_val {f : Flow} {m : ℕ} {c : Std.Array U32 11#usize} (h : nats c.val = eleven f 0 m) (i : ℕ) (hi : i < 11) :
    (c.val[i]!).val = Rule.modq.kept f 0 (11 * m + i) := by
  have l : i < c.val.length := by simpa using hi
  have := congrArg (·[i]?) h
  simp only [nats, eleven, List.getElem?_map, List.getElem?_eq_getElem l, Option.map_some, List.getElem?_ofFn, hi,
    _root_.dite_true, Option.some.injEq] at this
  rw [getElem!_pos c.val i l, this]
theorem eleven_fq {f : Flow} {m : ℕ} {c : Std.Array U32 11#usize} (h : nats c.val = eleven f 0 m)
    (s : Rule.modq.Serves f 0 (11 * (m + 1))) : Canonical c ∧ fq c = elevenOf f m :=
  ⟨fun i hi => by rw [eleven_val h i hi]; exact s.lt (by omega),
    congrArg fqOf (funext fun i => by rw [eleven_val h i i.isLt])⟩
theorem point_unique {f : Flow} {a b : ℕ} (x : ResiduePoint f 0 a) (y : ResiduePoint f 0 b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  exacts [absurd (y.2.2 a h) x.2.1, h, absurd (x.2.2 b h) y.2.1]
theorem serves_one (R : Rule) (h : ∀ i, R.value (fun _ => 1) i < R.bound) (i n) : R.Serves (fun _ => 1) i n := fun _ _ => ⟨0, h _⟩
theorem modq_one (i n) : Rule.modq.Serves (fun _ => 1) i n := serves_one _ (fun _ => (by decide : 1 + 256 * 1 + 65536 * (1 % 128) < q)) i n
theorem digit_one (i n) : digitRule.Serves (fun _ => 1) i n := serves_one _ (fun _ => (by decide : (1 + 256 * 1) &&& 3 < 3)) i n
theorem keygenJoins : KeygenJoins := fun A kem pk en de K => by
  obtain ⟨k₁, k₂, k₃, k₄⟩ := K
  letI := made kem
  let at' (s x : Bytes) : ℕ := if h : ∃ m, ResiduePoint (coinFlow s x) 0 m then h.choose else 0
  refine ⟨⟨Engine.sized, sha3 64, Engine.realDigest, realOracles.mac, fun s g => elevenOf (coinFlow s g),
    fun s g => read (coinFlow s g) 0 32, fun s x => elevenOf (coinFlow s x) (at' s x),
    fun seed clock k => read (cshake256 (ascii "nunatak/hedge")
      (seed ++ le 8 clock ++ read (flow "nonce-hedge" k (List.replicate 64 0) 0) 0 32)) 0 32,
    fun own ek => read (cshake256 (ascii "nunatak/kem-coins") (own ++ ek)) 0 32, pk, en, de⟩, ?_,
    fun k s a b => funext fun _ => funext fun _ => if_pos ⟨a, b⟩, rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun s x m h => congrArg (elevenOf _) ((dif_pos ⟨m, h⟩ : at' s x = _).trans (point_unique (Exists.choose_spec ⟨m, h⟩) h)),
    fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  refine { stream := Engine.streams_sized bodies kem, sha := bodies.1.sid, digest := bodies.1.digest, mac := (joins kem).1
           weights := fun s g n hn => ?_, head := bodies.2.2.1.head, point := fun s x => ?_, hedge := bodies.1.hedge
           coins := bodies.1.coins, sizes := k₁, publicKey := k₂, encaps := k₃, decaps := k₄
           belowQ := fun s f i g F => ?_, below := fun s f i g F => ?_, plenty := fun k s n m => ?_ }
  · have S := (A.coins (bytes s.val) (bytes g.val) (Engine.bytes_length s)).2 (Engine.bytes_length g)
    refine spec_mono (bodies.2.2.1.oracleResidues s g n (S.mono (by omega))) fun v h => ?_
    have len : v.val.length = n.val := by simpa using congrArg List.length h
    refine ⟨len, fun j hj => eleven_fq ?_ (S.mono (by omega))⟩
    have := congrArg (·[j]?) h
    simpa [hj, len ▸ hj] using this
  · have F := (A.coins (bytes s.val) (bytes x.val) (Engine.bytes_length s)).1
    have e : at' (bytes s.val) (bytes x.val) = F.choose := dif_pos F
    refine spec_mono (bodies.2.2.1.pointResidues s x _ F.choose_spec) fun c h => ?_
    have v := eleven_fq h F.choose_spec.1
    refine ⟨v.1, v.2.trans (congrArg (elevenOf _) e.symm), fun y => F.choose_spec.2.1 ?_⟩
    obtain ⟨a, b⟩ := (Eleven.node_iff c v.1).1 ((Eleven.isNode_iff _).2 y)
    have l : c.val.length = 11 := by simp
    rw [← h]
    refine ⟨fun z hz => ?_, by rwa [nats, getElem!_pos _ 0 (by simp), List.getElem_map, ← getElem!_pos c.val 0]⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have hj' : j + 1 < 11 := by simp [nats] at hj; omega
    simp only [nats, List.getElem_tail, List.getElem_map]
    rw [← getElem!_pos c.val (j + 1)]
    exact a _ (by omega) hj'
  · have := (bodies.2.1 s f i g).belowQ
    rwa [if_pos F] at this
  · have := (bodies.2.1 s f i g).below 3#u32 3#u32
    exact (if_pos F).mp this
  · by_cases h : k.length = 32 ∧ s.length = 64
    · simp only [Engine.sized, if_pos h, Engine.prf_mod k s _ n]
      exact A.keys k s _ (Nat.mod_lt _ (by norm_num)) h.1 h.2 m
    · simp only [Engine.sized, if_neg h]
      exact ⟨digit_one _ _, fun _ _ => modq_one _ _⟩

end Refine.Nunatak.Keygen
