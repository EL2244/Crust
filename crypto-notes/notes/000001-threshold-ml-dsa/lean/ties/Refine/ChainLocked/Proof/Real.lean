import Refine.ChainLocked.Proof.Base
import Refine.Chain.Proof.Real
import Refine.Freshet.Witness.Calls.Bodies
import Refine.Nilas.Proof.Bodies
/-! # The crate's own hashes meet the laws, and vote keys that meet their laws exist -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Chain (dig SignedBy chunk encodeList bitmap)
open Refine.Freshet.Code (slice)

/-- A call that returns on each size and string is a function of the number and the bytes. -/
theorem tabulate {α β : Type} (f : Usize → Slice U8 → Result α) {P : Usize → α → Prop} {A : Usize → Prop} [Inhabited α]
    (h : ∀ n x, A n → f n x ⦃ P n ⦄) (g : α → Option β) :
    ∃ F : ℕ → Bytes → Option β, ∀ n x, A n → f n x ⦃ r => g r = F n.val (bytesOf x) ∧ P n r ⦄ := by
  choose! v ev hv using fun n x a => spec_imp_exists (h n x a)
  refine ⟨fun k b => if c : ∃ p : Usize × Slice U8, p.1.val = k ∧ bytesOf p.2 = b then g (v c.choose.1 c.choose.2) else none,
    fun n x a => ?_⟩
  have c : ∃ p : Usize × Slice U8, p.1.val = n.val ∧ bytesOf p.2 = bytesOf x := ⟨(n, x), rfl, rfl⟩
  rw [ev n x a, spec_ok]
  dsimp only
  rw [dif_pos c, UScalar.eq_of_val_eq c.choose_spec.1, Slice.ext _ _ (bytes_injective c.choose_spec.2)]
  exact ⟨rfl, hv n x a⟩

theorem same_real (rnd) {O : Refine.Freshet.Spec.Oracles} (real : Refine.Nilas.IsReal O.toRange.toOracles) (pk m σ : Bytes) :
    (Refine.Chain.screened rnd).verify pk (0 :: 0 :: m) σ = O.verify 65 pk (_root_.Nilas.formatted [] m) σ := by
  rw [Bool.eq_iff_iff, show O.verify 65 pk _ σ = true ↔ _ from real.verify .MlDsa65 pk _ σ, ← Refine.Nilas.formatted_eq]
  simp [Refine.Chain.screened, _root_.Consensus.standard, _root_.Consensus.unformat, Refine.Mldsa.par, Fips204.verify]
theorem realCalls : Real := by
  intro hw hq rnd K Q frame shape hK h S
  obtain ⟨O, real, -, run⟩ := Refine.Freshet.joins hq K Q hK
  obtain ⟨F, hF⟩ := tabulate frame (P := fun _ _ => True) (A := fun n => 1 ≤ n.val ∧ n.val < 2 ^ 32) (fun n x a => (h n x a.1 a.2).1) (·.map ownedOf)
  obtain ⟨G, hG⟩ := tabulate shape (P := fun n r => ∀ y ∈ r, y.signers.val.length ≤ n.val) (A := fun n => 1 ≤ n.val ∧ n.val < 2 ^ 32)
    (fun n x a => (h n x a.1 a.2).2) (·.map cutOf)
  refine ⟨O, ⟨F, G⟩, ⟨hw, (Refine.Chain.real_primitives rnd).1, run, fun n x a b => spec_mono (hF n x ⟨a, b⟩) fun _ h => h.1,
    fun n x a b => hG n x ⟨a, b⟩, fun l x h0 hl => ?_⟩, real, same_real rnd real⟩
  exact spec_mono (Refine.Chain.hash_labelled_spec l x hl h0) fun r hr => Subtype.ext (hr.trans (List.Vector.toList_ofFn _).symm)

theorem slice_bytes {b : Bytes} (h : b.length < 2 ^ 32) : bytesOf (slice b) = b ∧ (slice b).val.length = b.length := by
  have := usize_big
  rw [slice, dif_pos (by omega)]
  simp [bytesOf]

theorem quorumList_length {n : ℕ} {l : List (Option (Slice U8))} (h : Places n l) (hn : n ≤ 1024) :
    ∀ y ∈ quorumList (sigs l), y.length < 2 ^ 32 := by
  intro y hy
  unfold quorumList at hy
  dsimp only at hy
  split at hy
  swap
  · cases hy
  obtain rfl := Option.some.inj hy
  set c := ((sigs l).zipIdx.filterMap fun x => x.1.map (x.2, ·)).take (_root_.Consensus.quorum (sigs l).length)
  have ln : (sigs l).length = n := by simp [sigs, h.1]
  have lc : c.length ≤ n := (List.length_take_le ..).trans (ln ▸ Nat.sub_le _ _)
  have each : ∀ x ∈ c, x.2.length = 3309 := fun x hx => by
    obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 (List.mem_of_mem_take hx)
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨o, ho, eo⟩ := List.mem_map.1 (hσ ▸ List.fst_mem_of_mem_zipIdx hz)
    obtain ⟨s, rfl, rfl⟩ := Option.map_eq_some_iff.1 eo
    simpa using h.2 s ho
  have sum : (c.flatMap (·.2)).length = 3309 * c.length := by
    rw [List.length_flatMap, List.map_congr_left each]; simp [Nat.mul_comm]
  simp only [encodeList, List.length_append, sum, ln, be_eq, Refine.Freshet.be_length, bitmap, List.length_ofFn]
  omega

theorem keysExist : KeysExist := fun S K d sign hK hs =>
  ⟨⟨⟨fun _ m body σ => ok (decide (SignedBy S K d (bytesOf body) m.val (bytesOf σ))), fun _ body => ok ((sign (bytesOf body)).map slice),
      fun _ l => ok ((quorumList (sigs l.val)).map slice)⟩,
    ⟨fun _ _ _ _ _ => (spec_ok _).2 (by simp), fun body _ => (spec_ok _).2 (by
      rcases e : sign (bytesOf body) with _ | σ
      · simp
      · have l := hs _ σ e
        have := slice_bytes (b := σ) (by omega)
        simp [this, l]), fun l hl => (spec_ok _).2 (by
      rcases e : quorumList (sigs l.val) with _ | y
      · rfl
      · simp [(slice_bytes (quorumList_length hl hK y e)).1])⟩⟩,
  ⟨⟨fun _ body l => ok (decide (Signs S K d (bytesOf body) (_root_.Consensus.quorum K.length) (bytesOf l))),
      fun _ body c l => ok (decide (Signs S K d (bytesOf body) c.val (bytesOf l))),
      fun _ who bodies l => ok (decide (∀ j < who.val.length,
        SignedBy S K d (owned bodies.val)[j]! (nats who.val)[j]! (chunk K.length j (bytesOf l))))⟩,
    ⟨fun _ _ _ => (spec_ok _).2 (by simp), fun _ _ _ _ => (spec_ok _).2 (by simp), fun _ _ _ _ _ _ _ => (spec_ok _).2 decide_eq_true_iff⟩⟩⟩

end Refine.ChainLocked
