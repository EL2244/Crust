import Sylvanite.Proof.Math.Passwords.ToolsDefs
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Sample.Small
import Sylvanite.Proof.Math.Oracle.Hidden
/-! Uniform blocks and byte strings. -/
open ENNReal
namespace Sylvanite.Pw
open Final PMF

theorem first_length {n : ℕ} (h : n ≤ 136) (b : Block) : (first n b).length = n := by
  simp [first, h]

theorem card_bits (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr (BitVec.equivFin (m := n)).toEquiv, Fintype.card_fin]

theorem card_bytes (n : ℕ) : Fintype.card (List.Vector Byte n) = 2 ^ (8 * n) := by
  rw [card_vector, card_bits, pow_mul]

theorem card_block : Nat.card Block = 2 ^ (8 * 136) := by
  have h : Nat.card Word = 2 ^ 64 := by
    rw [Nat.card_congr (BitVec.equivFin (m := 64)).toEquiv, Nat.card_fin]
  rw [Nat.card_fun, h, Nat.card_fin, ← pow_mul]

/-- A block as its first `n` bytes and the others. -/
theorem exists_cut {n : ℕ} (h : n ≤ 136) : ∃ e : Block ≃ List.Vector Byte n × List.Vector Byte (136 - n),
    ∀ b, (e b).1.toList = first n b := by
  let f : Block → List.Vector Byte n × List.Vector Byte (136 - n) := fun b =>
    (⟨first n b, first_length h b⟩, ⟨(Hash.bytes (List.ofFn b)).drop n, by simp⟩)
  have hi : Function.Injective f := fun a b e => by
    have h1 : first n a = first n b := congrArg (·.1.1) e
    have h2 : (Hash.bytes (List.ofFn a)).drop n = (Hash.bytes (List.ofFn b)).drop n := congrArg (·.2.1) e
    refine List.ofFn_injective (Hash.bytes_injective ?_)
    rw [← List.take_append_drop n (Hash.bytes (List.ofFn a)), h2, ← first, h1, first, List.take_append_drop]
  have hc : Nat.card Block = Nat.card (List.Vector Byte n × List.Vector Byte (136 - n)) := by
    rw [card_block, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_bytes, card_bytes,
      ← pow_add, ← mul_add, Nat.add_sub_cancel' h]
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hi, hc⟩), fun _ => rfl⟩

theorem map_first {n : ℕ} (h : n ≤ 136) : (PMF.uniformOfFintype Block).map (first n) = bytes n := by
  obtain ⟨e, he⟩ := exists_cut h
  have : first n = List.Vector.toList ∘ Prod.fst ∘ e := funext fun b => (he b).symm
  rw [this, ← map_comp, ← map_comp, Sample.uniform_map_equiv, Sample.uniform_map_fst, bytes]

theorem pr_bytes (n : ℕ) (k : Bytes) : Pr (bytes n) (· = k) ≤ 1 / 2 ^ (8 * n) := by
  rw [bytes, Privacy.Pr_map]
  refine (Hidden.pr_unif_unique fun a b ha hb => List.Vector.toList_injective (ha.trans hb.symm)).trans_eq ?_
  rw [card_bytes, one_div]; norm_cast

theorem pr_first {n : ℕ} (h : n ≤ 136) (k : Bytes) :
    Pr (PMF.uniformOfFintype Block) (first n · = k) ≤ 1 / 2 ^ (8 * n) := by
  have := pr_bytes n k
  rwa [← map_first h, Privacy.Pr_map] at this

theorem mem_bytes {n : ℕ} {k : Bytes} : k ∈ (bytes n).support ↔ k.length = n := by
  simp only [bytes, support_map, support_uniformOfFintype, Set.top_eq_univ, Set.image_univ, Set.mem_range]
  exact ⟨by rintro ⟨v, rfl⟩; exact v.2, fun h => ⟨⟨k, h⟩, rfl⟩⟩

theorem xor_length (a b : Bytes) : (xor a b).length = min a.length b.length := by simp [xor]

theorem xor_xor {m a : Bytes} (h : a.length ≤ m.length) : xor m (xor m a) = a := by
  induction a generalizing m with
  | nil => simp [xor]
  | cons x a ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      have := ih (m := m) (by simpa using h)
      simp only [xor, List.zipWith_cons_cons] at this ⊢
      rw [this, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Adding `m`. -/
def xorV (m : Bytes) : Equiv.Perm (List.Vector Byte m.length) :=
  Function.Involutive.toPerm (fun v => ⟨xor m v.1, by simp [xor_length, v.2]⟩)
    fun v => Subtype.ext (xor_xor v.2.le)

/-- Adding a string to the first bytes permutes the blocks. -/
theorem exists_xorPerm {m : Bytes} (h : m.length ≤ 136) :
    ∃ e : Equiv.Perm Block, ∀ b, first m.length (e b) = xor m (first m.length b) := by
  obtain ⟨e, he⟩ := exists_cut h
  refine ⟨e.trans (((xorV m).prodCongr (Equiv.refl _)).trans e.symm), fun b => ?_⟩
  rw [← he, ← he, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

end Sylvanite.Pw
