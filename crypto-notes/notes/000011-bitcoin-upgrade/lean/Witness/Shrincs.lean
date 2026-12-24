import Proof.Shrincs.Eps
import Proof.Shrincs.Fips205
/-! Instances for SHRINCS: the trees of the specification, a pruned key, the figure for `2^27` keys, and values that
`shrincs.py` computes. -/
open ENNReal
namespace Upgrade.Shrincs
open ManyKeys Scheme
variable {n : ℕ}

theorem own_fxmssPath {tree} : ∀ m z i, z + m ≤ 255 → (∀ y < m, tree (fin _ (z + y + 1)) (fin _ (i / 2 ^ (y + 1))) = .node) →
    ∀ e ∈ fxmssPath m z i, (shrincs n tree).Own e.1
  | m + 1, z, i, h, k, _, .head _ => by
    have := k 0 (by omega)
    rw [show fin 256 (z + 0 + 1) = (fin 255 z).succ by simp [Fin.ext_iff]; omega, zero_add, pow_one] at this
    simp only [Key.Own, Tw.out, Build.dfn, this]; rfl
  | m + 1, z, i, h, k, e, .tail _ a => own_fxmssPath m (z + 1) (i / 2) (by omega) (fun y hy => by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', add_right_comm z 1 y]; exact k (y + 1) (by omega)) e a

theorem live_of {tree} (p : KF) (a : tree p.1.1.castSucc p.1.2 = .leaf)
    (b : ∀ y < 255 - p.1.1.val, tree (fin _ (p.1.1 + y + 1)) (fin _ (p.1.2 / 2 ^ (y + 1))) = .node) :
    (shrincs n tree).Live (.inr p) := by
  refine ⟨?_, own_fxmssPath _ _ _ (by omega) b⟩
  simp only [Key.Own, Tw.out, Build.dfn, a]
  exact dite_eq_left ⟨p.1.1.2, p.2⟩

/-- In a balanced tree, every position at the tree's depth signs. -/
theorem balanced_live (p : KF) : (shrincs n (fxmss 1 (255 - p.1.1))).Live (.inr p) :=
  live_of p (by simp [fxmss]) fun y hy => ite_eq_right (by simp; omega)

/-- In an unbalanced tree, index 1 signs at every level, and index 0 at the deepest. -/
theorem unbalanced_live (depth) (p : KF) (h : 255 - p.1.1.val ≤ depth ∧ p.1.2 = 1 ∨ 255 - p.1.1.val = depth ∧ p.1.2 = 0) :
    (shrincs n (fxmss 0 depth)).Live (.inr p) := by
  refine live_of p (ite_eq_left (by simp; tauto)) fun y hy => ite_eq_right ?_
  have : p.1.2.val / 2 ^ (y + 1) = 0 := Nat.div_eq_of_lt (lt_of_le_of_lt (b := 1)
    (by rcases h with h | h <;> simp [h.2]) (Nat.one_lt_two_pow (by omega)))
  rw [this]
  simp; omega

/-- A key that keeps 128 of the 512 one-time keys of each tree. -/
noncomputable abbrev pruned (n tries : ℕ) (tree : Fin 256 → Fin (2 ^ 64) → Place) (limit : ℕ) : Key Word := key n tries ⟨tree, keepFirst fun _ => 128, limit⟩

theorem pruned_usable {tries tree limit} : (pruned n tries tree limit).Usable 0 := by
  refine ⟨trivial, ?_, fun k hk => ?_⟩
  · rintro τ (rfl | ⟨j, h⟩)
    exacts [rfl, own_forsPlan _ _ _ _ _ h]
  · have : ∀ l t m z, ∀ e ∈ xmssPath l t m z 0, (pruned n tries tree limit).Own e.1 := fun l t m => by
      induction m with
      | zero => simp [xmssPath]
      | succ m ih =>
        rintro z e (_ | ⟨_, h⟩)
        exacts [by simp [Key.Own, Tw.out, Build.dfn, keepFirst], ih _ e h]
    have z : ∀ m l, ∀ k ∈ hypertree m l 0 0, k.2.2 = 0 := fun m => by
      induction m with
      | zero => simp [hypertree]
      | succ m ih => rintro l k (_ | ⟨_, h⟩); exacts [rfl, ih _ k h]
    obtain ⟨l, t, i⟩ := k
    obtain rfl : i = 0 := z 5 0 _ (by simpa [digestTree, digestPair] using hk)
    exact ⟨by simp [Key.Own, Tw.out, Build.dfn, keepFirst], this _ _ 9 0⟩
theorem pruned_unusable {tries tree limit} : ¬ (pruned n tries tree limit).Usable (fin _ (128 * 2 ^ 64)) := fun h => by
  cases (h.2.2 _ (.head _)).1

instance {tries tree limit} : Nonempty (pruned n tries tree limit).Draw := ⟨fun _ => ⟨0, pruned_usable⟩⟩

/-- For pruned keys the search costs `σ = 2^-128`. -/
theorem pruned_sigma {U} [Nonempty U] {tries tree limit} :
    sigma (fun _ : U => pruned n tries tree limit) = (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  rw [sigma, iSup_const, iSup_pos ⟨⟨_, pruned_usable⟩, _, pruned_unusable⟩, Fintype.card_fin]; norm_num

/-- For `2^27` keys, `ε` exceeds `2^-127` by less than one part in a hundred: 127.0 bits. -/
theorem eps_figure (tree : Fin (2 ^ 27) → _) : eps (fun u => shrincs n (tree u)) ≤ 2⁻¹ ^ 127 * (1 + 2⁻¹ ^ 7) := by
  refine (eps_le' tree).trans_eq ?_
  rw [Nat.card_fin, Nat.cast_pow, Nat.cast_ofNat, show 161 = 27 + (127 + 7) by rfl, pow_add, ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul, pow_add, mul_add, mul_one]

section
open Standards.Fips205 Reference
/-- The address of a tweak, in the 32 bytes of FIPS 205. -/
def Tw.bytes (τ : Tw) : Address := let (l, t, Y, x, y, z) := τ.address; Standards.Fips205.address l t Y x y z

/-- At the address of a tweak, the standard's hash functions read the table at that tweak. -/
theorem reads_address {tries} (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i) (s : 𝔹 16) (t k) (x y : Word)
    (f : ℕ → Word) :
    (∀ τ, (∃ l c j, τ = .wotsTwHash (l, t, k) c j) ∨ (∃ i, τ = .forsLeaf t k i) →
      (functions H).F s τ.bytes (string x) = string (H (.hash τ fun _ => x))) ∧
    (∀ τ, (∃ l z i, τ = .xmssTree l t z i) ∨ (∃ z i, τ = .forsTree t k z i) →
      (functions H).H s τ.bytes (string x ++ string y) = string (H (.hash τ fun j => if j.val = 0 then x else y))) ∧
    (∀ τ, (∃ l, τ = .wotsTwPk (l, t, k)) ∨ τ = .forsRoots t k → ∀ h,
      (functions H).T τ.ar s τ.bytes (Vector.ofFn fun j => string (f j)).flatten h = string (H (.hash τ (f ·)))) := by
  have pair : (fun j : Fin 2 => if j.val = 0 then x else y) = ![x, y] := by funext j; fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro _ (⟨l, c, j, rfl⟩ | ⟨i, rfl⟩)
    · exact (F_wots H s l t k c j x (by omega)).trans (by rw [fin_val, fin_val])
    · exact (F_fors H s t k i x (by omega)).trans (by rw [fin_val])
  · rintro _ (⟨l, z, i, rfl⟩ | ⟨z, i, rfl⟩)
    · exact (H_xmss H s l t (z + 1) i x y (by omega)).trans (by
        rw [xmssHash, Nat.add_sub_cancel, fin_val, fin_val, ← pair])
    · exact (H_fors H s t k (z + 1) i x y (by omega)).trans (by
        rw [forsHash, Nat.add_sub_cancel, fin_val, fin_val, ← pair])
  · rintro _ (⟨l, rfl⟩ | rfl) h
    · exact T_ends H s l t k f 35 h rfl
    · exact T_fors H s t k f h

/-- The same for the secrets of one-time and few-time keys. -/
theorem reads_secret {tries} (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i) (s : 𝔹 16) (l : Fin 5) (t : Tree)
    (k : Pair) (x : Word) (c : Fin 35) (i : Fin 81920) :
    (functions H).PRF s (string x) (address l t WOTS_PRF k c 0) = string (H (.prf x (.wotsTwPrf (l, t, k) c))) ∧
    (functions H).PRF s (string x) (address 0 t FORS_PRF k 0 i) = string (H (.prf x (.forsPrf t k i))) :=
  ⟨(PRF_wots H s l t k x c c.2).trans (by rw [fin_val]), (PRF_fors H s t k x i (by omega)).trans (by rw [forsSk, fin_val])⟩

/-- Algorithms 2, 3 and 4, the digits of Algorithm 7, the parts of a digest in Algorithm 19 and the message of Algorithm 22. -/
theorem standard_forms {tries} (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i) :
    letI := functions H
    (∀ ℓ (X : 𝔹 ℓ), fromBytes (ofStd X.toList) = toInt X) ∧ (∀ x ℓ, toBytes x ℓ = ofStd (toByte x ℓ).toList) ∧
    (∀ ℓ (X : 𝔹 ℓ) b out h (j : Fin out), base2b (toInt X) (8 * ℓ) b j = (base_2b X b out h)[j]) ∧
    (∀ y (c : Fin len), wotsTwIndex y c = (wots_msg (string y))[c]) ∧
    (∀ (d : Digest) h, let x := split (Standards.first _ (toByte d 32).toList h)
      (∀ j, leaf x.1 j = forsIndex d j) ∧ x.2.1.val = digestTree d ∧ x.2.2.val = digestPair d) ∧
    ∀ ctx M : Bytes, ctx.length ≤ 255 →
      encodeMessage ctx M = ofStd ((toByte 0 1).toList ++ (toByte ctx.length 1).toList) ++ ctx ++ M := by
  refine ⟨fun ℓ X => ?_, fun x ℓ => (ofStd_toByte x ℓ).symm, fun ℓ X b out h j => ?_, fun y c => (msg_eq H y c).symm,
    split_eq H, fun ctx M h => ?_⟩
  · rw [← toByte_toInt X, ofStd_toByte, from_to, toInt_toByte]
  · rw [Fin.getElem_fin, getElem_base_2b, Nat.shiftRight_eq_div_pow, mul_comm (j.val + 1), base2b]
  · simp [encodeMessage, toBytes, Fin.ext_iff]; omega
end

/-! Values from `shrincs.py`, for the SHA-256 hash of the letter d and its first half. -/
def traceDigest : Digest := fin _ 11159837076962333191061022530120819165602563890003519397264714176721379981540
theorem trace_digits : (List.range 35).map (wotsTwIndex (fin _ 32795813600165831120655421269653923345)) =
    [1, 8, 10, 12, 3, 14, 7, 3, 4, 3, 15, 0, 1, 6, 8, 9, 0, 12, 5, 1, 0, 14, 9, 3, 15, 9, 3, 5, 2, 6, 1, 1, 1, 2, 2] := by
  decide +kernel
theorem trace_fors : (List.range 10).map (forsIndex traceDigest) =
    [789, 12537, 22945, 32513, 36114, 41748, 51316, 62457, 67236, 79941] := by decide +kernel
theorem trace_key : (digestTree traceDigest, digestPair traceDigest) = (42479215939, 41) := by decide +kernel
theorem trace_sizes : [1, 8, 9, 64, 65, 255].map Reference.leafIndexSize = [1, 1, 2, 8, 8, 8] := by decide +kernel

end Upgrade.Shrincs
