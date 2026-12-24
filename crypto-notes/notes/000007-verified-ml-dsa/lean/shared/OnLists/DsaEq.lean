import OnLists.Dsa
import OnLists.BaseEq
import Standards.Fips204.Lemmas.Encoding
/-! Rounding and the encodings of ML-DSA in the form in which proofs compute. -/
namespace Sig.Encode
/-- Algorithm 20, inner loop: for j from 0 to 255, if h[i]_j ≠ 0 then y[Index] ← j; Index ← Index + 1. -/
def packRow (hi : Nat → Bool) (st : Bytes × Nat) : Bytes × Nat :=
  (List.range 256).foldl (fun st j => if hi j then (st.1.set st.2 j, st.2 + 1) else st) st
end Sig.Encode

namespace OnLists
open Standards Standards.Fips204 Sig.Encode
open Agree.MlDsa (val_cast)
unseal norm power2Round highBits lowBits makeHint useHint pkEncode w1Encode sigEncode sigC sigZ sigH

/-- r mod± α, in (-⌈α/2⌉, ⌊α/2⌋]. -/
def modpm (r α : Int) : Int := if r % α ≤ α / 2 then r % α else r % α - α
def decompose (γ r : Int) : Int × Int :=
  let rp := r % 8380417
  let r0 := modpm rp (2 * γ)
  if rp - r0 = 8380417 - 1 then (0, r0 - 1) else ((rp - r0) / (2 * γ), r0)

theorem modPM_eq (r : Int) (α : Nat) [NeZero α] : r mod± α = modpm r α := by
  have := Int.emod_nonneg r (b := α) (by simpa using NeZero.ne α)
  have e := val_mod r α
  simp only [modpm, modPM]
  generalize (r mod α).val = x at e
  by_cases c : r % α ≤ α / 2
  · rw [if_pos c, if_pos (by omega)]; omega
  · rw [if_neg c, if_neg (by omega)]; omega
theorem norm_eq (r : Int) : norm r = (modpm r 8380417).natAbs := by
  show ((r mod q).val mod± q).natAbs = _
  rw [modPM_eq, val_cast]; simp [modpm]
theorem power2Round_eq (r : Int) : power2Round r =
    ((r % 8380417 - modpm (r % 8380417) (2 ^ 13)) / 2 ^ 13, modpm (r % 8380417) (2 ^ 13)) := by
  simp only [power2Round, Power2Round, modPM_eq, val_cast, Int.emod_emod]; rfl
theorem decompose_eq {γ : Int} (h : γ = 95232 ∨ γ = 261888) (r : Int) : @Decompose (withGamma γ) (r mod q) = decompose γ r := by
  simp only [Decompose, modPM_eq, val_cast, Int.emod_emod]
  rcases h with rfl | rfl <;> rfl
theorem highBits_eq {γ : Int} (h : γ = 95232 ∨ γ = 261888) (r : Int) : highBits γ r = (decompose γ r).1 :=
  congrArg (·.1) (decompose_eq h r)
theorem lowBits_eq {γ : Int} (h : γ = 95232 ∨ γ = 261888) (r : Int) : lowBits γ r = (decompose γ r).2 :=
  congrArg (·.2) (decompose_eq h r)
theorem makeHint_eq (γ z r : Int) : makeHint γ z r = (highBits γ r != highBits γ (r + z)) := by
  simp only [makeHint, MakeHint, highBits, Agree.MlDsa.mod_add, bne, ne_eq, decide_not]; rfl
theorem useHint_eq {γ : Int} (hγ : γ = 95232 ∨ γ = 261888) (h : Bool) (r : Int) : useHint γ h r =
    if h ∧ lowBits γ r > 0 then (highBits γ r + 1) % ((8380417 - 1) / (2 * γ))
    else if h ∧ lowBits γ r ≤ 0 then (highBits γ r - 1) % ((8380417 - 1) / (2 * γ)) else highBits γ r := by
  have e (x : Int) (n : Nat) [NeZero n] : ((x mod n).val : Int) = x % n :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 (NeZero.ne _)))
  simp only [useHint, UseHint, e, lowBits, highBits, LowBits, HighBits]
  rcases hγ with rfl | rfl <;> rfl

variable [P : ParameterSet]

theorem useHint_set (h : Bool) (r : Z q) : useHint γ₂ h r.val = UseHint h r := by
  simp only [useHint, Agree.MlDsa.mod_val, UseHint, Decompose]
  obtain ⟨_, _, _, g, _, _, _, _, -, -, -, rfl | rfl, -⟩ := P <;> rfl

theorem pkEncode_eq {ρ : List Nat} (l : ρ.length = 32) (b : ∀ x ∈ ρ, x < 256) (t₁ : Nat → Nat → Nat) :
    pkEncode ρ t₁ = ρ ++ (List.range k).flatMap fun i => simpleBitPack 10 (t₁ i) := by
  simp only [pkEncode, Fips204.pkEncode, Vector.toList_cast, Vector.toList_append, nats_append, nats_fit l b]
  refine congrArg _ (nats_flatten _ fun i => ?_)
  exact nats_SimpleBitPack (by decide +kernel) fun j hj => by simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn]; omega
theorem w1Encode_eq (w₁ : Nat → Nat → Int) : w1Encode w₁ = (List.range k).flatMap fun i =>
    simpleBitPack (bitlen ((q - 1) / (2 * γ₂) - 1)) fun j => (w₁ i j).toNat % ((q - 1) / (2 * γ₂)) := by
  simp only [w1Encode, Fips204.w1Encode, Vector.toList_cast]
  refine nats_flatten _ fun i => nats_SimpleBitPack rfl fun j hj => ?_
  simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn, val_mod, Int.toNat_natCast, ← Int.natCast_emod]
theorem w1_congr {w w' h h'} (e : w = w') : nats (Fips204.w1Encode w h).toList = nats (Fips204.w1Encode w' h').toList := by subst e; rfl
theorem w1Encode_cell (w : Vector R k) (h) : w1Encode (cell 0 w) = nats (Fips204.w1Encode w h).toList := by
  refine w1_congr (rows_eq fun i j hi hj => ?_)
  have := h ⟨i, hi⟩ ⟨j, hj⟩
  have := Nat.pos_of_neZero ((q - 1) / (2 * γ₂))
  simp only [Fin.getElem_fin] at *
  rw [cell_eq _ _ hi hj, val_mod, Int.emod_eq_of_lt] <;> omega
theorem w1Encode_congr {a b : Nat → Nat → Int} (h : ∀ i j, i < k → j < 256 → a i j = b i j) : w1Encode a = w1Encode b :=
  w1_congr (rows_congr fun i j hi hj => by rw [h i j hi hj])

theorem ones_rows (h : Nat → Nat → Bool) :
    ones (rows k h) = ((List.range k).map fun i => ((List.range 256).filter (h i)).length).sum := by
  rw [ones, ← Vector.sum_toList, Vector.toList_map, Agree.MlDsa.range_eq k, List.map_map, Agree.MlDsa.toList_eq, List.map_map]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp, rows, Fin.getElem_fin, Vector.getElem_ofFn, ← Vector.count_toList, List.count_eq_length_filter]
  rw [show (Vector.ofFn fun j : Fin 256 => h i j).toList = (List.range 256).map (h i) from List.ext_getElem (by simp) (by simp),
    List.filter_map, List.length_map]
  exact congrArg (fun p => (List.filter p _).length) (funext fun j => by simp)

/-- Algorithm 20 is the recursion y over the rows. -/
theorem hintBitPack_eq (h : Nat → Nat → Bool) (hω) (y : Nat → List Nat × Nat) (h0 : y 0 = (.replicate (ω + k) 0, 0))
    (hs : ∀ i, y (i + 1) = ((packRow (h i) (y i)).1.set (ω + i) (packRow (h i) (y i)).2, (packRow (h i) (y i)).2)) :
    nats (HintBitPack (rows k h) hω).toList = (y k).1.map (· % 256) := by
  rw [Agree.MlDsa.toList_HintBitPack, ← nats_bytes_mod]
  refine congrArg (fun s : Standards.Bytes × Nat => nats s.1) (foldl_finRange (fun t s => s = (bytes (y t).1, (y t).2)) (by simp [h0, bytes]) ?_)
  rintro i _ rfl
  have : (List.finRange 256).foldl (fun (s : Standards.Bytes × Nat) j => if (rows k h)[i][j] then (s.1.set s.2 (.ofNat 8 j), s.2 + 1) else s)
      (bytes (y i).1, (y i).2) = (bytes (packRow (h i) (y i)).1, (packRow (h i) (y i)).2) := by
    rw [packRow, Agree.MlDsa.range_eq, List.foldl_map]
    exact List.foldl_hom (fun s : List Nat × Nat => (bytes s.1, s.2)) fun s j => by
      simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn]; split <;> simp [bytes]
  simp only [this, hs]; simp [bytes]

theorem two_γ₁ : 2 * γ₁ = 2 ^ bitlen (γ₁ - 1 + γ₁) := by rcases P.range.2.2.1 with h | h <;> rw [h] <;> decide +kernel
theorem sigEncode_eq {ct : List Nat} (l : ct.length = lam / 4) (b : ∀ x ∈ ct, x < 256) (z : Nat → Nat → Int) {h : Nat → Nat → Bool}
    (hω : ones (rows k h) ≤ ω) : sigEncode ct z h = ct ++ (((List.range ℓ).flatMap fun i =>
      bitPack (bitlen (γ₁ - 1 + γ₁)) γ₁ (z i)) ++ nats (HintBitPack (rows k h) hω).toList) := by
  simp only [sigEncode, dif_pos hω, Fips204.sigEncode, Vector.toList_cast, Vector.toList_append, nats_append, nats_fit l b, List.append_assoc]
  refine congrArg (ct ++ ·) (congrArg (· ++ _) (nats_flatten _ fun i => nats_BitPack (f := z i) rfl fun j hj => ?_))
  simp only [rows, Fin.getElem_fin, Vector.getElem_ofFn, two_γ₁]
  rw [show ∀ a b : Int, a - (a - b) = b by omega, Int.toNat_natCast, Nat.mod_mod]
theorem sigEncode_congr (ct : List Nat) {z z' : Nat → Nat → Int} {h h' : Nat → Nat → Bool}
    (ez : ∀ l j, l < ℓ → j < 256 → z l j = z' l j) (eh : ∀ i j, i < k → j < 256 → h i j = h' i j) :
    sigEncode ct z h = sigEncode ct z' h' := by
  have a := rows_congr eh
  have b : (rows ℓ fun i j => (γ₁ : Int) - (((γ₁ : Int) - z i j).toNat % (2 * γ₁) : Nat)) =
    rows ℓ fun i j => (γ₁ : Int) - (((γ₁ : Int) - z' i j).toNat % (2 * γ₁) : Nat) := rows_congr fun i j hi hj => by rw [ez i j hi hj]
  simp only [sigEncode, a, b]
theorem length_sigEncode (ct : List Nat) (z : Nat → Nat → Int) {h : Nat → Nat → Bool} (hω : ones (rows k h) ≤ ω) :
    (sigEncode ct z h).length = lam / 4 + ℓ * 32 * (1 + bitlen (γ₁ - 1)) + ω + k := by
  rw [sigEncode, dif_pos hω, length_nats, Vector.length_toList]
theorem sig_roundtrip {ct : List Nat} (l : ct.length = lam / 4) (b : ∀ x ∈ ct, x < 256) (z : Nat → Nat → Int) {h : Nat → Nat → Bool}
    (hω : ones (rows k h) ≤ ω) : sigC (sigEncode ct z h) = ct ∧
    (∀ i j, i < ℓ → j < 256 → (sigZ (sigEncode ct z h) i j = z i j ↔ (-γ₁ < z i j ∧ z i j ≤ γ₁))) ∧
    ∃ h', sigH (sigEncode ct z h) = some h' ∧ ∀ i j, i < k → j < 256 → h' i j = h i j := by
  simp only [sigC, sigZ, sigH, sigEncode, dif_pos hω, fit_nats, sigDecode_sigEncode, nats_fit l b, true_and]
  refine ⟨fun i j hi hj => ?_, _, rfl, fun i j => cell_rows _ _⟩
  rw [cell_rows _ _ hi hj]
  rcases P.range.2.2.1 with e | e <;> rw [e] <;> omega
theorem ones_sigH {σ : List Nat} {h : Nat → Nat → Bool} (e : sigH σ = some h) : ones (rows k h) ≤ ω := by
  obtain ⟨v, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨hz, -⟩ := sigEncode_sigDecode (σ := fit _ σ) (Prod.ext rfl (Prod.ext rfl e'))
  rw [rows_cell]; exact hz.2
theorem sig_canonical {σ : List Nat} (l : σ.length = lam / 4 + ℓ * 32 * (1 + bitlen (γ₁ - 1)) + ω + k) (b : ∀ x ∈ σ, x < 256)
    {h : Nat → Nat → Bool} (e : sigH σ = some h) : sigEncode (sigC σ) (sigZ σ) h = σ := by
  rw [sigEncode, dif_pos (ones_sigH e)]
  obtain ⟨v, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨hz, s⟩ := sigEncode_sigDecode (σ := fit _ σ) (Prod.ext rfl (Prod.ext rfl e'))
  have c {a a' z z' h h' p p'} (e1 : a = a') (e2 : z = z') (e3 : h = h') :
    Fips204.sigEncode a z h p = Fips204.sigEncode a' z' h' p' := by subst e1 e2 e3; rfl
  refine Eq.trans (congrArg (nats ·.toList) ((c (fit_nats _) ?_ (rows_cell ..)).trans s)) (nats_fit l b)
  · refine rows_eq fun i j hi hj => ?_
    have := hz.1 ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Fin.getElem_fin] at this
    rw [sigZ, cell_eq _ _ hi hj]
    generalize (sigDecode (fit _ σ)).2.1[i][j] = x at *
    rcases P.range.2.2.1 with e | e <;> rw [e] at this ⊢ <;> omega

theorem pkEncode_lt (ρ t₁) : ∀ b ∈ pkEncode ρ t₁, b < 256 := nats_lt _
theorem w1Encode_lt (w₁) : ∀ b ∈ w1Encode w₁, b < 256 := nats_lt _
theorem sigC_lt (σ) : ∀ b ∈ sigC σ, b < 256 := nats_lt _
theorem length_sigC (σ) : (sigC σ).length = lam / 4 := by rw [sigC, length_nats, Vector.length_toList]
theorem sigC_eq (σ : List Nat) : sigC σ = nats (fit (lam / 4) σ).toList := by
  rw [sigC, (Agree.MlDsa.sigDecode_eq _).1]
  exact congrArg _ (List.ext_getElem (by simp; omega) fun i _ _ => by simp [fit])
theorem sigC_take {σ : List Nat} (l : lam / 4 ≤ σ.length) (b : ∀ x ∈ σ.take (lam / 4), x < 256) : sigC σ = σ.take (lam / 4) := by
  rw [sigC_eq, toList_fit l, nats_bytes b]
theorem sigZ_eq (σ : List Nat) {i j : Nat} (hi : i < ℓ) (hj : j < 256) : let c := bitlen (γ₁ - 1 + γ₁)
    sigZ σ i j = bitUnpack c γ₁ (((σ.drop (lam / 4)).drop (i * (32 * c))).take (32 * c)) j := by
  have := @Agree.MlDsa.piece_le (32 * bitlen (γ₁ - 1 + γ₁)) _ ⟨i, hi⟩
  have := σ_length
  simp only [sigZ, cell_eq _ _ hi hj, (Agree.MlDsa.sigDecode_eq _).2.1, Vector.getElem_ofFn, bitUnpack, List.drop_drop] at *
  rw [field_fit (by omega), Nat.mul_comm i]
theorem sigH_eq (σ : List Nat) :
    sigH σ = (HintBitUnpack (fit _ (σ.drop (lam / 4 + ℓ * (32 * bitlen (γ₁ - 1 + γ₁)))))).map (cell false) := by
  obtain ⟨y, e, s⟩ := (Agree.MlDsa.sigDecode_eq (fit _ σ)).2.2
  rw [sigH, s]; congr 2
  ext1 i hi
  have := σ_length
  exact (Vector.getElem_toList (by simpa using hi)).symm.trans ((List.getElem_of_eq e _).trans (by simp [fit]))
theorem pkDecode_fit (pk : List Nat) : (pkDecode (fit _ pk)).1 = fit 32 pk ∧ (pkDecode (fit _ pk)).2 =
    rows k fun i j => (simpleBitUnpack 10 ((pk.drop (32 + 320 * i)).take 320) j : Int) := by
  obtain ⟨a, b⟩ := Agree.MlDsa.pkDecode_eq (fit _ pk)
  refine ⟨Vector.toList_inj.1 (a.trans (List.ext_getElem (by simp) fun i _ _ => by simp [fit])), b.trans (rows_eq fun i j hi hj => ?_).symm⟩
  simp only [Vector.getElem_ofFn]
  rw [field_fit (show _ ≤ 32 + 32 * k * (bitlen (q - 1) - d) from show 32 + 320 * i + 320 ≤ 32 + 32 * k * 10 by omega)]

omit P in
theorem coeffs_lt (s : List Nat) : ∀ v ∈ coeffs s, v < 8380417 := by
  fun_induction coeffs s with
  | case1 a b c s ih =>
    refine fun v m => (List.mem_append.1 m).elim (fun m => ?_) (ih v)
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m); exact z.isLt
  | case2 => nofun
omit P in
theorem coeffs_cons {b₀ b₁ b₂ : Nat} (h₀ : b₀ < 256) (h₁ : b₁ < 256) (s : List Nat) : coeffs (b₀ :: b₁ :: b₂ :: s) =
    if 65536 * (b₂ % 128) + 256 * b₁ + b₀ < 8380417 then (65536 * (b₂ % 128) + 256 * b₁ + b₀) :: coeffs s else coeffs s := by
  rw [coeffs]
  cases e : CoeffFromThreeBytes (.ofNat 8 b₀) (.ofNat 8 b₁) (.ofNat 8 b₂) with
  | some z =>
    have := (CoeffFromThreeBytes_eq_some ..).1 e
    have := z.isLt
    simp [natOfBytesLE, q] at *
    rw [if_pos (by omega)]; congr 1; omega
  | none =>
    rw [if_neg fun h => ?_]; rfl
    rw [(CoeffFromThreeBytes_eq_some _ _ _ ⟨_, h⟩).2 (by simp [natOfBytesLE]; omega)] at e; cases e
end OnLists
