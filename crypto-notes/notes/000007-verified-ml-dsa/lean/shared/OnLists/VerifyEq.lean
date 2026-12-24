import OnLists.DsaEq
import Forms.MlDsaLoops
import Standards.Fips204.Lemmas.Norm
/-! The verifier on arrays of integers, in the form in which proofs compute, and the verifier against Verify_internal. -/
namespace OnLists
open Standards Standards.Fips204 Sig.Encode
open Agree.MlDsa hiding zeta

def bitRev8 (m : Nat) : Nat := (List.range 8).foldl (fun r i => 2 * r + m / 2 ^ i % 2) 0
def zeta (m : Nat) : Int := 1753 ^ bitRev8 m % 8380417
/-- Algorithms 41 and 42, with one pass of the outer loop for each len. -/
def ntt (w : Array Int) : Array Int := [128, 64, 32, 16, 8, 4, 2, 1].foldl (init := w) fun w len => poly fun j =>
  let z := zeta (128 / len + j / (2 * len))
  if j % (2 * len) < len then w[j]! + z * w[j + len]! else w[j - len]! - z * w[j]!
def nttInv (w : Array Int) : Array Int :=
  let w := [1, 2, 4, 8, 16, 32, 64, 128].foldl (init := w) fun w len => poly fun j =>
    let z := -zeta (256 / len - 1 - j / (2 * len))
    if j % (2 * len) < len then w[j]! + w[j + len]! else z * (w[j - len]! - w[j]!)
  poly fun j => 8347681 * w[j]!

/-- The array holds the entries of f modulo q. -/
def Holds (w : Array Int) (f : Rq) : Prop := ∀ j, j < 256 → w[j]! mod q = entry f j

theorem poly_get (f : Nat → Int) {j : Nat} (hj : j < 256) : (poly f)[j]! = f j % 8380417 := by
  unfold poly
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_ofFn]
theorem holds_poly {g : Nat → Int} {f : Rq} (h : ∀ j (_ : j < 256), g j mod q = f[j]) : Holds (poly g) f := fun j hj => by
  rw [poly_get _ hj, ← val_cast, mod_val, entry_eq _ _ hj, h j hj]
theorem zeta_eq : ∀ m < 256, zeta m mod q = Agree.MlDsa.zeta m := by decide +kernel
theorem holds_foldl {f g} {lens : List Nat} (h : ∀ len ∈ lens, ∀ w v, Holds w v → Holds (f w len) (g v len)) {w v} (e : Holds w v) :
    Holds (lens.foldl f w) (lens.foldl g v) := by
  induction lens generalizing w v with
  | nil => exact e
  | cons l ls ih => exact ih (fun a m => h a (.tail _ m)) (h l (.head _) w v e)
theorem inside : ∀ len ∈ [1, 2, 4, 8, 16, 32, 64, 128], ∀ j < 256, 128 / len + j / (2 * len) < 256 ∧
    256 / len - 1 - j / (2 * len) < 256 ∧ (j % (2 * len) < len → j + len < 256) := by decide +kernel
attribute [local irreducible] poly zeta
theorem Holds.ntt {w f} (h : Holds w f) : Holds (ntt w) (NTT f) := by
  rw [NTT_eq]
  refine holds_foldl (fun len m w v e => holds_poly fun j hj => ?_) h
  obtain ⟨a, -, c⟩ := inside len (by simp at m ⊢; omega) j hj
  simp only [forward, layer, Vector.getElem_ofFn]
  split
  next p => rw [mod_add, mod_mul, zeta_eq _ a, e j hj, e _ (c p)]
  next => rw [mod_sub, mod_mul, zeta_eq _ a, e j hj, e _ (by omega)]
theorem Holds.nttInv {w f} (h : Holds w f) {j : Nat} (hj : j < 256) : (nttInv w)[j]! = (NTTinv f)[j].val := by
  have := holds_foldl (g := backward) (lens := [1, 2, 4, 8, 16, 32, 64, 128]) (f := fun w len => poly fun j =>
    if j % (2 * len) < len then w[j]! + w[j + len]! else -zeta (256 / len - 1 - j / (2 * len)) * (w[j - len]! - w[j]!))
    (fun len m w v e => holds_poly fun j hj => by
      obtain ⟨-, a, c⟩ := inside len m j hj
      simp only [backward, layer, Vector.getElem_ofFn]
      split
      next p => rw [mod_add, e j hj, e _ (c p)]
      next => rw [mod_mul, mod_neg, mod_sub, zeta_eq _ a, e j hj, e _ (by omega)]) h j hj
  rw [NTTinv_eq, OnLists.nttInv, poly_get _ hj, ← val_cast, mod_mul, this, Vector.getElem_map, entry_eq _ _ hj]; rfl

variable [P : ParameterSet]

theorem w1Approx_eq (A : List (List Nat)) (t z : Nat → Nat → Int) (c : Nat → Int) (h : Nat → Nat → Bool) {r j : Nat}
    (hr : r < k) (hj : j < 256) :
    cell 0 (w1Approx (.ofFn fun r => .ofFn fun s => .ofFn fun j => A[ℓ * r + s]![j.val]! mod q) (rows k t) (.ofFn (c ·)) (rows ℓ z) (rows k h)) r j =
      useHint γ₂ (h r j) (nttInv (poly fun j => ((List.range ℓ).map fun s => (A[ℓ * r + s]![j]! : Int) * (ntt (poly (z s)))[j]!).sum -
        (ntt (poly c))[j]! * (ntt (poly fun j => t r j * 2 ^ 13))[j]!))[j]! := by
  have n (g : Nat → Int) {j : Nat} (hj : j < 256) : (ntt (poly g))[j]! mod q = (NTT (R.cast (.ofFn (g ·))))[j] :=
    ((holds_poly fun j hj => by simp [getElem_cast]).ntt j hj).trans (entry_eq _ _ hj)
  simp only [cell_eq _ _ hr hj, w1Approx, UseHint.vec, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map, rows, ← useHint_set]
  refine congrArg _ (Holds.nttInv (holds_poly fun j hj => ?_) hj).symm
  simp only [mod_sub, mod_mul, n _ hj, Vector.getElem_sub, ScalarVectorNTT, MultiplyNTT, MatrixVectorNTT_eq, Fips204.cast, Fin.getElem_fin,
    Vector.getElem_ofFn, Vector.getElem_map, Vector.map_ofFn, Function.comp_def]
  refine congrArg (· - _) (foldl_finRange (fun u (w : Tq) => ((List.range u).map fun s =>
    (A[ℓ * r + s]![j]! : Int) * (ntt (poly (z s)))[j]!).sum mod q = w[j]) (by simp; rfl) fun s w e => ?_)
  simp only [List.range_succ, List.map_append, List.sum_append, mod_add, e, List.map_singleton, List.sum_singleton, mod_mul, n _ hj,
    AddNTT, Fin.getElem_fin, Vector.getElem_ofFn]

theorem short_iff (σ : List Nat) : ‖(sigDecode (fit _ σ)).2.1‖∞ < γ₁ - β ↔ ∀ l, l < ℓ → ∀ j, j < 256 → norm (sigZ σ l j) < γ₁ - β := by
  have e (i : Fin ℓ) (j : Fin 256) : norm (sigZ σ i j) = ‖(sigDecode (fit _ σ)).2.1[i][j]‖∞ := by
    have := sigDecode_small (fit _ σ) i j
    rw [norm_eq, sigZ, cell_eq _ _ i.isLt j.isLt, norm_int, modpm]
    simp only [Fin.getElem_fin] at *; split <;> omega
  simp only [norm_lt_iff _ bounds_pos.1, ← e]
  exact ⟨fun h l hl j hj => h ⟨l, hl⟩ ⟨j, hj⟩, fun h i j => h i i.isLt j j.isLt⟩

universe u
variable {m : Type → Type u} [Monad m] (H G : List Nat → Nat → m (List Nat))

/-- W is any function that gives the values of steps 9 and 10. -/
theorem verify_eq (n : Nat) (pk M σ : List Nat) (W : (Nat → Nat → Bool) → List (List Nat) → (Nat → Int) → Nat → Nat → Int)
    (hW : ∀ h A c r j, r < k → j < 256 → W h A c r j = useHint γ₂ (h r j) (nttInv (poly fun j =>
      ((List.range ℓ).map fun s => (A[ℓ * r + s]![j]! : Int) * (ntt (poly (sigZ σ s)))[j]!).sum - (ntt (poly c))[j]! *
        (ntt (poly fun j => simpleBitUnpack 10 ((pk.drop (32 + 320 * r)).take 320) j * 2 ^ 13))[j]!))[j]!)
    (S : Prop) [Decidable S] (hS : S ↔ ∀ l, l < ℓ → ∀ j, j < 256 → norm (sigZ σ l j) < γ₁ - β) :
    verify H G n pk M σ =
    if pk.length ≠ 32 + 32 * k * (bitlen (q - 1) - d) ∨ σ.length ≠ lam / 4 + ℓ * 32 * (1 + bitlen (γ₁ - 1)) + ω + k then pure (some false) else
    match sigH σ with
    | none => pure (some false)
    | some h => expandA G (nats (fit 32 pk).toList) >>= fun A => H pk 64 >>= fun tr => H (tr ++ M) 64 >>= fun μ =>
      sampleInBall H n (sigC σ) >>= fun c => if (∃ a ∈ A, a.length < 256) ∨ c.2 < 256 then pure none else
        H (μ ++ w1Encode (W h A c.1)) (lam / 4) >>= fun ct =>
          pure (some (decide (S ∧ sigC σ = ct))) := by
  unfold verify
  split
  · rfl
  simp only [sigH, sigC, hS.trans (short_iff σ).symm, (pkDecode_fit pk).1]
  cases (sigDecode (fit _ σ)).2.2 with
  | none => rfl
  | some h =>
    have e (A c) := w1Encode_congr fun r j hr hj => (hW (cell false h) A c r j hr hj).trans
      (w1Approx_eq A (fun r j => simpleBitUnpack 10 ((pk.drop (32 + 320 * r)).take 320) j) (sigZ σ) c (cell false h) hr hj).symm
    simp only [Option.map_some, e, ← (pkDecode_fit pk).2, sigZ, rows_cell, ← w1Encode_cell]

omit P in
theorem coeffs_range (t : Nat) (s : Nat → Byte) : coeffs ((List.range (3 * t)).map fun i => (s i).toNat) =
    ((List.range t).flatMap fun i => [CoeffFromThreeBytes (s (3 * i)) (s (3 * i + 1)) (s (3 * i + 2))].filterMap id).map (·.val) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have := ih fun i => s (i + 1 + 1 + 1)
    simp only [Nat.mul_succ, List.range_succ_eq_map, List.map_cons, List.map_map, coeffs, List.flatMap_cons,
      List.flatMap_map, Function.comp_def, Nat.succ_eq_add_one, this, BitVec.ofNat_toNat, BitVec.setWidth_eq, List.map_append]
    congr 1
    cases CoeffFromThreeBytes .. <;> rfl
variable [F : Fips202.Functions]
omit P in
theorem rej_sound (ρ : 𝔹 34) {a : List Nat} (e : a = (coeffs (nats (Fips204.G ρ.toList 1008).toList)).take 256) (h : ¬ a.length < 256) :
    RejNTTPoly ρ = some (.ofFn fun j => a[j.val]! mod q) := by
  rw [show nats _ = (List.range (3 * 336)).map fun i => (stream Fips204.G ρ i).toNat from
    List.ext_getElem (by simp) fun i _ _ => by simp [nats, getElem_G], coeffs_range] at e
  refine (RejNTTPoly_iff ..).2 ⟨336, ?_⟩
  change a = ((accepted (threeBytes ρ) 336).map (·.val)).take 256 at e
  generalize accepted .. = l at *
  subst e
  have : 256 ≤ l.length := by simp at h; omega
  rw [show Vector.toList _ = l.take 256 from List.ext_getElem (by simp [this]) fun i a _ => by
    have : i < 256 := by simpa using a
    simp [this, show i < l.length by omega, mod_val]]
  exact List.take_prefix ..
omit F in
theorem sibLoop_place (h : Bits) (l : Standards.Bytes) (i : Nat) (hi : i ≤ 256) (c : Nat → Int) :
    let s := sibLoop (h.getD · false) (nats l) i c
    s.2 ≤ 256 ∧ l.foldl (place h) (.ofFn (c ·), i) = (.ofFn (s.1 ·), s.2) := by
  induction l generalizing i c with
  | nil => exact ⟨hi, rfl⟩
  | cons b l ih =>
    simp only [nats, List.map_cons, sibLoop, List.foldl_cons, place]
    split
    · obtain rfl : i = 256 := by omega
      have := (ih 256 hi c).2
      refine ⟨hi, by rw [dif_neg (by omega), this]; cases l <;> simp [nats, sibLoop]⟩
    split
    · rw [dif_neg (by omega)]; exact ih i hi c
    · rw [dif_pos (by omega)]
      refine Eq.mp (congrArg (fun v : R => _ ∧ List.foldl _ (v, _) _ = _) ?_) (ih (i + 1) (by omega) _)
      ext1 n hn
      simp only [sibStep, Vector.getElem_ofFn, Vector.getElem_set, @eq_comm _ n]
      cases h.getD (i + τ - 256) false <;> rfl
omit F in
theorem sibLoop_congr {f g : Nat → Bool} (h : ∀ t < 64, f t = g t) (l i c) : sibLoop f l i c = sibLoop g l i c := by
  have := P.range.1
  fun_induction sibLoop f l i c <;> rw [sibLoop]
  next c => rw [if_pos c]
  next c d ih => rw [if_neg c, if_pos d, ih]
  next c d ih => rw [if_neg c, if_neg d, ih, h _ (by omega)]
attribute [local irreducible] Fips204.H Fips204.G
theorem ball_sound (ρ : 𝔹 (lam / 4)) {n : Nat} (h8 : 8 ≤ n) {s : List Nat} (e : s = nats (Fips204.H ρ.toList n).toList) :
    let c := sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8) (256 - τ) fun _ => 0
    ¬ c.2 < 256 → SampleInBall ρ = some (.ofFn (c.1 ·)) := by
  have := P.range.1
  have a (l i c) : sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8)) l i c =
      sibLoop ((BytesToBits (Fips204.H ρ.toList 8)).toList.getD · false) l i c := sibLoop_congr (fun t ht => by
    have : t / 8 < 8 := by omega
    rw [toList_BytesToBits, Agree.Keccak.getD_bits, e]
    simp [nats, this, show t / 8 < n by omega, getElem_H, BitVec.testBit_toNat]) ..
  have b : s.drop 8 = nats ((List.range (n - 8)).map fun t => stream Fips204.H ρ (8 + t)) :=
    e ▸ List.ext_getElem (by simp) fun i _ _ => by simp [nats, getElem_H]
  intro c hc
  obtain ⟨u, v⟩ := sibLoop_place (BytesToBits (Fips204.H ρ.toList 8)).toList
    ((List.range (n - 8)).map fun t => stream Fips204.H ρ (8 + t)) (256 - τ) (by omega) fun _ => 0
  rw [← b, ← a] at u v
  exact (SampleInBall_iff ..).2 ⟨n - 8, (congrArg (fun v : R => List.foldl _ (v, _) _) (by ext1; simp)).trans
    (v.trans (Prod.ext rfl (Nat.le_antisymm u (Nat.not_lt.1 hc))))⟩

/-- Gives x a says that the program x returns a when H and G on byte strings are answered by SHAKE256 and SHAKE128 of F. -/
structure Real (Gives : {α : Type} → m α → α → Prop) : Prop where
  pure {α} {a b : α} : Gives (pure a) b → b = a
  bind {α β} {x : m α} {f : α → m β} {b} : Gives (x >>= f) b → ∃ a, Gives x a ∧ Gives (f a) b
  H {x n y} : (∀ b ∈ x, b < 256) → Gives (H x n) y → y = nats (Fips204.H (bytes x) n).toList
  G {x n y} : (∀ b ∈ x, b < 256) → Gives (G x n) y → y = nats (Fips204.G (bytes x) n).toList

variable {H G} {Gives : {α : Type} → m α → α → Prop} (real : Real H G Gives)
include real

omit P in
theorem Real.mapM {α β : Type} {f : α → m β} {g : α → β} {l : List α} (h : ∀ a ∈ l, ∀ b, Gives (f a) b → b = g a) {y}
    (e : Gives (l.mapM f) y) : y = l.map g := by
  have (acc) (e' : Gives (List.mapM.loop f l acc) y) : y = acc.reverse ++ l.map g := by
    clear e
    induction l generalizing acc with
    | nil => simpa using real.pure e'
    | cons a l ih => obtain ⟨b, e1, e2⟩ := real.bind e'; simpa [h a (.head _) b e1] using ih (fun a m => h a (.tail _ m)) _ e2
  exact this [] e
theorem Real.expandA (ρ : 𝔹 32) {A} (e : Gives (expandA G (nats ρ.toList)) A) (h : ¬ ∃ a ∈ A, a.length < 256)
    (hk : k ≤ 256 ∧ ℓ ≤ 256) :
    ExpandA ρ = some (.ofFn fun r => .ofFn fun s => .ofFn fun j => A[ℓ * r + s]![j.val]! mod q) := by
  have e := real.mapM (g := fun n => (coeffs (nats (Fips204.G (bytes (nats ρ.toList ++ [n % ℓ, n / ℓ])) 1008).toList)).take 256)
    (fun n m b e => by
      obtain ⟨s, e1, e2⟩ := real.bind e
      have := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ List.mem_range.1 m)
      have := Nat.mod_lt n (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (List.mem_range.1 m)))
      rw [real.pure e2, real.G (List.forall_mem_append.2 ⟨nats_lt _, by simp; omega⟩) e1]) e
  refine (ExpandA_iff ..).2 fun r s => ?_
  have lt : ℓ * r + s < k * ℓ := by have := parts_lt r s; rwa [Nat.mul_comm] 
  have la : ℓ * r + s < A.length := by rw [e]; simpa using lt
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, getElem!_pos A (ℓ * r + s) la]
  refine rej_sound _ ?_ fun c => h ⟨_, List.getElem_mem _, c⟩
  simp only [e, List.getElem_map, List.getElem_range, bytes_append, bytes_nats, Vector.toList_append, toList_IntegerToBytes,
    Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt, Nat.mul_add_div (Nat.zero_lt_of_lt s.isLt), Nat.div_eq_of_lt s.isLt]
  simp [bytes]

/-- Where no stream runs out, the verifier returns what Verify_internal returns after the tests of length. -/
theorem Real.verify {n : Nat} (h8 : 8 ≤ n) (hk : k ≤ 256 ∧ ℓ ≤ 256) (pk M σ : Standards.Bytes) {b : Bool}
    (e : Gives (verify H G n (nats pk) (nats M) (nats σ)) (some b)) :
    LengthChecked (ML_DSA.Verify_internal · (bitsOfBytesLsb M)) pk σ = some b := by
  unfold OnLists.verify at e
  unfold LengthChecked
  simp only [length_nats] at e
  split at e
  next c => rw [dif_neg (by omega), real.pure e]
  next c =>
  rw [dif_pos (by omega)]
  obtain ⟨pk, rfl⟩ : ∃ v : PublicKey, pk = v.toList := ⟨⟨pk.toArray, by rw [List.size_toArray]; omega⟩, rfl⟩
  obtain ⟨σ, rfl⟩ : ∃ v : Signature, σ = v.toList := ⟨⟨σ.toArray, by rw [List.size_toArray]; omega⟩, rfl⟩
  have f {n} (v : 𝔹 n) (h) : first n v.toList h = v := by ext1; simp
  rw [f, f]
  simp only [fit_nats, ML_DSA.Verify_internal, ML_DSA.Verify_μ, Agree.MlDsa.bits_eq] at e ⊢
  cases hh : (sigDecode σ).2.2 with
  | none => rw [hh] at e; exact (real.pure e).symm
  | some h =>
    rw [hh] at e
    obtain ⟨A, eA, e⟩ := real.bind e
    obtain ⟨tr, et, e⟩ := real.bind e
    obtain ⟨μ, eμ, e⟩ := real.bind e
    obtain ⟨c, ec, e⟩ := real.bind e
    obtain ⟨s, es, ec⟩ := real.bind ec
    split at e
    · cases real.pure e
    next out =>
    obtain ⟨ct, ect, e⟩ := real.bind e
    have := real.H (nats_lt _) et; subst this
    have := real.H (List.forall_mem_append.2 ⟨nats_lt _, nats_lt _⟩) eμ; subst this
    have := real.H (List.forall_mem_append.2 ⟨nats_lt _, nats_lt _⟩) ect; subst this
    have := real.pure ec; subst this
    rw [real.expandA _ eA (fun c => out (.inl c)) hk, ball_sound _ h8 (by rw [real.H (nats_lt _) es, bytes_nats]) fun c => out (.inr c), real.pure e]
    simp only [bytes_append, bytes_nats, nats_inj, Vector.toList_inj, Vector.toList_append, w1Approx, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
end OnLists
