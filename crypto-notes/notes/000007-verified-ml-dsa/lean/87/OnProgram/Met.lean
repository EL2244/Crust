import OnProgram.Fips
import Signer.View
/-! Under the oracle still, key generation gives a key, the first attempt of signing is accepted, and the verifier tells signatures apart. -/
namespace MlDsa.PPf
open Lean.Grind Sig Sig.NP Sig.Polys Sig.Encode MlDsa.Pm MlDsa.Orc MlDsa.Lang MlDsa.Pf Classical
open MlDsa.Signer.Spec (Short Pass secret packed unpacked rows flat cent high failZ failR hint hintOk pkOf skOf)
open MlDsa.Signer (still)
open Problems (tab polysQ)
open Rounding (power2Round highBits lowBits makeHint modpm)
attribute [local instance] Semiring.natCast Ring.intCast

theorem still_stream (d : Dom) (x : Bytes) (n : Nat) : stream still d x n = .replicate n (if d = .shake128 then 0 else 136) := by
  refine List.eq_replicate_iff.2 ⟨length_stream .., fun b hb => ?_⟩
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hb)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
  unfold still; dsimp only; split <;> rfl
theorem still_128 (x : Bytes) (n : Nat) : stream still .shake128 x n = .replicate n 0 := still_stream ..
theorem still_256 (x : Bytes) (n : Nat) : stream still .shake256 x n = .replicate n 136 := still_stream ..
section
variable {O : Oracle} (h : ∀ x n, stream O .shake128 x n = .replicate n 0) (ρ : Bytes)
include h
theorem zero_rows : rowsA O ρ = tab 56 fun _ => .replicate 256 0 := by
  unfold rowsA; simp only [h]; decide +kernel
theorem zero_full : ¬ Short (rowsA O ρ) := by
  rw [zero_rows h]; unfold Short; decide +kernel
theorem zero_mat (v : Nat → Rq) (i : Nat) : matVec (matA O ρ) v i = 0 := by
  refine sumTo_eq_zero fun l _ => ?_
  have z : ∀ n k, ((tab 56 fun _ => List.replicate 256 0).getD n []).getD k 0 = 0 := fun n k => by
    rw [List.getD_eq_getElem?_getD (l := tab ..)]
    cases e : (tab 56 fun _ => List.replicate 256 0)[n]? with
    | none => rfl
    | some a =>
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
      rw [Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  rw [matA_eq, zero_rows h, Fips.matrix, unhat_of (a := 0) fun k _ => by
    rw [z, hat, (isHom_slot (ψ := Codec.ζ) Codec.ζ_pow_256 _).map_zero]; rfl]
  exact Semiring.zero_mul _
end
theorem still_ball (ct : Bytes) : 256 ≤ (ballO still ct).2 := by
  unfold ballO; simp only [still_256]; decide +kernel
theorem mem_chunks (c : Nat) : ∀ (n j : Nat) (l : List Nat), j < n → (l.drop (j * c)).take c ∈ chunks c n l
  | n + 1, 0, l, _ => by simp [Encode.chunks]
  | n + 1, j + 1, l, h => by
    rw [Encode.chunks, Nat.succ_mul, Nat.add_comm, ← List.drop_drop]; exact List.mem_cons_of_mem _ (mem_chunks c n j _ (by omega))
theorem still_mask (ρ : Bytes) (κ : Nat) {l j : Nat} (hl : l < 7) (hj : j < 256) :
    ∃ y : Int, y.natAbs ≤ 100000 ∧ coef (polysQ (maskO still ρ κ) l) j = y % 8380417 := by
  have : ∀ j < 256, (bitUnpack 20 524288 (.replicate 640 136) j).natAbs ≤ 100000 := fun j hj =>
    (by decide +kernel : ∀ x ∈ chunks 20 256 (bytesToBits (.replicate 640 136)), ((524288 : Int) - bitsToInt x).natAbs ≤ 100000) _ (mem_chunks _ _ _ _ hj)
  exact ⟨_, this j hj, by rw [← rowY_eq still ρ κ hl, coef_ofInts _ hj, rowY, still_256]⟩

attribute [local irreducible] stream maskO matA sib toq matVec ballO polysQ
/-- With A = 0 and short y, an attempt on short s and t₀ is accepted. -/
theorem accepts_of (O : Oracle) (A : Problems.Mat) (μ ρ : Bytes) (κ : Nat) (hA : ∀ v i, matVec A v i = 0) (hb : ∀ ct, 256 ≤ (ballO O ct).2)
    (hy : ∀ l j, l < 7 → j < 256 → ∃ y : Int, y.natAbs ≤ 100000 ∧ coef (polysQ (maskO O ρ κ) l) j = y % 8380417) {s t s' t' : Nat → Int} (hs : ∀ n, -2 ≤ s n ∧ s n ≤ 2) (ht : ∀ n, -2 ≤ t n ∧ t n ≤ 2)
    (es : ∀ i, i < 15 → polysQ s' i = polysQ s i) (et : ∀ i, i < 8 → polysQ t' i = polysQ t i) :
    (passO O A s' t' μ ρ κ).accepts = true ∧ ∀ i j, i < 8 → j < 256 → (passO O A s' t' μ ρ κ).h i j = false := by
  unfold Pass.accepts passO
  dsimp only
  generalize stream O .shake256 (μ ++ _) 64 = ct
  have a := small_product O ct hs
  have b := small_product O ct ht
  have r (i j) (hi : i < 8) : (Rounding.norm (coef (matVec A (polysQ (maskO O ρ κ)) i - toq (sib O ct) * polysQ s' (7 + i)) j) : Int) ≤ 120 := by
    have := a (7 + i) j
    rw [hA, es _ (by omega), coef_sub, coef_zero]
    simp only [Rounding.norm_eq, modpm] at this ⊢
    split at this <;> split <;> omega
  generalize hR : (fun i => matVec A (polysQ (maskO O ρ κ)) i - toq (sib O ct) * polysQ s' (7 + i)) = R
  replace r : ∀ i j, i < 8 → (Rounding.norm (coef (R i) j) : Int) ≤ 120 := fun i j hi => by rw [← hR]; exact r i j hi
  clear hR
  have low : ∀ x : Int, (Rounding.norm x : Int) ≤ 240 → highBits 261888 x = 0 := fun x h => by
    simp only [Rounding.norm_eq, modpm] at h
    simp only [Rounding.high_eq, Rounding.decompose, modpm]
    split at h <;> split <;> split <;> dsimp only <;> omega
  have z : ∀ i j, i < 8 → j < 256 → hint (fun i => toq (sib O ct) * polysQ t' i) R i j = false := fun i j hi _ => by
    have := b i j
    have := r i j hi
    rw [hint, Rounding.makeHint_eq, et i hi, low, low]
    · rfl
    all_goals
      simp only [Rounding.norm_eq, modpm] at *
      repeat' split at this
      all_goals split <;> omega
  refine ⟨?_, z⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨hb ct, Bool.eq_false_iff.2 fun h => ?_⟩, Bool.eq_false_iff.2 fun h => ?_⟩, fun n hn => ?_, ?_⟩
  · obtain ⟨n, hn, h⟩ := (or_tab ..).1 h
    obtain ⟨y, y1, y2⟩ := hy (n / 256) (n % 256) (by omega) (by omega)
    have := a (n / 256) (n % 256)
    rw [cent, flat, coef_add, y2, es _ (by omega)] at h
    simp only [Rounding.norm_eq, modpm] at this
    unfold Sig.cmod at h
    split at this <;> split at h <;> omega
  · obtain ⟨n, hn, h⟩ := (or_tab ..).1 h
    have := r (n / 256) (n % 256) (by omega)
    simp only [flat, Rounding.low_eq, Rounding.decompose, modpm] at h
    simp only [Rounding.norm_eq, modpm] at this
    split at this <;> split at h <;> split at h <;> dsimp only at h <;> omega
  · have := b (n / 256) (n % 256)
    rw [cent, flat, et _ (by omega)]
    simp only [Rounding.norm_eq, modpm] at this
    unfold Sig.cmod
    split at this <;> split <;> omega
  · rw [Sig.Encode.weight_to, weightTo_congr (h' := fun _ _ => false) 8 z]
    decide +kernel
attribute [local irreducible] Fips.keyGen packed unpacked Problems.abar streamsS secret flat Fips.halves rowsA pkOf skOf
/-- The parts of a key. -/
theorem key_parts {O : Oracle} {ξ pk sk : Bytes} (h : Gives O (Fips.keyGen ξ) (some (pk, sk))) : ∃ ρ K tr s, ρ.length = 32 ∧ K.length = 32 ∧
    tr.length = 64 ∧ IsBytes (ρ ++ K ++ tr) ∧ (∀ n, -2 ≤ s n ∧ s n ≤ 2) ∧ pk = pkOf ρ (flat (Problems.abar (matA O ρ) (polysQ s))) ∧
    sk = skOf ρ K tr s (flat (Problems.abar (matA O ρ) (polysQ s))) := by
  have e := h.unique (gives_keyGen O ξ)
  unfold keyO at e
  dsimp only at e
  have lx : (stream O .shake256 (ξ ++ [8, 7]) 128).length = 128 := length_stream ..
  have bx := stream_lt O .shake256 (ξ ++ [8, 7]) 128
  generalize stream O .shake256 (ξ ++ [8, 7]) 128 = x at e lx bx
  split at e
  · cases e
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
  refine ⟨_, _, _, _, by rw [List.length_take]; omega, by rw [List.length_drop]; omega, length_stream .., fun b hb => ?_,
    fun n => by unfold secret; exact halves_range .., e1, e1 ▸ e2⟩
  simp only [List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · exact bx b (List.mem_of_mem_take hb)
  · exact bx b (List.mem_of_mem_drop hb)
  · exact stream_lt _ _ _ _ b hb
section
variable {ρ K tr : Bytes} {s t : Nat → Int} (hρ : ρ.length = 32) (hK : K.length = 32) (ht : tr.length = 64)
include hρ
theorem sk_rho : (skOf ρ K tr s t).take 32 = ρ := by
  rw [skOf, List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' hρ]
theorem pk_rho (b : IsBytes ρ) : (pkOf ρ t).take 32 = ρ := by rw [pkOf, Codec.pkEncode_eq hρ b]; exact List.take_left' hρ
include hK ht
theorem sk_s (hs : ∀ n, -2 ≤ s n ∧ s n ≤ 2) (i : Nat) (hi : i < 15) : polysQ (unpacked 3 2 (skOf ρ K tr s t) 128) i = polysQ s i := by
  unfold polysQ
  refine ofInts_congr fun j hj => ?_
  have := hs (256 * i + j)
  rw [skOf, List.append_assoc, unpacked_packed _ (by simp only [List.length_append]; omega) hi hj (by omega)]
theorem sk_t {i j : Nat} (hi : i < 8) (hj : j < 256) :
    unpacked 13 4096 (skOf ρ K tr s t) 1568 (256 * i + j) = (power2Round (t (256 * i + j))).2 := by
  have a := Rounding.power2Round_spec (t (256 * i + j))
  have u := unpacked_packed (c := 13) (n := 8) (o := 1568) (b := 4096) (v := fun n => (power2Round (t n)).2)
    (pre := ρ ++ K ++ tr ++ packed 3 2 15 s) [] (by simp only [List.length_append, length_packed]; omega) hi hj (by omega)
  rw [List.append_nil] at u; unfold skOf; exact u
end
/-- Generated keys fit. -/
theorem key_fits {O : Oracle} {ξ pk sk : Bytes} (h : Gives O (Fips.keyGen ξ) (some (pk, sk))) : sk.length = 4896 ∧ IsBytes sk := by
  obtain ⟨ρ, K, tr, s, a, b, c, d, -, -, rfl⟩ := key_parts h
  have p : ∀ c b n v, IsBytes (packed c b n v) := fun c b n v x hx => by
    rw [packed, Fips.bitPack_eq] at hx
    obtain ⟨i, -, h⟩ := List.mem_flatMap.1 hx
    exact bitsToBytes_lt _ (bits_flatMap _ _ _) x h
  refine ⟨by simp only [skOf, List.length_append, length_packed]; omega, fun x hx => ?_⟩
  rw [skOf, List.mem_append, List.mem_append] at hx
  exact hx.elim (·.elim (d x) (p _ _ _ _ x)) (p _ _ _ _ x)
theorem still_key (ξ : Bytes) : ∃ k, Gives still (Fips.keyGen ξ) (some k) := by
  have g := gives_keyGen still ξ
  unfold keyO at g
  dsimp only at g
  rw [if_neg] at g
  · exact ⟨_, g⟩
  refine fun h => h.elim (zero_full still_128 _) ?_
  unfold streamsS Short; simp only [still_256]; decide +kernel
attribute [local irreducible] passO in
/-- Under still, a key that was made with A = 0 has its first attempt accepted, without hints. -/
theorem still_accepts {O : Oracle} (hO : ∀ x n, stream O .shake128 x n = .replicate n 0) {ξ pk sk : Bytes}
    (h : Gives O (Fips.keyGen ξ) (some (pk, sk))) (μ ρ' : Bytes) :
    let p := passO still (matA still (sk.take 32)) (unpacked 3 2 sk 128) (unpacked 13 4096 sk 1568) μ ρ' 0
    p.accepts = true ∧ ∀ i j, i < 8 → j < 256 → p.h i j = false := by
  obtain ⟨ρ, K, tr, s, a, b, c, -, hs, -, e⟩ := key_parts h
  exact accepts_of still (matA still (sk.take 32)) μ ρ' 0 (zero_mat still_128 _) still_ball (fun _ _ => still_mask _ _) hs
    (t := fun n => if n < 2048 then unpacked 13 4096 sk 1568 n else 0) (s' := unpacked 3 2 sk 128) (t' := unpacked 13 4096 sk 1568)
    (fun n => by
      split
      · have := hs (256 * (7 + n / 256) + n % 256)
        rw [e, ← Nat.div_add_mod n 256, sk_t a b c (by omega) (by omega), flat_at _ _ (by omega), Problems.abar, zero_mat hO, coef_add, coef_zero]
        simp only [polysQ, Rounding.power2Round_eq, modpm]
        rw [coef_ofInts _ (by omega)]
        split <;> omega
      · omega)
    (e ▸ sk_s a b c hs) fun i hi => by unfold polysQ; exact ofInts_congr fun j hj => by dsimp only; rw [if_pos (by omega)]
attribute [local irreducible] passO Fips.signMu in
theorem still_signs {ξ pk sk : Bytes} (h : Gives still (Fips.keyGen ξ) (some (pk, sk))) (μ rnd : Bytes) :
    ∃ σ, Gives still (Fips.signMu sk μ rnd) (some σ) := by
  obtain ⟨r, g, -, k⟩ := gives_signMuF still sk μ rnd
  have k := (k (zero_full still_128 _)).1
  have y := fun ρ' => (still_accepts still_128 h μ ρ').1
  unfold passesO at k
  rw [upToO, if_pos (by rw [Pass.stops, y]; exact Bool.or_true _), List.getLast?_singleton, Option.elim, Pass.sig, if_pos (y _)] at k
  cases r with
  | some σ => exact ⟨σ, g⟩
  | none =>
    exact absurd k.symm (sigEncode_ne (passO_weight _ (y _)))
attribute [local irreducible] Fips.verify wOf Fips.expandA Fips.sampleInBall MlDsa.hash in
/-- A signature that verifies does not verify with another c~. -/
theorem still_refuses {pk M σ : Bytes} (h : Gives still (Fips.verify pk M σ) (some true)) (ct : Bytes) (hb : IsBytes ct) (hl : ct.length = (sigC σ).length)
    (hn : ct ≠ sigC σ) : Gives still (Fips.verify pk M (ct ++ σ.drop ct.length)) (some false) := by
  rw [verify_eq] at h ⊢
  split at h
  · cases h
  rename_i l
  have l' : pk.length = 2592 ∧ σ.length = 4627 := ⟨Decidable.by_contra fun h => l (.inl h), Decidable.by_contra fun h => l (.inr (.inl h))⟩
  have lc : ct.length = 64 := hl.trans (length_sigC σ)
  have e : sigH (ct ++ σ.drop ct.length) = sigH σ := by
    rw [OnLists.sigH_eq, OnLists.sigH_eq]
    refine congrArg (fun x => (Standards.Fips204.HintBitUnpack (OnLists.fit _ x)).map _) ?_
    show List.drop (64 + 4480) _ = List.drop (64 + 4480) _
    rw [← List.drop_drop, ← List.drop_drop, List.drop_left' lc, lc]
  rw [if_neg (by rw [List.length_append, List.length_drop]; rintro (h | h | h); omega; omega; exact l (.inr (.inr h))), e]
  split at h
  · cases h
  have b : ∀ x y, ¬ ((∃ a ∈ rowsA still x, a.length < 256) ∨ (ballO still y).2 < 256) := fun x y => by
    rintro (h | h); exact zero_full still_128 _ h; exact Nat.not_le.2 h (still_ball _)
  simp only [Gives.bind_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, h⟩ := h
  split at h
  · cases h
  obtain ⟨_, h, g⟩ := Gives.bind_iff.1 h
  obtain rfl := h.unique (hash_gives ..)
  refine Gives.bind (gives_expandA _ _) (Gives.bind (hash_gives _ ..) (Gives.bind (hash_gives _ ..) (Gives.bind (gives_ball _ _) ?_)))
  rw [if_neg (b _ _)]
  refine Gives.bind (hash_gives _ ..) (congrArg some (decide_eq_false fun k => hn ?_).symm)
  have g := (_root_.of_decide_eq_true (Option.some.inj (show some true = some (decide _) from g)).symm).2
  rw [g, still_256]
  have := k.2
  rwa [still_256, sigC_take (by rw [List.length_append]; omega) (by rwa [List.take_left' lc]), List.take_left' lc] at this
/-- One more byte of pk or σ is refused. -/
theorem longer_refused {O : Oracle} {pk M σ : Bytes} (h : Gives O (Fips.verify pk M σ) (some true)) (b : Nat) :
    Gives O (Fips.verify (pk ++ [b]) M σ) (some false) ∧ Gives O (Fips.verify pk M (σ ++ [b])) (some false) := by
  rw [verify_eq] at h
  split at h
  · cases h
  rename_i l
  have l' : pk.length = 2592 ∧ σ.length = 4627 := ⟨Decidable.by_contra fun h => l (.inl h), Decidable.by_contra fun h => l (.inr (.inl h))⟩
  rw [verify_eq, verify_eq, if_pos (.inl (by rw [List.length_append, List.length_singleton]; omega)),
    if_pos (.inr (.inl (by rw [List.length_append, List.length_singleton]; omega)))]
  exact ⟨rfl, rfl⟩
end MlDsa.PPf
