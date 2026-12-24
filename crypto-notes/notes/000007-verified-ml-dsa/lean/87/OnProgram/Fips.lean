import OnProgram.FipsC
/-! The specification computes KeyGen_internal and Sign_internal, and signatures verify. -/
namespace MlDsa.PPf
open Lean.Grind Sig Sig.NP Sig.Polys Sig.Encode MlDsa.Pm MlDsa.Orc MlDsa.Lang MlDsa.Pf Classical
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk pkOf skOf events)
open Sig.Codec (brv8 ζ ζ_pow_256 pkEncode pkT1)
open Problems (Mat tab polysQ polys)
open Rounding (power2Round highBits lowBits useHint makeHint modpm)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Fips.poly Fips.nttInv simpleBitUnpack simpleBitPack Sig.sumTo stream MlDsa.hash Fips.coeffs
  Sig.sibLoop Fips.expandA Fips.sampleInBall rowsA ballO Fips.halves
variable (O : Oracle)

theorem fips_keygen (ξ : Bytes) : ∃ r, Gives O (Fips.keyGen ξ) r ∧ ∃ l : List (List Nat),
    keygenO O ξ = l.map .reveal ++ [.reply (r.getD ([], [])).1 (r.getD ([], [])).2] := ⟨_, gives_keyGen O ξ, keygenO_eq O ξ⟩
attribute [local irreducible] passesO Fips.signMu passO in
theorem fips_signMu (quick : Bool) (sk μ rnd : Bytes) : ∃ r, Gives O (Fips.signMu sk μ rnd) r ∧ ∃ l : List (List Nat),
    signMuO O quick sk μ rnd = l.map .reveal ++ [.reply (r.getD []) []] := by
  obtain ⟨r, h1, h2, h3⟩ := gives_signMuF O sk μ rnd
  refine ⟨r, h1, ?_⟩
  unfold signMuO
  split
  · next c => rw [h2 c]; exact ⟨[sk.take 32], rfl⟩
  · next c =>
    obtain ⟨m, hm⟩ := reveals_of (l := (passesO O sk μ rnd).flatMap (·.shows quick)) fun e he => by
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.1 he
      exact shows_reveals p quick e hp
    exact ⟨sk.take 32 :: m, by rw [events, hm, (h3 c).1]; rfl⟩

attribute [local irreducible] maskO matA sib toq matVec Fips.keyGen Fips.signMu Fips.verify packed unpacked wOf
   failZ failR hint hintOk cent Problems.abar polysQ streamsS secret flat in
theorem fips_correct (ξ pk sk M rnd σ : Bytes) (hk : Gives O (Fips.keyGen ξ) (some (pk, sk)))
    (hs : Gives O (Fips.sign sk M rnd) (some σ)) : Gives O (Fips.verify pk M σ) (some true) := by
  have e := hk.unique (gives_keyGen O ξ)
  unfold keyO at e
  dsimp only at e
  have lx : (stream O .shake256 (ξ ++ [8, 7]) 128).length = 128 := length_stream ..
  have bx : ∀ b ∈ (stream O .shake256 (ξ ++ [8, 7]) 128).take 32, b < 256 := fun b m => stream_lt _ _ _ _ b (List.mem_of_mem_take m)
  generalize stream O .shake256 (ξ ++ [8, 7]) 128 = x at e lx bx
  have hb : ∀ n, -2 ≤ secret (streamsS O ((x.drop 32).take 64)) n ∧ secret (streamsS O ((x.drop 32).take 64)) n ≤ 2 := fun n => by
    unfold secret; exact halves_range ..
  split at e
  · cases e
  rename_i c
  generalize secret (streamsS O ((x.drop 32).take 64)) = s at e hb
  generalize ht : flat (Problems.abar (matA O (x.take 32)) (polysQ s)) = t at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
  rw [← e1] at e2
  have lρ : (x.take 32).length = 32 := by rw [List.length_take]; omega
  have lK : (x.drop 96).length = 32 := by rw [List.length_drop]; omega
  have lt : (stream O .shake256 pk 64).length = 64 := length_stream ..
  have p2 := fun n => Rounding.power2Round_spec (t n)
  obtain ⟨k1, k2, k3⟩ := Sig.Codec.pk_roundtrip (x.take 32) lρ bx (fun i j => (power2Round (rows t i j)).1.toNat) fun i j => by
    have := p2 (256 * i + j); unfold rows; omega
  rw [show (pkEncode (x.take 32) fun i j => (power2Round (rows t i j)).1.toNat) = pk from e1.symm] at k1 k2 k3
  unfold skOf at e2
  have s1 : sk.take 32 = x.take 32 := by
    rw [e2, List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' lρ]
  have s2 : (sk.drop 64).take 64 = stream O .shake256 pk 64 := by
    rw [e2, List.append_assoc, List.append_assoc, List.drop_left' (by rw [List.length_append]; omega), List.take_left' lt]
  have s3 : ∀ i, i < 15 → polysQ (unpacked 3 2 sk 128) i = polysQ s i := fun i hi => by
    unfold polysQ
    refine ofInts_congr fun j hj => ?_
    have := hb (256 * i + j)
    rw [e2, List.append_assoc, unpacked_packed _ (by simp only [List.length_append]; omega) hi hj (by omega)]
  have s4 : ∀ i, i < 8 → ofInts (fun j => ((power2Round (rows t i j)).1.toNat : Int) * 2 ^ 13) + polysQ (unpacked 13 4096 sk 1568) i = Problems.abar (matA O (x.take 32)) (polysQ s) i :=
    fun i hi => by
      rw [← ofInts_coef (Problems.abar _ _ i), ← ofInts_coef (_ + _)]
      refine ofInts_congr fun j hj => ?_
      have a := p2 (256 * i + j)
      have u := unpacked_packed (c := 13) (n := 8) (o := 1568) (b := 4096) (v := fun n => (power2Round (t n)).2)
        (pre := x.take 32 ++ x.drop 96 ++ stream O .shake256 pk 64 ++ packed 3 2 15 s) []
        (by simp only [List.length_append, length_packed]; omega) hi hj (by omega)
      rw [List.append_nil, ← e2] at u
      rw [coef_add, coef_ofInts _ hj, ← flat_at (Problems.abar _ _) i hj, ht]
      unfold polysQ
      rw [coef_ofInts _ hj, u, rows]
      omega
  unfold Fips.sign at hs
  have hM : M ≠ [] := fun c => by rw [if_pos c] at hs; cases hs
  rw [if_neg hM] at hs
  obtain ⟨μ, g1, hs⟩ := Gives.bind_iff.1 hs
  obtain rfl := g1.unique (hash_gives O ..)
  obtain ⟨r, h1, -, h3⟩ := gives_signMuF O sk (stream O .shake256 ((sk.drop 64).take 64 ++ M) 64) rnd
  obtain rfl := hs.unique h1
  rw [s1, s2] at h3
  obtain ⟨ρ, κ, a, rfl⟩ := (h3 fun h => c (.inl h)).2 σ rfl
  unfold Pass.sig
  rw [if_pos a]
  unfold Pass.accepts passO at a
  unfold passO
  dsimp only at a ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at a
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := a
  generalize hct : stream O .shake256 (stream O .shake256 (stream O .shake256 pk 64 ++ M) 64 ++
    high (matVec (matA O (x.take 32)) (polysQ (maskO O ρ κ)))) 64 = ct at a1 a2 a3 a4 ⊢
  have lc : ct.length = 64 := hct ▸ length_stream ..
  have hw : weight (hint (fun i => toq (sib O ct) * polysQ (unpacked 13 4096 sk 1568) i)
      fun i => matVec (matA O (x.take 32)) (polysQ (maskO O ρ κ)) i - toq (sib O ct) * polysQ (unpacked 3 2 sk 128) (7 + i)) ≤ 75 := by
    unfold hintOk at a4; exact a4.2
  generalize hP : (fun l => polysQ (maskO O ρ κ) l + toq (sib O ct) * polysQ (unpacked 3 2 sk 128) l) = P at a2 ⊢
  have bz : ∀ l j, l < 7 → j < 256 → (rows (cent P) l j).natAbs < 524168 := fun l j hl hj => Nat.lt_of_not_le fun h => by
    have := (or_tab 1792 fun n => 524168 - 0 ≤ (cent P n).natAbs).2 ⟨256 * l + j, by omega, h⟩
    unfold failZ at a2; rw [a2] at this; cases this
  obtain ⟨r1, r2, h', r3, r4⟩ := sig_roundtrip ct (rows (cent P)) _ lc (hct ▸ stream_lt _ _ _ _) hw
  have ls := length_sigEncode ct (rows (cent P)) _ hw
  generalize sigEncode ct (rows (cent P)) _ = σ at r1 r2 r3 ls ⊢
  have ez : ∀ l j, l < 7 → j < 256 → sigZ σ l j = rows (cent P) l j := fun l j hl hj =>
    (r2 l j hl hj).2 (by have := bz l j hl hj; omega)
  have ew : w1Encode (wOf pk σ h' (rowsA O (x.take 32)) (ballO O ct).1) = high (matVec (matA O (x.take 32)) (polysQ (maskO O ρ κ))) := by
    unfold high
    refine w1Encode_congr fun i j hi hj => ?_
    rw [wOf_gen _ _ _ _ _ hi hj, ← matA_eq, ← sib_eq]
    refine recover O _ ct s _ _ _ _ _ _ _ hb s3 k3 s4 (fun l hl => ?_) a3 a4 r4 hi hj
    rw [ofInts_congr (g := fun j => Sig.cmod (coef (P l) j) 8380417) fun j hj => by
      rw [ez l j hl hj, rows]; unfold cent; rw [flat_at _ _ hj]]
    rw [← hP]; exact ofInts_cmod _
  rw [verify_eq, if_neg (by rintro (h | h | h); omega; omega; exact hM h), r3]
  dsimp only
  rw [Fips.rho_eq (by omega) (k2 ▸ bx), k2, r1]
  refine Gives.bind (gives_expandA O _) (Gives.bind (hash_gives O ..) (Gives.bind (hash_gives O ..) (Gives.bind (gives_ball O _) ?_)))
  rw [if_neg (by rintro (h | h); exact c (.inl h); omega), ew]
  refine Gives.bind (hash_gives O ..) ?_
  rw [hct]
  refine congrArg some (decide_eq_true ⟨fun l hl j hj => ?_, rfl⟩).symm
  have := bz l j hl hj
  rw [ez l j hl hj, norm_centred _ (by omega)]
  omega
end MlDsa.PPf
