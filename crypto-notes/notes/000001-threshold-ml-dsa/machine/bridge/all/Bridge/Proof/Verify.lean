import Bridge.Proof.Keccak
import Bridge.Proof.Sample
import Fips204.Proof.Standard
/-! The two verifiers agree: they call the same parts of note 000014, and their samplers agree. -/
namespace Bridge
open Threshold Fips204 Fips204.Adapt Agree.Threshold
open Standards.Fips204 (ParameterSet k ℓ PublicKey Signature UseHint UseHint_range)
variable {O : XQ → E2E.Y} {b : Bound}

theorem nat_bytesIn (x : Standards.Bytes) : nat (bytesIn x) = OnLists.nats x := List.map_map

theorem approx_eq [ParameterSet] (A : Vector (Vector Rq ℓ) k) (t : Vector R k) (c : R) (z : Vector R ℓ) (h : Vector R2 k) :
    Vector.zipWith (Vector.zipWith (useHint ofSet)) h ((sub (matrixVectorNTT A ((modq z).map ntt))
      (scalarVectorNTT (ntt (toRq c)) ((modq (t.map (·.map (· * 2 ^ d)))).map ntt))).map intt) = OnLists.w1Approx A t c z h := by
  simp only [show useHint ofSet = UseHint from funext₂ useHint_eq, modq_eq, funext ntt_eq, funext intt_eq, toRq_eq]
  erw [matrixVectorNTT_eq, scalarVectorNTT_eq, sub_eq, zip_zip_eq]
  rfl

/-- For each parameter set, from the values L and C of the samplers. -/
theorem of_samplers [ParameterSet] {L : Octets → List (List ℕ)} {C : Octets → (ℕ → ℤ) × ℕ}
    (a1 : ∀ ρ, Gives O (OnLists.expandA (hash .shake128) (nat ρ)) (L ρ))
    (a2 : ∀ ρ, expandA ofSet (xof O) b ρ = if ∃ a ∈ L ρ, a.length < 256 then none else
      some (.ofFn fun r => .ofFn fun s => .ofFn fun j => Standards.mod (((L ρ)[ℓ * r + s]!)[j.val]! : ℕ) q))
    (c1 : ∀ x, Gives O (OnLists.sampleInBall (hash .shake256) b.ball (nat x)) (C x))
    (c2 : ∀ x, sampleInBall ofSet (xof O) b x = if (C x).2 < 256 then none else some (.ofFn fun j => (C x).1 j)) (pk M σ : Octets) :
    Gives O (OnLists.verify (hash .shake256) (hash .shake128) b.ball pk.nat M.nat σ.nat) (verifyInternal ofSet (xof O) b pk M σ) := by
  unfold OnLists.verify verifyInternal verifyMu
  rw [Agree.Threshold.lengths.1, Agree.Threshold.lengths.2, length_nat, length_nat]
  split
  · rfl
  rename_i good
  rw [not_or, not_not, not_not] at good
  obtain ⟨pk, rfl⟩ : ∃ v : PublicKey, pk = bytesIn v.toList := ⟨_, (bytesIn_fit good.1).symm⟩
  obtain ⟨σ, rfl⟩ : ∃ v : Signature, σ = bytesIn v.toList := ⟨_, (bytesIn_fit good.2).symm⟩
  have fit {n} (v : Vector Standards.Byte n) : OnLists.fit n (Octets.nat (bytesIn v.toList)) = v :=
    (congrArg _ (nat_bytesIn _)).trans (OnLists.fit_nats v)
  rw [pkDecode_eq, sigDecode_eq, fit, fit]
  generalize bytesIn pk.toList = key, Standards.Fips204.pkDecode pk = x, Standards.Fips204.sigDecode σ = y
  obtain ⟨ρ, t⟩ := x
  obtain ⟨ct, z, _ | h⟩ := y
  · rfl
  dsimp only
  rw [← nat_bytesIn, ← nat_bytesIn]
  generalize bytesIn ρ.toList = ρ, bytesIn ct.toList = ct
  have g : Gives O (hash .shake256 (nat ((xof O).h key 64) ++ M.nat) 64) _ := nat_append _ M ▸ (hash256 _ _ _).2 rfl
  refine gives_bind.2 ⟨_, a1 ρ, gives_bind.2 ⟨_, (hash256 _ _ _).2 rfl, gives_bind.2 ⟨_, g, gives_bind.2 ⟨_, c1 ct, ?_⟩⟩⟩⟩
  rw [a2, c2]
  split
  · next out =>
    refine Eq.trans ?_ (rfl : none = _)
    rcases out with out | out
    · rw [if_pos out]; rfl
    · rw [if_pos out]; split <;> rfl
  rename_i full
  rw [if_neg fun a => full (.inl a), if_neg fun a => full (.inr a)]
  simp only [Option.bind_eq_bind, Option.bind_some, norm_eq]
  rw [approx_eq, w1Encode_eq, ← nat_bytesIn, ← nat_append]
  · exact gives_bind.2 ⟨_, (hash256 _ _ _).2 rfl, congrArg some (decide_eq_decide.2 (and_congr .rfl nat_inj.symm))⟩
  · intro i j
    simp only [OnLists.w1Approx, UseHint.vec, Fin.getElem_fin, Vector.getElem_ofFn]
    exact UseHint_range ..

attribute [local irreducible] List.range entry in
theorem sameVerify : SameVerify := fun O b pk M σ hb => by
  have g := of_samplers (O := O) (L := fun ρ => (List.range (P.k * P.l)).map fun n => entry O ρ (n / P.l) (n % P.l)) gives_expandA
    (fun ρ => (expandA_eq hb ρ).trans (by rw [matrix_eq]; rfl)) (gives_sampleInBall hb) sampleInBall_eq pk M σ
  rw [hb.2] at g
  unfold Fips.verify
  first
  | rw [if_neg (c := P.k = 8 ∧ M = []) fun e => absurd e.1 (by decide)]; exact g
  | by_cases e : M = []
    · rw [if_pos (c := M.nat = []) (List.map_eq_nil_iff.2 e), if_pos ⟨rfl, e⟩]; rfl
    · rw [if_neg (c := M.nat = []) (mt List.map_eq_nil_iff.1 e), if_neg fun c => e c.2]; exact g

theorem standard : Standard := fun pk M σ v hM g => by
  have hb : Bounded ⟨if P.k = 8 then 384 else 256, 0, 336, 0⟩ := ⟨rfl, rfl⟩
  have e := g.unique (sameVerify keccakOracle _ pk M σ hb)
  rw [if_neg fun c => hM c.2, sameHashes.real] at e
  exact ⟨fun ⟨b, a⟩ n => Bool.noConfusion ((verifyInternal_keeps pk M σ).unique a (e.symm.trans n)), fun t => ⟨_, e.symm.trans t⟩⟩

end Bridge
