import Proof.Twin.Dsa
import Proof.Twin.DsaApi
import Spec.DsaApi
/-! # The values that the contracts of ML-DSA name, against their forms on lists -/
namespace PQ.Twin.Dsa
open Standards hiding Byte Bytes Hash
open Standards.Fips204 Agree.MlDsa
open Spec (fit take shake128 shake256)

theorem toList_fit {n} {b : Bytes} (h : b.length = n) : (fit n b).toList = b :=
  List.ext_getElem (by simp [h]) fun i _ _ => by simp [fit, *]

theorem fit_toList {n} (v : 𝔹 n) : fit n v.toList = v := Vector.toList_inj.1 (toList_fit (by simp))

variable {P : ParameterSet}

theorem pk_size {b : Bytes} (h : b.length = MlDsa.pkBytes P) : ∃ v : PublicKey, b = v.toList :=
  ⟨fit _ b, (toList_fit (h.trans (by show 32 + 320 * k = 32 + 32 * k * 10; omega))).symm⟩
theorem sk_size {b : Bytes} (h : b.length = MlDsa.skBytes P) : ∃ v : PrivateKey, b = v.toList :=
  ⟨fit _ b, (toList_fit (h.trans (by simp only [MlDsa.skBytes, d]; grind))).symm⟩
theorem sig_size {b : Bytes} (h : b.length = MlDsa.sigBytes P) : ∃ v : Signature, b = v.toList :=
  ⟨fit _ b, (toList_fit (h.trans (by simp only [MlDsa.sigBytes]; grind))).symm⟩
theorem size {n} {b : Bytes} (h : b.length = n) : ∃ v : 𝔹 n, b = v.toList := ⟨fit _ b, (toList_fit h).symm⟩

theorem triples_eq : ∀ z : Bytes, (Math.Dsa.triples z).length = MlDsa.triples z
  | a :: b :: c :: r => by
    have e : Spec.Dsa.coeffFromThreeBytes a.toNat b.toNat c.toNat = (CoeffFromThreeBytes a b c).map fun z => (z.val : Int) := by
      simp only [Spec.Dsa.coeffFromThreeBytes, CoeffFromThreeBytes, Spec.Dsa.q, q]
      split <;> split <;> simp [*]
    rw [Math.Dsa.triples, MlDsa.triples, List.length_append, triples_eq r, e]
    cases CoeffFromThreeBytes a b c <;> rfl
  | [] | [_] | [_, _] => rfl

theorem half_eq (x : Fin 16) : (Spec.Dsa.coeffFromHalfByte η x).isSome = (CoeffFromHalfByte x).isSome := by
  simp only [Spec.Dsa.coeffFromHalfByte, CoeffFromHalfByte, Fin.lt_def, show ((15 : Fin 16) : Nat) = 15 from rfl, show ((9 : Fin 16) : Nat) = 9 from rfl]
  split <;> (try split) <;> simp_all

theorem verdicts_eq (z : Bytes) : PQ.Dsa.verdicts η z = MlDsa.verdicts P z := by
  refine congrArg (List.flatMap · z) (funext fun b => ?_)
  have := b.isLt
  simp only [List.map_cons, List.map_nil, ← half_eq]
  rw [show ((b.toNat mod 16 : Fin 16) : Nat) = b.toNat % 16 by simp only [Standards.mod]; omega,
    show (((b.toNat / 16 : Int) mod 16 : Fin 16) : Nat) = b.toNat / 16 by simp only [Standards.mod]; omega]

theorem halves_eq (z : Bytes) : (Math.Dsa.halves η z).length = (MlDsa.verdicts P z).count 1 := by
  rw [← verdicts_eq]
  induction z with
  | nil => rfl
  | cons b z ih =>
    simp only [Math.Dsa.halves, PQ.Dsa.verdicts, List.flatMap_cons, List.length_append, List.count_append, List.map_cons, List.map_nil] at ih ⊢
    rw [ih]
    cases Spec.Dsa.coeffFromHalfByte η (b.toNat % 16) <;> cases Spec.Dsa.coeffFromHalfByte η (b.toNat / 16) <;> simp

theorem placed_eq (z : Bytes) : (Math.Dsa.ballWalk τ z).1 = MlDsa.placed P z := by
  rw [Math.Dsa.ballWalk, MlDsa.placed]
  exact (List.foldl_hom Prod.fst (init := (256 - τ, ([] : List Nat))) fun s b => by simp only [Math.Dsa.ballStep]; split <;> rfl).symm

theorem short_eq {sk : Bytes} (h : sk.length = MlDsa.skBytes P) :
    (List.range (ℓ + k)).map (PQ.Dsa.shortOf (params P) sk) = MlDsa.short P sk := by
  obtain ⟨sk, rfl⟩ := sk_size h
  have e := skDecode_eq' sk
  simp only [MlDsa.short, fit_toList]
  rw [← show (Spec.Dsa.skDecode (params P) sk.toList).s1 = (skDecode sk).2.2.2.1.toList from congrArg (·.s1) e,
    ← show (Spec.Dsa.skDecode (params P) sk.toList).s2 = (skDecode sk).2.2.2.2.1.toList from congrArg (·.s2) e, List.range_add, List.map_append]
  simp only [Spec.Dsa.skDecode, pieces_eq, List.map_map]
  refine congr (congrArg _ (List.map_congr_left fun i _ => ?_)) (List.map_congr_left fun i _ => ?_) <;>
    simp only [Function.comp, PQ.Dsa.shortOf, Math.Dsa.part, part, PQ.Dsa.sBytes, List.drop_drop]
  rw [Nat.mul_add, Nat.mul_comm ℓ, Nat.add_assoc 128]

theorem below_iff (w : R) : Math.Dsa.Below (η + 1) w ↔ Within (-η) η w :=
  ⟨fun h i => by have := h i i.isLt; rw [at_eq _ i.isLt] at this; simp only [Fin.getElem_fin]; omega,
    fun h i hi => by have := h ⟨i, hi⟩; rw [at_eq _ hi]; simp only [Fin.getElem_fin] at this; omega⟩

theorem inRange_iff {sk : Bytes} (h : sk.length = MlDsa.skBytes P) : PQ.Dsa.InRange (params P) sk ↔ MlDsa.InRange P sk := by
  simp only [PQ.Dsa.InRange, MlDsa.InRange, ← short_eq h, List.forall_mem_map, List.mem_range, below_iff]

theorem opening_eq {sk : Bytes} (h : sk.length = MlDsa.skBytes P) : PQ.Dsa.opening (params P) sk = MlDsa.opening P sk := by
  simp only [PQ.Dsa.opening, MlDsa.opening, ← short_eq h, List.map_map, below_iff]
  refine congrArg (fun l => [_, l]) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp]

theorem matrixHashes_eq : PQ.Dsa.matrixHashes (params P) = MlDsa.matrixHashes P := by
  funext ρ; simp only [PQ.Dsa.matrixHashes, MlDsa.matrixHashes, integerToBytes_eq]

variable [Perm]

theorem takeH (m n) : take (shake256 m) n = (H m n).toList := H_eq m n
theorem takeG (m n) : take (shake128 m) n = (G m n).toList := shake128Take_eq m n

theorem fullA_eq : PQ.Dsa.FullA (params P) = MlDsa.FullA P := by
  funext ρ; simp only [PQ.Dsa.FullA, MlDsa.FullA, takeG, triples_eq, integerToBytes_eq]
theorem fullS_eq : PQ.Dsa.FullS (params P) = MlDsa.FullS P := by
  funext ρ; simp only [PQ.Dsa.FullS, MlDsa.FullS, takeH, halves_eq, integerToBytes_eq]
theorem fullC_eq : PQ.Dsa.FullC (params P) = MlDsa.FullC P := by
  funext ρ; simp only [PQ.Dsa.FullC, MlDsa.FullC, takeH, placed_eq]
theorem seeds_eq : PQ.Dsa.seeds (params P) = MlDsa.seeds P := by
  funext ρ; simp only [PQ.Dsa.seeds, MlDsa.seeds, H_eq, integerToBytes_eq]
theorem mu_eq : PQ.Dsa.mu = MlDsa.mu 0 := by
  funext tr ctx M; simp only [PQ.Dsa.mu, MlDsa.mu, Spec.Dsa.formatted, H_eq, integerToBytes_eq]
theorem fallsShort_eq : PQ.Dsa.FallsShort (params P) = MlDsa.FallsShort P := by
  funext ξ; simp only [PQ.Dsa.FallsShort, MlDsa.FallsShort, fullA_eq, fullS_eq, seeds_eq]
theorem returns_eq : PQ.Dsa.Returns (params P) = MlDsa.Returns P := by
  funext v pk σ s; simp only [PQ.Dsa.Returns, MlDsa.Returns, fullA_eq, fullC_eq]; rfl
theorem generating_eq : PQ.Dsa.generating (params P) = MlDsa.generating P := by
  funext ξ; simp only [PQ.Dsa.generating, MlDsa.generating, seeds_eq, takeH, verdicts_eq, integerToBytes_eq]
theorem length_mu (a b c e) : (MlDsa.mu a b c e).length = 64 := by simp [MlDsa.mu]

theorem keyGen_eq {ξ : Bytes} (h : ξ.length = 32) : Spec.Dsa.keyGenInternal (params P) ξ = MlDsa.keyGenInternal P ξ := by
  obtain ⟨ξ, rfl⟩ := size h; rw [MlDsa.keyGenInternal, fit_toList, keyGenInternal_eq]

theorem length_sk {ξ pk sk : Bytes} (h : MlDsa.keyGenInternal P ξ = some (pk, sk)) : sk.length = MlDsa.skBytes P := by
  obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.1 h
  cases e; simp only [MlDsa.skBytes, d, Vector.length_toList]; grind

section
variable {pk σ : Bytes} (hp : pk.length = MlDsa.pkBytes P) (hσ : σ.length = MlDsa.sigBytes P)
include hp hσ

theorem verifyMu_same {μ : Bytes} (hμ : μ.length = 64) : Spec.Dsa.verifyMu (params P) pk μ σ = MlDsa.verifyMu P pk μ σ := by
  obtain ⟨pk, rfl⟩ := pk_size hp; obtain ⟨σ, rfl⟩ := sig_size hσ; obtain ⟨μ, rfl⟩ := size hμ
  simp only [MlDsa.verifyMu, fit_toList, verifyMu_eq]

theorem verify_same {M ctx : Bytes} (h : ctx.length < 256) : Spec.Dsa.verify (params P) pk M σ ctx = MlDsa.verify P pk M σ ctx := by
  obtain ⟨pk, rfl⟩ := pk_size hp; obtain ⟨σ, rfl⟩ := sig_size hσ
  simp only [MlDsa.verify, fit_toList, verify_eq _ _ _ _ (Nat.le_of_lt_succ h)]
end

section
variable {sk μ rnd : Bytes} (hs : sk.length = MlDsa.skBytes P) (hμ : μ.length = 64) (hr : rnd.length = 32)

include hs hr in
theorem sign_same {M ctx : Bytes} (h : ctx.length < 256) : Spec.Dsa.sign (params P) sk M ctx rnd = MlDsa.sign P sk M ctx rnd := by
  obtain ⟨sk, rfl⟩ := sk_size hs; obtain ⟨rnd, rfl⟩ := size hr
  have := congrArg Option.join (sign_eq sk M ctx rnd (Nat.le_of_lt_succ h))
  simp only [MlDsa.sign, fit_toList]
  have j (x : Option Bytes) : (x.map some).join = x := by cases x <;> rfl
  rcases e : ML_DSA.Sign sk (bitsOfBytesLsb M) ctx (some rnd) with _ | _ | _ <;> simpa [e, j] using this

include hs hμ hr in
theorem signMu_same : Spec.Dsa.signMu (params P) sk μ rnd = MlDsa.signMu P sk μ rnd := by
  obtain ⟨sk, rfl⟩ := sk_size hs; obtain ⟨rnd, rfl⟩ := size hr; obtain ⟨μ, rfl⟩ := size hμ
  simp only [MlDsa.signMu, fit_toList, signMu_eq]

theorem seed_eq : Spec.Dsa.H (Math.Dsa.part sk 32 32 ++ rnd ++ μ) 64 = (MlDsa.maskSeed sk μ rnd).toList := H_eq ..

variable (A : Vector (Vector Tq ℓ) k) (n : Nat)

theorem commitment_eq : Reduces ((Spec.Dsa.matrixVectorNTT (matrix A) ((Spec.Dsa.expandMask (params P) (MlDsa.maskSeed sk μ rnd).toList (n * ℓ)).map
    Spec.Dsa.ntt)).map Spec.Dsa.nttInv) (MlDsa.commitment P sk μ rnd A n) := by
  rw [expandMask_eq]; exact ((reduces _).ntt.matrix A).nttInv

theorem commitHash_eq : PQ.Dsa.commitHash (params P) (matrix A) μ (MlDsa.maskSeed sk μ rnd).toList (n * ℓ) =
    (MlDsa.commitHash P sk μ rnd A n).toList := by
  rw [PQ.Dsa.commitHash, show Spec.Dsa.each (Spec.Dsa.highBits γ₂) _ = (HighBits.vec _).toList from
    (Under.each (c := id) (commitment_eq A n) highBits_eq).eq, w1Encode_eq _ fun i j => by simpa [HighBits.vec] using HighBits_range _, H_eq]
  rfl

include hs hμ in
theorem attempt_same : Spec.Dsa.attempt (params P) (Spec.Dsa.skDecode (params P) sk) (matrix A) μ (MlDsa.maskSeed sk μ rnd).toList (n * ℓ) =
    (MlDsa.attempt P sk μ rnd A n).map (·.map encode) := by
  obtain ⟨sk, rfl⟩ := sk_size hs; obtain ⟨μ, rfl⟩ := size hμ
  simp only [MlDsa.attempt, fit_toList, skDecode_eq']
  exact attempt_eq _ (reduces _) (reduces _) (reduces _) ..

include hs hμ in
theorem rejected_iff : Spec.Dsa.attempt (params P) (Spec.Dsa.skDecode (params P) sk) (matrix A) μ (MlDsa.maskSeed sk μ rnd).toList (n * ℓ) = some none ↔
    MlDsa.Rejected P sk μ rnd A n := by
  rw [attempt_same hs hμ, MlDsa.Rejected]
  rcases MlDsa.attempt P sk μ rnd A n with _ | _ | _ <;> simp

omit [Perm] in
theorem Under.each_norm {S m} [InfinityNorm S] {a : Int → S} {u} {W : Vector (Vector S 256) m} (h : Under a u W)
    (e : ∀ w ∈ u, ∀ x ∈ w.toList, (Spec.Dsa.modPM x Spec.Dsa.q).natAbs = ‖a x‖∞) {b} (hb : 0 < b) :
    u.map (Spec.Dsa.normGe [·] b) = W.toList.map (decide <| ‖·‖∞ ≥ b) := by
  rw [← h, List.map_map]
  refine List.map_congr_left fun w hw => ?_
  rw [Under.normGe (u := [w]) (W := #v[w.map a]) rfl (fun v hv => by cases List.mem_singleton.1 hv; exact e w hw) hb]
  simp only [Function.comp, ge_iff_le, le_norm_iff #v[w.map a] hb]; simp

include hs in
theorem firstRefused_eq : PQ.Dsa.firstRefused (params P) (Spec.Dsa.skDecode (params P) sk) (matrix A) μ (MlDsa.maskSeed sk μ rnd).toList (n * ℓ) =
    MlDsa.firstRefused P sk μ rnd A n := by
  have pos : 0 < γ₁ - β ∧ 0 < γ₂ - β := by
    have := P.range
    have := Nat.mul_le_mul this.1 (show η ≤ 4 by omega)
    simp only [β, q] at *; omega
  obtain ⟨sk, rfl⟩ := sk_size hs
  simp only [PQ.Dsa.firstRefused, MlDsa.firstRefused, commitHash_eq, sampleInBall_eq, fit_toList, skDecode_eq']
  cases SampleInBall _ with
  | none => rfl
  | some c =>
    have z := (show Reduces (Spec.Dsa.expandMask (params P) (MlDsa.maskSeed sk.toList μ rnd).toList (n * ℓ)) (MlDsa.mask P sk.toList μ rnd n) by
      rw [expandMask_eq]; exact reduces _).add ((reduces (skDecode sk).2.2.2.1).ntt.scalar c).nttInv
    have r := (commitment_eq (sk := sk.toList) (μ := μ) (rnd := rnd) A n).sub ((reduces (skDecode sk).2.2.2.2.1).ntt.scalar c).nttInv
    simp only [Option.bind_eq_bind, Option.bind_some, show (params P).β = β from rfl,
      show Spec.Dsa.each (Spec.Dsa.lowBits γ₂) _ = (LowBits.vec _).toList from (Under.each (c := id) r lowBits_eq).eq]
    rw [Under.each_norm z (fun _ _ x _ => congrArg _ (modPM_cast x)) pos.1, Under.each_norm (under_id _) (fun w hw x hx => ?_) pos.2]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have : ((LowBits.vec _).toList[i].toList[j]).natAbs ≤ 4190208 := by simpa [LowBits.vec] using LowBits_small _
    revert this; generalize (Vector.toList _)[j] = x; intro
    show _ = x.natAbs
    simp only [Spec.Dsa.modPM, Spec.Dsa.q]; grind

include hs in
theorem expand_eq : Spec.Dsa.expandA (params P) (Math.Dsa.part sk 0 32) = (ExpandA (fit _ (MlDsa.part sk 0 32))).map matrix := by
  rw [← expandA_eq, toList_fit (by simp [MlDsa.part, hs, MlDsa.skBytes]; omega)]; rfl

include hs hμ in
theorem givesUp_iff : PQ.Dsa.GivesUp (params P) sk μ rnd ↔ MlDsa.GivesUp P sk μ rnd := by
  simp only [PQ.Dsa.GivesUp, MlDsa.GivesUp, expand_eq hs, seed_eq]
  cases ExpandA _ with
  | none => simp
  | some A => simp [rejected_iff hs hμ, commitHash_eq, fullC_eq]

include hs hμ in
theorem refuses_iff : PQ.Dsa.Refuses (params P) sk μ rnd ↔ MlDsa.Refuses P sk μ rnd := by
  simp only [PQ.Dsa.Refuses, MlDsa.Refuses, inRange_iff hs, givesUp_iff hs hμ, fullA_eq]; rfl

omit hs hμ hr in
theorem loop_eq {P s A μ ρ σ} (n : Nat) : ∀ κ : Nat, (∀ m < n, Spec.Dsa.attempt P s A μ ρ (κ + m * P.l) = some none) →
    Spec.Dsa.attempt P s A μ ρ (κ + n * P.l) = some (some σ) → Spec.Dsa.signLoop P s A μ ρ κ = some σ := by
  induction n with
  | zero => intro κ _ h; rw [Nat.zero_mul, Nat.add_zero] at h; rw [Spec.Dsa.signLoop, h]; rfl
  | succ n ih =>
    intro κ a h
    have e (m) : κ + P.l + m * P.l = κ + (m + 1) * P.l := by rw [Nat.succ_mul]; omega
    rw [Spec.Dsa.signLoop, show Spec.Dsa.attempt P s A μ ρ κ = _ by simpa using a 0 (by omega)]
    exact ih _ (fun m hm => e m ▸ a _ (by omega)) (e n ▸ h)

open Classical in
include hs hμ hr in
theorem attempts_eq : PQ.Dsa.attempts (params P) sk μ rnd = MlDsa.attempts P sk μ rnd := by
  simp only [PQ.Dsa.attempts, MlDsa.attempts, expand_eq hs, seed_eq]
  refine List.map_congr_left fun n _ => ?_
  cases e : ExpandA _ with
  | none => rfl
  | some A =>
    simp only [Option.map_some, Option.getD_some]
    refine ite_congr (by simp only [seed_eq, rejected_iff hs hμ, commitHash_eq, fullC_eq, fullA_eq, inRange_iff hs]; rfl) (fun ok => ?_) fun _ => rfl
    refine congr (congrArg _ (commitHash_eq ..)) (ite_congr (by rw [commitHash_eq, fullC_eq]) (fun _ => ?_) fun _ => rfl)
    rw [firstRefused_eq hs, integerToBytes_eq]
    refine congrArg _ ?_
    rw [← signMu_same hs hμ hr]
    have a := attempt_same (rnd := rnd) hs hμ A n
    rw [a]
    rcases x : MlDsa.attempt P sk μ rnd A n with _ | _ | y
    · rfl
    · rfl
    rw [x] at a
    have := loop_eq n 0 (fun m hm => by rw [Nat.zero_add]; exact (rejected_iff hs hμ A m).2 (ok.2.2 m hm).1) (by rw [Nat.zero_add]; exact a)
    have x := expand_eq hs
    rw [e] at x
    simp only [Spec.Dsa.signMu]
    rw [show (Spec.Dsa.skDecode (params P) sk).ρ = Math.Dsa.part sk 0 32 from rfl, x, show (Spec.Dsa.skDecode (params P) sk).K = Math.Dsa.part sk 32 32 from rfl, seed_eq]
    simp [this]

include hs hr in
theorem attemptsOn_eq {ctx M} : PQ.Dsa.attemptsOn (params P) sk ctx M rnd = MlDsa.attemptsOn P sk ctx M rnd := by
  rw [PQ.Dsa.attemptsOn, MlDsa.attemptsOn, mu_eq, attempts_eq hs (length_mu ..) hr]; rfl
end

end PQ.Twin.Dsa
