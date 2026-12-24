import Aggregate.Built.Proof.Shake
import Aggregate.Circuit.Proof.Verifier.Ntt
import Digest.Statement
import Fips204.Main
open Aggregate.Circuit Aggregate.Circuit.Ball Aggregate.Circuit.Ring Aggregate.Circuit.Rounds

/-! # The circuit's model of ML-DSA-65 against the standard on bytes -/

namespace Aggregate.Built.Std
open Fips204 Finset
open Aggregate.Circuit (Poly Hint)

theorem integerToBits_eq (x α : ℕ) : Circuit.integerToBits x α = _root_.Fips204.integerToBits x α := by
  induction α generalizing x with
  | zero => rw [_root_.Fips204.integerToBits]; rfl
  | succ α ih =>
    rw [Circuit.integerToBits, ih, _root_.Fips204.integerToBits, _root_.Fips204.integerToBits, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one, pow_succ', Nat.div_div_eq_div_mul]

theorem bytesToBits_eq (z : Bytes) : Circuit.bytesToBits z = _root_.Fips204.bytesToBits z := by
  simp only [Circuit.bytesToBits, _root_.Fips204.bytesToBits, integerToBits_eq]

theorem bitsToBytes_eq (y : List Bool) (m : ℕ) (h : y.length = m * 8) : Circuit.bitsToBytes y = _root_.Fips204.bitsToBytes y := by
  rw [Circuit.bitsToBytes_eq y m h, _root_.Fips204.bitsToBytes, show (y.length + 7) / 8 = m by omega]
  refine List.map_congr_left fun j _ => ?_
  rw [Nat.mul_comm, _root_.Fips204.bitsToInteger]; rfl

theorem pkDecode_fst (pk : Bytes) : (_root_.Fips204.pkDecode ml65 pk).1 = (Circuit.pkDecode pk).1 := by rewrite [Fips204.pkDecode_fun, Circuit.pkDecode]; rfl

theorem pkDecode_snd (pk : Bytes) (k : Fin 6) (n : Fin 256) : (_root_.Fips204.pkDecode ml65 pk).2[k][n] = (Circuit.pkDecode pk).2 k n := by
  have b1 : _root_.Fips204.bitlen (Common.q - 1) - _root_.Fips204.d = 10 := by decide +kernel
  simp only [_root_.Fips204.pkDecode, Circuit.pkDecode, b1, Fin.getElem_fin, Vector.getElem_ofFn, _root_.Fips204.simpleBitUnpack,
    Circuit.simpleBitUnpack, bytesToBits_eq, _root_.Fips204.bitsToInteger]
  rfl

theorem w1Encode_eq (w : Vector R 6) : _root_.Fips204.w1Encode ml65 w = Circuit.w1Encode fun k n => w[k][n] := by
  have one (v : R) : _root_.Fips204.simpleBitPack v 15 = Circuit.simpleBitPack (fun n => v[n]) 15 := by
    rw [Circuit.simpleBitPack, bitsToBytes_eq _ (32 * Circuit.bitlen 15) (packBits_length _ _), _root_.Fips204.simpleBitPack]
    congr 1
    have : v.toList = (List.finRange 256).map fun n => v[n] := List.ext_getElem (by simp) fun i _ _ => by simp
    rw [this, List.flatMap_map]
    simp only [integerToBits_eq]; rfl
  have : w.toList = (List.finRange 6).map fun k => w[k] := List.ext_getElem (by simp) fun i _ _ => by simp
  rw [_root_.Fips204.w1Encode, this, List.flatMap_map, Circuit.w1Encode]
  simp only [← one]; rfl

theorem useHint_eq (h : Bool) (r : Fq) : _root_.Fips204.useHint ml65 h r = Circuit.useHint h r.val := by
  have hr : ((r.val : ℕ) : ℤ) % Circuit.q = r.val := Int.emod_eq_of_lt (by omega) (by
    have : r.val < 8380417 := r.val_lt
    unfold Circuit.q; omega)
  have e : _root_.Fips204.decompose ml65 r = Circuit.decompose r.val := by
    simp only [_root_.Fips204.decompose, Circuit.decompose, hr]; rfl
  simp only [_root_.Fips204.useHint, Circuit.useHint, e]; rfl

theorem ntt_eq (w : Fin 256 → Fq) : Ring.ntt w = Ntt.ntt w := by
  have b : ∀ i < 256, Ring.bitRev8 i = Ntt.brv i := by decide +kernel
  rw [ntt_eq_eval]
  funext i
  simp only [evalNtt, Ntt.ntt, zetaAt, Ntt.root, b i i.2]

theorem intt_eq (w : Fin 256 → Fq) : Ring.intt w = Ntt.intt w :=
  (Ntt.intt_eq (by rw [← ntt_eq, Ring.ntt_intt])).symm

attribute [local irreducible] Ntt.ntt Ntt.intt in
/-- Line 9 of Algorithm 8. -/
theorem line9_eq (A : Vector (Vector Rq 5) 6) (z : Vector R 5) (a : R) (t1 : Vector R 6) (k : Fin 6) (n : Fin 256) :
    ((((sub (matrixVectorNTT A ((modq z).map _root_.Fips204.ntt))
      (scalarVectorNTT (_root_.Fips204.ntt (toRq a)) ((modq (t1.map (·.map (· * 2 ^ _root_.Fips204.d)))).map _root_.Fips204.ntt))).map _root_.Fips204.intt)[k][n]).val : ℤ) =
    line9 (fun k m i => A[k][m][i]) (fun m i => z[m][i]) (fun i => a[i]) (fun k i => t1[k][i]) k n := by
  have t (v : R) : (toRq v).get = red fun i => v[i] := funext fun _ => Vector.getElem_map ..
  have e : (sub (matrixVectorNTT A ((modq z).map _root_.Fips204.ntt))
      (scalarVectorNTT (_root_.Fips204.ntt (toRq a)) ((modq (t1.map (·.map (· * 2 ^ _root_.Fips204.d)))).map _root_.Fips204.ntt)))[k.val].get = fun s =>
      (∑ m : Fin 5, A[k][m][s] * Ring.ntt (red fun i => z[m][i]) s) -
        Ring.ntt (red fun i => a[i]) s * Ring.ntt (red fun i => t1[k][i] * 2 ^ Circuit.d) s := by
    rw [sub_get, matrix_get, scalar_get]
    funext s
    have : (fun i : Fin 256 => (t1[k.val].map (· * 2 ^ _root_.Fips204.d))[i]) = fun i => t1[k][i] * 2 ^ Circuit.d := by
      funext i; simp [Circuit.d, _root_.Fips204.d]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, modq, Vector.getElem_map, ntt_get, t, ntt_eq, this]
    rfl
  rw [line9, rep, intt_eq, ← e, ← intt_get]
  simp only [Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]

theorem loop_eq (x : ℕ → Fin 256) (hb : ℕ → Bool) (hh : ∀ k < 64, hb k = (x (k / 8)).val.testBit (k % 8))
    (l : List (Fin 256)) (m : ℕ) (hm : m ≤ 49) (c : Fin 256 → ℤ) (f : ℕ → ℤ) (hf : ∀ k : Fin 256, c k = f k) (c' : Fin 256 → ℤ)
    (h : sibLoop hb (steps (256 - m) m) c l = some c') :
    (l.foldl (ballStep 49 x) (f, 256 - m)).2 = 256 ∧ ∀ k : Fin 256, c' k = (l.foldl (ballStep 49 x) (f, 256 - m)).1 k := by
  have done (l : List (Fin 256)) (g : ℕ → ℤ) : l.foldl (ballStep 49 x) (g, 256) = (g, 256) := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.foldl_cons, ballStep, if_neg (by simp), ih]
  induction l generalizing m c f with
  | nil =>
    cases m with
    | zero => cases h; exact ⟨rfl, hf⟩
    | succ m => rw [steps_succ, sibLoop_nil_stream] at h; cases h
  | cons j l ih =>
    cases m with
    | zero => cases h; rw [Nat.sub_zero, done]; exact ⟨rfl, hf⟩
    | succ m =>
      have hi : (idx (256 - (m + 1))).val = 256 - (m + 1) := idx_val (by omega)
      rw [steps_succ, sibLoop_cons_stream] at h
      rw [List.foldl_cons, ballStep]
      by_cases cj : j ≤ idx (256 - (m + 1))
      · rw [if_pos cj, show 256 - (m + 1) + 1 = 256 - m by omega] at h
        rw [if_pos ⟨by simp only; omega, by rw [Fin.le_def, hi] at cj; exact cj⟩]
        simp only [show 256 - (m + 1) + 1 = 256 - m by omega]
        refine ih m (by omega) _ _ (fun k => ?_) h
        rw [hi, hh _ (by unfold τ; omega), show 256 - (m + 1) + τ - 256 = 256 - (m + 1) - (256 - 49) by
          unfold τ; omega]
        simp only [swapIn, Function.update_apply, Fin.ext_iff, hi, hf, sgn]
      · rw [if_neg cj, ← steps_succ] at h
        rw [if_neg (fun a => cj (by rw [Fin.le_def, hi]; exact a.2))]
        exact ih (m + 1) hm _ _ hf h

theorem sampleInBall_eq {B : ℕ} {ct : Bytes} {a : R} {b : Bound} (hb : b.ball = B)
    (h : sibCap Shake.shake256 B ct = some fun i => a[i]) : _root_.Fips204.sampleInBall ml65 real b ct = some a := by
  rw [sibCap, Hash.shake_eq, Ball.sampleInBall, h_length] at h
  split_ifs at h with h8
  rw [h_drop] at h
  have := loop_eq (real.H ct) _ (fun k hk => by
    rw [Ball.bytesToBits, h_take _ h8, h_getD _ (by omega)]) _ 49 le_rfl 0 (fun _ => 0) (fun _ => rfl) _ h
  rw [sampleInBall_eq_some (by decide), ballAfter, hb]
  exact this

theorem weight_eq (h : Vector R2 6) : (h.toList.map (·.count true)).sum = Circuit.weight fun k n => h[k][n] := by
  have one (v : R2) : v.count true = #{n : Fin 256 | v[n] = true} := by
    rw [← filter_length v, ← List.toFinset_card_of_nodup ((List.nodup_finRange 256).filter _)]
    congr 1; ext n; simp
  have : h.toList = List.ofFn fun k : Fin 6 => h[k] := List.ext_getElem (by simp) fun i _ _ => by
    rw [List.getElem_ofFn]; simp
  rw [this, List.map_ofFn, List.sum_ofFn, Circuit.weight, card_filter, Fintype.sum_prod_type]
  simp only [Function.comp, one, card_filter]

/-- Digits that give a short response, a light hint and the challenge of their own commitment hash unpack to a
signature that the standard's verifier accepts. -/
theorem accepts {pk M : Bytes} {b : Bound} {A : Vector (Vector Rq 5) 6} (hA : expandA ml65 real b (_root_.Fips204.pkDecode ml65 pk).1 = some A)
    (hpk : pk.length = 1952) (X : Digest.Digits) (z : Fin 5 → Circuit.Poly) (h : Hint) (c : Circuit.Poly) (ct : Bytes) (B : ℕ)
    (ez : ∀ (m : Fin 5) u, Digest.digit X m u + 1024 * Digest.digit X (5 + m) u - 524091 = z m u)
    (eh : ∀ (k : Fin 6) u, (Digest.digit X 10 u).toNat.testBit k = h k u)
    (ec : ∀ u, Digest.digit X 10 u / 64 % 2 - Digest.digit X 10 u / 128 % 2 = c u)
    (hz : ∀ m u, |z m u| ≤ 524091) (hw : Circuit.weight h ≤ 55)
    (hc : sibCap Shake.shake256 B ct = some c)
    (hct : ct = Shake.shake256 (Circuit.bytesToBits (Shake.shake256 (Circuit.bytesToBits
      (Shake.shake256 (Circuit.bytesToBits pk) 64 ++ M)) 64 ++ Circuit.w1Encode fun k n => Circuit.useHint (h k n)
        (line9 (fun k m i => A[k][m][i]) z c (Circuit.pkDecode pk).2 k n))) 48) :
    ∃ b', _root_.Fips204.verifyInternal ml65 real b' pk M (Digest.unpack real b pk M X) = some true := by
  simp only [Hash.shake_eq] at hct
  set Z : Vector R 5 := .ofFn fun m => .ofFn (z m) with hZ
  set H : Vector R2 6 := .ofFn fun k => .ofFn (h k) with hH
  set C : R := .ofFn c with hC
  have z' : (fun (m : Fin 5) (i : Fin 256) => Z[m][i]) = z := by funext m i; simp [Z]
  have h' : (fun (k : Fin 6) (i : Fin 256) => H[k][i]) = h := by funext m i; simp [H]
  have c' : (fun i : Fin 256 => C[i]) = c := by funext i; simp [C]
  have t' : (fun (k : Fin 6) (i : Fin 256) => (_root_.Fips204.pkDecode ml65 pk).2[k][i]) = (Circuit.pkDecode pk).2 := by
    funext k i; exact pkDecode_snd pk k i
  have small : ∀ (i : Fin 5) (j : Fin 256), |Z[i][j]| ≤ 524091 := fun i j => by
    have := hz i j
    rw [← z'] at this; exact this
  set w := (sub (matrixVectorNTT A ((modq Z).map _root_.Fips204.ntt)) (scalarVectorNTT (_root_.Fips204.ntt (toRq C))
    ((modq ((_root_.Fips204.pkDecode ml65 pk).2.map (·.map (· * 2 ^ _root_.Fips204.d)))).map _root_.Fips204.ntt))).map _root_.Fips204.intt with hw'
  have hct' : ct = real.h (real.h (real.h pk 64 ++ M) 64 ++
      _root_.Fips204.w1Encode ml65 (Vector.zipWith (Vector.zipWith (_root_.Fips204.useHint ml65)) H w)) 48 := by
    rw [hct, w1Encode_eq]
    congr 3
    funext k n
    have := line9_eq A Z C (_root_.Fips204.pkDecode ml65 pk).2 k n
    rw [z', c', t'] at this
    rw [← this, ← useHint_eq, ← h']
    simp only [Fin.getElem_fin, Vector.getElem_zipWith, w]
  have hwt : (H.toList.map (·.count true)).sum ≤ 55 := by rw [weight_eq, h']; exact hw
  have hu : Digest.unpack real b pk M X = _root_.Fips204.sigEncode ml65 ct Z H := by
    simp only [Digest.unpack, ez, eh, ec, hA]
    rw [if_neg (not_lt.2 hwt), hct']
  have hl : ct.length = ml65.lambda / 4 := by
    rw [hct', h_length, show ml65.lambda = 192 from rfl]
  have inside : Within (-(ml65.gamma1 : ℕ)) (ml65.gamma1 : ℕ) Z := fun i j => by
    have := abs_le.1 (small i j)
    rw [show ml65.gamma1 = 524288 by norm_num]
    constructor <;> omega
  obtain ⟨e1, e2⟩ := (Main.roundTrips ml65 (Or.inr (Or.inl (Eq.refl _)))).2.2 ct Z H hl inside hwt
  have hA' : expandA ml65 real { b with ball := B } (_root_.Fips204.pkDecode ml65 pk).1 = some A := hA
  have hC' : _root_.Fips204.sampleInBall ml65 real { b with ball := B } ct = some C := sampleInBall_eq rfl (by rw [c']; exact hc)
  have hn : _root_.Fips204.norm Z < ml65.gamma1 - ml65.beta := (norm_lt Z (by decide)).2 fun i j => by
    have := abs_le.1 (small i j)
    show _ < 524092
    omega
  refine ⟨{ b with ball := B }, ?_⟩
  rw [hu, _root_.Fips204.verifyInternal, verifyMu]
  simp only [e1, e2, hpk, (by decide +kernel : ml65.pkLen = 1952), ne_eq, not_true, or_self, if_false, hA', hC',
    bind, pure, Option.bind_some, hn, true_and, Option.some.injEq, decide_eq_true_eq]
  exact hct'

theorem sigDecode_eq (σ : Bytes) : Circuit.sigDecode σ = let s := _root_.Fips204.sigDecode ml65 σ
    (s.1, Lib.rows s.2.1, s.2.2.map Lib.rows) := by
  have f : @Lib.fit = @Adapt.fit := by
    funext n s; exact Vector.ext fun i _ => by
      by_cases h : i < s.length <;> simp [Lib.fit, Adapt.fit, List.getElem_append, h]
  rw [sigDecode_cut]
  delta Circuit.sigDecode; rewrite [Seal.wrap_eq]
  rw [f]; rfl

/-- Algorithm 8 over the circuit's primitives is that of the standard, where the matrix is that of ExpandA and
SampleInBall ends within B bytes. -/
theorem verifies {pk M σ : Bytes} {b : Bound} {A : Vector (Vector Rq 5) 6} {eA B c}
    (hA : expandA ml65 real b (_root_.Fips204.pkDecode ml65 pk).1 = some A)
    (he : eA (Circuit.pkDecode pk).1 = fun k m i => A[k][m][i]) (hpk : pk.length = 1952) (hσ : σ.length = 3309)
    (hc : sibCap Shake.shake256 B (σ.take 48) = some c) :
    _root_.Fips204.verifyInternal ml65 real { b with ball := B } pk M σ =
      some (Circuit.verifyInternal (fips Shake.shake256 eA) pk (Circuit.bytesToBits M) σ) := by
  have e1 : (_root_.Fips204.sigDecode ml65 σ).1 = σ.take 48 :=
    (congrArg (·.1) (sigDecode_eq σ)).symm.trans (by rw [Circuit.sigDecode]; rfl)
  have hA' : expandA ml65 real { b with ball := B } (_root_.Fips204.pkDecode ml65 pk).1 = some A := hA
  have hC : _root_.Fips204.sampleInBall ml65 real { b with ball := B } (σ.take 48) = some (.ofFn c) :=
    sampleInBall_eq rfl (hc.trans (congrArg some (funext fun i => by simp)))
  have t' : (Circuit.pkDecode pk).2 = fun (k : Fin 6) (i : Fin 256) => (_root_.Fips204.pkDecode ml65 pk).2[k][i] := by
    funext k i; exact (pkDecode_snd pk k i).symm
  have c' : c = fun i : Fin 256 => (Vector.ofFn c)[i] := by funext i; simp
  rw [verifyInternal_form, sigDecode_eq, _root_.Fips204.verifyInternal, verifyMu]
  generalize _root_.Fips204.sigDecode ml65 σ = s at e1
  obtain ⟨ct, Z, _ | H⟩ := s <;> obtain rfl : ct = _ := e1 <;>
    simp only [hpk, hσ, (by decide +kernel : ml65.pkLen = 1952), (by decide +kernel : ml65.sigLen = 3309), ne_eq, not_true,
      or_self, if_false, hA', hC, bind, pure, Option.bind_some, Option.map_none, Option.map_some, Option.elim_none,
      Option.elim_some, Option.some.injEq, fips, he, sibFips_of_cap Shake.isXof hc, ← Shake.bytesToBits_append, Hash.shake_eq]
  rw [Bool.decide_and]
  refine congrArg₂ _ (decide_eq_decide.2 ((norm_lt Z (by decide)).trans (forall₂_congr fun i j => ?_)))
    (decide_eq_decide.2 (Eq.congr_right ?_))
  · show _ < 524092 ↔ |Z[i][j]| < 524092
    rw [abs_lt]; omega
  · rw [w1Encode_eq]
    congr 3
    funext k n
    have := line9_eq A Z (.ofFn c) (_root_.Fips204.pkDecode ml65 pk).2 k n
    rw [← c', ← t'] at this
    refine .trans ?_ (congrArg (Circuit.useHint _) this)
    rw [← useHint_eq]
    simp only [Fin.getElem_fin, Vector.getElem_zipWith, Lib.rows]

end Aggregate.Built.Std
