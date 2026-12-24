import Refine.Nilas.Witness.Stock
import Refine.Nilas.Witness.HostSigns
/-! # A table of H under which FIPS 204 makes keys whose secrets hold only ones, and signs in its first pass -/
noncomputable section
namespace Refine.Nilas.Code.Quietly
open Common Fips204
set_option maxRecDepth 100000

/-- Bytes that ExpandMask reads as 0 and on which SampleInBall ends. -/
def pat (i : ℕ) : Fin 256 := [0, 0, 8, 0, 128].getD (i % 5) 0
/-- A byte whose halves ExpandS reads as 1. -/
def still (p : Fips204.Params) : Fin 256 := if p.eta = 4 then 0x33 else 0x11
/-- The seed 0 gives `ρ₁` and each other seed `ρ₂`, each with ones after it. -/
def table (p : Fips204.Params) (ρ₁ ρ₂ : Rho) (x : Bytes) : Long := fun i =>
  if x.length = 34 then (List.ofFn (if x.head? = some 0 then ρ₁ else ρ₂)).getD i 1
  else if x.length = 66 ∧ x.head? = some 1 then still p else pat i

abbrev zq (n : ℕ) : Vector Rq n := .replicate n (.replicate 256 0)
abbrev zz (n : ℕ) : Vector R n := .replicate n (.replicate 256 0)
theorem ntt_zero : ntt (.replicate 256 0) = .replicate 256 0 := get_ext (by
  rw [ntt_get]; funext i; simp [Ntt.ntt, Vector.get])
theorem intt_zero : intt (.replicate 256 0) = .replicate 256 0 := by
  have := intt_ntt (.replicate 256 0); rwa [ntt_zero] at this
variable {n k : ℕ}
theorem modq_zz : Fips204.modq (zz n) = zq n := by simp [Fips204.modq, toRq]
theorem map_ntt : (zq n).map ntt = zq n := by simp [ntt_zero]
theorem matrix_zero (A : Vector (Vector Rq n) k) : matrixVectorNTT A (zq n) = zq k :=
  Vector.ext fun i hi => get_ext (by
    rw [show (matrixVectorNTT A (zq n))[i] = (matrixVectorNTT A (zq n))[(⟨i, hi⟩ : Fin k)] from rfl, matrixVectorNTT_get]
    funext j; simp [Vector.get])
theorem scalar_zero (c : Rq) : scalarVectorNTT c (zq n) = zq n := by
  ext i hi j hj; simp [scalarVectorNTT, multiplyNTT]
theorem add_zero' : add (zq n) (zq n) = zq n := by ext i hi j hj; simp [add]
theorem sub_zero' : sub (zq n) (zq n) = zq n := by ext i hi j hj; simp [sub]
theorem centre_zero : Fips204.centre (zq n) = zz n := by ext i hi j hj; simp [Fips204.centre, modpm]
theorem norm_zero' : norm (zz n) = 0 := Nat.le_zero.1 ((norm_le _ _).2 fun i j => by simp)

variable {p : Fips204.Params} (hp : p = ml65 ∨ p = ml87) {ρ₁ ρ₂ : Rho} {G : Stream}
theorem h_pat {x : Bytes} (h1 : x.length ≠ 34) (h2 : ¬ (x.length = 66 ∧ x.head? = some 1)) {m : ℕ} (hm : m ≤ 1024) :
    (xofOf (table p ρ₁ ρ₂) G).h x m = List.ofFn fun i : Fin m => pat i := by
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [xofOf, dif_pos (i.isLt.trans_le hm), table, if_neg h1, if_neg h2]
theorem digits_pat : ∀ i : Fin 256, Pack.number (List.ofFn fun i : Fin 640 => pat i) / 2 ^ (20 * i.val) % 2 ^ 20 = 2 ^ 19 := by
  decide +kernel
theorem mask_pat : bitUnpack (List.ofFn fun i : Fin 640 => pat i) (2 ^ 19 - 1) (2 ^ 19) = .replicate 256 0 :=
  Vector.ext fun i hi => (bitUnpack_get _ _ _ ⟨i, hi⟩).trans (by
    rw [bitlens.2.2.2.2.2.1, digits_pat ⟨i, hi⟩, Vector.getElem_replicate]; norm_num)
def turns (i : ℕ) (j : Fin 256) : ℕ := if i < 256 ∧ j.val ≤ i then i + 1 else i
theorem fold_turns (q : Fips204.Params) (h : Bits) (l : Bytes) (s : R × ℕ) : (l.foldl (vstep q h) s).2 = l.foldl turns s.2 := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, List.foldl_cons, ih, vstep, turns]; split <;> rfl
theorem turns_pat : ∀ p ∈ [ml65, ml87], ((List.ofFn fun i : Fin 256 => pat i).drop 8).foldl turns (256 - p.tau) = 256 := by
  decide +kernel
theorem halves_still : ∀ p ∈ [ml65, ml87], [(still p).val % 16, (still p).val / 16].filterMap (coeffFromHalfByte p) = [1, 1] := by
  decide +kernel
theorem flat_zero (m : ℕ) : (List.replicate m ([1, 1] : List ℤ)).flatten = .replicate (2 * m) 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl
theorem bounded_still (p) (hp : p ∈ [ml65, ml87]) :
    rejBoundedPoly p ⟨fun _ _ => still p, fun _ _ => 0⟩ Mldsa.used [] = some (.replicate 256 1) := by
  rw [rejBoundedPoly, Xof.h, List.ofFn_const, List.flatMap, List.map_replicate, halves_still p hp, flat_zero, first256_eq_some]
  refine ⟨by rw [List.length_replicate]; decide, fun j => ?_⟩
  rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact j.isLt.trans_le (by decide)), List.getElem_replicate]; simp
theorem ball_ends {ct : Bytes} (h : ct.length = 48 ∨ ct.length = 64) (q : Fips204.Params) (hq : q = ml65 ∨ q = ml87) :
    (sampleInBall q (xofOf (table p ρ₁ ρ₂) G) Mldsa.used ct).isSome := by
  rw [sampleInBall_fold, show Mldsa.used.ball = 256 from rfl, h_pat (m := 256) (by omega) (by omega) (by decide)]
  have e := fun h => (fold_turns q h ((List.ofFn fun i : Fin 256 => pat i).drop 8) (.replicate _ 0, 256 - q.tau)).trans
    (turns_pat q (by simpa using hq))
  generalize (List.ofFn fun i : Fin 256 => pat i).drop 8 = l at e ⊢
  simp only [e, if_true, Option.isSome_some]
include hp
theorem expandS_zero {r : Bytes} (l : r.length = 64) (h : r.head? = some 1) :
    expandS p (xofOf (table p ρ₁ ρ₂) G) Mldsa.used r = some (ones _, ones _) := by
  have one (j : ℕ) : rejBoundedPoly p (xofOf (table p ρ₁ ρ₂) G) Mldsa.used (r ++ integerToBytes j 2) = some (.replicate 256 1) := by
    rw [← bounded_still p (by simpa using hp), rejBoundedPoly, rejBoundedPoly]
    refine congrArg (fun x : Bytes => first256 (x.flatMap _)) (congrArg List.ofFn (funext fun i => ?_))
    have : (r ++ integerToBytes j 2).length = 66 := by simp [integerToBytes, l]
    have hd : (r ++ integerToBytes j 2).head? = some 1 := by rw [List.head?_append, h]; rfl
    simp only [xofOf, dif_pos (i.isLt.trans_le (by decide : Mldsa.used.bounded ≤ 1024)), table, this, hd]
    simp
  have all {m : ℕ} (f : Fin m → ℕ) : (every fun j : Fin m => rejBoundedPoly p (xofOf (table p ρ₁ ρ₂) G) Mldsa.used
      (r ++ integerToBytes (f j) 2)) = some (ones m) := (every_eq_some _ _).2 fun j => by rw [one]; simp [ones]
  rw [expandS, all, all]; rfl
/-- KeyGen gives the key of these secrets at the seed that the table names. -/
theorem keyGen_ones (ξ : Coins) (ρ : Rho) (hρ : ρ = if ξ 0 = 0 then ρ₁ else ρ₂) {A}
    (hA : expandA p ⟨fun _ _ => 0, G⟩ Mldsa.used (List.ofFn ρ) = some A) : ∃ sk,
    keyGenInternal p (xofOf (table p ρ₁ ρ₂) G) Mldsa.used (List.ofFn ξ) = some (keyOfOnes p ρ A, sk) := by
  have ex : (xofOf (table p ρ₁ ρ₂) G).h (List.ofFn ξ ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) 128 =
      List.ofFn ρ ++ .replicate 96 1 := by
    have l : (List.ofFn ξ ++ integerToBytes p.k 1 ++ integerToBytes p.l 1).length = 34 := by simp [integerToBytes]
    have hd : (List.ofFn ξ ++ integerToBytes p.k 1 ++ integerToBytes p.l 1).head? = some (ξ 0) := by rewrite [Fips204.integerToBytes_fun]; rfl
    refine List.ext_getElem (by simp [Xof.h]) fun i h1 h2 => ?_
    have hi : i < 128 := by simpa [Xof.h] using h1
    simp only [Xof.h, List.getElem_ofFn, xofOf, dif_pos (show i < 1024 by omega), table, if_pos l, hd, Option.some.injEq, ← hρ]
    by_cases c : i < 32
    · rw [List.getElem_append_left (by simpa using c), List.getD_eq_getElem _ _ (by simpa using c)]
    · rw [List.getElem_append_right (by simpa using c), List.getD_eq_default _ _ (by simpa using c), List.getElem_replicate]
  have e1 : Fips204.part (List.ofFn ρ ++ List.replicate 96 1) 0 32 = List.ofFn ρ := by
    rw [Fips204.part, List.drop_zero, List.take_left' List.length_ofFn]
  have e2 : Fips204.part (List.ofFn ρ ++ List.replicate 96 1) 32 64 = List.replicate 64 1 := by
    rw [Fips204.part, List.drop_left' List.length_ofFn]; rfl
  replace hA : expandA p (xofOf (table p ρ₁ ρ₂) G) Mldsa.used (List.ofFn ρ) = some A :=
    (expandA_congr (X := xofOf (table p ρ₁ ρ₂) G) (X' := ⟨fun _ _ => 0, G⟩) rfl _).trans hA
  simp only [keyGenInternal, ex, e1, e2, hA, expandS_zero hp List.length_replicate rfl, Option.bind_eq_bind, Option.bind_some]
  exact ⟨_, rfl⟩
omit hp in
theorem centre_small {x : ℤ} (h : x.natAbs < 261888) : modpm (x : Fq).val q = x := by
  have := ZMod.val_intCast (n := q) x
  simp only [modpm, q, this] at this ⊢
  split_ifs <;> omega
theorem bits_small {x : ℤ} (h : x.natAbs < 261888) : highBits p x = 0 ∧ lowBits p x = x := by
  have v := ZMod.val_intCast (n := q) x
  have c := dec_char (p := p) (G := 261888) (.inr rfl) (by rcases hp with rfl | rfl <;> rfl) (x : Fq)
  rw [v] at c
  simp only [q] at c
  omega
/-- Sign returns under each key of KeyGen, on each message and all coins. -/
theorem sign_any {pk sk : Bytes} (l : sk.length = p.skLen) (h : Paired p (xofOf (table p ρ₁ ρ₂) G) Mldsa.used pk sk)
    (M : Bytes) (rnd : Coins) : (signInternal p (xofOf (table p ρ₁ ρ₂) G) Mldsa.used sk M (List.ofFn rnd)).isSome := by
  obtain ⟨A, hA, n1, n2, e0, -⟩ := h
  have lK : (skDecode p sk).K.length = 32 ∧ (skDecode p sk).tr.length = 64 := by
    have : 128 ≤ sk.length := by rw [l]; rcases hp with rfl | rfl <;> decide
    simp only [skDecode, Fips204.part, List.length_take, List.length_drop]; omega
  have n0 : norm (skDecode p sk).t0 ≤ 4096 := (norm_le ..).2 fun i j => by
    rw [e0]
    simp only [Fin.getElem_fin, Vector.getElem_map]
    generalize (add _ _)[i.val][j.val] = r
    have := power2Round_spec r
    generalize power2Round r = y at this ⊢
    obtain ⟨r1, r0⟩ := y
    simp only at this ⊢
    omega
  rw [signInternal, signMu]
  clear e0
  generalize skDecode p sk = s at *
  generalize hmu : (xofOf (table p ρ₁ ρ₂) G).h (s.tr ++ M) 64 = mu
  have lm : mu.length = 64 := hmu ▸ List.length_ofFn
  dsimp only
  rw [h_pat (x := s.K ++ List.ofFn rnd ++ mu) (by simp [lK, lm]) (by simp [lK, lm]) (by decide)]
  have mask : expandMask p (xofOf (table p ρ₁ ρ₂) G) (List.ofFn fun i : Fin 64 => pat i) 0 = zz _ := Vector.ext fun r hr => by
    have g : p.gamma1 = 2 ^ 19 := by rcases hp with rfl | rfl <;> rfl
    simp only [expandMask, Vector.getElem_ofFn, g, show 32 * (1 + bitlen (2 ^ 19 - 1)) = 640 by rw [bitlens.2.2.2.1]]
    rw [h_pat (by simp [integerToBytes]) (fun c => by cases c.2) (by decide), mask_pat, Vector.getElem_replicate]
  have hb : highBits p 0 = 0 := by rcases hp with rfl | rfl <;> decide +kernel
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (ball_ends (p := p) (ρ₁ := ρ₁) (ρ₂ := ρ₂) (G := G)
    (ct := (xofOf (table p ρ₁ ρ₂) G).h (mu ++ w1Encode p (zz _)) (p.lambda / 4))
    (by rw [Xof.h, List.length_ofFn]; rcases hp with rfl | rfl <;> decide) p hp)
  obtain ⟨tau, eta, g1, g2, om⟩ : p.tau ≤ 60 ∧ p.eta ≤ 4 ∧ 300 < p.gamma1 - p.beta ∧ (300 < p.gamma2 - p.beta ∧ p.gamma2 = 261888) ∧
    0 ≤ p.omega := by rcases hp with rfl | rfl <;> decide
  have small {n} (u : Vector R n) (B) (hu : norm u ≤ B) (i : Fin n) (j : Fin 256) : ∃ x : ℤ, x.natAbs ≤ 60 * B ∧
      ((scalarVectorNTT (ntt (toRq c)) ((Fips204.modq u).map ntt)).map intt)[i.val][j.val] = x := by
    obtain ⟨x, hx, e⟩ := short c u B hu i i.isLt j
    rw [(sampleInBall_weight (by omega) hc).2] at hx
    exact ⟨x, hx.trans (Nat.mul_le_mul_right _ tau), e⟩
  have first : ∃ v, attempt p (xofOf (table p ρ₁ ρ₂) G) Mldsa.used A ((Fips204.modq s.s1).map ntt) ((Fips204.modq s.s2).map ntt)
      ((Fips204.modq s.t0).map ntt) mu (List.ofFn fun i : Fin 64 => pat i) 0 = some (some v) := by
    have a1 := small _ _ (n1.trans eta)
    have a2 := small _ _ (n2.trans eta)
    have a0 := small _ _ n0
    simp only [attempt, mask, modq_zz, ntt_zero, matrix_zero, intt_zero, Vector.map_replicate, hb, hc, Option.bind_eq_bind,
      Option.bind_some]
    generalize (scalarVectorNTT (ntt (toRq c)) ((Fips204.modq s.s1).map ntt)).map intt = u1 at a1 ⊢
    generalize (scalarVectorNTT (ntt (toRq c)) ((Fips204.modq s.s2).map ntt)).map intt = u2 at a2 ⊢
    generalize (scalarVectorNTT (ntt (toRq c)) ((Fips204.modq s.t0).map ntt)).map intt = u0 at a0 ⊢
    have hint : Vector.zipWith (Vector.zipWith (Fips204.makeHint p)) (neg u0) (add (sub (zq p.k) u2) u0) =
        .replicate _ (.replicate _ false) := by
      ext i hi j hj
      obtain ⟨x, hx, ex⟩ := a2 ⟨i, hi⟩ ⟨j, hj⟩
      obtain ⟨y, hy, ey⟩ := a0 ⟨i, hi⟩ ⟨j, hj⟩
      simp only [neg, add, sub, Fips204.makeHint, Vector.getElem_zipWith, Vector.getElem_map, Vector.getElem_replicate, ex, ey]
      rw [show (0 - x + y : Fq) + -y = ((-x : ℤ) : Fq) by push_cast; ring, show (0 - x + y : Fq) = ((y - x : ℤ) : Fq) by push_cast; ring,
        (bits_small hp (by omega)).1, (bits_small hp (by omega)).1]
      simp
    rw [if_neg (not_or.2 ⟨not_le.2 ((norm_lt _ (by omega)).2 fun i j => ?_), not_le.2 ((norm_lt _ (by omega)).2 fun i j => ?_)⟩),
      hint, if_neg (not_or.2 ⟨not_le.2 ((norm_lt _ (by omega)).2 fun i j => ?_), by
        simp only [Vector.toList_replicate, List.map_replicate, Vector.count_replicate]; simp⟩)]
    · exact ⟨_, rfl⟩
    · obtain ⟨x, hx, e⟩ := a0 i j
      simp only [Fips204.centre, Fin.getElem_fin, Vector.getElem_map, e]
      rw [centre_small (by omega)]; omega
    · obtain ⟨x, hx, e⟩ := a1 i j
      simp only [Fips204.centre, add, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_zipWith, Vector.getElem_replicate, e, zero_add]
      rw [centre_small (by omega)]; omega
    · obtain ⟨x, hx, e⟩ := a2 i j
      simp only [sub, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_zipWith, Vector.getElem_replicate, e]
      rw [show (0 - x : Fq) = ((-x : ℤ) : Fq) by push_cast; ring, (bits_small hp (by omega)).2]; omega
  obtain ⟨v, hv⟩ := first
  have loop := (attempts_eq_some (p := p) (attempt p (xofOf (table p ρ₁ ρ₂) G) Mldsa.used A ((Fips204.modq s.s1).map ntt)
    ((Fips204.modq s.s2).map ntt) ((Fips204.modq s.t0).map ntt) mu (List.ofFn fun i : Fin 64 => pat i)) Mldsa.used.tries 0 v).2
    ⟨0, by decide, hv, nofun⟩
  simp only [Option.mem_def.1 hA, loop, Option.bind_eq_bind, Option.bind_some]
  rfl
/-- Under the matrix whose transformed entries hold only 8192, the high part of the key holds only the number of columns. -/
theorem ones_filled (ρ : Rho) : Mldsa.Filled p (keyOfOnes p ρ (.replicate _ (.replicate _ (.replicate 256 8192)))) := by
  have m : matrixVectorNTT (.replicate p.k (.replicate p.l (.replicate 256 8192))) ((Fips204.modq (ones p.l)).map ntt) =
      .replicate _ (ntt (.replicate 256 (p.l * 8192))) := Vector.ext fun i hi => get_ext (by
    rw [show ∀ v : Vector Rq p.k, v[i] = v[(⟨i, hi⟩ : Fin p.k)] from fun _ => rfl, matrixVectorNTT_get]
    funext j
    have e (c : Fq) : (ntt (.replicate 256 c)).get j = c * (ntt (.replicate 256 1)).get j := by
      rw [show ∀ w : Rq, w.get j = w[j] from fun _ => rfl, show (ntt (.replicate 256 1)).get j = (ntt (.replicate 256 1))[j] from rfl,
        ntt_eval, ntt_eval, Finset.mul_sum]
      simp
    simp only [ones, Fips204.modq, toRq, Vector.map_replicate, Vector.getElem_replicate, Fin.getElem_fin, Int.cast_one, Finset.sum_apply,
      Pi.mul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e (p.l * 8192), show (Vector.replicate 256 (8192 : Fq)).get j = 8192 from Vector.getElem_replicate _, mul_assoc])
  have r : (power2Round (p.l * 8192 + 1)).1 = p.l := by rcases hp with rfl | rfl <;> decide +kernel
  have t : (add ((Vector.replicate p.k (ntt (.replicate 256 (p.l * 8192)))).map intt) (Fips204.modq (ones p.k))).map
      (·.map fun r => (power2Round r).1) = .replicate _ (.replicate _ (p.l : ℤ)) := by
    ext i hi j hj; simp [add, ones, Fips204.modq, toRq, intt_ntt, r]
  have l : 0 < p.l ∧ p.l < 1023 := by rcases hp with rfl | rfl <;> decide
  obtain ⟨p1, p2⟩ := pk_trip (p := p) (List.ofFn ρ) (.replicate _ (.replicate _ (p.l : ℤ))) List.length_ofFn fun i j => by
    simp only [Fin.getElem_fin, Vector.getElem_replicate]; omega
  have z : Mldsa.ends (.replicate _ (p.l : ℤ)) = 0 := by
    rw [Mldsa.ends, List.countP_eq_zero]
    simp only [Vector.toList_replicate, List.mem_replicate, decide_eq_true_eq]
    rintro _ ⟨-, rfl⟩; omega
  rw [keyOfOnes, m, t]
  exact ⟨p1, by rw [p2]; simp [z]⟩
end Refine.Nilas.Code.Quietly
