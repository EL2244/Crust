import Aggregate.Inner.Proof.RingCheckBase.BAlg
import Aggregate.Inner.Proof.RingCheckBase.Words

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

theorem np_even (n : ℕ) : np n % 2 = 0 := by unfold np; omega

theorem queryList_length {t capLog : ℕ} (ht : t < 2 ^ (capLog + 1))
    (wd : Query t capLog → Fin (2 ^ 64)) : (queryList t capLog wd).length = t := by
  unfold queryList
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_reverse, List.sum_reverse]
  rw [← Fin.sum_univ_def (fun f : Fin (capLog + 1) => if t.testBit f then 2 ^ (f : ℕ) else 0),
    Fin.sum_univ_eq_sum_range (fun f => if t.testBit f then 2 ^ f else 0), sum_set_bits _ _ ht]

theorem queryList_mem {t capLog : ℕ} (ht : t < 2 ^ (capLog + 1))
    (wd : Query t capLog → Fin (2 ^ 64)) (j : Query t capLog) :
    ∃ q < t, (queryList t capLog wd).getD q 0 = queryAt j.1 j.2 (wd j) := by
  have hm : queryAt j.1 j.2 (wd j) ∈ queryList t capLog wd := by
    unfold queryList
    rw [List.mem_flatMap]
    exact ⟨j.1, by simp, List.mem_map.2 ⟨j.2, List.mem_finRange _, rfl⟩⟩
  obtain ⟨q, hq, e⟩ := List.getElem_of_mem hm
  exact ⟨q, by rwa [queryList_length ht] at hq, by rw [List.getD_eq_getElem _ _ hq, e]⟩

noncomputable def zAt (π : Fin 2) (x : ℕ × ℕ) : F π :=
  algebraMap (ZMod (prime π)) (F π) (regPoint π x)

theorem val_cast (π : Fin 2) (x : ZMod (prime π)) :
    ((x.val : ℕ) : F π) = algebraMap (ZMod (prime π)) (F π) x := by
  haveI : NeZero (prime π) := ⟨(prime_prime π).ne_zero⟩
  conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem inner_limb (l : Decode.InnerStmt) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) (i : ℕ) :
    (limb β (leafItem β l n π x (i / 2)) (i % 2) : F π) =
      if i < (if π = 0 then 276 else 128) + np n then
        algebraMap (ZMod (prime π)) (F π) (leafVal l n π (regPoint π x) i) else 0 := by
  haveI : NeZero (prime π) := ⟨(prime_prime π).ne_zero⟩
  have hnp := np_even n
  have hb : (if π = 0 then 276 else 128) % 2 = 0 := by split <;> rfl
  generalize hB : (if π = 0 then 276 else 128) = b at hb
  unfold leafItem
  rw [hB]
  by_cases hi : i < b + np n
  · rw [if_pos hi, if_pos (by omega), ← val_cast]
    have := limb_pair β
      ((ZMod.val_lt (leafVal l n π (regPoint π x) (2 * (i / 2)))).trans (prime_lt π))
      ((ZMod.val_lt (leafVal l n π (regPoint π x) (2 * (i / 2) + 1))).trans (prime_lt π))
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [h, this.1, show 2 * (i / 2) = i by omega]
    · rw [h, this.2, show 2 * (i / 2) + 1 = i by omega]
  · rw [if_neg hi, if_neg (by omega), limb_zero, Nat.cast_zero]

theorem map_keyCol (l : Decode.InnerStmt) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) (c h : ℕ) :
    algebraMap (ZMod (prime π)) (F π) (keyCol l n π (regPoint π x) c h) =
      ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64, (l.R π i c (64 * h + k) : F π) * zAt π x ^ (64 * i + k) := by
  unfold keyCol zAt
  simp only [map_sum, map_mul, map_pow, map_intCast]

theorem inner_key (l : Decode.InnerStmt) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) {c h : ℕ} (hc : c < 69) (hh : h < 4) :
    (limb β (leafItem β l n π x (leafCol n c h / 2)) (leafCol n c h % 2) : F π) =
      ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64,
        (keyRow l π i c (64 * h + k) : F π) * zAt π x ^ (64 * i + k) := by
  rw [inner_limb]
  by_cases h37 : 37 ≤ c
  · have e : leafCol n c h = 4 * (c - 37) + h := if_pos h37
    rw [e, if_pos (by split <;> omega), leafVal, if_pos (by omega),
      show 37 + (4 * (c - 37) + h) / 4 = c by omega, show (4 * (c - 37) + h) % 4 = h by omega,
      map_keyCol]
    simp only [keyRow, if_neg (show ¬ (π = 1 ∧ c < 37) by omega)]
  · have e : leafCol n c h = 128 + np n + 4 * c + h := if_neg h37
    by_cases hπ : π = 0
    · rw [e, if_pos hπ, if_pos (by omega), leafVal, if_neg (by omega), if_neg (by omega),
        show (128 + np n + 4 * c + h - 128 - np n) / 4 = c by omega,
        show (128 + np n + 4 * c + h - 128 - np n) % 4 = h by omega, map_keyCol]
      simp only [keyRow, if_neg (show ¬ (π = 1 ∧ c < 37) by omega)]
    · rw [e, if_neg hπ, if_neg (by omega)]
      simp only [keyRow, if_pos (show π = 1 ∧ c < 37 by omega), Int.cast_zero, zero_mul,
        sum_const_zero]

theorem inner_pow (l : Decode.InnerStmt) (n : ℕ) (π : Fin 2) (x : ℕ × ℕ) {j : ℕ} (hj : j < np n) :
    (limb β (leafItem β l n π x ((128 + j) / 2)) ((128 + j) % 2) : F π) = zAt π x ^ powExp n j := by
  rw [inner_limb, if_pos (by split <;> omega), leafVal, if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left, map_pow, zAt]

variable [Fintype K] (l : Decode.InnerStmt) (n nq : ℕ) (t₀ : Items K) (mu : Fin 9 → K)
  (qs : List (ℕ × ℕ)) (s : Rounds K) (fu : Read K 2 2) (π : Fin 2)

theorem packB_lt {i : ℕ} (h : i < 5 * n + 277) : packB β l n nq t₀ mu qs s fu π i = t₀ π i :=
  if_pos h

omit [Fintype K] in
theorem valsA_congr {t t' : Items K} (h : ∀ i < 5 * n + 277, t π i = t' π i) :
    valsA β n π t = valsA β n π t' := by
  unfold valsA
  rw [ValsA.mk.injEq]
  refine ⟨by rw [h _ (by omega)], by rw [h _ (by omega)], by rw [h _ (by omega)],
    funext fun k => ?_, funext fun k => ?_, funext fun k => ?_, funext fun k => ?_,
    funext fun k => funext fun j => ?_⟩
  all_goals
    split
    · rw [h _ (by omega)]
    · rfl

theorem valsA_packB : valsA β n π (packB β l n nq t₀ mu qs s fu) = valsA β n π t₀ :=
  valsA_congr β n π fun _ hi => packB_lt β l n nq t₀ mu qs s fu π hi

theorem packB_mu : (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).mu = chalF β π (point mu) := by
  show chalF β π (packB β l n nq t₀ mu qs s fu π (5 * n + 277)) = _
  unfold packB itemsA
  rw [if_neg (by omega), if_pos rfl]

theorem packB_inner {q : ℕ} (hq : q < nq) (i : ℕ) :
    (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).leaf q i =
      (limb β (leafItem β l n π (qs.getD q 0) (i / 2)) (i % 2) : F π) := by
  show (if q < nq then
    (limb β (packB β l n nq t₀ mu qs s fu π (5 * n + 278 + q) (i / 2)) (i % 2) : F π) else 0) = _
  unfold packB itemsA
  rw [if_pos hq, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem packB_y : (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).y = cut (n + 6) (xOf β π s) := by
  funext k
  show (if k < n + 6 then chalF β π (packB β l n nq t₀ mu qs s fu π
    (5 * n + 278 + nq + 3 * (n + 5 - k) + 2)) else 0) = if k < n + 6 then chalF β π (s.2 k) else 0
  split
  · unfold packB itemsA
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      if_pos (by omega),
      show n + 5 - (5 * n + 278 + nq + 3 * (n + 5 - k) + 2 - (5 * n + 278 + nq)) / 3 = k by omega]
  · rfl

theorem packB_m {k j : ℕ} (hk : k < n + 6) (hj : j < 2) :
    (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).m k j = dOf β π s k j := by
  show (if k < n + 6 ∧ j < 2 then readF β π (packB β l n nq t₀ mu qs s fu π
    (5 * n + 278 + nq + 3 * (n + 5 - k) + j)) else 0) = readF β π (s.1 k π j)
  unfold packB itemsA
  rw [if_pos ⟨hk, hj⟩, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    if_neg (by omega),
    show n + 5 - (5 * n + 278 + nq + 3 * (n + 5 - k) + j - (5 * n + 278 + nq)) / 3 = k by omega,
    show (5 * n + 278 + nq + 3 * (n + 5 - k) + j - (5 * n + 278 + nq)) % 3 = j by omega]

theorem packB_f : (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).f = readF β π (fu.items π 0) := by
  show readF β π (packB β l n nq t₀ mu qs s fu π (8 * n + 296 + nq)) = _
  unfold packB itemsA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.sub_self]

theorem packB_u : (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).u = readF β π (fu.items π 1) := by
  show readF β π (packB β l n nq t₀ mu qs s fu π (8 * n + 297 + nq)) = _
  unfold packB itemsA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 8 * n + 297 + nq - (8 * n + 296 + nq) = 1 by omega]

theorem check2_packB (hn : Even n) (V : ValsA (F π)) (f : ℕ → ℕ → F π) (eh : ℕ → F π)
    (hu : readF β π (fu.items π 1) = eExt n eh (cut (n + 6) (xOf β π s)))
    (hf : readF β π (fu.items π 0) = fExt n 6 f (cut (n + 6) (xOf β π s))) :
    (valsB β n nq π (packB β l n nq t₀ mu qs s fu)).Check2 V n nq ↔
      rounds (fun j c => stepR (dOf β π s j) (xOf β π s j) c) (n + 6)
        (V.batch + ∑ q ∈ range nq, chalF β π (point mu) ^ (nq - q) *
          pv n 6 (fold V (keyRow l π)) (zAt π (qs.getD q 0))) =
      Psi n 6 nq f eh V.r (chalF β π (point mu)) (fun q => zAt π (qs.getD q 0))
        (cut (n + 6) (xOf β π s)) := by
  rw [check2_iff _ V hn nq (keyRow l π) (fun q => zAt π (qs.getD q 0)) f eh
    (fun q hq c hc h hh => by rw [packB_inner _ _ _ _ _ _ _ _ _ _ hq, inner_key _ _ _ _ _ hc hh])
    (fun q hq j hj => by rw [packB_inner _ _ _ _ _ _ _ _ _ _ hq, inner_pow _ _ _ _ _ hj])
    (by rw [packB_u, packB_y, hu]) (by rw [packB_f, packB_y, hf]), packB_mu, packB_y,
    rounds_congr (g := fun j c => stepR (dOf β π s j) (xOf β π s j) c) (n + 6) _ fun j hj => ?_]
  funext c
  unfold ValsB.regStep stepR
  rw [packB_m _ _ _ _ _ _ _ _ _ _ hj (by norm_num), packB_m _ _ _ _ _ _ _ _ _ _ hj (by norm_num),
    packB_y, show cut (n + 6) (xOf β π s) j = xOf β π s j from if_pos hj]

end Aggregate.Iop.Inner.FrontProof

namespace Aggregate.Iop.Inner
open Aggregate.Iop.Inner.FrontProof

theorem FrontProof.chance_start {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (π : Fin 2) {n t capLog : ℕ} (hc : capLog ≤ 13)
    (ht : t < 2 ^ (capLog + 1)) (b r : F π) (f g : ℕ → ℕ → F π) (eh : ℕ → F π)
    (hb : b ≠ bv n 6 f eh r) :
    Compressed.chance {d : (Query t capLog → Fin (2 ^ 64)) × (Fin 9 → K) |
      b + ∑ q ∈ range t, chalF β π (point d.2) ^ (t - q) *
          pv n 6 f (zAt π ((queryList t capLog d.1).getD q 0)) =
        bv n 6 g eh r + ∑ q ∈ range t, chalF β π (point d.2) ^ (t - q) *
          pv n 6 g (zAt π ((queryList t capLog d.1).getD q 0))} ≤
      ((64 * 2 ^ n - 1) / (8192 * 512)) ^ t + t * eps 1 := by
  have he : eps π ≤ eps 1 := by
    fin_cases π
    exacts [eps_le.1, le_rfl]
  have h1 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  by_cases hfg : ∀ i < 2 ^ n, ∀ l < 2 ^ 6, f i l = g i l
  · have e1 : bv n 6 g eh r = bv n 6 f eh r := sum_congr rfl fun i hi => sum_congr rfl fun l hl => by
      rw [hfg i (mem_range.1 hi) l (mem_range.1 hl)]
    have e2 : ∀ z, pv n 6 g z = pv n 6 f z := fun z =>
      sum_congr rfl fun i hi => sum_congr rfl fun l hl => by
        rw [hfg i (mem_range.1 hi) l (mem_range.1 hl)]
    refine (chance_mono (B := ∅) fun d hd => ?_).trans ?_
    · simp only [Set.mem_setOf_eq, e1, e2] at hd
      exact hb (add_right_cancel hd)
    · rw [chance_empty]
      have := eps_nonneg 1
      have h2 : (0 : ℚ) ≤ (64 * 2 ^ n - 1) / (8192 * 512) := div_nonneg (by linarith) (by norm_num)
      positivity
  · push Not at hfg
    obtain ⟨i, hi, l, hl, hne⟩ := hfg
    obtain ⟨G, G0, Gd, Ge⟩ := pv_gap f g hi hl hne
    have hU := (queries_sound t capLog hc ht).2 π _ G G0 Gd
    rw [show (((2 ^ 6 * 2 ^ n : ℕ) : ℚ) - 1) = 64 * 2 ^ n - 1 by push_cast; ring] at hU
    refine le_trans (chance_mono fun d hd => Or.inr ?_) (chance_fst_or_snd_le _
      (fun wd => {mu : Fin 9 → K | (b - bv n 6 g eh r) + ∑ q ∈ range t,
        chalF β π (point mu) ^ (t - q) * G.eval (zAt π ((queryList t capLog wd).getD q 0)) = 0})
      hU (mul_nonneg (Nat.cast_nonneg t) (eps_nonneg 1)) fun wd hwd => ?_)
    · simp only [Set.mem_setOf_eq, Ge, mul_sub, sum_sub_distrib] at hd ⊢
      linear_combination hd
    · obtain ⟨j, hj⟩ := not_forall.1 hwd
      obtain ⟨q, hq, e⟩ := queryList_mem ht wd j
      obtain ⟨M, M0, Md, Me⟩ := mu_gap t (b - bv n 6 g eh r)
        (fun q => G.eval (zAt π ((queryList t capLog wd).getD q 0))) hq (by rw [e]; exact hj)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg t))
      simpa only [Me] using chance_root β front_fields mass_sound π M0 Md

theorem front_b : FrontBStmt := by
  intro K _ _ _ β p l lr0 m1 s κ t a c hok hl hmid
  obtain ⟨hn, -, hc, ht, hg⟩ := hok
  obtain ⟨π, hπ⟩ := not_forall.1 hmid
  have gReg : p.gReg ≤ 56 := hg _ (by simp)
  have gRound : p.gRound ≤ 56 := hg _ (by simp)
  have hκ6 := hl.2.2.2.2.2
  have he : eps π ≤ eps 1 := by
    fin_cases π
    exacts [eps_le.1, le_rfl]
  by_cases h1 : (valsA β p.n π t).Check1 p.n s (onF π) (inv32 π) (slots β p.n lr0 a)
  · have hb : (valsA β p.n π t).batch ≠ bv p.n 6 (FrontProof.fold (valsA β p.n π t) (keyRow l π))
        ((valsA β p.n π t).ehat p.n l) (valsA β p.n π t).r := fun e =>
      hπ ⟨h1, by rw [batch_eq]; exact e⟩
    refine doomed_ground_of (by omega) _ (chance_start β π hc ht _ _ _
      (fOf (AdjoinRoot.root _) (fInt β p.n m1 c π)) _ hb) hκ6 fun d hd => ?_
    have hκ5 : ((2 : ℕ) : ℚ) * eps π * pass p.gRound ≤ κ :=
      le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (pass_nonneg _)) hl.2.2.2.2.1
    refine Doomed.bind ?_ (rounds_doomed β front_fields mass_sound π (a := 2) (b := 2) gRound hκ5
      (deg_Psi p.n 6 p.t (fOf (AdjoinRoot.root _) (fInt β p.n m1 c π))
        ((valsA β p.n π t).ehat p.n l) (valsA β p.n π t).r (chalF β π (point d.2))
        fun q => zAt π ((queryList p.t p.capLog d.1).getD q 0))
      stepR (fun m c => stepR_poly _ c) (p.n + 6) _ (by rw [cube_Psi]; exact hd))
    intro o ho fu hch
    obtain ⟨-, c2, c3, c4⟩ := hch π
    rw [valsA_packB] at c2 c3
    rw [check4_iff, packB_f, packB_y] at c4
    refine ho ((check2_packB β l p.n p.t t d.2 _ o fu π hn _ _ _ ?_ c4).1 c2)
    have := c3
    unfold ValsB.Check3 at this
    rw [packB_u, packB_y] at this
    exact this
  · have h0 : (0 : ℚ) ≤ κ := le_trans (mul_nonneg (mul_nonneg (by norm_num) (eps_nonneg 1))
      (pass_nonneg _)) hl.2.2.2.2.1
    refine doomed_ground_of (by omega) ∅ (x := 0) (by rw [chance_empty]) (by simpa using h0)
      fun d _ => ?_
    refine Doomed.bind (R := fun _ => False) ?_ (doomed_of_false _ _)
    intro o _ fu hch
    have := (hch π).1
    rw [valsA_packB] at this
    exact h1 this

end Aggregate.Iop.Inner
