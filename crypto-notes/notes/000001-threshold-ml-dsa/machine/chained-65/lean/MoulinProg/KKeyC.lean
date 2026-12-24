import MoulinProg.KKeyA
/-! Contracts: rounds 11, 12 and 16 of a key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {hd px A d : Vec} {sh : Val → FP} {zz : Nat → FP} (hg : R.kind = .keygen) (hh : HdrK R i hd px A) (hd' : IsD R d)
theorem _root_.Threshold.JCode.j_keyCap.spec (n : Nat) : j_keyCap.Does O [n] [] fun r _ => r = Pg.cap n ∧ r < 16291530649 := by
  vc_start
  vc
  unfold Pg.cap
  refine ⟨rfl, ?_⟩
  repeat' split
  all_goals decide
theorem kkSub (x : FP) {c r : Nat} (h : r < 16291530649 ∧ (nat r : FP) = nat x.val - nat c) : r = (((x.val : Int) - c) % primeP).toNat := by
  have e : (nat r : FP) = (((x.val : Int) - (c : Int) : Int) : FP) := by
    rw [h.2, nat_cast, nat_cast, Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_natCast, Lean.Grind.Ring.intCast_natCast]
  have := congrArg (·.val) e
  simp only [val_nat (p := Fields.P) h.1, val_int] at this
  exact this
/-- The values under test, from Γ_0, the squares x and Γ'_0. -/
noncomputable def kkTest (γ y : FP) (x : Nat → FP) (n : Nat) : FP :=
  if n = 0 then γ else if n < 65 then x (n - 1)
  else if n < 70 then lsum (List.range (if n < 69 then 15 else 4)) fun j => x (15 * (n - 65) + j)
  else if n = 70 then lsum (List.range 64) x else if n = 71 then y else x 64
theorem kkAdd {a b r : Nat} {x y : FP} (h : r < 16291530649 ∧ (nat r : FP) = nat a + nat b) (ha : a = x.val) (hb : b = y.val) : r = (x + y).val :=
  nat_eq h.1 (by rw [h.2, ha, hb, nat_val, nat_val])
theorem kkInit : 16291530649 - 36 = ((0 : FP) - nat 36).val ∧ 16291530649 - 35 = ((0 : FP) - nat 35).val := by decide +kernel
section
variable {A d : Vec} (N : KN A d)
include N
theorem keyVals_aux {V : Vec} {γ x : Nat → FP} {y : FP} (sv : V.size = 73) (hΓ : W8 A 30720 1 γ) (hx : W8 A 1066160 65 x) (hw : W8 A 1079024 1 fun _ => y) :
    j_keyVals.Does O [] [V, A, d] fun _ out => IsP (out 0) 73 (kkTest (γ 0) y x) := by
  obtain ⟨sd, ⟨d0, d1, d4, d5, d6, d11⟩, ⟨sa, sa'⟩, ba⟩ := N
  have hp := kkMd
  have fp := kkFp
  vc_start
  vc_call load64.spec O _ (size_slice (by omega)) ba.slice
  have e0 : _ = (γ 0).val := h_load64.1.trans (kl_one8 hΓ (k := 0) (by decide) rfl)
  vc_step
  vc_call ld8 O (hx.at (k := 0) (l := 64) (g := x) rfl (by decide) fun j _ => by rw [Nat.zero_add]) ba (by omega) rfl
    (size_slice (by first | omega | (rw [size_wr]; omega))) (by decide)
  have L := h_j_ld
  vc_for rd v 0 = (γ 0).val ∧ (∀ t, t < 64 → rd v (1 + t) = (x t).val) ∧ ∀ t, 65 ≤ t → t < k → rd v t = 0
  · refine ⟨?_, fun t ht => ?_, fun _ _ _ => by omega⟩
    · rw [rd_splice_out (.inl (by omega)), rd_wr_same (by omega)]; exact e0
    · rw [rd_splice_add (by have := L.1; omega) (by rw [size_wr]; have := L.1; omega)]; exact L.2 t ht
  · vc
    refine ⟨by rw [rd_wr_ne (by omega)]; exact inv.1, fun t ht => by rw [rd_wr_ne (by omega)]; exact inv.2.1 t ht, fun t h1 h2 => ?_⟩
    by_cases c : t = k
    · subst c; exact rd_wr_same (by omega)
    · rw [rd_wr_ne c]; exact inv.2.2 t h1 (by omega)
  vc_for rd v 0 = (γ 0).val ∧ (∀ t, t < 64 → rd v (1 + t) = (x t).val) ∧
    (∀ t, t < 5 → rd v (65 + t) = (lsum (List.range (min 15 (j - 15 * t))) fun u => x (15 * t + u)).val) ∧ rd v 70 = (lsum (List.range j) x).val
  · exact ⟨inv.1, inv.2.1, fun t ht => by rw [inv.2.2 _ (by omega) (by omega), Nat.zero_sub]; rfl, inv.2.2 _ (by omega) (by omega)⟩
  · obtain ⟨i0, i1, i2, i3⟩ := inv
    have a1 := i1 j hi_j
    have a2 := i2 (j / 15) (by omega)
    have b1 : rd v (1 + j) < 16291530649 := a1 ▸ val_lt _
    have b2 : rd v (65 + j / 15) < 16291530649 := a2 ▸ val_lt _
    have b3 : rd v 70 < 16291530649 := i3 ▸ val_lt _
    vc_step 2
    have r1 := kkAdd h_j_add a2 a1
    generalize ev : wr v (65 + j / 15) _ = v1
    have s1 : v1.size = 73 := by rw [← ev, size_wr]; omega
    have c0 : ∀ t, t ≠ 65 + j / 15 → rd v1 t = rd v t := fun t ht => by rw [← ev, rd_wr_ne ht]
    have c1 : rd v1 (65 + j / 15) = (lsum (List.range (min 15 (j + 1 - 15 * (j / 15)))) fun u => x (15 * (j / 15) + u)).val := by
      rw [← ev, rd_wr_same (by omega), r1, show min 15 (j + 1 - 15 * (j / 15)) = min 15 (j - 15 * (j / 15)) + 1 by omega, lsum_range_succ,
        show 15 * (j / 15) + min 15 (j - 15 * (j / 15)) = j by omega]
    have b4 : rd v1 (1 + j) < 16291530649 := by rw [c0 _ (by omega)]; exact b1
    have b5 : rd v1 70 < 16291530649 := by rw [c0 _ (by omega)]; exact b3
    vc
    have r2 := kkAdd h_j_add ((c0 _ (by omega)).trans i3) ((c0 _ (by omega)).trans a1)
    refine ⟨by rw [rd_wr_ne (by omega), c0 _ (by omega)]; exact i0, fun t ht => by rw [rd_wr_ne (by omega), c0 _ (by omega)]; exact i1 t ht,
      fun t ht => ?_, by rw [rd_wr_same (by omega), r2, lsum_range_succ]⟩
    rw [rd_wr_ne (by omega)]
    by_cases c : t = j / 15
    · subst c; exact c1
    · rw [c0 _ (by omega), i2 t ht, show min 15 (j + 1 - 15 * t) = min 15 (j - 15 * t) by omega]
  obtain ⟨i0, i1, i2, i3⟩ := inv
  vc_call load64.spec O _ (size_slice (by omega)) ba.slice
  have e1 : _ = y.val := h_load64.1.trans (kl_one8 hw (k := 0) (by decide) (by omega))
  vc_step
  vc_call load64.spec O _ (size_slice (by omega)) ba.slice
  have e2 : _ = (x 64).val := h_load64.1.trans (kl_one8 hx (k := 64) (by decide) (by omega))
  vc
  refine ⟨by rw [size_wr, size_wr]; omega, fun n hn => ?_⟩
  show rd _ n = (kkTest (γ 0) y x n).val
  unfold kkTest
  by_cases c2 : n = 72
  · subst c2; rw [rd_wr_same (by rw [size_wr]; omega)]; exact e2
  rw [rd_wr_ne c2]
  by_cases c1 : n = 71
  · subst c1; rw [rd_wr_same (by omega)]; exact e1
  rw [rd_wr_ne c1]
  split
  · next h => rw [h]; exact i0
  split
  · rw [← i1 _ (by omega), show 1 + (n - 1) = n by omega]
  split
  · have := i2 (n - 65) (by omega)
    rw [show 65 + (n - 65) = n by omega, show min 15 (64 - 15 * (n - 65)) = if n < 69 then 15 else 4 by split <;> omega] at this
    exact this
  · rw [if_pos (by omega), show n = 70 by omega]; exact i3
theorem key11_aux {px : Vec} {γ x β : Nat → FP} {y : FP} {pk : Nat → Nat} (sp : 219552 ≤ px.size) (bp : Bnd px 256) (hΓ : W8 A 30720 1 γ)
    (hx : W8 A 1066160 65 x) (hw : W8 A 1079024 1 fun _ => y) (hb : W8 A 1114096 3128 β) (hk : ∀ n, n < 73 → rd px (219168 + n) = pk n ∧ pk n < 92) :
    j_key11.Does O [] [A, px, d] fun _ out => Only A (out 0) [(1078456, 1079040)] ∧
      W8 (out 0) 1078456 73 fun n => kkTest (γ 0) y x n + numV (fun t => β (34 * pk n + t)) 34 := by
  have N' := N
  obtain ⟨sd, ⟨d0, d1, d4, d5, d6, d11⟩, ⟨sa, sa'⟩, ba⟩ := N
  have hp := kkMd
  have fp := kkFp
  vc_start
  vc_call keyVals_aux O N' size_zeros hΓ hx hw
  have V0 := h_j_keyVals
  vc_for Fill v v₀ (fun t => (kkTest (γ 0) y x t + numV (fun u => β (34 * pk t + u)) 34).val) n
  · exact Fill.start
  · obtain ⟨q1, q2⟩ := hk n hi_n
    have e : rd v n = (kkTest (γ 0) y x n).val := inv.here.trans (V0.2 n hi_n)
    have e' : rd v n < 16291530649 := e ▸ val_lt _
    vc_call ld8 O (hb.at (k := 34 * pk n) (l := 34) (g := fun t => β (34 * pk n + t)) rfl (by omega) fun j _ => rfl) ba (by omega) rfl sz_s (by decide)
    vc_call num_spec O h_j_ld (by decide)
    have e2 : j_num_r < 16291530649 := h_j_num ▸ val_lt _
    vc
    exact inv.wr (by omega) (kkAdd h_j_add e h_j_num)
  have V1 : IsV v 73 fun t => kkTest (γ 0) y x t + numV (fun u => β (34 * pk t + u)) 34 := inv.is sz_v
  vc_call kkSt O V1 ba 1078456 (by omega) (by omega) (by omega) (by omega) (by omega)
  vc
  exact h_j_st
theorem key12_aux {lt eq Y px : Vec} {S : Nat → SV} {β π f : Nat → FP} {pk : Nat → Nat} (sp : 219552 ≤ px.size) (bp : Bnd px 256)
    (h : IsSeg lt eq 3504 0 (fun _ => 17) S) (hy : IsP Y 73 f) (h1 : W8 A 1114096 3128 β) (h2 : W8 A 1014144 1564 π)
    (hk : ∀ n, n < 73 → rd px (219168 + n) = pk n ∧ pk n < 92) : j_key12.Does O [] [A, lt, eq, Y, px, d] fun _ out =>
      Only A (out 0) [(1114080, 1114096)] ∧
      W8 (out 0) 1114080 2 (fun h => lsum (List.range (37 - h)) (fun j => ind ((f (37 * h + j)).val < Pg.cap (37 * h + j))) - nat (36 - h)) ∧
      IsSeg (out 1) (out 2) 3504 146 (fun _ => 17) fun k => segV (fun t => β (34 * pk (k / 2) + t)) (fun t => π (17 * pk (k / 2) + t))
        (if k % 2 = 0 then (f (k / 2)).val + 1 else ((((f (k / 2)).val : Int) - Pg.cap (k / 2)) % primeP).toNat) 17 := by
  have N' := N
  obtain ⟨sd, ⟨d0, d1, d4, d5, d6, d11⟩, ⟨sa, sa'⟩, ba⟩ := N
  have hp := kkMd
  have fp := kkFp
  have sy : Y.size = 73 := hy.1
  have sl : lt.size = 3504 := by obtain ⟨_, _, a, -⟩ := h; exact a.1
  have se : eq.size = 3504 := by obtain ⟨_, _, -, a, -⟩ := h; exact a.1
  generalize hI : (fun n => (ind ((f n).val < Pg.cap n) : FP)) = I
  have eI : ∀ n, (ind ((f n).val < Pg.cap n) : FP) = I n := fun n => congrFun hI n
  simp only [eI]
  vc_start
  vc
  vc_for IsSeg lt eq 3504 (2 * n) (fun _ => 17) (fun k => segV (fun t => β (34 * pk (k / 2) + t)) (fun t => π (17 * pk (k / 2) + t))
        (if k % 2 = 0 then (f (k / 2)).val + 1 else ((((f (k / 2)).val : Int) - Pg.cap (k / 2)) % primeP).toNat) 17) ∧
      u = (lsum (List.range (min n 37)) I - nat 36).val ∧ v = (lsum (List.range (n - 37)) (fun j => I (37 + j)) - nat 35).val
  · exact ⟨h.cast nofun, by rw [show min 0 37 = 0 from rfl, List.range_zero, lsum_nil]; exact kkInit.1, by rw [List.range_zero, lsum_nil]; exact kkInit.2⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    obtain ⟨q1, q2⟩ := hk n hi_n
    have z1 : rd Y n = (f n).val := hy.2 n hi_n
    have z2 : rd Y n < 16291530649 := z1 ▸ val_lt _
    have u2 : u < 16291530649 := i2 ▸ val_lt _
    have v2 : v < 16291530649 := i3 ▸ val_lt _
    vc_step 2
    obtain ⟨c1, c2⟩ := h_j_keyCap
    vc_call keySeg_aux O N' i1 (by omega) (by omega) (by omega) h1 h2
    have s1 := h_j_keySeg
    vc_step
    have r1 : _ = _ := kkSub (f n) (by rw [← z1]; exact h_j_sub)
    have r2 := h_j_sub.1
    vc_call keySeg_aux O N' s1 (by omega) (by omega) (by omega) h1 h2
    have s2 : IsSeg lt eq 3504 (2 * (n + 1)) (fun _ => 17) (fun k => segV (fun t => β (34 * pk (k / 2) + t)) (fun t => π (17 * pk (k / 2) + t))
        (if k % 2 = 0 then (f (k / 2)).val + 1 else ((((f (k / 2)).val : Int) - Pg.cap (k / 2)) % primeP).toNat) 17) :=
      h_j_keySeg.cast fun k hk => ⟨hk, Nat.le_refl _, by
        by_cases e1 : k = 2 * n + 1
        · subst e1
          rw [if_pos rfl, if_neg (by omega), show (2 * n + 1) / 2 = n by omega, q1, r1, ← c1]
          first | done | (subst_vars; rfl)
        rw [if_neg e1]
        by_cases e2 : k = 2 * n
        · subst e2
          rw [if_pos rfl, if_pos (by omega), show 2 * n / 2 = n by omega, q1, z1]
        · rw [if_neg e2]⟩
    have eb : (nat (bit (rd Y n < c)) : FP) = I n := by rw [← eI]; exact kkBit (by rw [z1]; subst_vars; rfl)
    have lb := @bit_le (rd Y n < c) _
    vc
    · refine ⟨s2, nat_eq h_j_add.1 ?_, by rw [show n + 1 - 37 = n - 37 by omega]; exact i3⟩
      rw [h_j_add.2, eb, i2, nat_val, show min (n + 1) 37 = n + 1 by omega, show min n 37 = n by omega, lsum_range_succ]; grind
    · refine ⟨s2, by rw [show min (n + 1) 37 = min n 37 by omega]; exact i2, nat_eq h_j_add.1 ?_⟩
      rw [h_j_add.2, eb, i3, nat_val, show n + 1 - 37 = n - 37 + 1 by omega, lsum_range_succ, show 37 + (n - 37) = n by omega]; grind
  obtain ⟨i1, i2, i3⟩ := inv
  vc_call kkSt1 O i2 ba 1114080 (by omega) (by omega) (by omega)
  obtain ⟨o1, w1⟩ := h_j_st8
  have s1 := o1.1
  vc_call kkSt1 O i3 o1.2.1 1114088 (by omega) (by omega) (by omega)
  obtain ⟨o2, w2⟩ := h_j_st8
  vc
  refine ⟨(((KFr.refl (S := fun u => 1114080 ≤ u ∧ u < 1114096) ba).step o1 fun _ _ _ => by omega).step o2 fun _ _ _ => by omega).only fun n hn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hn
      omega, ?_, i1⟩
  refine W8.snoc (n := 1) (W8.snoc (n := 0) (.nil (by have := o2.1; omega)) (kpKeep o2 w1 (by omega)) rfl ?_) w2 rfl rfl
  simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero]; rfl
theorem key16_aux {lt eq : Vec} {S : Nat → SV} {c B : Nat → FP} (h : IsSeg lt eq 3504 146 (fun _ => 2) S) (hc : W8 A 1114080 2 c)
    (hB : W8 A 435100 2 B) : j_key16.Does O [] [A, lt, eq, d] fun _ out =>
      Only A (out 0) [(623176, 624344), (800752, 801920), (1114080, 1114096)] ∧
      W8 (out 0) 623176 146 (fun k => if k % 2 = 0 then (S k).2 0 else - (S k).2 0) ∧ W8 (out 0) 800752 146 (fun k => (S k).1 1) ∧
      W8 (out 0) 1114080 2 fun h => ltK S h + c h - B h := by
  obtain ⟨sd, ⟨d0, d1, d4, d5, d6, d11⟩, ⟨sa, sa'⟩, ba⟩ := N
  obtain ⟨f1, f2, hf1, hf2, hs⟩ := h
  have sl : lt.size = 3504 := hf1.1
  have se : eq.size = 3504 := hf2.1
  have bl : Bnd lt 16291530649 := IsV.bnd hf1
  have be : Bnd eq 16291530649 := IsV.bnd hf2
  have hp := kkMd
  have fp := kkFp
  generalize hD : (fun j => (S (2 * j)).1 0 - (S (2 * j + 1)).1 0) = D
  have eD : ∀ j, (S (2 * j)).1 0 - (S (2 * j + 1)).1 0 = D j := fun j => congrFun hD j
  vc_start
  vc_call ld8 O hc ba (by omega) rfl size_zeros (by decide)
  have L := h_j_ld
  vc_for (∀ k, k < 2 * n → rd x k = (if k % 2 = 0 then (S k).2 0 else - (S k).2 0).val ∧ rd y k = ((S k).1 1).val) ∧
    rd s 0 = (c 0 + lsum (List.range (min n 37)) D).val ∧ rd s 1 = (c 1 + lsum (List.range (n - 37)) fun j => D (37 + j)).val
  · refine ⟨nofun, (L.2 0 (by decide)).trans (congrArg _ ?_), (L.2 1 (by decide)).trans (congrArg _ ?_)⟩
    · rw [show min 0 37 = 0 from rfl, List.range_zero, lsum_nil]; grind
    · rw [List.range_zero, lsum_nil]; grind
  · obtain ⟨i0, i1, i2⟩ := inv
    have p0 := hs (2 * n) (by omega) 0 (by simp)
    have p1 := hs (2 * n) (by omega) 1 (by simp)
    have q0 := hs (2 * n + 1) (by omega) 0 (by simp)
    have q1 := hs (2 * n + 1) (by omega) 1 (by simp)
    rw [show 24 * (2 * n) + 0 = 48 * n by omega] at p0; rw [show 24 * (2 * n) + 1 = 48 * n + 1 by omega] at p1
    rw [show 24 * (2 * n + 1) + 0 = 48 * n + 24 by omega] at q0; rw [show 24 * (2 * n + 1) + 1 = 48 * n + 25 by omega] at q1
    have b0 : rd s 0 < 16291530649 := i1 ▸ val_lt _
    have b1 : rd s 1 < 16291530649 := i2 ▸ val_lt _
    have lb := @bit_le (37 ≤ n) _
    have bs : rd s (bit (37 ≤ n)) < 16291530649 := by unfold bit; split <;> assumption
    vc_step 2
    have r1 : _ = (- (S (2 * n + 1)).2 0).val := nat_eq h_j_sub.1 (h_j_sub.2.trans (by rw [kkNat hf2 (by omega), q0.2, nat_zero]; grind))
    vc_step 4
    vc
    have r2 : (nat j_sub_r_2 : FP) = D n := h_j_sub.2.trans (by rw [kkNat hf1 (by omega), kkNat hf1 (by omega), p0.1, q0.1, eD])
    have k2 : ∀ t, t = bit (37 ≤ n) → (j_add_r < 16291530649 ∧ (nat j_add_r : FP) = nat (rd s t) + nat j_sub_r_2) →
        rd (wr s t j_add_r) 0 = (c 0 + lsum (List.range (min (n + 1) 37)) D).val ∧
        rd (wr s t j_add_r) 1 = (c 1 + lsum (List.range (n + 1 - 37)) fun j => D (37 + j)).val := fun t et ha => by
      by_cases e : 37 ≤ n
      · obtain rfl : t = 1 := et.trans (bit_pos e)
        rw [rd_wr_ne (by decide), rd_wr_same (by omega), show min (n + 1) 37 = min n 37 by omega]
        refine ⟨i1, nat_eq ha.1 ?_⟩
        rw [ha.2, r2, i2, nat_val, show n + 1 - 37 = n - 37 + 1 by omega, lsum_range_succ, show 37 + (n - 37) = n by omega]; grind
      · obtain rfl : t = 0 := et.trans (bit_neg e)
        rw [rd_wr_same (by omega), rd_wr_ne (by decide), show n + 1 - 37 = n - 37 by omega]
        refine ⟨nat_eq ha.1 ?_, i2⟩
        rw [ha.2, r2, i1, nat_val, show min (n + 1) 37 = n + 1 by omega, show min n 37 = n by omega, lsum_range_succ]; grind
    refine ⟨fun k hk => ?_, k2 _ (by first | rfl | assumption | omega) h_j_add⟩
    · by_cases e1 : k = 2 * n + 1
      · subst e1
        rw [rd_wr_same (by rw [size_wr]; omega), rd_wr_same (by rw [size_wr]; omega), if_neg (by omega)]
        exact ⟨r1, (hf1.2 _ (by omega)).trans (congrArg _ q1.1)⟩
      rw [rd_wr_ne e1, rd_wr_ne e1]
      by_cases e2 : k = 2 * n
      · subst e2
        rw [rd_wr_same (by omega), rd_wr_same (by omega), if_pos (by omega)]
        exact ⟨(hf2.2 _ (by omega)).trans (congrArg _ p0.2), (hf1.2 _ (by omega)).trans (congrArg _ p1.1)⟩
      · rw [rd_wr_ne e2, rd_wr_ne e2]; exact i0 k (by omega)
  obtain ⟨i0, i1, i2⟩ := inv
  have X : IsV x 146 fun k => if k % 2 = 0 then (S k).2 0 else - (S k).2 0 := ⟨sz_x, fun k hk => (i0 k hk).1⟩
  have Y : IsV y 146 fun k => (S k).1 1 := ⟨sz_y, fun k hk => (i0 k hk).2⟩
  have Z : IsV s 2 fun h => ltK S h + c h := ⟨sz_s, fun k hk => by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · refine i1.trans (congrArg _ ?_)
      simp only [ltK, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, eD]
      exact Lean.Grind.Semiring.add_comm ..
    · refine i2.trans (congrArg _ ?_)
      simp only [ltK, Nat.mul_one, eD]
      exact Lean.Grind.Semiring.add_comm ..⟩
  vc_call kkSt O X ba 623176 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o1, w1⟩ := h_j_st
  have s1 := o1.1
  vc_call kkSt O Y o1.2.1 800752 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o2, w2⟩ := h_j_st
  have s2 := o2.1
  vc_call kkSt O Z o2.2.1 1114080 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o3, w3⟩ := h_j_st
  have s3 := o3.1
  vc_call submask_spec O o3.2.1 (by omega) (W8.cast (kpKeep o3 (kpKeep o2 (kpKeep o1 hB (by omega)) (by omega)) (by omega)) (by omega))
    (by omega) (fun _ => w3.cast (by omega)) (by omega)
  vc
  obtain ⟨o4, w4⟩ := h_j_submask
  refine ⟨(((((KFr.refl (S := fun u => (623176 ≤ u ∧ u < 624344) ∨ (800752 ≤ u ∧ u < 801920) ∨ (1114080 ≤ u ∧ u < 1114096)) ba).step o1
    fun _ _ _ => by omega).step o2 fun _ _ _ => by omega).step o3 fun _ _ _ => by omega).step o4 fun _ _ _ => by omega).only fun n hn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn
      omega, kpKeep o4 (kpKeep o3 (kpKeep o2 w1 (by omega)) (by omega)) (by omega), kpKeep o4 (kpKeep o3 w2 (by omega)) (by omega),
    w4.at (k := 0) (by omega) (by omega) fun j _ => ?_⟩
  simp only [Nat.zero_add, ↓reduceIte]
end
theorem kkCand (c : Nat) : candK sh zz c = (fun t => bitV sh zz (15600 + (34 * c + t))) ∧
    piK sh zz c = fun t => wireK sh zz (17 * c + t) (26528 + (17 * c + t)) :=
  ⟨funext fun t => by rw [candK, Nat.add_assoc], funext fun t => by rw [piK, Nat.add_assoc]⟩
theorem kkPx (hh : HdrK R i hd px A) : 219552 ≤ px.size := by have := hh.out.1; have := hh.out.2.1; omega
include hg hh hd'
theorem key11_spec (hΓ : W8 A 30720 1 (gamV sh zz)) (hx : W8 A (oZ R + 264240) 65 (xK sh zz)) (hw : W8 A (oZ R + 277104) 1 fun _ => gamW sh zz 0)
    (hb : W8 A (oN R) 3128 fun t => bitV sh zz (15600 + t)) (hp : ∀ n, n < 73 → rd px (219168 + n) = pickK zz n) :
    j_key11.Does O [] [A, px, d] fun _ out => Only A (out 0) [(oZ R + 276536, oZ R + 277120)] ∧
      W8 (out 0) (oZ R + 276536) 73 fun n => testV sh zz n + numV (candK sh zz (pickK zz n)) 34 := by
  obtain ⟨-, -, -, -, -, n6, n11, -⟩ := keyNums hg hh
  rw [n6] at hx hw ⊢; rw [n11] at hb
  refine (key11_aux O (keyKN hg hh hd') (kkPx hh) hh.bpx hΓ hx hw hb fun n hn => ⟨hp n hn, pickK_lt _ _⟩).mono fun _ _ h => ⟨h.1, ?_⟩
  simp only [(kkCand _).1]
  exact h.2
theorem key12_spec {lt eq y : Vec} {S : Nat → SV} (h : IsSeg lt eq 3504 0 (fun _ => 17) S) (hy : IsP y 73 fun n => zz (34567 + n))
    (h1 : W8 A (oN R) 3128 fun t => bitV sh zz (15600 + t)) (h2 : W8 A (oZ R + 212224) 1564 fun t => wireK sh zz t (26528 + t))
    (hp : ∀ n, n < 73 → rd px (219168 + n) = pickK zz n) : j_key12.Does O [] [A, lt, eq, y, px, d] fun _ out =>
      Only A (out 0) [(oZ R + 312160, oZ R + 312176)] ∧ W8 (out 0) (oZ R + 312160) 2 (indK zz) ∧
      IsSeg (out 1) (out 2) 3504 146 (fun _ => 17) fun k => less2 sh zz k 0 := by
  obtain ⟨-, -, -, -, -, n6, n11, -⟩ := keyNums hg hh
  rw [n6] at h2 ⊢; rw [n11] at h1
  refine (key12_aux O (keyKN hg hh hd') (kkPx hh) hh.bpx h hy h1 h2 fun n hn => ⟨hp n hn, pickK_lt _ _⟩).mono fun _ _ h => ⟨h.1, h.2.1, ?_⟩
  simp only [less2, bound2, (kkCand _).1, (kkCand _).2]
  exact h.2.2
theorem key16_spec {lt eq : Vec} {S : Nat → SV} {c : Nat → FP} (h : IsSeg lt eq 3504 146 (fun _ => 2) S) (hc : W8 A (oZ R + 312160) 2 c)
    (hB : W8 A (oB R) 3212 fun n => sh (.inr n)) : j_key16.Does O [] [A, lt, eq, d] fun _ out =>
      Only A (out 0) [(oX R + 176408, oX R + 177576), (oY R + 176408, oY R + 177576), (oZ R + 312160, oZ R + 312176)] ∧
      W8 (out 0) (oX R + 176408) 146 (fun k => if k % 2 = 0 then (S k).2 0 else - (S k).2 0) ∧ W8 (out 0) (oY R + 176408) 146 (fun k => (S k).1 1) ∧
      W8 (out 0) (oZ R + 312160) 2 fun h => ltK S h + c h - sh (.inr (3202 + h)) := by
  obtain ⟨-, n1, -, n4, n5, n6, -⟩ := keyNums hg hh
  rw [n1] at hB; rw [n6] at hc; rw [n4, n5, n6]
  exact key16_aux O (keyKN hg hh hd') h hc (hB.at (k := 3202) (l := 2) (g := fun j => sh (.inr (3202 + j))) rfl (by omega) fun _ _ => rfl)
end Threshold.JPf
