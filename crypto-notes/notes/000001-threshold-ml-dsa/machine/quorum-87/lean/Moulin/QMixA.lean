import Moulin.JBlocks
import Moulin.JTied
/-! The law of one chunk that is read from a uniform answer, from both sides. -/
namespace Threshold.Moulin.Blk
open Skel Skel.Prog Skel.Dist E2E E2E.RO Fields MM Spec Classical

section
variable {B Z A : Type}
/-- Each value has c preimages or fewer. -/
theorem dom_up [FinT Z] [Nonempty Z] [FinT A] [Nonempty A] (ρ : Z → A) (c : Nat) {F : Rat} (hc : ∀ a, (cnt fun z => ρ z = a) ≤ c)
    (hF : (c : Rat) * (card A : Nat) ≤ F * (card Z : Nat)) : Skel.Dom F ((unifT Z).map ρ) (unifT A) := by
  refine dom_iff.2 fun a => ?_
  have e1 : (unifT A).pmf a = ((card A : Nat) : Rat)⁻¹ := Orc.unifT_point a
  have e2 : ((unifT Z).map ρ).pmf a = (cnt (fun z => ρ z = a) : Rat) / (card Z : Rat) := by
    rw [← PF.Pr_unifT, pmf, E_map]
    exact E_congr _ fun z => by by_cases h : ρ z = a <;> simp [h]
  have pA : (0 : Rat) < (card A : Nat) := by exact_mod_cast card_pos
  have pZ : (0 : Rat) < (card Z : Nat) := by exact_mod_cast card_pos
  have k : ((cnt fun z => ρ z = a : Nat) : Rat) ≤ c := by exact_mod_cast hc a
  have k1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right k (Rat.le_of_lt pA)) hF
  have k2 := Rat.mul_le_mul_of_nonneg_right k1
    (Rat.mul_nonneg (Skel.inv_nonneg' (Rat.le_of_lt pA)) (Skel.inv_nonneg' (Rat.le_of_lt pZ)))
  have a0 : ((card A : Nat) : Rat) ≠ 0 := by grind
  have z0 : ((card Z : Nat) : Rat) ≠ 0 := by grind
  rw [e1, e2]
  generalize ((card A : Nat) : Rat) = x at *
  generalize ((card Z : Nat) : Rat) = y at *
  generalize ((cnt fun z => ρ z = a : Nat) : Rat) = w at *
  have s1 : w * x * (x⁻¹ * y⁻¹) = w / y := by grind
  have s2 : F * y * (x⁻¹ * y⁻¹) = F * x⁻¹ := by grind
  rwa [s1, s2] at k2
/-- Of two laws of mass one, neither lies below the other. -/
theorem dom_back {D D' : Dist A} (h : Skel.Dom 1 D D') (hD : D.mass = 1) (hD' : D'.mass = 1) : Skel.Dom 1 D' D := by
  refine dom_iff.2 fun a => ?_
  have k := h (fun y => 1 - if y = a then 1 else 0) fun y => by
    show (0 : Rat) ≤ 1 - if y = a then 1 else 0
    split <;> decide +kernel
  have e : ∀ d : Dist A, d.E (fun y => 1 - if y = a then 1 else 0) = d.mass - d.pmf a := fun d => E_sub ..
  rw [e, e, hD, hD'] at k
  grind
/-- A part of a uniform value is uniform. -/
theorem marg [FinT B] [Nonempty B] [FinT Z] [Nonempty Z] (get : B → Z) (put : B → Z → B) (h1 : ∀ b z, put (put b z) (get b) = b)
    (h2 : ∀ b z, get (put b z) = z) (G : Z → Rat) : (unifT B).E (fun b => G (get b)) = (unifT Z).E G := by
  rw [resample get put h1 h2]
  simp only [h2]
  exact PF.E_one PF.unifT_mass _
/-- Parts of two uniform values can be joined. -/
theorem swap_E [FinT B] [Nonempty B] (put : B → B → B) (h : ∀ b b', put (put b b') (put b' b) = b) (G : B → Rat) :
    (unifT B).E G = (unifT B).E fun b => (unifT B).E fun b' => G (put b b') := by
  have a := PF.unifT_inj (fun x : B × B => (put x.1 x.2, put x.2 x.1)) (fun x y e => by
    have e1 : put x.1 x.2 = put y.1 y.2 := congrArg Prod.fst e
    have e2 : put x.2 x.1 = put y.2 y.1 := congrArg Prod.snd e
    exact Prod.ext ((h x.1 x.2).symm.trans ((congr (congrArg put e1) e2).trans (h y.1 y.2)))
      ((h x.2 x.1).symm.trans ((congr (congrArg put e2) e1).trans (h y.2 y.1)))) fun x => G x.1
  rw [PE.unifT_prod, PE.unifT_prod] at a
  refine Eq.trans ?_ a.symm
  exact E_congr _ fun b => (PF.E_one PF.unifT_mass _).symm
end

theorem window_up {N s s₀ d w : Nat} (h0 : 0 < s₀) (hs : s₀ ≤ s) (hN : 0 < N) (h : w * s / N = d) :
    (d * N + s - 1) / s ≤ w ∧ w < (d * N + s - 1) / s + (N / s₀ + 1) := by
  have s0 : 0 < s := by omega
  have a1 : d * N ≤ w * s := by rw [← h]; exact Nat.div_mul_le_self _ _
  have a2 : w * s < d * N + N := by
    have := Nat.lt_mul_div_succ (w * s) hN
    rwa [h, Nat.mul_succ, Nat.mul_comm N] at this
  have z2 : d * N + s - 1 < s * ((d * N + s - 1) / s + 1) := Nat.lt_mul_div_succ _ s0
  have lo : (d * N + s - 1) / s ≤ w := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul s0).2 (by rw [Nat.succ_mul]; omega))
  refine ⟨lo, ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, (d * N + s - 1) / s = z := ⟨_, rfl⟩
  rw [hz] at z2 lo ⊢
  obtain ⟨i, rfl⟩ : ∃ i, w = z + i := ⟨w - z, by omega⟩
  rw [Nat.mul_succ, Nat.mul_comm s] at z2
  rw [Nat.add_mul] at a2
  have b : i * s₀ ≤ i * s := Nat.mul_le_mul_left _ hs
  have : i ≤ N / s₀ := (Nat.le_div_iff_mul_le h0).2 (by omega)
  omega
/-- The pads that give x lie in a short window. -/
theorem few {M N a x : Nat} (hM : 0 < M) (hk : M ≤ N) : ∃ w₀, ∀ w,
    (a * N + M - 1) / M + w * (((a + 1) * N + M - 1) / M - (a * N + M - 1) / M) / N = x → w₀ ≤ w ∧ w < w₀ + (N / (N / M) + 1) := by
  have hs : N / M ≤ ((a + 1) * N + M - 1) / M - (a * N + M - 1) / M := by
    have b1 := Nat.div_mul_le_self (a * N + M - 1) M
    have b2 := Nat.div_mul_le_self N M
    have e : (a + 1) * N = a * N + N := Nat.succ_mul a N
    have : (a * N + M - 1) / M + N / M ≤ ((a + 1) * N + M - 1) / M :=
      (Nat.le_div_iff_mul_le hM).2 (by rw [Nat.add_mul, e]; omega)
    omega
  exact ⟨_, fun w h => window_up (d := x - (a * N + M - 1) / M) (Nat.div_pos hk hM) hs (by omega)
    (by rw [← h, Nat.add_sub_cancel_left])⟩
def vals {p k : Nat} (z : Fin k → Zp p) (i : Nat) : Nat := if h : i < k then (z ⟨i, h⟩).val else 0
theorem mix_pre {p k : Nat} [FermatPrime p] (hp : 0 < p) (hk : p ^ k ≤ 2 ^ 512) {z : Y × (Fin k → Zp p)} {y : Y} (h : mix p k z = y) :
    unext p k (vals z.2) (num (bytesOf z.1)) = num (bytesOf y) ∧ ∀ i : Fin k, (z.2 i).val = digit p (num (bytesOf y)) i := by
  have d := digit_unext hp hk (v := vals z.2) (fun i hi => by rw [vals, dif_pos hi]; exact Sig.ZP.val_lt _) (num_y z.1).2
  have e : unext p k (vals z.2) (num (bytesOf z.1)) = num (bytesOf y) := by rw [← h]; exact (num_yOf d.1).symm
  refine ⟨e, fun i => ?_⟩
  rw [← e, d.2 i i.isLt, vals, dif_pos i.isLt]
set_option exponentiation.threshold 600 in
theorem mix_up (p k : Nat) [FermatPrime p] {F : Rat} (hk : p ^ k ≤ 2 ^ 512)
    (hF : ((2 ^ 512 / (2 ^ 512 / p ^ k) + 1 : Nat) : Rat) ≤ F * (p ^ k : Nat)) :
    Skel.Dom F ((unifT (Y × (Fin k → Zp p))).map (mix p k)) (unifT Y) := by
  have hp : 0 < p := by have := FermatPrime.three_le (p := p); omega
  refine dom_up _ (2 ^ 512 / (2 ^ 512 / p ^ k) + 1) (fun y => ?_) ?_
  · by_cases c : ∃ z₀, mix p k z₀ = y
    · obtain ⟨z₀, h₀⟩ := c
      obtain ⟨w₀, hw⟩ : ∃ w₀, ∀ w, unext p k (vals z₀.2) w = num (bytesOf y) → w₀ ≤ w ∧ w < w₀ + (2 ^ 512 / (2 ^ 512 / p ^ k) + 1) :=
        few (Nat.pow_pos hp) hk
      generalize 2 ^ 512 / (2 ^ 512 / p ^ k) + 1 = c at hw ⊢
      have k1 := cnt_le_of_list (p := fun z => mix p k z = y) ((List.range c).map fun i => (yOf (le 64 (w₀ + i)), z₀.2)) fun z hz => by
        have e : z.2 = z₀.2 := funext fun i => Sig.ZP.ext (((mix_pre hp hk hz).2 i).trans ((mix_pre hp hk h₀).2 i).symm)
        have b := hw (num (bytesOf z.1)) (by rw [← e]; exact (mix_pre hp hk hz).1)
        refine List.mem_map.2 ⟨num (bytesOf z.1) - w₀, List.mem_range.2 (by omega), Prod.ext ?_ e.symm⟩
        show yOf (le 64 (w₀ + (num (bytesOf z.1) - w₀))) = z.1
        rw [show w₀ + (num (bytesOf z.1) - w₀) = num (bytesOf z.1) by omega]
        exact (num_y z.1).1
      rwa [List.length_map, List.length_range] at k1
    · rw [cnt_eq_zero fun z h => c ⟨z, h⟩]; exact Nat.zero_le _
  · rw [card_prod, card_fun (Fin k), card_Zp, card_fin, Rat.natCast_mul, Rat.mul_comm ((card Y : Nat) : Rat), ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right hF Rat.natCast_nonneg

/-- d is the uniform law, up to small factors. -/
def Near (d : Dist Y) : Prop := Skel.Dom (1 + 1 / 2 ^ 143) d (unifT Y) ∧ Skel.Dom (1 + 1 / 2 ^ 144) (unifT Y) d
theorem Near.congr {d d' : Dist Y} (h : Near d) (e : Eqv d d') : Near d' := ⟨h.1.congr e (Eqv.refl _), h.2.congr (Eqv.refl _) e⟩
theorem near_of {d : Dist Y} (h : Skel.Dom 1 d (unifT Y)) (h' : Skel.Dom 1 (unifT Y) d) : Near d :=
  ⟨h.mono (by decide +kernel), h'.mono (by decide +kernel)⟩
theorem near_unif : Near (unifT Y) := near_of (Skel.Dom.refl _) (Skel.Dom.refl _)
theorem near_four : Near ((unifT (Fin 4 → Fin (2 ^ 128))).map four) :=
  near_of (dom_back four_dom PF.unifT_mass ((PF.mass_map ..).trans PF.unifT_mass)) four_dom
theorem near_P : Near ((unifT (Y × (Fin 8 → Zp P))).map (mix P 8)) :=
  ⟨mix_up P 8 (by decide +kernel) (by decide +kernel),
    mix_dom P 8 (2 ^ 512 / (2 ^ 512 / P ^ 8 + 1)) (by decide +kernel) (Nat.div_mul_le_self ..) (by decide +kernel)⟩
theorem near_q : Near ((unifT (Y × (Fin 16 → Zp q))).map (mix q 16)) :=
  ⟨mix_up q 16 (by decide +kernel) (by decide +kernel),
    mix_dom q 16 (2 ^ 512 / (2 ^ 512 / q ^ 16 + 1)) (by decide +kernel) (Nat.div_mul_le_self ..) (by decide +kernel)⟩
theorem near_y : Near ((unifT Big).map Big.y) := near_unif.congr fun g => (E_y g).symm.trans (E_map ..).symm

theorem chunk_bytes (b : Big) {n : Nat} (h : n < 2 ^ 19) : b.1 ∘ at' (2 ^ 25) 64 n = chunkOf .bytes b (n / 64) (n % 64) := by
  simp only [chunkOf, pad_eq b h, yOf_bytes]
theorem chunk_P (b : Big) {n : Nat} (h : n < 2 ^ 19) :
    mix P 8 (b.1 ∘ at' (2 ^ 25) 64 n, b.2.1 ∘ at' (2 ^ 22) 8 n) = chunkOf .modP b (n / 64) (n % 64) := by
  simp only [chunkOf, pad_eq b h, mix]
  refine congrArg (fun x => yOf (le 64 x)) (unext_congr fun i hi => ?_)
  rw [dif_pos hi, bigP, dif_pos (show 512 * (n / 64) + 8 * (n % 64) + i < 2 ^ 22 by omega)]
  refine congrArg (fun x => (b.2.1 x).val) (Fin.ext ?_)
  simp only [at', Fin.val_ofNat]
  omega
theorem chunk_q (b : Big) {n : Nat} (h : n < 2 ^ 18) :
    mix q 16 (b.1 ∘ at' (2 ^ 25) 64 n, b.2.2.1 ∘ at' (2 ^ 22) 16 n) = chunkOf .modQ b (n / 64) (n % 64) := by
  simp only [chunkOf, pad_eq b (show n < 2 ^ 19 by omega), mix]
  refine congrArg (fun x => yOf (le 64 x)) (unext_congr fun i hi => ?_)
  rw [dif_pos hi, bigQ, dif_pos (show 1024 * (n / 64) + 16 * (n % 64) + i < 2 ^ 22 by omega)]
  refine congrArg (fun x => (b.2.2.1 x).val) (Fin.ext ?_)
  simp only [at', Fin.val_ofNat]
  omega
theorem chunk_gauss (b : Big) {n : Nat} (h : n < 64 * 315) : four (b.2.2.2 ∘ atG n) = chunkOf .gauss b (n / 64) (n % 64) := by
  have e : ∀ i (hi : i < 4), ((b.2.2.2 ∘ atG n) ⟨i, hi⟩).val = bigG b (256 * (n / 64 % 15) + 4 * (n % 64) + i) (n / 64 / 15) := fun i hi => by
    rw [bigG, dif_pos ⟨by omega, by omega⟩]
    refine congrArg (fun x => (b.2.2.2 x).val) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> simp only [atG, Fin.val_ofNat] <;> omega
  simp only [chunkOf, four]
  refine congrArg yOf (congrArg List.flatten (List.map_congr_left fun i hi => ?_))
  rw [dif_pos (inR hi), e i (inR hi)]
theorem near_part {Z : Type} [FinT Z] [Nonempty Z] {ρ : Z → Y} (h : Near ((unifT Z).map ρ)) (get : Big → Z) (put : Big → Z → Big)
    (h1 : ∀ b z, put (put b z) (get b) = b) (h2 : ∀ b z, get (put b z) = z) {f : Big → Y} (e : ∀ b, ρ (get b) = f b) :
    Near ((unifT Big).map f) :=
  h.congr fun g => by
    rw [E_map, E_map, ← marg get put h1 h2 fun z => g (ρ z)]
    exact E_congr _ fun b => congrArg g (e b)
theorem near_chunk (u : Use) {n : Nat} (h : n < 64 * u.blocks) : Near ((unifT Big).map fun b => chunkOf u b (n / 64) (n % 64)) := by
  cases u
  · have h : n < 2 ^ 19 := h
    exact near_part (ρ := id) (near_unif.congr fun g => (E_map ..).symm) (fun b => b.1 ∘ at' (2 ^ 25) 64 n)
      (fun b z => (fput (at' (2 ^ 25) 64 n) b.1 z, b.2)) (fun b z => Prod.ext (fput_put ..) rfl)
      (fun b z => fput_get (fun k k' e => (at_ne (by omega) (by omega) e).2) _ _) fun b => chunk_bytes b h
  · have h : n < 2 ^ 19 := h
    exact near_part near_P (fun b => (b.1 ∘ at' (2 ^ 25) 64 n, b.2.1 ∘ at' (2 ^ 22) 8 n))
      (fun b z => (fput (at' (2 ^ 25) 64 n) b.1 z.1, fput (at' (2 ^ 22) 8 n) b.2.1 z.2, b.2.2))
      (fun b z => Prod.ext (fput_put ..) (Prod.ext (fput_put ..) rfl))
      (fun b z => Prod.ext (fput_get (fun k k' e => (at_ne (by omega) (by omega) e).2) _ _)
        (fput_get (fun k k' e => (at_ne (by omega) (by omega) e).2) _ _)) fun b => chunk_P b h
  · have h : n < 2 ^ 18 := h
    exact near_part near_q (fun b => (b.1 ∘ at' (2 ^ 25) 64 n, b.2.2.1 ∘ at' (2 ^ 22) 16 n))
      (fun b z => (fput (at' (2 ^ 25) 64 n) b.1 z.1, b.2.1, fput (at' (2 ^ 22) 16 n) b.2.2.1 z.2, b.2.2.2))
      (fun b z => Prod.ext (fput_put ..) (Prod.ext rfl (Prod.ext (fput_put ..) rfl)))
      (fun b z => Prod.ext (fput_get (fun k k' e => (at_ne (by omega) (by omega) e).2) _ _)
        (fput_get (fun k k' e => (at_ne (by omega) (by omega) e).2) _ _)) fun b => chunk_q b h
  · have h : n < 64 * 315 := h
    exact near_part near_four (fun b => b.2.2.2 ∘ atG n) (fun b z => (b.1, b.2.1, b.2.2.1, fput (atG n) b.2.2.2 z))
      (fun b z => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (fput_put ..))))
      (fun b z => fput_get (fun k k' e => (atG_ne h h e).2) _ _) fun b => chunk_gauss b h
/-- The law of the chunk at each point. -/
theorem near (p : XQ) : Near ((unifT Big).map (route p).2) := by
  rcases route_cases p with ⟨-, a⟩ | ⟨c, t, j, hc, ht, hj, rfl⟩ | a
  · rw [a]; exact near_y
  · have k := near_chunk (use c) (n := 64 * t + j) (by omega)
    rw [show (64 * t + j) / 64 = t by omega, show (64 * t + j) % 64 = j by omega] at k
    rw [route_named hc ht hj]; exact k
  · rw [a]; exact near_y
end Threshold.Moulin.Blk
