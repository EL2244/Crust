import Graupel.Proof.NoiseMoveTurn
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows

theorem path_phase (spread : Spread) {G : Ground} {h : Hidden} {n : Name} {L m k : ℕ} {c : ℕ → RingSk × RingSk}
    (own : ∀ σ : Emb, ‖σ h.S‖ ≤ smax) (rows : Holds G h n) (main : n.sub = false) (start : c 0 = (0, (k : RingSk)))
    (pay : 1 < m → n.payload h.S = n.map h.S) (steps : ∀ j < m, Applies G n L (c j) (c (j + 1))) (j : ℕ) (hj : j < m) :
    ∃ N, Cong (chainPrimes.take L) (h.phase false (c (j + 1))) (k * n.map^[j] (n.payload h.S) + N) ∧ ∀ σ : Emb, ‖σ N‖ ≤
      (j + 1) * 14006991 + (1358 + j * 21723) * ((n.moduli L).sum * (one * n.err) / (specials n.shape.2.2.1).prod) := by
  induction j with
  | zero =>
    obtain ⟨N, c, b⟩ := applies_phase spread own rows main (steps 0 hj) (F := 1358) (by norm_num) fun x q pos r d σ =>
      integer_norm spread pos r (by rwa [start, map_natCast] at d) σ
    rw [start] at c
    exact ⟨N, by simpa using c, fun σ => (b σ).trans (le_of_eq (by push_cast; ring))⟩
  | succ j ih =>
    obtain ⟨N, c', b⟩ := ih (by omega)
    obtain ⟨N', c'', b'⟩ := applies_phase spread own rows main (steps (j + 1) hj) (F := 21723) (by norm_num)
      fun x q _ r _ σ => rounded_norm spread r σ
    refine ⟨n.map N + N', cong_trans c'' ?_, fun σ => ?_⟩
    · have := cong_add (cong_map n.map c') (cong_refl _ N')
      rw [phase_eq, under] at this
      rw [Function.iterate_succ_apply', ← add_assoc]
      nth_rewrite 1 [pay (by omega)]
      simpa only [map_add, map_mul, map_natCast, Bool.false_eq_true, if_false] using this
    · rw [map_add]
      refine (norm_add_le ..).trans ((add_le_add (b (after σ n.map)) (b' σ)).trans (le_of_eq ?_))
      push_cast; ring
theorem last_division {l s L k : ℕ} (low : l ≤ L) (high : L ≤ 29) {digit : List ℕ} (below : ∀ p ∈ digit, p ∈ chainPrimes.take l)
    (cls : ∀ p ∈ chainPrimes.take L, k ≡ (if p ∈ digit then (dropped L (L - l)).prod else 0) [MOD p]) {y z w A N : RingSk}
    (ph : Cong (chainPrimes.take L) y (k * A + N)) (near : Cong (dropped L (L - l)) ((specials s).prod * y) z)
    (div : Cong (primes l s) ((dropped L (L - l)).prod * w) ((specials s).prod * y - z)) :
    ∃ E, (specials s).prod * N - z = (dropped L (L - l)).prod * E ∧ ∀ p ∈ primes l s,
      (p : RingSk) ∣ w - (A * ((if p ∈ digit then (specials s).prod else 0 : ℕ) : RingSk) + E) := by
  have split := primes_split L (L - l) s
  rw [Nat.sub_sub_self low] at split
  have nd := List.nodup_append.1 (split ▸ primes_nodup high s)
  have nd' := List.nodup_append.1 nd.2.1
  have mem (p : ℕ) (hp : p ∈ dropped L (L - l)) : p ∈ chainPrimes.take L := List.mem_of_mem_drop hp
  have kc {p : ℕ} (hp : p ∈ chainPrimes.take L) : (p : RingSk) ∣ ((if p ∈ digit then (dropped L (L - l)).prod else 0 : ℕ) : RingSk) - k := by
    simpa only [eq_intCast, Int.cast_sub, Int.cast_natCast] using map_dvd (Int.castRingHom RingSk) (Nat.modEq_iff_dvd.1 (cls p hp))
  obtain ⟨E, hE⟩ : (((dropped L (L - l)).prod : ℕ) : RingSk) ∣ (specials s).prod * N - z :=
    (Rows.prod_dvd_iff _ _ nd'.1 fun p hp => primes_prime (s := 0) (low_mem (mem p hp))).2 fun p hp => by
      have a := kc (mem p hp)
      rw [if_neg fun t => nd.2.2 p (below p t) p (List.mem_append_left _ hp) rfl, Nat.cast_zero] at a
      convert dvd_add (dvd_sub (near p hp) ((ph p (mem p hp)).mul_left (specials s).prod)) (a.mul_left ((specials s).prod * A)) using 1
      ring
  refine ⟨E, hE, fun p hp => ?_⟩
  have a := div p hp
  rcases List.mem_append.1 hp with hl | hs
  · refine (coprime_apart (s := 0) (low_mem (take_mono low hl)) (fun q hq => low_mem (mem q hq)) fun q hq =>
      nd.2.2 p hl q (List.mem_append_left _ hq)).dvd_of_dvd_mul_left ?_
    convert dvd_sub (dvd_add a ((ph p (take_mono low hl)).mul_left (specials s).prod))
      ((kc (take_mono low hl)).mul_left ((specials s).prod * A)) using 1
    split_ifs
    · linear_combination hE
    · rw [Nat.cast_zero]; linear_combination hE
  · refine (coprime_apart (l := L) (List.mem_append_right _ hs) (fun q hq => low_mem (mem q hq)) fun q hq =>
      (nd'.2.2 q hq p hs).symm).dvd_of_dvd_mul_left ?_
    split_ifs
    · convert dvd_add a ((special_dvd hs).mul_right (y - N - (dropped L (L - l)).prod * A)) using 1
      linear_combination hE
    · convert dvd_add a ((special_dvd hs).mul_right (y - N)) using 1
      rw [Nat.cast_zero]; linear_combination hE
theorem bound_cast (i : Fin 17) (L : ℕ) (pos : 1 ≤ (derived i).2.2.1) : ((keyBound 1358 i L : ℚ) : ℝ) =
    ((specials (derived i).1.2.2.1).prod : ℕ) * (((((derived i).2.2.1 - 1 : ℕ) : ℝ) + 1) * 14006991 +
      (1358 + ((derived i).2.2.1 - 1 : ℕ) * 21723) * ((((Name.dealt (derived i).2.1).moduli L).sum : ℕ) * (one * 42200) /
        ((specials (Name.dealt (derived i).2.1).shape.2.2.1).prod : ℕ))) / ((dropped L (L - (derived i).1.2.1)).prod : ℕ) + 14006991 := by
  simp only [keyBound, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_sub pos, Nat.cast_one,
    Rat.cast_sub, Rat.cast_one, one]
  ring
theorem made_holds (autos : Autos) (spread : Spread) {G : Ground} {h : Hidden} (B : Dealt G h) (D : Derives G) (i : Fin 17) :
    Holds G h (.made i) := fun g => by
  obtain ⟨k, c, r, start, cls, steps, near, r1, r2, div⟩ := D i g
  obtain ⟨pos, low, high, main, main', -⟩ := path i
  obtain ⟨ends, pay⟩ := path_payload autos i h.S
  obtain ⟨N, ph, b⟩ := path_phase spread B.inside.1 (B.keys _) main start pay steps _ (Nat.sub_lt pos one_pos)
  rw [Nat.sub_add_cancel pos, ends] at ph
  have near := phase_cong h false near
  have div := phase_cong h false div
  rw [phase_nsmul] at near
  rw [phase_sub, phase_nsmul, phase_nsmul] at div
  obtain ⟨E, hE, cong⟩ := last_division low (high.trans (shaped _).1) ((shaped (.made i)).2.2.2.2.2 g).2 cls ph near div
  refine ⟨E, fun σ => (quotient_norm (prod_pos (s := 0) fun p hp => low_mem (List.mem_of_mem_drop hp)) hE
    (le_of_eq_of_le (by rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast])
      (mul_le_mul_of_nonneg_left (b σ) (Nat.cast_nonneg (specials (derived i).1.2.2.1).prod)))
    (rounded_phase spread B.inside.1 r1 r2 σ)).trans ?_, fun p hp => ?_⟩
  · refine (bound_cast i _ pos).ge.trans (((Rat.cast_le (K := ℝ)).2 (levels.1 i)).trans ?_)
    norm_num [one, Name.err]
  · rw [row_gadget, main']
    exact cong p (row_primes g ▸ hp :)
theorem holds_rows {G : Ground} {h : Hidden} {n : Name} (rows : Seeds) (k : Holds G h n) : Holds G { h with rows } n :=
  fun g => k g
theorem tight_rows {G : Ground} {h : Hidden} {n : Name} (rows : Seeds) (k : Tight G h n) : Tight G { h with rows } n :=
  fun g => k g
theorem dealt_rows {G : Ground} {h : Hidden} (rows : Seeds) (B : Dealt G h) : Dealt G { h with rows } := by
  have e : Hidden.phase { h with rows } = h.phase := rfl
  refine ⟨B.inside, B.sub, B.seeds, B.short, fun i => holds_rows rows (B.keys i), ?_, ?_, ?_, tight_rows rows B.source⟩ <;>
    rw [e] <;> dsimp only
  exacts [B.seed, B.sbar, B.gamma]
theorem twice_of (hR : Noise.Ring) : Twice := fun _ _ B D T => by
  obtain ⟨rows, turned, far⟩ := turned_rows hR.2.1 hR.2.2.2.1 hR.2.2.2.2.1 B T
  exact ⟨rows, dealt_rows rows B, made_holds hR.2.1 hR.2.2.2.1 (dealt_rows rows B) D, turned, far⟩
end Graupel.Proof.Noise.Moves
