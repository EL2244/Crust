import MoulinHelped.Proof.CleanBoundOnBytes
open Common Common.Hop MoulinMajority MoulinHelped.Clean MoulinHelped.ManyKeys
noncomputable section
namespace MoulinHelped.CleanOnBytes
open Finset Shared.Games Moulin.Proof Common _root_.Real
open MoulinHelped.Byte (near_final staged_collide core_mixed)
open MoulinHelped.KeyOnly (Counts trim stock)
open Shared.Gauss.Tidy Shared.Gauss.Four
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G} {A : ByteAdversary G Win}

section
variable {Q α : Type} {R : Q → Type} {E : α → Prop}
theorem tidy_of {p : Prog Q R α} (h : Leaves E p) : Tidy' (fun _ => True) E p := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨trivial, fun r => ih r (h r)⟩
theorem map_same {P : Q → Prop} {p : Prog Q R α} {f : α → α} (h : Tidy' P E p) (e : ∀ a, E a → f a = a) : f <$> p = p := by
  induction p with
  | ret a => exact congrArg Prog.ret (e a h)
  | draw q g ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x g ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h.2 r))
theorem tidy_through {I I' Q' : Type} {R' : Q' → Type} (L : Layer I R α I' R' α) (e : ∀ a s, L.last a s = pure a) {B : I → Prog Q R α}
    (h : ∀ i, Tidy' (fun _ => True) E (B i)) (i : I') : Tidy' (fun _ => True) E (L.run B i) :=
  tidy_run' L (fun _ => True) (fun _ => tidy_free' _) (fun _ _ _ => tidy_free' _) (fun a s c => by rw [e]; exact c) h i
end
theorem tidy_reduced (hl : ∀ i, Leaves (Counts false) (A i)) (i) : Tidy' (fun _ => True) (Counts false) (reduced (k := k) A i) := by
  rw [reduced, tools.composes, tools.composes]
  exact tidy_through _ (fun _ _ => rfl) (tidy_through _ (fun _ _ => rfl) (tidy_through _ (fun _ _ => rfl) fun i => tidy_of (hl i))) i
theorem trim_same (hl : ∀ i, Leaves (Counts false) (A i)) : (fun i => trim false <$> reduced (k := k) A i) = reduced (k := k) A :=
  funext fun i => map_same (tidy_reduced hl i) fun _ c => if_pos c
theorem verdict_le (hl : ∀ i, Leaves (Counts false) (A i)) (b : Bool) :
    (game (adversaryWins b)).chance (reduced (k := k) A) ≤ (game (stock false b)).chance (reduced (k := k) A) := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  rw [game, game]
  refine (last_le'' _ (l' := fun a z => stock false b a z.2) (l'' := fun _ _ => pure false) (fun _ _ => True) (fun _ => ends_any _)
    (fun _ _ _ _ _ => ends_any _) (fun g o z c _ => le_trans ?_ le_self_add) (tidy_reduced hl)).trans_eq (by rw [chance_false, add_zero])
  simp only [stock, c, decide_true, Bool.and_true, id_map', le_refl]

theorem classical_of {M n : ℕ} (ok : k.Ok) (hs : Sizes G M) (hn : n ≤ 2 ^ 258) (hv : (Gains.counted n).Bounds ByteMove.isOra A)
    (hM : Common.Sends ByteMove.isOra A M) (hl : ∀ i, Leaves (Counts false) (A i)) (b : Bool) : let c : ℝ := 2 * n + own M
    (onBytes k (adversaryWins b)).chance A ≤ KeyOnly.bound G false (reduced (k := k) A) (c / 2 ^ 512) + kemTerms' (k := k) (adversaryWins b) A +
      5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512 := by
  intro c
  obtain ⟨hu, hs'⟩ := Byte.reduced_counts G k Win ok A _ M hv hM
  obtain ⟨o1, o2⟩ := calls_own M
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have cp : 0 ≤ c := by positivity
  have K := KeyOnly.wins_of ok.1 (M := 2 ^ 30 * (M + 2)) hs.1 hs.2.1 hs.2.2.1 (by have := hs.2.2.2; omega) _ _ hu hs' (e := c / 2 ^ 512)
    (fun j hj => by
      rw [staged_search]; simp only [Gains.counted, Nat.cast_ofNat]
      have := search_own hj
      refine max_le (div_nonneg cp (pow_nonneg zero_le_two _)) ?_
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by simp only [c]; linarith) (by positivity))
    (fun j hj => by
      rw [(staged_fresh _ _ j G.maxAttempts _).1, (staged_fresh _ _ j G.maxAttempts _).2]
      have := KeyOnly.fresh_small (n := 2 * n + (j + 2 ^ 3 * (M + 2))) (by have := hs.2.2.2; omega) hs.2.2.1
      refine ⟨by simp only [Gains.counted]; unfold Chain.eCell; positivity, ?_, sqrt_nonneg _⟩
      simp only [Gains.counted]; exact_mod_cast this)
  have e := hashes_le (c := c) c0 (by simp only [c]; linarith) (c' := 2 * n + calls M) (by positivity) (by simp only [c]; linarith)
  have p1 := pairs_le (c := c) (x := 2 * n + calls M) (by positivity) (by simp only [c]; linarith)
  have p2 : ((((Gains.counted n).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).collide 1 (1024 * (2 ^ 30 * (M + 2) + 2))
      (1 / 2 ^ 512) ≤ c ^ 2 / 2 / 2 ^ 512 := by
    rw [staged_collide]; simp only [Gains.counted, Nat.cast_ofNat]
    exact (le_max_right _ _).trans (pairs_le (by positivity) (by simp only [c]; linarith))
  have cc : (0 : ℝ) ≤ c ^ 2 / 2 / 2 ^ 512 := by positivity
  have two : 7 * c ^ 2 / 2 ^ 512 = 6 * c ^ 2 / 2 ^ 512 + c ^ 2 / 2 / 2 ^ 512 + c ^ 2 / 2 / 2 ^ 512 := by ring
  have fin (last) (z y : ℝ) (z0 : 0 ≤ z) (hy : y ≤ z + c ^ 2 / 2 / 2 ^ 512) (h : Close' (k := k) last (Gains.counted n) M A y) :
      (onBytes k last).chance A ≤ z + kemTerms' (k := k) last A + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512 := by
    unfold Close' Near at h
    simp only [Gains.counted, Nat.cast_ofNat, max_self, mul_zero, add_zero] at h
    have h' := h.trans (sqrt_le_sqrt (show _ ≤ z + kemTerms' (k := k) last A + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512 by rw [two]; linarith))
    exact (sqrt_le_sqrt_iff (add_nonneg (add_nonneg (add_nonneg z0 (kems_nonneg ..)) (by positivity)) (by positivity))).1 h'
  have L := (linked G k Win (adversaryWins b) ok fun a _ _ => by cases a <;> rfl).1 A _ M hv hM
  have v := verdict_le (k := k) hl b
  have z0 := ko_nonneg false (reduced (k := k) A) (e := c / 2 ^ 512) (div_nonneg cp (pow_nonneg zero_le_two _))
  cases b
  · exact fin (adversaryWins false) _ _ z0 (v.trans ((K false).2.trans (add_le_add le_rfl p2))) L
  · exact fin (adversaryWins true) _ _ z0 (v.trans ((K false).1.trans (le_add_of_nonneg_right cc))) L
theorem quantum_of {M n d h : ℕ} (ok : k.Ok) (hs : Sizes G M) (hn : n + d + h ≤ 2 ^ 258) (hv : (Mix.mixed n d h).Bounds ByteMove.isOra A)
    (hM : Common.Sends ByteMove.isOra A M) (hl : ∀ i, Leaves (Counts false) (A i)) (b : Bool) :
    let c : ℝ := 2 * h + own M; let x₀ := 4 * √(d * n / 2 ^ 256) + 6 * √(2 * d * n * own M / 2 ^ 512)
    (onBytes k (adversaryWins b)).chance A ≤ (x₀ + √(KeyOnly.bound G false (reduced (k := k) A) ((√(c / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2) +
      kemTerms' (k := k) (adversaryWins b) A + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 + 2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2 := by
  intro c x₀
  obtain ⟨hu, hs'⟩ := Byte.reduced_counts G k Win ok A _ M hv hM
  obtain ⟨o1, o2⟩ := calls_own M
  have n0 : (0 : ℝ) ≤ 3 * n := by positivity
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have cp : 0 ≤ c := by positivity
  have K := KeyOnly.wins_of ok.1 (M := 2 ^ 30 * (M + 2)) hs.1 hs.2.1 hs.2.2.1 (by have := hs.2.2.2; omega) _ _ hu hs'
    (e := (√(c / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2)
    (fun j hj => by
      rw [staged_search]; simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat]
      have := search_own hj
      refine max_le (sq_nonneg _) ?_
      rw [mul_one_div, mul_one_div]
      gcongr
      simp only [c]; linarith)
    (fun j hj => by
      rw [(staged_fresh _ _ j G.maxAttempts _).1, (staged_fresh _ _ j G.maxAttempts _).2]
      have := KeyOnly.fresh_small (n := 2 * n + (j + 2 ^ 3 * (M + 2) + 2 * h)) (by have := hs.2.2.2; omega) hs.2.2.1
      refine ⟨by simp only [Mix.mixed, Gains.quantum]; unfold Chain.eCell; positivity, ?_, le_rfl⟩
      simp only [Mix.mixed, Gains.quantum]; exact_mod_cast this)
  have e := hashes_le (c := c) c0 (by simp only [c]; linarith) (c' := calls M + 2 * h) (by positivity) (by simp only [c]; linarith)
  have p1 := price_mono (b := 3 * d) (c := c) (x := calls M + 2 * h) n0 (by positivity) (by simp only [c]; linarith)
  have p2 : ((((Mix.mixed n d h).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).collide 1 (1024 * (2 ^ 30 * (M + 2) + 2))
      (1 / 2 ^ 512) ≤ Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512) := by
    rw [staged_collide]; simp only [Mix.mixed, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]
    exact price_mono n0 (by positivity) (by simp only [c]; linarith)
  have pc := price_nonneg (b := 3 * d) (x := c) n0 cp
  have p0 := price_nonneg (b := 3 * d) (x := calls M + 2 * h) n0 (by positivity)
  have fin (last) (z y : ℝ) (hy : y ≤ z + Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))
      (hc : Close' (k := k) last (Mix.mixed n d h) M A y) : (onBytes k last).chance A ≤
      (x₀ + √(z + kemTerms' (k := k) last A + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 +
        2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2 := by
    unfold Close' at hc
    simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num] at hc
    rw [max_eq_right p0] at hc
    have hx : max 0 (2 * √(2 * d * n * (2 / 2 ^ 256 : ℝ))) + 3 * max 0 (2 * √(2 * d * n * ((calls M : ℝ) / 2 ^ 512))) ≤ x₀ := by
      rw [max_eq_right (by positivity), max_eq_right (by positivity),
        show (2 * d * n * (2 / 2 ^ 256) : ℝ) = 2 ^ 2 * (d * n / 2 ^ 256) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      have : √(2 * d * n * ((calls M : ℝ) / 2 ^ 512)) ≤ √(2 * d * n * own M / 2 ^ 512) := by
        rw [mul_div_assoc]; gcongr
      simp only [x₀]; linarith
    have := near_final (B₁ := z + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512)
      (B₂ := 2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512)) hc (Byte.chance_nonneg _ _) hx (by linarith) le_rfl
    refine this.trans_eq ?_
    congr 3; ring
  have L := (linked G k Win (adversaryWins b) ok fun a _ _ => by cases a <;> rfl).1 A _ M hv hM
  have v := verdict_le (k := k) hl b
  cases b
  · exact fin _ _ _ (v.trans ((K false).2.trans (add_le_add le_rfl p2))) L
  · exact fin _ _ _ (v.trans ((K false).1.trans (le_add_of_nonneg_right pc))) L
end MoulinHelped.CleanOnBytes
