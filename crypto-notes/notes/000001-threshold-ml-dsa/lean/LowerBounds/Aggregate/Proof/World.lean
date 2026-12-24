import LowerBounds.Aggregate.Proof.Good
import LowerBounds.Aggregate.Proof.Size
/-! # The world of ML-DSA-65: digests, spread, returned values, and the size bound -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset Common Common.Regularity
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 7000

theorem Pr_mono_inst {Z : Type} {i i' : Fintype Z} {E F : Z → Prop} {c : ℝ} (h : @Pr Z i' F ≤ c) (hE : ∀ z, E z → F z) :
    @Pr Z i E ≤ c := by
  obtain rfl := Subsingleton.elim i i'
  exact (Pr_mono hE).trans h

/-- If the values `val z f` are independent uniform entries of a table, no guess from the whole table names the entry
of a uniform `f` with probability above `1/|F| + |F|/|D|`. -/
theorem Pr_guess {Z F D : Type} [Fintype Z] [Fintype F] [Fintype D] [Nonempty Z] [Nonempty F] [Nonempty D]
    (val : Z → F → D) (l : F → Lens Z D) (hget : ∀ z f, (l f).get z = val z f)
    (hset : ∀ z f d f', f' ≠ f → val ((l f).set z d) f' = val z f') (guess : Z → D) :
    (Pr fun p : Z × F => val p.1 p.2 = guess p.1) ≤ 1 / Fintype.card F + Fintype.card F / Fintype.card D := by
  have h1 : (Pr fun p : Z × F => val p.1 p.2 = guess p.1 ∧ ∀ f', val p.1 f' = val p.1 p.2 → f' = p.2) ≤
      1 / Fintype.card F :=
    Lens.snd.Pr_le fun p => Pr_le_inv fun a b ha hb => hb.2 a (ha.1.trans hb.1.symm)
  have h2 : (Pr fun p : Z × F => val p.1 p.2 ∈ (univ.erase p.2).image (val p.1)) ≤ Fintype.card F / Fintype.card D :=
    Lens.fst.Pr_le fun p => by
      simp only [Lens.fst, ← hget _ p.2]
      exact (l p.2).Pr_hit (fun z => (univ.erase p.2).image (val z))
        (fun z d => image_congr fun f' hf => hset z _ d f' (ne_of_mem_erase (mem_coe.1 hf)))
        fun z => by exact_mod_cast card_image_le.trans (card_erase_le.trans (card_univ (α := F)).le)
  refine (Pr_mono fun p hp => ?_).trans ((Pr_or _ _).trans (add_le_add h1 h2))
  by_cases h : ∀ f', val p.1 f' = val p.1 p.2 → f' = p.2
  · exact .inl ⟨hp, h⟩
  · push Not at h
    obtain ⟨f', e, hf⟩ := h
    exact .inr (mem_image.2 ⟨f', mem_erase.2 ⟨hf, mem_univ _⟩, e⟩)

namespace MLDSA
variable {N L : ℕ} {M : Type}

instance : Nonempty (World N M) :=
  ⟨⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩⟩

def World.parts (j : Fin N) : Lens (World N M) Parts where
  get w := (w.expandA (w.rho j), w.s1 j, w.s2 j, w.ball)
  set w p := { w with expandA := update w.expandA (w.rho j) p.1, s1 := update w.s1 j p.2.1, s2 := update w.s2 j p.2.2.1,
                      ball := p.2.2.2 }
  get_set := by simp
  set_get := by simp
  set_set := by simp
/-- The input of the key digest. -/
def World.pk (w : World N M) (j : Fin N) : Rho × Vec 6 (Fin 1024) := (w.rho j, (w.key j).pub.t1)
def World.rhoAt (j : Fin N) : Lens (World N M) Rho :=
  ⟨fun w => w.rho j, fun w b => { w with rho := update w.rho j b }, by simp, by simp, by simp⟩
def World.trAt (j : Fin N) : Lens (World N M) Dig where
  get w := w.tr (w.pk j)
  set w b := { w with tr := update w.tr (w.pk j) b }
  get_set w b := update_self (w.pk j) b w.tr
  set_get w := by simp
  set_set w b b' := congrArg (fun t => { w with tr := t }) (update_idem (a := w.pk j) b b' w.tr)
def World.muAt (j : Fin N) (m : M) : Lens (World N M) Dig where
  get w := w.mu (w.tr (w.pk j), m)
  set w b := { w with mu := update w.mu (w.tr (w.pk j), m) b }
  get_set w b := update_self (w.tr (w.pk j), m) b w.mu
  set_get w := by simp
  set_set w b b' := congrArg (fun t => { w with mu := t }) (update_idem (a := (w.tr (w.pk j), m)) b b' w.mu)

theorem card_Rho : (Fintype.card Rho : ℝ) = 2 ^ 256 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem card_Dig : (Fintype.card Dig : ℝ) = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num

variable [Fintype M]
theorem Pr_same {i j : Fin N} (hij : i ≠ j) (m m' : M) :
    (Pr fun w : World N M => w.digest i m = w.digest j m') ≤ 1 / 2 ^ 255 := by
  have h1 : (Pr fun w : World N M => w.rho i = w.rho j) ≤ 1 / Fintype.card Rho :=
    (World.rhoAt i).Pr_le fun w => Pr_le_inv fun a b ha hb => by
      simp only [World.rhoAt, update_self, update_of_ne hij.symm] at ha hb; rw [ha, hb]
  have h2 : (Pr fun w : World N M => w.pk i ≠ w.pk j ∧ w.tr (w.pk i) = w.tr (w.pk j)) ≤ 1 / Fintype.card Dig :=
    (World.trAt i).Pr_le fun w => Pr_le_inv fun a b ha hb => by
      have e : ∀ c : Dig, (w.pk i ≠ w.pk j ∧ update w.tr (w.pk i) c (w.pk i) = update w.tr (w.pk i) c (w.pk j)) →
          c = w.tr (w.pk j) := fun c h => by
        rw [← update_of_ne h.1.symm c w.tr, ← h.2, update_self]
      exact (e a ha).trans (e b hb).symm
  have h3 : (Pr fun w : World N M => w.tr (w.pk i) ≠ w.tr (w.pk j) ∧ w.digest i m = w.digest j m') ≤
      1 / Fintype.card Dig :=
    (World.muAt i m).Pr_le fun w => Pr_le_inv fun a b ha hb => by
      have e : ∀ c : Dig, (w.tr (w.pk i) ≠ w.tr (w.pk j) ∧ update w.mu (w.tr (w.pk i), m) c (w.tr (w.pk i), m) =
          update w.mu (w.tr (w.pk i), m) c (w.tr (w.pk j), m')) → c = w.mu (w.tr (w.pk j), m') := fun c h => by
        have hne : (w.tr (w.pk j), m') ≠ (w.tr (w.pk i), m) := fun e => h.1 (congrArg Prod.fst e).symm
        rw [← update_of_ne hne c w.mu, ← h.2, update_self]
      exact (e a ha).trans (e b hb).symm
  rw [card_Rho] at h1
  rw [card_Dig] at h2 h3
  refine (Pr_mono fun w hw => ?_).trans (((Pr_or _ _).trans (add_le_add h1 ((Pr_or _ _).trans
    (add_le_add h2 h3)))).trans (by norm_num))
  by_cases a : w.rho i = w.rho j
  · exact .inl a
  by_cases b : w.tr (w.pk i) = w.tr (w.pk j)
  · exact .inr (.inl ⟨fun e => a (congrArg Prod.fst e), b⟩)
  · exact .inr (.inr ⟨b, hw⟩)

variable {Ω₀ : Type} (A : Design M N L) (e : A.Ω ≃ World N M × Ω₀)
/-- The world inside the coins of a scheme. -/
def world : Lens A.scheme.Ω (World N M) := Lens.fst.comp ((Lens.ofEquiv e).comp Lens.fst)

theorem digests (h : Stock A e) {pick : Rho → M} (hp : Injective pick) :
    A.scheme.Digests pick (N * N / 2 ^ 255) (1 / 2 ^ 255) := by
  have hd : ∀ ω : A.scheme.Ω, A.scheme.digest ω = ((world A e).get ω).digest := fun ω => h.digest ω.1
  refine ⟨?_, fun j guess => ?_⟩
  · let ms := A.msg (Classical.arbitrary _)
    have hm : ∀ (ω : A.scheme.Ω) j, A.scheme.mu ω j = ((world A e).get ω).digest j (ms j) := fun ω j => by
      rw [Scheme.mu, hd, show A.scheme.msg ω = ms from h.msg _ _]
    calc _ ≤ Pr fun ω : A.scheme.Ω => ∃ i j, i ≠ j ∧
            ((world A e).get ω).digest i (ms i) = ((world A e).get ω).digest j (ms j) :=
          Pr_mono fun ω hω => by
            obtain ⟨i, j, h1, h2⟩ := not_injective_iff.1 hω
            exact ⟨i, j, h2, by rw [← hm, ← hm, h1]⟩
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) / 2 ^ 255 :=
          (Pr_exists_fin _).trans (sum_le_sum fun i _ => (Pr_exists_fin _).trans (sum_le_sum fun j _ => by
            by_cases hij : i = j
            · exact (Pr_mono (F := fun _ => False) fun ω hω => hω.1 hij).trans (Pr_false.trans_le (by positivity))
            · exact (Pr_mono fun ω hω => hω.2).trans (((world A e).Pr_get fun w =>
                w.digest i (ms i) = w.digest j (ms j)).trans_le (Pr_same hij _ _))))
      _ = _ := by simp; ring
  · have := Pr_guess (fun (ω : A.scheme.Ω) f => ((world A e).get ω).digest j (pick f))
      (fun f => (world A e).comp (World.muAt j (pick f))) (fun _ _ => rfl) (fun ω f d f' hf => by
        simp only [Lens.comp, Lens.get_set]
        exact update_of_ne (fun e => hf (hp (congrArg Prod.snd e))) _ _) guess
    rw [card_Rho, card_Dig] at this
    simp only [hd]
    exact this.trans (by norm_num)

omit [Fintype M] in
theorem key_eq (h : Stock A e) (ω : A.scheme.Ω) (j : Fin N) :
    A.scheme.key ω j = toKey (((world A e).comp (World.parts j)).get ω) := congrFun (h.key ω.1) j

omit [Fintype M] in
theorem spread (h : Stock A e) : A.scheme.Spread signer (1 / 2 ^ 6000) (1 / 2 ^ 295) := fun j => by
  let l : Lens (A.scheme.Ω × Nonce) Mat := Lens.fst.comp (((world A e).comp (World.parts j)).comp Lens.fst)
  refine le_trans (Pr_mono fun p hp hA => ?_) ((l.Pr_get fun A => ¬ fine A ≤ 1 / 2 ^ 100).trans_le Pr_fine)
  have hA' : fine (A.scheme.key p.1 j).A ≤ 1 / 2 ^ 100 := by rw [key_eq A e h]; exact hA
  generalize A.scheme.key p.1 j = k at hp hA'
  have h1 := mass_le k (signer.commit k p.2)
  have c0 : 0 ≤ cellShare := pow_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) _
  have h2 : cellShare * (1 + fine k.A) ≤ cellShare * 2 :=
    mul_le_mul_of_nonneg_left (add_le_add_right (hA'.trans (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1)) 1 |>.trans
      (by norm_num)) c0
  rw [mul_comm cellShare 2] at h2
  unfold Signer.mass at hp
  rw [signer_commit] at hp h1
  exact absurd (h1.trans (h2.trans cellShare_le)) (not_le.2 hp)

omit [Fintype M] in
theorem returns (h : Stock A e) :
    A.scheme.Returns signer L (1 / 2 ^ 6140) (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) := fun j => by
  let l : Lens ((A.scheme.Ω × (W1 → Seed)) × (Fin L → Nonce)) (Parts × (W1 → Seed)) :=
    Lens.fst.comp ((world A e).comp (World.parts j)).beside
  have h1 := (l.Pr_get fun p => ¬ Good (toKey p.1) p.2).trans_le Pr_bad
  refine Pr_mono_inst h1 fun p hp g => ?_
  obtain ⟨s, -, hs⟩ := hp
  have g' : Good (A.scheme.key p.1.1 j) p.1.2 := by rw [key_eq A e h]; exact g
  exact absurd (returns_le g' L _) (not_le.2 hs)

theorem Long.mono {N QV len : ℕ} {b p p' : ℝ} (h : Long N QV len b p') (hp : 0 < p) (hle : p ≤ p') : Long N QV len b p :=
  ⟨h.1, le_trans (sub_le_sub_left (Real.logb_le_logb_of_le (by norm_num) (by have := hp.trans_le hle; positivity)
    (one_div_le_one_div_of_le hp hle)) _) h.2⟩

theorem bytes {N QV len k : ℕ} {p : ℝ} (h : Long N QV len 6140 p) (hN : 0 < N) (hp : 1 / 8 ≤ p) (hk : k ≤ 6136)
    (hQ : QV ≤ 2 ^ k * N) : (6136 - k) * N ≤ len := by
  have n0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have q0 : (0 : ℝ) < QV := by exact_mod_cast hN.trans_le h.1
  have h1 : Real.logb 2 (QV / N) ≤ k := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast, div_le_iff₀ (by positivity)]
    exact_mod_cast hQ
  have h2 : Real.logb 2 (1 / p) ≤ 3 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), div_le_iff₀ (by positivity)]
    norm_num; linarith
  have h3 := h.2
  have : ((6136 - k : ℕ) : ℝ) * N ≤ len := by
    rw [Nat.cast_sub hk]; push_cast; nlinarith
  exact_mod_cast this

theorem arith (δ ε : ℝ) {n k r c u v x y : ℝ} (n0 : 0 ≤ n) (k0 : 0 ≤ k) (r0 : 0 ≤ r) (c0 : 0 ≤ c) (a : u ≤ n * (n + r) * c)
    (b1 : n * y ≤ n * v) (b2 : n * x ≤ n * (k * c)) (b3 : n * u ≤ n * (n * (n + r) * c)) :
    1 - δ - n * (ε + v) - n * (n + 3) * (n + k + r) * c ≤ 1 - (δ + u) - n * n * c - n * (ε + u + (y + x + (k + n) * c)) := by
  nlinarith [mul_nonneg (mul_nonneg n0 (add_nonneg (mul_nonneg n0 k0) (add_nonneg k0 (add_nonneg r0 r0)))) c0]

theorem size65_holds : Size65 := by
  intro M Ω₀ _ _ N L A e pick T Q QV R len δ ε hN hL hp hS hR hSound p hp0
  have hH := hedging_holds signer A pick R T Q QV len δ ε hR hSound
  simp only [card_Rho, card_Dig] at hH
  have key := size_of_returns signer A.scheme pick L T Q QV len _ _ _ _ _ _ _ _ hN (by positivity) (by positivity) hH
    (digests A e hS hp) (spread A e hS) (returns A e hS)
  have e1 : Real.logb 2 (1 / (1 / 2 ^ 6140)) = 6140 := by
    rw [one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [e1] at key
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have l0 : (L : ℝ) ≤ 13107 := by exact_mod_cast hL
  have a1 : (L : ℝ) * (1 / 2 ^ 295) + (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) ≤ 1 / 2 ^ 54 :=
    (add_le_add_left (mul_le_mul_of_nonneg_right l0 (by positivity)) _).trans (by norm_num)
  have a2 : (L : ℝ) * Q * (1 / 2 ^ 6000) ≤ Q * (1 / 2 ^ 255) := by
    rw [mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right l0 (by positivity)).trans (by norm_num)) q0
  have a3 : (N : ℝ) * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ N * (N + R) * (1 / 2 ^ 255) :=
    mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hle : p ≤ 1 - (δ + N * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512)) - N * N / 2 ^ 255 -
      N * (ε + N * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512) + (L * (1 / 2 ^ 295) + (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) +
        L * Q * (1 / 2 ^ 6000) + (Q + N) * (1 / 2 ^ 255))) := by
    have b1 := mul_le_mul_of_nonneg_left a1 n0
    have b2 := mul_le_mul_of_nonneg_left a2 n0
    have b3 := mul_le_mul_of_nonneg_left a3 n0
    have c0 : (0 : ℝ) ≤ 1 / 2 ^ 255 := by positivity
    have := arith δ ε n0 q0 r0 c0 a3 b1 b2 b3
    simp only [mul_one_div _ ((2 : ℝ) ^ 255)] at this ⊢
    exact this
  have hl := Long.mono (key (hp0.trans_le hle)) hp0 hle
  exact ⟨hl, fun h8 => ⟨fun hq => bytes (k := 0) hl hN h8 (by norm_num) (by omega),
    fun hq => bytes (k := 64) hl hN h8 (by norm_num) hq⟩⟩
end MLDSA
end LowerBounds.Aggregate
