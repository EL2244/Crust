import LowerBounds.Timelock.Witness.Server
/-! # Witnesses: the class holds a secure scheme, also with a tag in the wrap

One server with one key serves one view, with `ε = 0` and `η = 2^(-λ)`. A program with `n` calls opens the ciphertext
early with chance at most `2^(-λ) + 2(1 + n) 2^(-λ) + n/(2^λ - n)`. At `λ = 256` and keys of 9,242 bits the view loses
less than 1%, so the premises of the numbers are met. The file `Two` shows a scheme with two views. -/
namespace LowerBounds.Timelock.Kem
open Finset LowerBounds.Timelock LowerBounds.Timelock.Count LowerBounds.Timelock.Views
open scoped Classical

variable {K Pb Rho Ct G : Type} [AddCommGroup G] [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct] [Fintype G]

omit [AddCommGroup G] in
theorem unifW_unit : unifW (G × Unit) = fun _ => (Fintype.card G : ℝ)⁻¹ := by
  funext _; simp [unifW]

/-- A program that is given the public key alone seldom names the secret key. -/
theorem touch_avg [Nonempty K] [Nonempty Rho] [Nonempty (Rho ↪ Ct)] (d : Pb)
    (B : Pb → (ℕ → Option (Option K)) → (Pb → Option Ct) × G → Tree (Query K Pb Rho Ct) (Answer Pb Ct G) G) (n : ℕ)
    (hB : ∀ p rs ct, AtMost (B p rs ct) n) (hn : n < Fintype.card K) :
    ∑ Γ ∈ Inj K Pb, ∑ θ, Scheme.wθ (unifW K) θ * Pw (Scheme.wc (unifW (G × Unit)))
      (fun c => θ.2 ∈ xs (Tree.calls (answer Γ θ.1) ((withDecryptor d B).dec 1 Γ θ c))) ≤
      n / (Fintype.card K - n : ℝ) * (Inj K Pb).card := by
  set P : Encaps Pb Rho Ct G → (Pb → Rho) × G × Unit → Pb → Tree (Query K Pb Rho Ct) (Answer Pb Ct G) G :=
    fun θ c y => B y r0 (restrict {y} fun ek => θ.1 ek (c.1 ek), c.2.1 + θ.2 y (c.1 y))
  have e : ∀ Γ (θ : Encaps Pb Rho Ct G × K) c, (withDecryptor d B).dec 1 Γ θ c = P θ.1 c (Γ θ.2) := fun Γ θ c => by
    have : (withDecryptor d B).challenge 1 Γ θ c = (server d).challenge 1 Γ θ c := rfl
    simp only [Scheme.dec, this, server_ciph]; rfl
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card K - n := by rw [sub_pos]; exact_mod_cast hn
  have one : ∀ θ c, (Fintype.card K : ℝ)⁻¹ * ∑ x0 : K, ∑ Γ ∈ Inj K Pb,
      (if x0 ∈ xs (Tree.calls (answer Γ θ) (P θ c (Γ x0))) then (1 : ℝ) else 0) ≤
      n / (Fintype.card K - n : ℝ) * (Inj K Pb).card := fun θ c => by
    have := touch_count θ (P θ c) n fun y => hB _ _ _
    rw [Nat.cast_sub hn.le] at this
    rw [inv_mul_le_iff₀ hK, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ hd]
    linarith
  have hc1 : ∑ c : (Pb → Rho) × G × Unit, Scheme.wc (unifW (G × Unit)) c = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Scheme.wc, ← mul_sum, unifW_sum, mul_one, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  have hc0 : ∀ c : (Pb → Rho) × G × Unit, 0 ≤ Scheme.wc (unifW (G × Unit)) c := fun c => by
    unfold Scheme.wc unifW; positivity
  calc _ = ∑ θ : Encaps Pb Rho Ct G, (Fintype.card (Encaps Pb Rho Ct G) : ℝ)⁻¹ *
        ∑ c, Scheme.wc (unifW (G × Unit)) c * ((Fintype.card K : ℝ)⁻¹ * ∑ x0 : K, ∑ Γ ∈ Inj K Pb,
          (if x0 ∈ xs (Tree.calls (answer Γ θ) (P θ c (Γ x0))) then (1 : ℝ) else 0)) := by
        rw [sum_comm, Fintype.sum_prod_type]
        refine sum_congr rfl fun θ _ => ?_
        simp only [e, Scheme.wθ, Pw, mul_sum]
        rw [sum_comm (s := univ) (t := univ)]
        refine sum_congr rfl fun x0 _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun c _ => sum_congr rfl fun Γ _ => ?_
        simp only [unifW]; ring
    _ ≤ ∑ θ : Encaps Pb Rho Ct G, (Fintype.card (Encaps Pb Rho Ct G) : ℝ)⁻¹ *
        ∑ c, Scheme.wc (unifW (G × Unit)) c * (n / (Fintype.card K - n : ℝ) * (Inj K Pb).card) :=
        sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (one θ c) (hc0 c)) (by positivity)
    _ = _ := by
        rw [← sum_mul _ (Scheme.wc (unifW (G × Unit))), hc1, one_mul, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

/-- An early opening breaks the pad, or names the sender's coins, or names the server's secret key. -/
theorem server_secure [Nonempty K] [Nonempty Rho] [Nonempty (Rho ↪ Ct)] [Nonempty Pb] (d : Pb) (n : ℕ)
    (hI : 0 < (Inj K Pb).card) (hn : n < Fintype.card K) (hq : 2 * (1 + n) ≤ Fintype.card Rho) :
    Secure (server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d) 1 n
      ((Fintype.card G : ℝ)⁻¹ + 2 * (1 + n) / Fintype.card Rho + n / (Fintype.card K - n : ℝ)) := by
  intro B hB
  rw [chance_eq]
  refine avg3 _ (fun θ => by unfold Scheme.wθ unifW; positivity) _ (fun c => by unfold Scheme.wc unifW; positivity) hI
    _ _ _ _ _ _ _ (fun Γ hΓ θ c h => inst_cover d B Γ (mem_filter.1 hΓ).2 θ c ?_) (fun Γ => ?_) (fun Γ => ?_)
    (touch_avg d B n hB hn)
  · have e : upTo ((server (Rho := Rho) (Ct := Ct) (G := G) d).pub Γ θ).2 (1 - 1) = r0 := by
      funext j; simp only [server_pub, upTo, r0]; split_ifs <;> simp_all
    have h' : Tree.run (answer Γ θ.1) (B _ (upTo _ (1 - 1)) _) = c.2.1 := h
    rw [e] at h'
    exact h'
  · rw [unifW_unit]
    exact inst_eta_one d (fun p _ _ ct => sim ct.1 (B p r0 ct)) Γ
  · have := (withDecryptor d B).hit_avg (unifW K) (fun _ => by unfold unifW; positivity) (unifW_sum _)
      (unifW (G × Unit)) (fun _ => by unfold unifW; positivity) (unifW_sum _) 1 n
      (server_hyps d).2.2.2.2.1 (fun _ _ _ _ _ => hB _ _ _) hq 1 Γ
    simpa using this

/-- Strings of `n` bits. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by simp

/-- The server at the sizes of the model. -/
noncomputable abbrev serverAt (lam len : ℕ) := server (K := Bits lam) (Pb := Bits len) (Rho := Bits lam)
  (Ct := Bits len) (G := Bits lam) 0

variable {lam len : ℕ}
theorem inj_pos (h : 2 * lam + 1 ≤ len) : 0 < (Inj (Bits lam) (Bits len)).card := by
  convert Inj_pos (K := Bits lam) (Pb := Bits len) (room (card_bits _).le (card_bits _).ge h)

theorem emb_nonempty (h : 2 * lam + 1 ≤ len) : Nonempty (Bits lam ↪ Bits len) :=
  Function.Embedding.nonempty_of_card_le (by
    rw [card_bits, card_bits]; exact Nat.pow_le_pow_right (by norm_num) (by omega))

theorem server_shape (h : 3 ≤ lam) (hl : 2 * lam + 1 ≤ len) : Shape (serverAt lam len) len lam lam len 1 1 1 1 0 1 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := server_hyps (K := Bits lam) (Rho := Bits lam) (Ct := Bits len)
    (G := Bits lam) (0 : Bits len)
  refine ⟨⟨(card_bits _).le, (card_bits _).le, (card_bits _).ge, hl, card_bits _,
    by rw [card_bits]; exact Nat.pow_le_pow_right (by norm_num) (by omega), h, le_rfl, Nat.one_le_two_pow, one_pos, ?_⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, a8, fun v p out => ⟨a1 v p out, a2 v p out⟩, a3, a4,
    ⟨a5, a6, a7⟩, fun v hv => ?_⟩
  · exact Nat.pow_le_pow_right (n := 2) (i := 1) (by norm_num) (by omega)
  · obtain rfl : v = 1 := by simpa using hv
    simp [chance, Pr, inst_eps]

theorem server_hides (hl : 2 * lam + 1 ≤ len) (n : ℕ) : WrapHides (serverAt lam len) 1 n (2 ^ lam)⁻¹ := fun B _ => by
  have := emb_nonempty hl
  rw [chance_eq, unifW_unit]
  refine le_trans (inst_eta (0 : Bits len) (by convert inj_pos hl) B) (le_of_eq ?_)
  rw [card_bits]; push_cast; rfl

theorem server_resists : Resists (serverAt 256 9242) 1 ⌊((256 : ℕ) : ℝ) * (1 : ℕ) / (1 / 1000)⌋₊ 0 1 (2 ^ 256)⁻¹
    fun _ => (2 ^ 200)⁻¹ := by
  have hn : observerCalls 256 1 1 0 1 (1 / 1000) = 1536000 := by
    have : ((256 : ℕ) : ℝ) * (1 : ℕ) / (1 / 1000) = (256000 : ℕ) := by norm_num
    rw [observerCalls, this, Nat.floor_natCast]
  have hl : 2 * 256 + 1 ≤ 9242 := by norm_num
  have := emb_nonempty hl
  refine calls_holds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (server_shape (by norm_num) hl) (by norm_num)
    (by norm_num) (fun v hv => ?_) fun v hv B hB => ?_ <;> obtain rfl : v = 1 := by simpa using hv
  · simpa using server_hides hl _
  · rw [hn] at hB
    refine (server_secure (0 : Bits 9242) 1536000 (by convert inj_pos hl)
      (by rw [card_bits]; norm_num) (by rw [card_bits]; norm_num) B hB).trans ?_
    simp only [card_bits]
    norm_num

theorem small_loss : ((2 : ℝ) ^ 200)⁻¹ + slack 256 1 1 1 0 (2 ^ 256)⁻¹ (1 / 1000) ≤ 0.01 := by
  have h1 : Real.exp (-(256 : ℝ)) ≤ 1 / 257 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (256 : ℝ)])
  simp only [slack]
  push_cast
  have : ((2 : ℝ) ^ 200)⁻¹ + (2 ^ 256)⁻¹ + 2 * (1 + 1) / 2 ^ 256 ≤ 1 / 1000 := by norm_num
  linarith

/-- **Witness.** At `λ = 256`, keys of 9,242 bits and `γ = 1/1000` the server meets every premise of the numbers. -/
theorem witness : Shape (serverAt 256 9242) 9242 256 256 9242 1 1 1 1 0 1 0 ∧
    Resists (serverAt 256 9242) 1 ⌊((256 : ℕ) : ℝ) * (1 : ℕ) / (1 / 1000)⌋₊ 0 1 (2 ^ 256)⁻¹ (fun _ => (2 ^ 200)⁻¹) ∧
    ((2 : ℝ) ^ 200)⁻¹ + slack 256 1 1 1 0 (2 ^ 256)⁻¹ (1 / 1000) ≤ 0.01 :=
  ⟨server_shape (by norm_num) (by norm_num), server_resists, small_loss⟩

/-- The server, with a tag of the session key beside the padded message. -/
noncomputable def tagged {T : Type} (tag : Bits lam → T) :
    Scheme (Bits lam) (Bits len) (Bits lam) (Bits len) (Bits lam) (Bits len) (Option (Bits lam)) (Bits lam) (Bits lam) Unit
      (Bits lam × T) where
  setup := (serverAt lam len).setup
  derive := (serverAt lam len).derive
  keys := (serverAt lam len).keys
  auth := (serverAt lam len).auth
  wrap v p l cts M sk r := ((serverAt lam len).wrap v p l cts M sk r, tag ((sk p).getD 0))
  unwrap v p l cts w := (serverAt lam len).unwrap v p l cts w.1
  decrypt v p rs l ct := (serverAt lam len).decrypt v p rs l (ct.1, ct.2.1)

theorem chance_true {Sk Seed Msg Rw : Type} [Fintype Sk] [Fintype Seed] [Fintype Msg] [Fintype Rw] [Nonempty Sk]
    [Nonempty Seed] [Nonempty Msg] [Nonempty Rw] [Nonempty Rho] [Nonempty (Rho ↪ Ct)]
    (E : (K → Pb) → Encaps Pb Rho Ct Sk × Seed → (Pb → Rho) × Msg × Rw → Prop) (_ : Nonempty (K ↪ Pb))
    (e : ∀ Γ θ c, E Γ θ c) : chance E = 1 := by
  simp only [chance, Pr, e, filter_true, card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- **Witness.** With any tag the premises still hold. With an injective tag, a program that computes without bound
finds the message from the wrap, so security against all programs would leave this scheme out. -/
theorem witness_tagged {T : Type} (tag : Bits 256 → T) :
    Shape (tagged (len := 9242) tag) 9242 256 256 9242 1 1 1 1 0 1 0 ∧
    Resists (tagged (len := 9242) tag) 1 ⌊((256 : ℕ) : ℝ) * (1 : ℕ) / (1 / 1000)⌋₊ 0 1 (2 ^ 256)⁻¹ (fun _ => (2 ^ 200)⁻¹) ∧
    (Function.Injective tag → ∀ η, WrapHides (tagged (len := 9242) tag) 1 0 η → 1 ≤ η) := by
  have s := witness.1
  refine ⟨⟨s.sizes, s.nonempty, s.all_keys, s.lists, s.monotone, fun v p l cts M sk r => s.unwraps v p l cts M sk r,
      ⟨s.calls.1, s.calls.2.1, fun v p rs l ct => s.calls.2.2 v p rs l (ct.1, ct.2.1)⟩, s.correct⟩, server_resists,
    fun ht η h => le_trans (le_of_eq ?_) (h (fun _ _ _ ct => .ret (ct.2.1 - Function.invFun tag ct.2.2)) fun _ _ _ _ => trivial)⟩
  have := emb_nonempty (lam := 256) (len := 9242) (by norm_num)
  have e : ∀ Γ θ c, (tagged (len := 9242) tag).WinsWrap
      (fun _ _ _ ct => .ret (ct.2.1 - Function.invFun tag ct.2.2)) 1 Γ θ c := fun Γ θ c =>
    ⟨by simp [Tree.run, Scheme.challenge, Scheme.enc, tagged, server, Function.leftInverse_invFun ht _],
      by simp [Tree.calls, tagged, server]⟩
  exact (chance_true _ (emb_nonempty (by norm_num)) e).symm

end LowerBounds.Timelock.Kem
