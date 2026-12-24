import LowerBounds.Timelock.Main
import LowerBounds.Timelock.Witness.Secure
/-! # Witness: one server, two views

The server makes one key pair for each of two views, publishes both public keys, and releases each secret key in its
view. The observer tests view 1 and records its secret key, which does not open view 2. -/
namespace LowerBounds.Timelock.Kem
open Finset LowerBounds.Timelock
open scoped Classical
section
variable {K Pb Rho Ct G : Type} [AddCommGroup G]

/-- The public key of the view `v`. -/
def keyAt (v : ℕ) (p : Pb × Pb) : Pb := if v = 1 then p.1 else p.2
/-- The secret key of the view `v`. -/
def secAt (v : ℕ) (x : K × K) : K := if v = 1 then x.1 else x.2

/-- Two keys, one for each view. The message is padded with the session key. -/
noncomputable def two (d : Pb) : Scheme K Pb Rho Ct G (Pb × Pb) (Option K) (K × K) G Unit G where
  setup x := .ask (.gen x.1) fun a => .ask (.gen x.2) fun a' =>
    .ret ((pkOf d a, pkOf d a'), fun j => if j = 0 then none else some (secAt j x))
  derive p := .ret [p.1, p.2]
  keys v _ out := if v = 1 then out.take 1 else (out.drop 1).take 1
  auth v p _ U := keyAt v p ∈ U
  wrap v p _ _ M sk _ := M + (sk (keyAt v p)).getD 0
  unwrap v p _ _ w sk := match sk (keyAt v p) with | some s => w - s | none => 0
  decrypt v p rs _ ct := match rs v, ct.1 (keyAt v p) with
    | some (some x), some c => .ask (.dec x c) fun a => .ret (ct.2 - (keyOf a).getD 0)
    | _, _ => .ret 0

variable (d : Pb) (v : ℕ) (Γ : K → Pb) (θ : Encaps Pb Rho Ct G × (K × K)) (c : (Pb → Rho) × G × Unit)

theorem two_pub : (two d).pub Γ θ = ((Γ θ.2.1, Γ θ.2.2), fun j => if j = 0 then none else some (secAt j θ.2)) := rfl
omit [AddCommGroup G] in
theorem key_sec : keyAt v (Γ θ.2.1, Γ θ.2.2) = Γ (secAt v θ.2) := by unfold keyAt secAt; split_ifs <;> rfl
theorem two_out : (two d).out Γ θ = [Γ θ.2.1, Γ θ.2.2] := rfl
theorem two_list : (two d).list v Γ θ = [Γ (secAt v θ.2)] := by
  unfold Scheme.list; rw [two_out]; unfold secAt two; dsimp only; split_ifs <;> rfl
theorem two_ch : (two d).challenge v Γ θ c = (restrict {Γ (secAt v θ.2)} fun ek => θ.1.1 ek (c.1 ek),
    c.2.1 + θ.1.2 (Γ (secAt v θ.2)) (c.1 (Γ (secAt v θ.2)))) := by
  rw [Scheme.challenge, two_list]
  have e : ([Γ (secAt v θ.2)] : List Pb).toFinset = {Γ (secAt v θ.2)} := by simp
  simp only [Scheme.enc, e, two_pub, encapsulated]
  simp [two, restrict, key_sec]

theorem two_eps (hv : v ≠ 0) : Tree.run (answer Γ θ.1) ((two d).dec v Γ θ c) = c.2.1 := by
  simp only [Scheme.dec, two_ch, two_pub, two_list]
  simp [two, upTo, restrict, Tree.run, answer, decaps_enc, keyOf, key_sec, hv]

theorem two_eta (hv : v ≠ 0) :
    ¬ (two d).WinsWrap (fun p rs l ct => sim ct.1 ((two d).decrypt v p (upTo rs v) l ct)) v Γ θ c := by
  rintro ⟨-, h⟩
  apply h
  simp only [two_ch, two_pub, two_list]
  simp [two, upTo, restrict, key_sec, hv, sim, Tree.calls, answerWrap, Refused, coinsOf, answer]

theorem named (H : Query K Pb Rho Ct → Answer Pb Ct G) (j : ℕ) (p rs l ct) (x : K)
    (h : x ∈ xs (Tree.calls H ((two (Rho := Rho) d).decrypt j p rs l ct))) : rs j = some (some x) := by
  unfold two at h
  dsimp only at h
  split at h
  · rename_i h1 _
    simp [Tree.calls, xs, xOf] at h
    rw [h1, h]
  · simp [Tree.calls, xs] at h

/-- An early opening needs equal secret keys or the message zero. -/
theorem two_early (hΓ : Function.Injective Γ) (hv : v = 1 ∨ v = 2) (R m N : ℕ) (cs)
    (h : (two d).OpensEarly ((two d).observer R m v N cs) v Γ θ c) : θ.2.1 = θ.2.2 ∨ c.2.1 = 0 := by
  by_contra hc
  rw [not_or] at hc
  unfold Scheme.OpensEarly Scheme.observer at h
  rw [run_bind, recording_run, run_bind, inTurn_run, run_bind, keyPairs_run, run_mapT] at h
  change (two d).unwrap v _ ((two d).list v Γ θ) _ _ (Tree.run _ (decapsAll _ _ ((two d).list v Γ θ) _)) = _ at h
  rw [decapsAll_run Γ θ.1 c.1 _ _ _ _ fun ek hek => by
    rw [two_list] at hek; simp at hek; simp [two_ch, restrict, hek]] at h
  generalize hxl : List.take N _ = xl at h
  have hno : ¬ ∃ x ∈ xl, Γ x = Γ (secAt v θ.2) := by
    rintro ⟨x, hx, e⟩
    have e' := hΓ e
    rw [← hxl] at hx
    have hx := List.mem_of_mem_take hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · simp [two, Tree.calls, xs] at hx
    · obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
      simp only [List.map_map, List.mem_map, Function.comp] at hl
      obtain ⟨ji, -, rfl⟩ := hl
      unfold Scheme.test at hx
      rw [run_bind, run_mapT, recording_run] at hx
      have := named d _ _ _ _ _ _ _ hx
      simp only [trunc, le_refl, if_true, upTo, two_pub] at this
      split_ifs at this with h1 h2
      · simp at this
      · simp only [Option.some.injEq] at this
        rcases hv with rfl | rfl
        · omega
        · have : (ji.1 : ℕ) = 1 := by omega
          simp_all [secAt]
  rw [two_list, two_pub] at h
  simp only [two, key_sec] at h
  simp [hno] at h
  exact hc.2 h.symm
end

theorem Pr_snd {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] (E : B → Prop) :
    Pr (fun ω : A × B => E ω.2) = Pr E := by
  have h0 : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (∑ ω : A × B, if E ω.2 then (1:ℝ) else 0) = Fintype.card A * ∑ b, if E b then (1:ℝ) else 0 :=
    (Fintype.sum_prod_type' (fun (_ : A) b => if E b then (1:ℝ) else 0)).trans (by rw [sum_const, card_univ, nsmul_eq_mul])
  rw [Pr_eq_sum, Pr_eq_sum]
  refine (congrArg (· / (Fintype.card (A × B) : ℝ)) h).trans ?_
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [mul_div_mul_left _ _ h0]
theorem Pr_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (E : A → Prop) :
    Pr (fun ω : A × B => E ω.1) = Pr E := by
  have h0 : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (∑ ω : A × B, if E ω.1 then (1:ℝ) else 0) = Fintype.card B * ∑ b, if E b then (1:ℝ) else 0 :=
    (Fintype.sum_prod_type_right' (fun a (_ : B) => if E a then (1:ℝ) else 0)).trans (by rw [sum_const, card_univ, nsmul_eq_mul])
  rw [Pr_eq_sum, Pr_eq_sum]
  refine (congrArg (· / (Fintype.card (A × B) : ℝ)) h).trans ?_
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [mul_comm (Fintype.card A : ℝ), mul_div_mul_left _ _ h0]
theorem chance_false {K Pb Rho Ct Sk Seed Msg Rw : Type} [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct]
    [Fintype Sk] [Fintype Seed] [Fintype Msg] [Fintype Rw]
    (E : (K → Pb) → Encaps Pb Rho Ct Sk × Seed → (Pb → Rho) × Msg × Rw → Prop) (e : ∀ Γ θ c, ¬ E Γ θ c) : chance E = 0 := by
  simp only [chance, Pr, e, filter_false, card_empty]; simp
theorem two_hyps {K Pb Rho Ct G : Type} [AddCommGroup G] (d : Pb) :
    (∀ v p out, (∀ ek ∈ (two (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).keys v p out, ek ∈ out) ∧
      ((two (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).keys v p out).length ≤ 1) ∧
    (∀ v p l cts M sk r U, U ⊆ l.toFinset → (two (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).auth v p l U →
      (two (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).unwrap v p l cts
        ((two (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).wrap v p l cts M (restrict l.toFinset sk) r) (restrict U sk) = M) ∧
    (∀ s, AtMost ((two (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).setupDerive s) 2) ∧
    (∀ v p rs l ct, AtMost ((two (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).decrypt v p rs l ct) 1) := by
  refine ⟨fun v p out => ⟨fun ek h => ?_, ?_⟩, fun v p l cts M sk r U hU h => ?_, fun s => ?_, fun v p rs l ct => ?_⟩
  · unfold two at h; dsimp only at h; split_ifs at h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · unfold two; dsimp only; split_ifs <;> simp
  · have h1 : keyAt v p ∈ U := h
    have h2 := hU h1
    simp only [two, restrict, h1, h2, if_true, Option.getD_some, add_sub_cancel_right]
  · exact ⟨by norm_num, fun _ => ⟨by norm_num, fun _ => trivial⟩⟩
  · unfold two; dsimp only; split
    · exact ⟨by norm_num, fun _ => trivial⟩
    · trivial
theorem Pr_or {Ω : Type*} [Fintype Ω] (E E1 E2 : Ω → Prop) (h : ∀ ω, E ω → E1 ω ∨ E2 ω) : Pr E ≤ Pr E1 + Pr E2 := by
  rw [Pr_eq_sum, Pr_eq_sum, Pr_eq_sum, ← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun ω _ => ?_) (by positivity)
  have := h ω
  split_ifs <;> simp_all
theorem Pr_diag {A : Type*} [Fintype A] [Nonempty A] : Pr (fun x : A × A => x.1 = x.2) = (Fintype.card A : ℝ)⁻¹ := by
  have : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Pr_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  simp
theorem Pr_pt {A : Type*} [Fintype A] (a : A) : Pr (fun x : A => x = a) = (Fintype.card A : ℝ)⁻¹ := by
  rw [Pr_eq_sum]; simp

theorem two_adv {K Pb Rho Ct G : Type} [AddCommGroup G] [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct] [Fintype G]
    [Nonempty K] [Nonempty Rho] [Nonempty (Rho ↪ Ct)] [Nonempty (K ↪ Pb)] (d : Pb) (v : ℕ) (hv : v = 1 ∨ v = 2) (R m N : ℕ) (cs) :
    chance ((two (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).OpensEarly ((two d).observer R m v N cs) v) ≤
      (Fintype.card K : ℝ)⁻¹ + (Fintype.card G : ℝ)⁻¹ := by
  unfold chance
  refine (Pr_or _ (fun ω => ω.2.1.2.1 = ω.2.1.2.2) (fun ω => ω.2.2.2.1 = 0)
    fun ω h => two_early d v _ _ _ ω.1.injective hv R m N cs h).trans (le_of_eq ?_)
  congr 1
  · refine (Pr_snd fun y : (Encaps Pb Rho Ct G × (K × K)) × (Pb → Rho) × G × Unit => y.1.2.1 = y.1.2.2).trans ?_
    refine (Pr_fst fun y : Encaps Pb Rho Ct G × (K × K) => y.2.1 = y.2.2).trans ?_
    exact (Pr_snd fun y : K × K => y.1 = y.2).trans Pr_diag
  · refine (Pr_snd fun y : (Encaps Pb Rho Ct G × (K × K)) × (Pb → Rho) × G × Unit => y.2.2.1 = 0).trans ?_
    refine (Pr_snd fun y : (Pb → Rho) × G × Unit => y.2.1 = 0).trans ?_
    refine (Pr_snd fun y : G × Unit => y.1 = 0).trans ?_
    exact (Pr_fst fun y : G => y = 0).trans (Pr_pt 0)

/-- The scheme at coins and seeds of 256 bits and keys of 9,242 bits. -/
noncomputable abbrev twoAt := two (K := Bits 256) (Pb := Bits 9242) (Rho := Bits 256) (Ct := Bits 9242) (G := Bits 256) 0

theorem two_resists (m : ℕ) : Resists twoAt 2 m 0 1 0 fun _ => (2 ^ 255)⁻¹ := by
  intro v hv
  have hv' : v = 1 ∨ v = 2 := by have := mem_Icc.1 hv; omega
  have := emb_nonempty (lam := 256) (len := 9242) (by norm_num)
  refine ⟨?_, @mean_le _ (_) ⟨fun _ _ => (0, 0, ())⟩ _ _ fun cs => (two_adv 0 v hv' _ _ _ cs).trans ?_⟩
  · exact (chance_false _ fun Γ θ c => two_eta _ v Γ θ c (by omega)).le
  · rw [card_bits]; norm_num

theorem two_shape : Shape twoAt (9242 + 9242) 256 256 9242 2 1 2 2 0 1 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := two_hyps (K := Bits 256) (Rho := Bits 256) (Ct := Bits 9242) (G := Bits 256) (0 : Bits 9242)
  exact ⟨⟨by rw [Fintype.card_prod, card_bits, pow_add], (card_bits _).le, (card_bits _).ge, by norm_num, card_bits _,
    by rw [card_bits]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num), by norm_num, le_rfl, by norm_num, one_pos, by norm_num⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, fun p H => le_rfl, a1,
    fun v p l s t hst h => hst h, a2, ⟨a3, fun p => trivial, a4⟩, fun v hv =>
      (chance_false _ fun Γ θ c => not_not.2 (two_eps _ v Γ θ c (by have := mem_Icc.1 hv; omega))).le⟩

theorem two_small : ((2 : ℝ) ^ 255)⁻¹ + slack 256 1 2 1 0 0 (1 / 1000) ≤ 0.01 := by
  have h1 : Real.exp (-(256 : ℝ)) ≤ 1 / 257 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (256 : ℝ)])
  simp only [slack]
  push_cast
  have : ((2 : ℝ) ^ 255)⁻¹ + 2 * (2 + 1) / 2 ^ 256 ≤ 1 / 1000 := by norm_num
  linarith

/-- **Witness.** Two views with two keys of 9,242 bits meet every premise of the numbers, for any number of tests. The
bound asks for 8,768 bits a view, less 266 over all views, and the scheme publishes 9,242 a view. -/
theorem witness_two : Shape twoAt (9242 + 9242) 256 256 9242 2 1 2 2 0 1 0 ∧
    (∀ m, Resists twoAt 2 m 0 1 0 fun _ => (2 ^ 255)⁻¹) ∧
    ((2 : ℝ) ^ 255)⁻¹ + slack 256 1 2 1 0 0 (1 / 1000) ≤ 0.01 :=
  ⟨two_shape, two_resists, two_small⟩

end LowerBounds.Timelock.Kem
