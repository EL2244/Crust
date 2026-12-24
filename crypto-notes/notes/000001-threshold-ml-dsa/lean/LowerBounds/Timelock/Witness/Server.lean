import LowerBounds.Timelock.Proof.Kem.Guess
import LowerBounds.Timelock.Proof.Kem.Claims
/-! # One server, one key, one view

A server with a secret key publishes its public key and releases the secret key at the view 1. The sender pads the
message with the session key. This file shows that decryption never fails, that the wrap falls with chance `1/|G|`,
and how an early opening splits into three unlikely events. -/

namespace LowerBounds.Timelock.Kem

open Finset LowerBounds.Timelock LowerBounds.Timelock.Count LowerBounds.Timelock.Views
open scoped Classical

variable {K Pb Rho Ct G : Type*} [AddCommGroup G]

def pkOf (d : Pb) : Answer Pb Ct G → Pb | .pk y => y | _ => d

/-- The scheme: the public data is one public key, and its secret key is the release of the view 1. -/
noncomputable def server (d : Pb) : Scheme K Pb Rho Ct G Pb (Option K) K G Unit G where
  setup x0 := .ask (.gen x0) fun a => .ret (pkOf d a, fun j => if j = 0 then none else some x0)
  derive p := .ret [p]
  keys _ _ out := out.take 1
  auth _ p _ U := p ∈ U
  wrap _ p _ _ M sk _ := M + (sk p).getD 0
  unwrap _ p _ _ w sk := w - (sk p).getD 0
  decrypt _ p rs _ ct := match rs 1, ct.1 p with
    | some (some x), some c => .ask (.dec x c) fun a => .ret (ct.2 - (keyOf a).getD 0)
    | _, _ => .ret 0

variable (d : Pb)

theorem server_pub (Γ : K → Pb) (θ : Encaps Pb Rho Ct G × K) :
    (server d).pub Γ θ = (Γ θ.2, fun j => if j = 0 then none else some θ.2) := rfl
theorem server_lst (Γ : K → Pb) (θ : Encaps Pb Rho Ct G × K) : (server d).list 1 Γ θ = [Γ θ.2] := rfl

theorem server_ciph (Γ : K → Pb) (θ : Encaps Pb Rho Ct G × K) (c : (Pb → Rho) × G × Unit) :
    (server d).challenge 1 Γ θ c = (restrict {Γ θ.2} fun ek => θ.1.1 ek (c.1 ek), c.2.1 + θ.1.2 (Γ θ.2) (c.1 (Γ θ.2))) := by
  rw [Scheme.challenge, server_lst]
  have e : ([Γ θ.2] : List Pb).toFinset = {Γ θ.2} := by simp
  simp only [Scheme.enc, e, server_pub, encapsulated]
  simp [server, restrict]

theorem inst_eps (Γ : K → Pb) (θ : Encaps Pb Rho Ct G × K) (c : (Pb → Rho) × G × Unit) :
    Tree.run (answer Γ θ.1) ((server d).dec 1 Γ θ c) = c.2.1 := by
  simp only [Scheme.dec, server_ciph, server_pub, server_lst]
  simp [server, upTo, restrict, Tree.run, answer, decaps_enc, keyOf]

theorem six {A B X R M U : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype R] [Fintype M] [Fintype U] (α β : ℝ)
    (f : A → B → X → R → M → U → ℝ) :
    ∑ a, ∑ b, ∑ x, α * ∑ r, ∑ m, ∑ u, β * f a b x r m u = α * β * ∑ a, ∑ x, ∑ r, ∑ b, ∑ m, ∑ u, f a b x r m u := by
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun b _ => sum_congr rfl fun m _ => sum_congr rfl fun u _ => by ring

theorem server_hyps (d : Pb) :
    (∀ v p out, ∀ ek ∈ (server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).keys v p out, ek ∈ out) ∧
    (∀ v p out, ((server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).keys v p out).length ≤ 1) ∧
    (∀ v p l s t, s ⊆ t → (server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).auth v p l s →
      (server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).auth v p l t) ∧
    (∀ v p l cts M sk r U, U ⊆ l.toFinset → (server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).auth v p l U →
      (server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).unwrap v p l cts
        ((server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).wrap v p l cts M (restrict l.toFinset sk) r) (restrict U sk) = M) ∧
    (∀ s, AtMost ((server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).setupDerive s) 1) ∧
    (∀ p, AtMost ((server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).derive p) 0) ∧
    (∀ v p rs l ct, AtMost ((server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).decrypt v p rs l ct) 1) ∧
    (∀ p H, (Tree.run H ((server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).derive p)).length ≤ 1) := by
  refine ⟨fun v p out ek hek => List.mem_of_mem_take hek, fun v p out => by simp [server], fun v p l s t hst h => hst h,
    fun v p l cts M sk r U hU hp => ?_, fun s => ?_, fun p => trivial, fun v p rs l ct => ?_, fun p H => by simp [server, Tree.run]⟩
  · have hp' : p ∈ U := hp
    have h1 : restrict U sk p = some (sk p) := by simp [restrict, hp']
    have h2 : restrict l.toFinset sk p = some (sk p) := by simp [restrict, hU hp']
    simp only [server, h1, h2, Option.getD_some]; abel
  · have := AtMost.bind (P := (server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).setup s) (a := 1) (b := 0)
      ⟨by norm_num, fun _ => trivial⟩ (fun pub => AtMost.bind (P := (server (K := K) (Rho := Rho) (Ct := Ct) (G := G) d).derive pub.1)
        (f := fun out => Tree.ret (pub, out)) (a := 0) (b := 0) trivial fun _ => trivial)
    simpa [Scheme.setupDerive] using this
  · simp only [server]
    split
    · exact ⟨by norm_num, fun _ => trivial⟩
    · trivial

variable [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct] [Fintype G]

theorem inst_eta_one [Nonempty K] [Nonempty Rho] [Nonempty (Rho ↪ Ct)]
    (B : Pb → (ℕ → Option K) → List Pb → (Pb → Option Ct) × G → Tree (Query K Pb Rho Ct ⊕ Pb) (Answer Pb Ct G) G) (Γ : K → Pb) :
    ∑ θ, Scheme.wθ (fun _ : K => (Fintype.card K : ℝ)⁻¹) θ * Pw (Scheme.wc (fun _ : G × Unit => (Fintype.card G : ℝ)⁻¹))
      ((server d).WinsWrap B 1 Γ θ) ≤ (Fintype.card G : ℝ)⁻¹ := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card (Pb → Rho) := by exact_mod_cast Fintype.card_pos
  have hC : (0 : ℝ) < Fintype.card (Pb → Rho ↪ Ct) := by exact_mod_cast Fintype.card_pos
  have hk : (0 : ℝ) < Fintype.card (Pb → Rho → G) := by exact_mod_cast Fintype.card_pos
  set B' : (Pb → Rho ↪ Ct) → K → (Pb → Rho) → G → Tree (Query K Pb Rho Ct ⊕ Pb) (Answer Pb Ct G) G := fun C x0 ρ w =>
    B (Γ x0) (fun j => if j = 0 then none else some x0) [Γ x0] (restrict {Γ x0} fun ek => C ek (ρ ek), w)
  have hW : ∀ C κ x0 ρ M, ((server d).WinsWrap B 1 Γ ((C, κ), x0) (ρ, M, ()) ↔
      Tree.run (answerWrap Γ (C, κ) ρ [Γ x0]) (B' C x0 ρ (M + κ (Γ x0) (ρ (Γ x0)))) = M ∧
        .inr (Γ x0) ∉ Tree.calls (answerWrap Γ (C, κ) ρ [Γ x0]) (B' C x0 ρ (M + κ (Γ x0) (ρ (Γ x0))))) := by
    intro C κ x0 ρ M
    simp only [Scheme.WinsWrap, server_lst, server_pub, server_ciph, B']
    simp [server]
  have hsum : ∀ C x0 ρ, ∑ κ : Pb → Rho → G, ∑ M : G, ∑ _u : Unit,
      (if (server d).WinsWrap B 1 Γ ((C, κ), x0) (ρ, M, ()) then (1 : ℝ) else 0) ≤ Fintype.card (Pb → Rho → G) := fun C x0 ρ => by
    refine le_trans (le_of_eq ?_) (otp_count Γ C ρ (Γ x0) (B' C x0 ρ))
    refine sum_congr rfl fun κ _ => sum_congr rfl fun M _ => ?_
    rw [Fintype.sum_unique]; simp only [hW]
  simp only [Scheme.wθ, Scheme.wc, Pw, Fintype.sum_prod_type, mul_assoc]
  simp only [← mul_assoc]
  have e : ∀ (C : Pb → Rho ↪ Ct) (κ : Pb → Rho → G) (x0 : K),
      (Fintype.card (Encaps Pb Rho Ct G) : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹ * ∑ ρ : Pb → Rho, ∑ M : G, ∑ u : Unit,
        (Fintype.card (Pb → Rho) : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ *
          (if (server d).WinsWrap B 1 Γ ((C, κ), x0) (ρ, M, u) then (1 : ℝ) else 0) =
      (Fintype.card (Encaps Pb Rho Ct G) : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹ * ∑ ρ : Pb → Rho, ∑ M : G, ∑ u : Unit,
        (Fintype.card (Pb → Rho) : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ *
          (if (server d).WinsWrap B 1 Γ ((C, κ), x0) (ρ, M, ()) then (1 : ℝ) else 0) := fun C κ x0 => by
    congr 1
  simp only [e]
  rw [six]
  have h2 : ∑ C : Pb → Rho ↪ Ct, ∑ x0 : K, ∑ ρ : Pb → Rho, ∑ κ : Pb → Rho → G, ∑ M : G, ∑ u : Unit,
      (if (server d).WinsWrap B 1 Γ ((C, κ), x0) (ρ, M, ()) then (1 : ℝ) else 0) ≤
      Fintype.card (Pb → Rho ↪ Ct) * Fintype.card K * Fintype.card (Pb → Rho) * Fintype.card (Pb → Rho → G) := by
    calc _ ≤ ∑ _C : Pb → Rho ↪ Ct, ∑ _x0 : K, ∑ _ρ : Pb → Rho, (Fintype.card (Pb → Rho → G) : ℝ) :=
          sum_le_sum fun C _ => sum_le_sum fun x0 _ => sum_le_sum fun ρ _ => hsum C x0 ρ
      _ = _ := by simp [mul_assoc]
  have hO : (Fintype.card (Encaps Pb Rho Ct G) : ℝ) = Fintype.card (Pb → Rho ↪ Ct) * Fintype.card (Pb → Rho → G) := by
    rw [Fintype.card_prod]; push_cast; ring
  calc _ ≤ (Fintype.card (Encaps Pb Rho Ct G) : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹ *
        ((Fintype.card (Pb → Rho) : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) *
        (Fintype.card (Pb → Rho ↪ Ct) * Fintype.card K * Fintype.card (Pb → Rho) * Fintype.card (Pb → Rho → G)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [hO]; field_simp

omit [AddCommGroup G] [Fintype G] in
theorem avg3 {Θ C : Type*} [Fintype Θ] [Fintype C] (wθ : Θ → ℝ) (hθ : ∀ θ, 0 ≤ wθ θ) (wc : C → ℝ) (hc : ∀ c, 0 ≤ wc c)
    (hI : 0 < (Inj K Pb).card) (E E1 E2 E3 : (K → Pb) → Θ → C → Prop) (a b e : ℝ)
    (h : ∀ Γ ∈ Inj K Pb, ∀ θ c, E Γ θ c → E1 Γ θ c ∨ E2 Γ θ c ∨ E3 Γ θ c)
    (h1 : ∀ Γ, ∑ θ, wθ θ * Pw wc (E1 Γ θ) ≤ a) (h2 : ∀ Γ, ∑ θ, wθ θ * Pw wc (E2 Γ θ) ≤ b)
    (h3 : ∑ Γ ∈ Inj K Pb, ∑ θ, wθ θ * Pw wc (E3 Γ θ) ≤ e * (Inj K Pb).card) :
    AvgI wθ (fun Γ θ => Pw wc (E Γ θ)) ≤ a + b + e := by
  have hI' : (0 : ℝ) < (Inj K Pb).card := by exact_mod_cast hI
  unfold AvgI
  rw [div_le_iff₀ hI']
  have hPw : ∀ Γ ∈ Inj K Pb, ∀ θ, Pw wc (E Γ θ) ≤ Pw wc (E1 Γ θ) + Pw wc (E2 Γ θ) + Pw wc (E3 Γ θ) := fun Γ hΓ θ => by
    have a := Pw_or wc hc (E := E Γ θ) (E1 := E1 Γ θ) (E2 := fun c => E2 Γ θ c ∨ E3 Γ θ c) fun c hc' => h Γ hΓ θ c hc'
    have b := Pw_or wc hc (E := fun c => E2 Γ θ c ∨ E3 Γ θ c) (E1 := E2 Γ θ) (E2 := E3 Γ θ) fun c h => h
    linarith
  calc ∑ θ, wθ θ * ∑ Γ ∈ Inj K Pb, Pw wc (E Γ θ) = ∑ Γ ∈ Inj K Pb, ∑ θ, wθ θ * Pw wc (E Γ θ) := by
        simp only [mul_sum]; exact sum_comm
    _ ≤ ∑ Γ ∈ Inj K Pb, (∑ θ, wθ θ * Pw wc (E1 Γ θ) + ∑ θ, wθ θ * Pw wc (E2 Γ θ) + ∑ θ, wθ θ * Pw wc (E3 Γ θ)) := by
        refine sum_le_sum fun Γ hΓ => ?_
        rw [← sum_add_distrib, ← sum_add_distrib]
        exact sum_le_sum fun θ _ => by rw [← mul_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (hPw Γ hΓ θ) (hθ θ)
    _ ≤ ∑ _Γ ∈ Inj K Pb, (a + b) + e * (Inj K Pb).card := by
        rw [sum_add_distrib]
        have h12 : ∑ Γ ∈ Inj K Pb, (∑ θ, wθ θ * Pw wc (E1 Γ θ) + ∑ θ, wθ θ * Pw wc (E2 Γ θ)) ≤ ∑ _Γ ∈ Inj K Pb, (a + b) :=
          sum_le_sum fun Γ _ => add_le_add (h1 Γ) (h2 Γ)
        linarith
    _ = (a + b + e) * (Inj K Pb).card := by rw [sum_const, nsmul_eq_mul]; ring

def r0 : ℕ → Option (Option K) := fun j => if j ≤ 0 then some none else none

noncomputable def withDecryptor (B : Pb → (ℕ → Option (Option K)) → (Pb → Option Ct) × G → Tree (Query K Pb Rho Ct) (Answer Pb Ct G) G) :
    Scheme K Pb Rho Ct G Pb (Option K) K G Unit G := { server d with decrypt := fun _ p _ _ ct => B p r0 ct }

theorem inst_cover (B : Pb → (ℕ → Option (Option K)) → (Pb → Option Ct) × G → Tree (Query K Pb Rho Ct) (Answer Pb Ct G) G)
    (Γ : K → Pb) (hinj : Function.Injective Γ) (θ : Encaps Pb Rho Ct G × K) (c : (Pb → Rho) × G × Unit)
    (hc : Tree.run (answer Γ θ.1) ((withDecryptor d B).dec 1 Γ θ c) = c.2.1) :
    (withDecryptor d B).WinsWrap (fun p rs l ct => sim ct.1 ((withDecryptor d B).decrypt 1 p (upTo rs 1) l ct)) 1 Γ θ c ∨
      Hit Γ ((withDecryptor d B).Pc 1 θ.2 c.2) (θ.1, c.1) ∨ θ.2 ∈ xs (Tree.calls (answer Γ θ.1) ((withDecryptor d B).dec 1 Γ θ c)) := by
  by_cases ht : θ.2 ∈ xs (Tree.calls (answer Γ θ.1) ((withDecryptor d B).dec 1 Γ θ c))
  · exact Or.inr (Or.inr ht)
  rcases (withDecryptor d B).eta_cover (fun _ _ _ s t hst h => hst h) 1 Γ θ c
    ((xs (Tree.calls (answer Γ θ.1) ((withDecryptor d B).dec 1 Γ θ c))).toFinset.image Γ)
    (fun x hx _ => mem_image.2 ⟨x, List.mem_toFinset.2 hx, rfl⟩) hc
    (fun hA => ht (by
      obtain ⟨x, hx, he⟩ := mem_image.1 hA
      have he' : Γ x = Γ θ.2 := he
      rw [← hinj he']; exact List.mem_toFinset.1 hx)) with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem inst_eta [Nonempty K] [Nonempty Rho] [Nonempty (Rho ↪ Ct)] [Nonempty Pb] (hI : 0 < (Inj K Pb).card)
    (B : Pb → (ℕ → Option K) → List Pb → (Pb → Option Ct) × G → Tree (Query K Pb Rho Ct ⊕ Pb) (Answer Pb Ct G) G) :
    AvgI (Scheme.wθ (fun _ : K => (Fintype.card K : ℝ)⁻¹)) (fun Γ θ =>
      Pw (Scheme.wc (fun _ : G × Unit => (Fintype.card G : ℝ)⁻¹)) ((server d).WinsWrap B 1 Γ θ)) ≤ (Fintype.card G : ℝ)⁻¹ := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h := avgI_le (Scheme.wθ (fun _ : K => (Fintype.card K : ℝ)⁻¹)) (fun θ => mul_nonneg (by positivity) (by positivity))
    (fun Γ θ => Pw (Scheme.wc (fun _ : G × Unit => (Fintype.card G : ℝ)⁻¹)) ((server d).WinsWrap B 1 Γ θ)) (fun _ _ => 0)
    (fun Γ θ => Pw (Scheme.wc (fun _ : G × Unit => (Fintype.card G : ℝ)⁻¹)) ((server d).WinsWrap B 1 Γ θ)) _ hI (fun _ _ => by simp)
    (fun Γ => inst_eta_one d B Γ)
  simpa [AvgI] using h

end LowerBounds.Timelock.Kem
