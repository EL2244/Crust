import QuantumEngine.KeccakNumbers
import QuantumEngine.FipsInstance
import QuantumEngine.BrokenSponges
/-! Theorem M(a) to (c) in the ideal-permutation model, its instances, and two variants for which it fails.
Definitions used: Run, mat, prob, nu, after, gap, Spg, Flat, chain, Pad, hash, bitSpg, Bits, XRun, and on, Msg, digest over Fips202.sponge;
for the lemmas Path, Bad, Ty, Mt, Full, On, an, Nul, V, e0, up, Qx, Oq, Oc, del, Step, Ob, Uq. -/
open scoped InnerProductSpace
open Finset QuantumRewinding QueryEngine.IdealPermModel Classical Matrix
open QueryEngine (Bd)
noncomputable section
namespace SpongeResults
section main
variable {W I Dg In : Type} [Fintype W] {b k t : ℕ} {𝒮 𝒯 : QueryEngine.IdealPermModel.Run W (Bits b)} {i : W → ℂ} {S : Spg (Bits b) I Dg}
  {pad : In → List (Bits b)} (P : S.Pad pad) (tup : W → Fin k → In) {p pc pc' : ℝ} (fl : S.Flat p pc)
  (c : pc' = pc ∨ pc' = 0 ∧ S.ℓ ≤ 1 ∧ pc ≤ p) (hi : ∑ w, ‖i w‖ ^ 2 = 1) (t1 : 1 ≤ t) (ht : 4096 * t ≤ Fintype.card (Bits b))
/-- Bit strings with c inner bits and a cut to any s bits meet Flat and Pad. -/
theorem mode_bits {c s : ℕ} (ec : Fin c ↪ Fin b) (es : Fin s ↪ Fin b) (v0 : Bits b) (ℓ : ℕ) :
    (bitSpg ec es v0 ℓ).Flat (1 / 2 ^ s) (1 / 2 ^ c) ∧ ∀ pad : In → List (Bits b), Function.Injective pad →
      (∀ x, pad x ≠ [] ∧ (pad x).length ≤ ℓ ∧ ∀ m ∈ pad x, ∀ i, m (ec i) = 0) → (bitSpg ec es v0 ℓ).Pad pad :=
  bit_ok ec es v0 ℓ
/-- So does the sponge of FIPS 202 with pad10*1, at any rate r and for digests of d ≤ r bits. -/
theorem mode_fips {r d : ℕ} (ℓ : ℕ) (r0 : 0 < r) (h : r ≤ b) (hd : d ≤ r) :
    ∃ (S : Spg (Bits b) (Bits (b - r)) (Bits d)) (pad : Fips202.Msg r ℓ → List (Bits b)),
      S.ℓ = ℓ ∧ S.Flat (1 / 2 ^ d) (1 / 2 ^ (b - r)) ∧ S.Pad pad ∧ Fips202.digest r ℓ d = S.hash pad :=
  ⟨_, _, rfl, (Fips202.pad_ok r0 h hd).1, (Fips202.pad_ok r0 h hd).2, Fips202.digest_eq r0 h hd⟩
/-- Programs that add π or π⁻¹ of an address to a register, under a control, are Runs with as many calls. -/
theorem mode_xor (Q : XRun W b) (σ : Equiv.Perm (Bits b)) : Q.run.q = Q.q ∧ Q.run.mat σ Q.q = Q.mat σ Q.q := ⟨rfl, Q.run_mat σ⟩
/-- Unruh's game: stage 1 names digests dg and holds preimages of them with certainty; dg is measured, and then tup or nothing. -/
theorem mode_unruh [Fintype Dg] [Fintype In] (H : Equiv.Perm (Bits b) → In → Dg) (dg : W → Fin k → Dg)
    (pre : ∀ σ w, (𝒮.mat σ 𝒮.q *ᵥ i) w ≠ 0 → ∀ l, H σ (tup w l) = dg w l) (acc : W → Prop) :
    |after (fun σ => 𝒮.mat σ 𝒮.q *ᵥ i) 𝒯 acc (fun _ => dg) - after (fun σ => 𝒮.mat σ 𝒮.q *ᵥ i) 𝒯 acc fun _ w => (dg w, tup w)|
      = gap H 𝒮 i tup (fun w y => y = dg w) 𝒯 acc :=
  valid_gap H tup dg pre acc
/-- Two inputs with one padding: gap 1/2 with no call. -/
theorem padding_needed [Fintype Dg] [Fintype In] {x y : In} (ne : x ≠ y) (same : pad x = pad y) :
    ∃ (𝒮 𝒯 : QueryEngine.IdealPermModel.Run (Bool × Bits b) (Bits b)) (i : _ → ℂ) (tup : _ → Fin 1 → In) (acc : _ → Prop),
      𝒮.q = 0 ∧ 𝒯.q = 0 ∧ ∑ w, ‖i w‖ ^ 2 = 1 ∧ gap (S.hash pad) 𝒮 i tup (fun _ _ => True) 𝒯 acc = 1 / 2 :=
  known_collision _ ne fun σ => by rw [Spg.hash, Spg.hash, same]
/-- No inner bits, one block, s < b: Pad holds, and the gap is 1/2 with one inverse call a stage.  Stage 1 holds preimages
of one digest dg with certainty, as mode_unruh asks, and ok is any test that dg passes. -/
theorem capacity_needed {s : ℕ} (ec : Fin 0 ↪ Fin b) (es : Fin s ↪ Fin b) (hs : s < b) (v0 : Bits b) :
    (bitSpg ec es v0 1).Pad (fun m => [m]) ∧
    ∃ (𝒮 𝒯 : QueryEngine.IdealPermModel.Run (Bool × Bits b) (Bits b)) (i : _ → ℂ) (tup : _ → Fin 1 → Bits b) (dg : Bits s)
      (acc : _ → Prop), 𝒮.q = 1 ∧ 𝒯.q = 1 ∧ ∑ w, ‖i w‖ ^ 2 = 1 ∧
      (∀ σ w, (𝒮.mat σ 𝒮.q *ᵥ i) w ≠ 0 → ∀ l, (bitSpg ec es v0 1).hash (fun m => [m]) σ (tup w l) = dg) ∧
      ∀ ok : _ → _ → Prop, (∀ w, ok w fun _ => dg) → gap ((bitSpg ec es v0 1).hash fun m => [m]) 𝒮 i tup ok 𝒯 acc = 1 / 2 :=
  no_capacity ec es hs v0
include P fl c hi t1 ht
/-- The collision bound; p_c' is p_c, or 0 for one block with p_c ≤ p. -/
theorem sponge_collision (out : W → Fin 2 → In) (e : t = 𝒮.q + 2 * S.ℓ) :
    prob (fun σ w => if out w 0 ≠ out w 1 ∧ S.hash pad σ (out w 0) = S.hash pad σ (out w 1) then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0)
      (fun _ => True) ≤ (√(1.34 * (t + 1) ^ 3 * (p + pc')) + nu (Fintype.card (Bits b)) t) ^ 2 :=
  plain_collision P fl c hi t1 ht out e
variable [Fintype Dg] [Fintype In] (k1 : 1 ≤ k) {t₁ t₂ : ℕ} (e1 : t₁ = 𝒮.q + k * S.ℓ) (e2 : t₂ = 𝒯.q + k * S.ℓ) (e : t = t₁ + t₂)
  (ok : W → (Fin k → Dg) → Prop) (acc : W → Prop)
include k1 e1 e2 e
/-- The collapsing gap, first bound. -/
theorem sponge_gap {a u : ℝ} (ha : a = √(1.34 * (t₁ + 1) ^ 3 * (p + pc')))
    (hu : u = 1.74 * ∑ j ∈ range (t₂ + 1), √(k * p + (t₁ + j + 1 : ℕ) * pc')) :
    gap (S.hash pad) 𝒮 i tup ok 𝒯 acc ≤ a ^ 2 + 6 * a * u + 3 * u ^ 2 + 7 * nu (Fintype.card (Bits b)) t :=
  (plain_gap P tup fl c hi t1 ht k1 e1 e2 e ok acc ha rfl).trans (add_le_add (form_le (ha ▸ Real.sqrt_nonneg _) (by positivity) le_rfl
    (hu ▸ mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) le_rfl)
/-- The gap, second bound; Y is the form at p_c = 0. -/
theorem sponge_gap_two {a u Y : ℝ} (ha : a = √(1.34 * (t₁ + 1) ^ 3 * p)) (hu : u = 1.74 * (t₂ + 1) * √(k * p))
    (hY : Y = a ^ 2 + 6 * a * u + 3 * u ^ 2) :
    gap (S.hash pad) 𝒮 i tup ok 𝒯 acc ≤ 2 * Y + 16.1 * (t + 2) ^ 3 * pc' + 7 * nu (Fintype.card (Bits b)) t ∧
    Y ≤ (2.7 * (t₁ + 1) ^ 3 + 37 * k * (t₂ + 1) ^ 2) * p := by
  have s := second fl.p0 (show 0 ≤ pc' from c.elim (fun h => h ▸ fl.c0) fun h => h.1.ge) rfl rfl ha hu
  rw [← hY, ← e] at s
  exact ⟨(plain_gap P tup fl c hi t1 ht k1 e1 e2 e ok acc rfl rfl).trans (add_le_add s.1 le_rfl), s.2⟩
end main

section keccak
open Fips202
set_option exponentiation.threshold 2000
variable {W : Type} [Fintype W] {k ℓ d : ℕ} (𝒮 𝒯 : QueryEngine.IdealPermModel.Run W (Bits 1600)) {i : W → ℂ} (hi : ∑ w, ‖i w‖ ^ 2 = 1) (l1 : 1 ≤ ℓ)
include hi l1
/-- Width 1600, rate 1088, 256-bit digests, 2^80 calls. -/
theorem keccak_collision (out : W → Fin 2 → Msg 1088 ℓ) (h : 𝒮.q + 2 * ℓ ≤ 2 ^ 80) :
    prob (fun σ w => if out w 0 ≠ out w 1 ∧ digest 1088 ℓ 256 σ (out w 0) = digest 1088 ℓ 256 σ (out w 1) then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0)
      (fun _ => True) ≤ 1 / 2 ^ 15 := by
  obtain ⟨S, pad, rfl, fl, P, e⟩ := mode_fips (b := 1600) (r := 1088) (d := 256) ℓ (by norm_num) (by norm_num) (by norm_num)
  have n := nu_small (t := 𝒮.q + 2 * S.ℓ) (by omega)
  rw [e]
  refine le_trans (by convert sponge_collision (𝒮 := 𝒮) P fl (Or.inl rfl) hi (by omega) (by rw [card_bits]; omega) out rfl)
    ((pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) n.1) (add_le_add (a_small (n := 2 ^ 80) (x := 1.2 / 2 ^ 8) (by exact_mod_cast h)
      (by positivity) (by positivity) (by norm_num)) n.2) 2).trans (by norm_num))
/-- Width 1600, rate 1088, digests of 512 to 1088 bits, 2^150 calls a stage. -/
theorem keccak_gap (k1 : 1 ≤ k) (d1 : 512 ≤ d) (d2 : d ≤ 1088) (h1 : 𝒮.q + k * ℓ ≤ 2 ^ 150) (h2 : 𝒯.q + k * ℓ ≤ 2 ^ 150)
    (tup : W → Fin k → Msg 1088 ℓ) (ok : W → (Fin k → Bits d) → Prop) (acc : W → Prop) :
    gap (digest 1088 ℓ d) 𝒮 i tup ok 𝒯 acc ≤ 1 / 2 ^ 56 ∧ (1024 ≤ d → gap (digest 1088 ℓ d) 𝒮 i tup ok 𝒯 acc ≤ 1 / 2 ^ 57) := by
  obtain ⟨S, pad, rfl, fl, P, e⟩ := mode_fips (b := 1600) (r := 1088) (d := d) ℓ (by norm_num) (by norm_num) d2
  have kl := Nat.le_mul_of_pos_right k l1
  have g := sponge_gap P tup fl (Or.inl rfl) hi (by omega) (by rw [card_bits]; omega) k1 rfl rfl rfl ok acc (𝒮 := 𝒮) (𝒯 := 𝒯) rfl rfl
  have n := (nu_small (t := 𝒮.q + k * S.ℓ + (𝒯.q + k * S.ℓ)) (by omega)).2
  have f := keccak_form h1 h2 (show k ≤ 2 ^ 150 by omega) d1 rfl rfl
  rw [e]
  exact ⟨g.trans (by linarith [f.1]), fun h => g.trans (by linarith [f.2 h])⟩
end keccak

variable {X : Type} [Fintype X] [DecidableEq X] {R Q : Finset X} {ψ χ : H X} {j t : ℕ} {x : X}
/-- G enters by its form on the parts of ψ cut out by rows and columns. -/
theorem record_levels (e : R.card = Q.card) : (On R Q (· = j) ψ → Nul ψ → (On R Q (· < j) χ → ⟪V R Q χ, V R Q ψ⟫_ℂ = 0) ∧
      (2 * j < R.card → ∀ p : Finset X × Finset X → Prop, χ = pj (fun D => p (rows D, cols D)) ψ →
        ‖χ‖ ^ 2 ≤ (⟪V R Q χ, V R Q ψ⟫_ℂ).re ∧ (⟪V R Q χ, V R Q ψ⟫_ℂ).re ≤ (1 + j / (R.card - 2 * j)) * ‖χ‖ ^ 2)) ∧
    (2 * t < R.card → On R Q (· < t + 1) ψ → Nul ψ →
      ‖ψ‖ ^ 2 ≤ ‖V R Q ψ‖ ^ 2 ∧ ‖V R Q ψ‖ ^ 2 ≤ (1 + t / (R.card - 2 * t)) * ‖ψ‖ ^ 2) ∧
    (On R Q (· < j) χ → ∃ φ, On R Q (· < j) φ ∧ Nul φ ∧ V R Q φ = V R Q χ) :=
  ⟨fun o n => ⟨orth e o n, fun h p a => a ▸ gform e o n h p⟩, fun h => iso e h _ le_rfl ψ, reach e j χ⟩
/-- For every χ on level j, a null v on level j near χ, by its row and column sums. -/
theorem record_null_near (e : R.card = Q.card) (l : (0 : ℝ) ≤ R.card - 2 * j + 2) (o : On R Q (· = j) χ) : ∃ v, On R Q (· = j) v ∧ Nul v ∧
    (R.card - 2 * j + 2) * ‖χ - v‖ ^ 2 ≤ ∑ x, ‖∑ y, an (x, y) χ‖ ^ 2 + ∑ y, ‖∑ x, an (x, y) χ‖ ^ 2 :=
  near e l o
/-- With the cap j + 1, and for all pairs of Λ. -/
theorem record_call_capped (h : 2 * t + 1 < Fintype.card X) {ph : X → ℝ} (hp : ∀ y, |ph y| = 1) (l : j < t) (o : On univ univ (· < j + 1) ψ) (n : Nul ψ) :
    ∃ χ, On univ univ (· < j + 1 + 1) χ ∧ Nul χ ∧ V univ univ χ = Oq x (fun y => ph y) (V univ univ ψ) ∧
      ‖χ - Oc x (fun y => ph y) (j + 1) ψ‖ ≤ 2 * del (Fintype.card X) t * ‖V univ univ ψ‖ :=
  call1 h hp l o n
theorem record_lacking_pair (h : 2 * t + 1 < Fintype.card X) (o : On univ univ (· < t + 1) ψ) (n : Nul ψ) (Λ : Rc X) (e : ∀ π, V univ univ ψ π ≠ 0 → Λ ⊆ π) :
    ‖pj (fun D => ¬ Λ ⊆ D) ψ‖ ^ 2 ≤ Λ.card * ((del (Fintype.card X) t + √(2 / (Fintype.card X - t))) * ‖ψ‖) ^ 2 :=
  held h o n Λ e
variable {I Dg : Type} {S : Spg X I Dg} {p pc pc' : ℝ} {ph : X → ℝ} (p1 : ∀ y, |ph y| ≤ 1) (p0 : ∑ y, ph y = 0)
  (hj : 4096 * j ≤ Fintype.card X) (f : S.Flat p pc) (c : pc' = pc ∨ pc' = 0 ∧ S.ℓ ≤ 1 ∧ pc ≤ p) (j1 : 1 ≤ j)
include p1 p0 hj f c j1
/-- What call j does to Bad and to I. -/
theorem mode_call_bad (b : Bool) : Bd (pj S.Bad * Ob b x ph j * (1 - pj S.Bad)) √(3.003 * (j * (p + pc'))) :=
  bad_call x p1 p0 hj f c j1 b
theorem mode_call_type {k : ℕ} (k1 : 1 ≤ k) (d : Fin k → Dg) (b : Bool) : ∃ A0, (∀ G : _ → Prop, Commute (pj fun D => G (S.Ty d D)) A0) ∧
    QueryEngine.IdealPermModel.Step (pj fun D => S.Uq d (S.Ty d D)) (Ob b x ph j) A0 √(3.003 * (k * p + j * pc')) :=
  ty_call x p1 p0 hj f c j1 k1 d b

end SpongeResults
#print axioms SpongeResults.mode_bits
#print axioms SpongeResults.mode_fips
#print axioms SpongeResults.mode_xor
#print axioms SpongeResults.mode_unruh
#print axioms SpongeResults.padding_needed
#print axioms SpongeResults.capacity_needed
#print axioms SpongeResults.sponge_collision
#print axioms SpongeResults.sponge_gap
#print axioms SpongeResults.sponge_gap_two
#print axioms SpongeResults.keccak_collision
#print axioms SpongeResults.keccak_gap
#print axioms SpongeResults.record_levels
#print axioms SpongeResults.record_null_near
#print axioms SpongeResults.record_call_capped
#print axioms SpongeResults.record_lacking_pair
#print axioms SpongeResults.mode_call_bad
#print axioms SpongeResults.mode_call_type
