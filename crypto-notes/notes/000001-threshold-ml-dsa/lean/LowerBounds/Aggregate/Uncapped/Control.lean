import LowerBounds.Aggregate.Uncapped.Witness
/-! # The term for the cap is needed

With no attempt before the rule, the rule alone makes all signatures. Here it hands in the hash value at a fixed `w₁`, the
aggregate is the sum of these values, and the verifier hashes the fixed points. This scheme of 384 bits meets all premises of
`Size65Uncapped` at `L = 0`. The value `p` passes 1/8 without the term `N (81/82)^L`, and the conclusion fails. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000
set_option maxRecDepth 4000
variable {N : ℕ} {M : Type} [Fintype M] (msg : Fin N → M)

/-- The sum of the hash values. -/
def sendT (_ : Fin N → Pub) (σ : Fin N → Option Signature) : List Bool :=
  enc (N := 0) (Fin.elim0, ∑ j, ((σ j).map Signature.ct).getD 0)
/-- Hash the point with `w₁ = 0` under each digest, and compare the sum. -/
def recvT (mu : Fin N → Dig) (a : List Bool) : Prog3 0 Bool :=
  if h : ∃ p, enc (N := 0) p = a then check h.choose.2 (List.ofFn fun j => (mu j, 0)) 0 else .ret false
theorem recvT_enc (mu : Fin N → Dig) (p) : recvT mu (enc (N := 0) p) = check p.2 (List.ofFn fun j => (mu j, 0)) 0 := by
  have h : ∃ p', enc (N := 0) p' = enc p := ⟨p, rfl⟩
  rw [recvT, dif_pos h, enc_injective h.choose_spec]
theorem recvT_send (mu : Fin N → Dig) (p : Fin N → Pub) (σ : Fin N → Option Signature) (H T) : (recvT mu (sendT p σ)).eval H T = true ↔
    ∑ j, H (mu j, 0) = ∑ j, ((σ j).map Signature.ct).getD 0 := by
  rw [sendT, recvT_enc, (check_spec _ H T _ _).1, decide_eq_true_eq, zero_add, List.map_ofFn, List.sum_ofFn]; rfl
theorem calls_T (mu : Fin N → Dig) (p : Fin N → Pub) (σ : Fin N → Option Signature) (H T) : (recvT mu (sendT p σ)).reads H T = [] ∧
      (asked H ((recvT mu (sendT p σ)).fix T id)).length = N := by
  rw [sendT, recvT_enc]
  exact ⟨(check_spec _ H T _ _).2.1, by rw [(check_spec _ H T _ _).2.2, List.length_ofFn]⟩
theorem sendT_len (p : Fin N → Pub) (σ : Fin N → Option Signature) : (sendT p σ).length ≤ 384 := (enc_length _).le
attribute [local irreducible] sendT recvT
def tags : Design M N 0 := design 0 msg sendT recvT
/-- The rule hands in the hash value at `w₁ = 0`. -/
def tag : Coins (tags msg).scheme.Ω (Dig × W1) Seed (tags msg).scheme.R Nonce Rho N 0 → (Fin N → Rho) → Fin N → Dig →
    Option Signature := fun z _ _ d => some ⟨z.H (d, 0), 0, fun _ => false⟩

theorem tags_sound {pick : Rho → M} (hp : Injective pick) :
    Stock (tags msg) (Equiv.refl _) ∧ (tags msg).Reads 0 ∧
    (tags msg).SoundUncapped signer pick (tag msg) N N N 384 0 (1 / 2 ^ 255 + 1 / 2 ^ 384) := by
  let A := tags msg
  let Z := Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N 0
  refine ⟨stock msg _ _, fun ω T H H' r σ => ?_, ?_, fun j => ?_⟩
  · show (([] ++ []) ++ (recvT (fun j => ω.1.digest j (msg j)) (sendT (fun j => (ω.1.key j).pub) σ)).reads H T).length ≤ 0
    rw [(calls_T _ _ σ H T).1]; exact le_rfl
  · rw [sub_zero, ← Pr_true (Z := Z × (Fin N → Rho))]
    refine Pr_mono fun q _ => ⟨⟨fun j _ => rfl, ?_⟩, ?_, (calls_T ..).2.le, sendT_len .., (card_fin N).ge⟩
    · exact (Alg3.run_fix q.1.H q.1.ω.2 id _).trans ((recvT_send ..).2 rfl)
    · exact (List.length_append.trans (zero_add _)).trans_le (calls_T ..).2.le
  · let dg : Z → Dig := fun z => A.digest z.ω.1 j (pick z.f)
    have h1' := (Coins.worldPick (X := Dig × W1) (C := Seed) (R := A.scheme.R) (Y := Nonce) (N := N) (L := 0)).Pr_get
      (fun p : A.scheme.Ω × Rho => A.scheme.digest p.1 j (pick p.2) = A.scheme.mu p.1 j) |>.trans_le
        ((digests A (Equiv.refl _) (stock msg _ _) hp).fresh j fun ω => A.scheme.mu ω j)
    have h1 : (Pr fun q : Z × (Fin N → Rho) => dg q.1 = A.scheme.mu q.1.ω j) ≤ 1 / 2 ^ 255 :=
      ((Lens.fst : Lens (Z × (Fin N → Rho)) Z).Pr_get fun z => dg z = A.scheme.mu z.ω j).trans_le h1'
    let row : Lens (Z × (Fin N → Rho)) (W1 → Seed) := Lens.fst.comp (rowAt fun ω => A.scheme.mu ω j)
    have h2 : (Pr fun q : Z × (Fin N → Rho) => dg q.1 ≠ A.scheme.mu q.1.ω j ∧
        q.1.H (A.scheme.mu q.1.ω j, 0) = q.1.H (dg q.1, 0)) ≤ 1 / Fintype.card Seed :=
      row.Pr_le fun q => by
        by_cases hne : dg q.1 = A.scheme.mu q.1.ω j
        · exact (Pr_mono (F := fun _ => False) fun h hh => hh.1 hne).trans (Pr_false.trans_le (by positivity))
        refine (Pr_mono fun h ⟨_, hh⟩ => ?_).trans (((Lens.at (0 : W1)).Pr_get
          fun c => c = q.1.H (dg q.1, 0)).trans_le (Pr_le_inv fun a b ha hb => ha.trans hb.symm))
        exact ((if_pos rfl).symm.trans hh).trans (if_neg hne)
    rw [card_Seed] at h2
    refine (Pr_mono fun q hq => (Classical.em _).imp_right fun hne => ⟨hne, ?_⟩).trans ((Pr_or _ _).trans (add_le_add h1 h2))
    obtain ⟨s, e1, -, h3, -⟩ := hq
    have hs : s.ct = q.1.H (dg q.1, 0) := (congrArg Signature.ct (Option.some.inj e1)).symm
    have h4 := (recvT_send ..).1 ((Alg3.run_fix q.1.H q.1.ω.2 id _).symm.trans h3)
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun l hl => ?_, update_self] at h4
    · exact (add_right_cancel h4).trans hs
    · rw [update_of_ne (ne_of_mem_erase hl), update_of_ne (ne_of_mem_erase hl)]; rfl

theorem tags_short (h0 : 0 < N) (hN : N ≤ 2 ^ 40) : ¬ (8 * 767 * N ≤ 384) ∧
    (1 : ℝ) / 8 ≤ 1 - 0 - N * (1 / 2 ^ 255 + 1 / 2 ^ 384 + 1 / 2 ^ 54) - N * (N + 3) * (N + N + (0 : ℕ)) / 2 ^ 255 := by
  refine ⟨by omega, ?_⟩
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have a : (N : ℝ) * (N + 3) * (N + N + (0 : ℕ)) ≤ 2 ^ 40 * 2 ^ 41 * 2 ^ 41 := by
    rw [Nat.cast_zero]
    exact mul_le_mul (mul_le_mul n1 (by linarith) (by positivity) (by positivity)) (by linarith) (by positivity) (by positivity)
  have b := div_le_div_of_nonneg_right a (show (0 : ℝ) ≤ 2 ^ 255 by positivity)
  have c := mul_le_mul_of_nonneg_right n1 (show (0 : ℝ) ≤ 1 / 2 ^ 255 + 1 / 2 ^ 384 + 1 / 2 ^ 54 by positivity)
  rw [sub_zero]
  refine le_trans ?_ (sub_le_sub (sub_le_sub_left c 1) b)
  norm_num

/-- **Control.** All premises hold at `L = 0` with 384 bits, `p` without the term for the cap passes 1/8, and 767 bytes fail. -/
theorem tags_fail (h0 : 0 < N) (hN : N ≤ 2 ^ 40) {pick : Rho → M} (hp : Injective pick) :
    (Stock (tags msg) (Equiv.refl _) ∧ (tags msg).Reads 0 ∧
      (tags msg).SoundUncapped signer pick (tag msg) N N N 384 0 (1 / 2 ^ 255 + 1 / 2 ^ 384)) ∧ ¬ (8 * 767 * N ≤ 384) ∧
    (1 : ℝ) / 8 ≤ 1 - 0 - N * (1 / 2 ^ 255 + 1 / 2 ^ 384 + 1 / 2 ^ 54) - N * (N + 3) * (N + N + (0 : ℕ)) / 2 ^ 255 :=
  ⟨tags_sound msg hp, tags_short h0 hN⟩
end LowerBounds.Aggregate.MLDSA
