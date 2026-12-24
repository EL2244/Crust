import LowerBounds.Aggregate.Shared.Main
import LowerBounds.Aggregate.Witness.Tight
/-! # Shared matrices and keys meet the premises

The scheme that sends each `w₁` and the sum of the values `c~` meets all premises of `Size65Shared` for any two maps, so
also with all keys under one matrix, and with one key on many messages. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 14000
variable {N L : ℕ} {M : Type} [Fintype M] (who seed : Fin N → Fin N) (msg : Fin N → M)

/-- A scheme whose set-up hands out the public keys and the digests of the shared world. -/
def designS (L : ℕ) (msg : Fin N → M) (agg : (Fin N → Pub) → (Fin N → Option Signature) → List Bool)
    (ver : (Fin N → Dig) → List Bool → Prog3 L Bool) : Design M N L :=
  { design L msg agg ver with
    key := fun ω => (ω.1.share who seed).key
    digest := fun ω => (ω.1.share who seed).digest
    setup := fun ω => .ret (fun j => ((ω.1.share who seed).key j).pub, fun j => (ω.1.share who seed).digest j (msg j)) }
/-- Send each `w₁` and the sum of the `c~`. -/
def pointsOn (msg : Fin N → M) (L : ℕ) : Design M N L := designS who seed L msg send receive

theorem shared (hm : ∀ i j, i ≠ j → who i = who j → msg i ≠ msg j) (agg ver) :
    Shared (designS who seed L msg agg ver) (Equiv.refl _) who seed :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => hm⟩

omit [Fintype M] in
variable {who seed} in
theorem all_signS {Ω₀ : Type} {A : Design M N 13107} {e : A.Ω ≃ World N M × Ω₀} (h : Shared A e who seed) (hN : N ≤ 2 ^ 40) :
    1 - N / 2 ^ 53 ≤ Pr fun p : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N 13107 × (Fin N → Rho) =>
      ∀ j, (A.scheme.sigs signer (A.derive p.1 p.2 (A.scheme.mu p.1.ω)) j).isSome := by
  have one : ∀ j, (Pr fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N 13107 =>
      ¬ (A.scheme.sigs signer z j).isSome) ≤ 1 / 2 ^ 54 + (81 / 82) ^ 13107 := fun j => by
    have h1 := A.scheme.Pr_row (F := Rho) (L := 13107) (Y := Nonce) (fun k g => signer.rate k g < 1 / 82) j
    have h2 := (((world A e).comp (partsS who seed j)).beside.Pr_get fun p : Parts × (W1 → Seed) =>
      ¬ Good (toKey p.1) p.2).trans_le (Pr_bad.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 54))
    have h3 := h1.trans_le (Pr_mono_inst h2 fun p hp g => absurd (rate_ge_82 (by rw [h.key_eq]; exact g)) (not_le.2 hp))
    have h4 : (Pr fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N 13107 =>
        1 / 82 ≤ signer.rate (A.scheme.key z.ω j) (fun w => z.H (A.scheme.mu z.ω j, w)) ∧
          ¬ (A.scheme.sigs signer z j).isSome) ≤ (1 - 1 / 82) ^ 13107 :=
      (Coins.nonces.comp (Lens.at j)).Pr_le fun z => by
        simp only [Lens.comp, Lens.at, Coins.nonces, Scheme.sigs, Scheme.sigOn, update_self]
        by_cases hr : 1 / 82 ≤ signer.rate (A.scheme.key z.ω j) fun w => z.H (A.scheme.mu z.ω j, w)
        · exact (Pr_mono fun ys hy => hy.2).trans (Pr_none signer _ _ hr _)
        · exact (Pr_mono (F := fun _ => False) fun ys hy => hr hy.1).trans (Pr_false.trans_le (by positivity))
    rw [show (1 : ℝ) - 1 / 82 = 81 / 82 by norm_num] at h4
    exact (Pr_mono fun z hz => (lt_or_ge _ _).imp_right fun l => ⟨l, hz⟩).trans ((Pr_or _ _).trans (add_le_add h3 h4))
  have all := (Pr_exists_fin _).trans (sum_le_sum fun j (_ : j ∈ univ) => one j)
  have t := A.transfer (F := Rho) (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl)
    (fun z => ∀ j, (A.scheme.sigs signer z j).isSome) (fun _ => []) (Q := 0) (fun _ => le_rfl) fun _ _ _ h => h
  have c := Pr_not fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N 13107 =>
    ∀ j, (A.scheme.sigs signer z j).isSome
  simp only [not_forall] at c
  rw [c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  rw [card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have a1 : ((81 : ℝ) / 82) ^ 13107 ≤ 1 / 2 ^ 55 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (by decide +kernel : 81 ^ 13107 * 2 ^ 55 ≤ 82 ^ 13107)
  have a2 : (N : ℝ) * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 55 :=
    (mul_le_mul_of_nonneg_right n1 (by positivity)).trans (by norm_num)
  have b1 := mul_le_mul_of_nonneg_left a1 n0
  have b2 := mul_le_mul_of_nonneg_left a2 n0
  generalize ((81 : ℝ) / 82) ^ 13107 = x at *
  generalize (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 = y at *
  clear one c a1 a2 n1
  linarith

theorem accepts_iffS (agg ver) (z : Coins (designS who seed L msg agg ver).scheme.Ω (Dig × W1) Seed (designS who seed L msg agg ver).scheme.R
    Nonce Rho N L) : (designS who seed L msg agg ver).scheme.Accepts signer z ↔
      (∀ j ∈ (univ : Finset (Fin N)), ((designS who seed L msg agg ver).scheme.sigs signer z j).isSome) ∧
      (ver (fun j => (z.ω.1.1.share who seed).digest j (msg j)) (agg (fun j => ((z.ω.1.1.share who seed).key j).pub)
        ((designS who seed L msg agg ver).scheme.sigs signer z))).eval z.H z.ω.2 = true :=
  and_congr_right fun _ => by rw [← show _ = (ver _ _).eval z.H z.ω.2 from Alg3.run_fix z.H z.ω.2 id _]; rfl

theorem points_acceptsS (z : Coins (pointsOn who seed msg L).scheme.Ω (Dig × W1) Seed (pointsOn who seed msg L).scheme.R Nonce Rho N L)
    (h : ∀ j, ((pointsOn who seed msg L).scheme.sigs signer z j).isSome) : (pointsOn who seed msg L).scheme.Accepts signer z := by
  choose s hs using fun j => Option.isSome_iff_exists.1 (h j)
  exact (accepts_iffS who seed msg send receive z).2 ⟨fun j _ => h j, (receive_send ..).2 ⟨s, funext hs, sum_congr rfl fun j _ => hash_at (hs j)⟩⟩

/-- The framing party wins against this scheme only if the hash answers alike under two digests. -/
def AlikeS (pick : Rho → M) (j : Fin N)
    (z : Coins (pointsOn who seed msg L).scheme.Ω (Dig × W1) Seed (pointsOn who seed msg L).scheme.R Nonce Rho N L) : Prop :=
  ∃ s, (pointsOn who seed msg L).scheme.sigOn signer z j ((z.ω.1.1.share who seed).digest j (pick z.f)) = some s ∧
    z.H ((z.ω.1.1.share who seed).digest j (msg j), point ((z.ω.1.1.share who seed).key j).pub s) = s.ct

theorem alike_of_framedS (pick : Rho → M) (j : Fin N) (z) (h : (pointsOn who seed msg L).scheme.Framed signer pick j z) :
    AlikeS who seed msg pick j z := by
  obtain ⟨s, h1, -, h3, -⟩ := h
  have h4 : (receive (fun j => (z.ω.1.1.share who seed).digest j (msg j)) (send (fun j => ((z.ω.1.1.share who seed).key j).pub)
      (update ((pointsOn who seed msg L).scheme.sigs signer z) j (some s)))).eval z.H z.ω.2 = true :=
    (Alg3.run_fix z.H z.ω.2 id _).symm.trans h3
  obtain ⟨s', e, hsum⟩ := (receive_send ..).1 h4
  have ej : s' j = s := by have := congrFun e j; rw [update_self] at this; exact (Option.some.inj this).symm
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun l hl => ?_, ej] at hsum
  · exact ⟨s, h1, add_right_cancel hsum⟩
  · have := congrFun e l
    rw [update_of_ne (ne_of_mem_erase hl)] at this
    exact hash_at this

theorem Pr_alikeS (hm : ∀ i j, i ≠ j → who i = who j → msg i ≠ msg j) {pick : Rho → M} (hp : Injective pick) (j : Fin N) :
    Pr (AlikeS (L := L) who seed msg pick j) ≤ 1 / 2 ^ 255 + 1 / 2 ^ 384 := by
  let A := pointsOn who seed msg L
  have h1 := (Coins.worldPick (X := Dig × W1) (C := Seed) (R := A.scheme.R) (Y := Nonce) (N := N) (L := L)).Pr_get
    (fun p : A.scheme.Ω × Rho => A.scheme.digest p.1 j (pick p.2) = A.scheme.mu p.1 j) |>.trans_le
      (((shared who seed msg hm _ _).digests hp).fresh j fun ω => A.scheme.mu ω j)
  let row : Lens (Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N L) (W1 → Seed) :=
    rowAt fun ω => A.scheme.mu ω j
  have h2 : (Pr fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N L =>
      A.scheme.digest z.ω j (pick z.f) ≠ A.scheme.mu z.ω j ∧ AlikeS who seed msg pick j z) ≤ 1 / Fintype.card Seed :=
    row.Pr_le fun z => by
      by_cases hne : A.scheme.digest z.ω j (pick z.f) = A.scheme.mu z.ω j
      · exact (Pr_mono (F := fun _ => False) fun h hh => hh.1 hne).trans (Pr_false.trans_le (by positivity))
      have same : ∀ h, A.scheme.sigOn signer (row.set z h) j (A.scheme.digest z.ω j (pick z.f)) =
          A.scheme.sigOn signer z j (A.scheme.digest z.ω j (pick z.f)) := fun h =>
        signer.sign_congr _ _ fun i => if_neg hne
      cases e : A.scheme.sigOn signer z j (A.scheme.digest z.ω j (pick z.f)) with
      | none =>
        refine (Pr_mono (F := fun _ => False) fun h ⟨_, s, hs, _⟩ => ?_).trans (Pr_false.trans_le (by positivity))
        exact Option.some_ne_none s (hs.symm.trans ((same h).trans e))
      | some s =>
        refine (Pr_mono fun h ⟨_, s', hs, hh⟩ => ?_).trans (((Lens.at (point ((z.ω.1.1.share who seed).key j).pub s)).Pr_get
          fun c => c = s.ct).trans_le (Pr_le_inv fun a b ha hb => ha.trans hb.symm))
        obtain rfl : s' = s := Option.some.inj (hs.symm.trans ((same h).trans e))
        exact (if_pos rfl).symm.trans hh
  rw [card_Seed] at h2
  exact (Pr_mono fun z hz => (Classical.em _).imp_right fun hne => ⟨hne, hz⟩).trans ((Pr_or _ _).trans (add_le_add h1 h2))

/-- **Witness.** For any two maps the premises of `Size65Shared` hold with `p ≥ 1/2`, `QV = N` and `6144 N + 384` bits. -/
theorem shared_meets (hm : ∀ i j, i ≠ j → who i = who j → msg i ≠ msg j) (hN : N ≤ 2 ^ 40) {pick : Rho → M} (hp : Injective pick) :
    Shared (pointsOn who seed msg 13107) (Equiv.refl _) who seed ∧ (pointsOn who seed msg 13107).Reads 0 ∧
      (pointsOn who seed msg 13107).Sound signer pick N N N (6144 * N + 384) (N / 2 ^ 53) (1 / 2 ^ 170) ∧
      (1 : ℝ) / 2 ≤ 1 - N / 2 ^ 53 - N * (1 / 2 ^ 170 + 1 / 2 ^ 54) - N * (N + 3) * (N + N + (0 : ℕ)) / 2 ^ 255 := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  refine ⟨shared who seed msg hm _ _, fun ω T H H' r σ => ?_, ⟨(all_signS (shared who seed msg hm _ _) hN).trans (Pr_mono fun p hp =>
    ⟨points_acceptsS who seed msg _ hp, ?_, (receive_calls ..).2, send_length .., (card_fin N).ge⟩), fun j => ?_⟩, ?_⟩
  · exact (congrArg List.length (receive_calls ..).1).le
  · exact (List.length_append.trans (zero_add _)).trans_le (receive_calls ..).2
  · have t := (pointsOn who seed msg 13107).transfer
      (fun z => update ((pointsOn who seed msg 13107).scheme.mu z.ω) j ((pointsOn who seed msg 13107).digest z.ω.1 j (pick z.f)))
      (fun _ _ _ => rfl) (fun z => ¬ AlikeS who seed msg pick j z) (fun _ => []) (Q := 0) (fun _ => le_rfl) fun _ _ _ h => h
    rw [Pr_not, Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
    have a := Pr_alikeS (L := 13107) who seed msg hm hp j
    have b : (N : ℝ) * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 175 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul n1 n1 n0 (by positivity)) (by positivity)).trans (by norm_num)
    refine (Pr_mono fun p hp => alike_of_framedS who seed msg pick j _ hp).trans ?_
    have c : (1 : ℝ) / 2 ^ 255 + 1 / 2 ^ 384 + 1 / 2 ^ 175 ≤ 1 / 2 ^ 170 := by norm_num
    exact le_trans (by linarith) c
  · have a : (N : ℝ) * (N + 3) * (N + N + (0 : ℕ)) ≤ 2 ^ 40 * 2 ^ 41 * 2 ^ 41 := by
      rw [Nat.cast_zero]
      exact mul_le_mul (mul_le_mul n1 (by linarith) (by positivity) (by positivity)) (by linarith) (by positivity)
        (by positivity)
    have b := div_le_div_of_nonneg_right a (show (0 : ℝ) ≤ 2 ^ 255 by positivity)
    have c := mul_le_mul_of_nonneg_right n1 (show (0 : ℝ) ≤ 1 / 2 ^ 170 + 1 / 2 ^ 54 by positivity)
    have d := div_le_div_of_nonneg_right n1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    refine le_trans ?_ (sub_le_sub (sub_le_sub (sub_le_sub_left d 1) c) b)
    norm_num

/-- **One matrix.** Distinct keys under one seed meet the premise on places for any list, one message for all among them,
and their matrices are equal in every world. -/
theorem one_matrix (c : Fin N) : Shared (pointsOn id (fun _ => c) msg L) (Equiv.refl _) id (fun _ => c) ∧
    ∀ ω i j, ((pointsOn id (fun _ => c) msg L).key ω i).A = ((pointsOn id (fun _ => c) msg L).key ω j).A :=
  ⟨shared _ _ msg (fun _ _ h e => absurd e h) _ _, fun _ _ _ => rfl⟩

omit [Fintype M] in
/-- **Control.** One key on one message at two places gives equal digests in every world. -/
theorem twice_same (w : World N M) {i j : Fin N} (h : who i = who j) (m : M) :
    (w.share who seed).digest i m = (w.share who seed).digest j m := by
  simp only [World.digest, World.key, World.share, h]
end LowerBounds.Aggregate.MLDSA
