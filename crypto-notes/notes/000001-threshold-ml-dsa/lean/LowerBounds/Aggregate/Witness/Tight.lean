import LowerBounds.Aggregate.Witness.Designs
/-! # The witness and the control -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000
variable {N L : ℕ} {M : Type} [Fintype M] (msg : Fin N → M)

theorem accepts_iff (agg ver) (z : Coins (design L msg agg ver).scheme.Ω (Dig × W1) Seed (design L msg agg ver).scheme.R
    Nonce Rho N L) : (design L msg agg ver).scheme.Accepts signer z ↔
      (∀ j ∈ (univ : Finset (Fin N)), ((design L msg agg ver).scheme.sigs signer z j).isSome) ∧
      (ver (fun j => z.ω.1.1.digest j (msg j)) (agg (fun j => (z.ω.1.1.key j).pub)
        ((design L msg agg ver).scheme.sigs signer z))).eval z.H z.ω.2 = true :=
  and_congr_right fun _ => by rw [← show _ = (ver _ _).eval z.H z.ω.2 from Alg3.run_fix z.H z.ω.2 id _]; rfl

theorem signer_point : signer.point = point := by simp only [signer]
theorem signer_pub : signer.pub = Key.pub := by simp only [signer]
theorem signer_hash : signer.hash = Signature.ct := by simp only [signer]

theorem hash_at {k : Key} {h : W1 → Seed} {ys : Fin L → Nonce} {s : Signature} (e : signer.sign k h ys = some s) :
    h (point k.pub s) = s.ct := by
  obtain ⟨i, -, h1, h2⟩ := signer.sign_some e
  rw [signer_point, signer_pub] at h1
  rw [signer_hash] at h2
  rw [h1, h2]

theorem points_accepts (z : Coins (points msg L).scheme.Ω (Dig × W1) Seed (points msg L).scheme.R Nonce Rho N L)
    (h : ∀ j, ((points msg L).scheme.sigs signer z j).isSome) : (points msg L).scheme.Accepts signer z := by
  choose s hs using fun j => Option.isSome_iff_exists.1 (h j)
  exact (accepts_iff msg send receive z).2 ⟨fun j _ => h j, (receive_send ..).2 ⟨s, funext hs, sum_congr rfl fun j _ => hash_at (hs j)⟩⟩

theorem receive_calls (mu : Fin N → Dig) (a : List Bool) (H T) :
    (receive (L := L) mu a).reads H T = [] ∧ (asked H ((receive (L := L) mu a).fix T id)).length ≤ N := by
  unfold receive
  split_ifs
  · exact ⟨(check_spec _ H T _ _).2.1, by rw [(check_spec _ H T _ _).2.2, List.length_ofFn]⟩
  · exact ⟨rfl, Nat.zero_le _⟩

theorem send_length (p : Fin N → Pub) (σ) : (send p σ).length ≤ 6144 * N + 384 := by
  unfold send
  split_ifs
  · exact (enc_length _).le
  · exact Nat.zero_le _

/-- The framing party wins against `points` only if the hash answers alike under two digests. -/
def Alike (pick : Rho → M) (j : Fin N)
    (z : Coins (points msg L).scheme.Ω (Dig × W1) Seed (points msg L).scheme.R Nonce Rho N L) : Prop :=
  ∃ s, (points msg L).scheme.sigOn signer z j (z.ω.1.1.digest j (pick z.f)) = some s ∧
    z.H (z.ω.1.1.digest j (msg j), point (z.ω.1.1.key j).pub s) = s.ct

theorem alike_of_framed (pick : Rho → M) (j : Fin N) (z) (h : (points msg L).scheme.Framed signer pick j z) :
    Alike msg pick j z := by
  obtain ⟨s, h1, -, h3, -⟩ := h
  have h4 : (receive (fun j => z.ω.1.1.digest j (msg j)) (send (fun j => (z.ω.1.1.key j).pub)
      (update ((points msg L).scheme.sigs signer z) j (some s)))).eval z.H z.ω.2 = true :=
    (Alg3.run_fix z.H z.ω.2 id _).symm.trans h3
  obtain ⟨s', e, hsum⟩ := (receive_send ..).1 h4
  have ej : s' j = s := by have := congrFun e j; rw [update_self] at this; exact (Option.some.inj this).symm
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun l hl => ?_, ej] at hsum
  · exact ⟨s, h1, add_right_cancel hsum⟩
  · have := congrFun e l
    rw [update_of_ne (ne_of_mem_erase hl)] at this
    exact hash_at this

/-- The oracle's values under the digest `d ω`. -/
def rowAt {Ω D W C R Y F : Type} (d : Ω → D) : Lens (Coins Ω (D × W) C R Y F N L) (W → C) where
  get z := fun w => z.H (d z.ω, w)
  set z h := { z with H := fun q => if q.1 = d z.ω then h q.2 else z.H q }
  get_set := by simp
  set_get z := by
    have : (fun q : D × W => if q.1 = d z.ω then z.H (d z.ω, q.2) else z.H q) = z.H := by
      funext q; split_ifs with h
      · rw [← h]
      · rfl
    simp only [this]
  set_set z b b' := by
    have : (fun q : D × W => if q.1 = d z.ω then b' q.2 else if q.1 = d z.ω then b q.2 else z.H q) =
        fun q => if q.1 = d z.ω then b' q.2 else z.H q := by
      funext q; split_ifs <;> rfl
    simp only [this]

theorem Pr_alike {pick : Rho → M} (hp : Injective pick) (j : Fin N) :
    Pr (Alike (L := L) msg pick j) ≤ 1 / 2 ^ 255 + 1 / 2 ^ 384 := by
  let A := points msg L
  have h1 := (Coins.worldPick (X := Dig × W1) (C := Seed) (R := A.scheme.R) (Y := Nonce) (N := N) (L := L)).Pr_get
    (fun p : A.scheme.Ω × Rho => A.scheme.digest p.1 j (pick p.2) = A.scheme.mu p.1 j) |>.trans_le
      ((digests A (Equiv.refl _) (stock msg _ _) hp).fresh j fun ω => A.scheme.mu ω j)
  let row : Lens (Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N L) (W1 → Seed) :=
    rowAt fun ω => A.scheme.mu ω j
  have h2 : (Pr fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N L =>
      A.scheme.digest z.ω j (pick z.f) ≠ A.scheme.mu z.ω j ∧ Alike msg pick j z) ≤ 1 / Fintype.card Seed :=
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
        refine (Pr_mono fun h ⟨_, s', hs, hh⟩ => ?_).trans (((Lens.at (point (z.ω.1.1.key j).pub s)).Pr_get
          fun c => c = s.ct).trans_le (Pr_le_inv fun a b ha hb => ha.trans hb.symm))
        obtain rfl : s' = s := Option.some.inj (hs.symm.trans ((same h).trans e))
        exact (if_pos rfl).symm.trans hh
  rw [card_Seed] at h2
  exact (Pr_mono fun z hz => (Classical.em _).imp_right fun hne => ⟨hne, hz⟩).trans ((Pr_or _ _).trans (add_le_add h1 h2))

/-- **Witness.** The premises of `Size65` hold with `p ≥ 1/2`, `QV = N` and `6144 N + 384` bits. -/
theorem points_meets (hN : N ≤ 2 ^ 40) {pick : Rho → M} (hp : Injective pick) :
    Stock (points msg 13107) (Equiv.refl _) ∧ (points msg 13107).Reads 0 ∧
      (points msg 13107).Sound signer pick N N N (6144 * N + 384) (N / 2 ^ 53) (1 / 2 ^ 170) ∧
      (1 : ℝ) / 2 ≤ 1 - N / 2 ^ 53 - N * (1 / 2 ^ 170 + 1 / 2 ^ 54) - N * (N + 3) * (N + N + (0 : ℕ)) / 2 ^ 255 := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  refine ⟨stock msg _ _, fun ω T H H' r σ => ?_, ⟨(all_sign _ _ (stock msg _ _) hN).trans (Pr_mono fun p hp =>
    ⟨points_accepts msg _ hp, ?_, (receive_calls ..).2, send_length .., (card_fin N).ge⟩), fun j => ?_⟩, ?_⟩
  · exact (congrArg List.length (receive_calls ..).1).le
  · exact (List.length_append.trans (zero_add _)).trans_le (receive_calls ..).2
  · have t := (points msg 13107).transfer
      (fun z => update ((points msg 13107).scheme.mu z.ω) j ((points msg 13107).digest z.ω.1 j (pick z.f)))
      (fun _ _ _ => rfl) (fun z => ¬ Alike msg pick j z) (fun _ => []) (Q := 0) (fun _ => le_rfl) fun _ _ _ h => h
    rw [Pr_not, Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
    have a := Pr_alike (L := 13107) msg hp j
    have b : (N : ℝ) * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 175 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul n1 n1 n0 (by positivity)) (by positivity)).trans (by norm_num)
    refine (Pr_mono fun p hp => alike_of_framed msg pick j _ hp).trans ?_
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

/-- **Control.** Without the premise on framing, a complete scheme makes no call and sends no bit. -/
theorem blind_fails (hN : N ≤ 2 ^ 40) (h0 : 0 < N) (p : ℝ) :
    Stock (blind msg 13107) (Equiv.refl _) ∧ (blind msg 13107).Reads 0 ∧
      (1 - N / 2 ^ 53 ≤ Pr fun p : Coins (blind msg 13107).scheme.Ω (Dig × W1) Seed (blind msg 13107).scheme.R Nonce Rho N
        13107 × (Fin N → Rho) => (blind msg 13107).scheme.Succeeds signer N 0 0 0
          ((blind msg 13107).derive p.1 p.2 ((blind msg 13107).scheme.mu p.1.ω))) ∧
      ¬ Long N 0 0 6140 p :=
  ⟨stock msg _ _, fun _ _ _ _ _ _ => le_rfl,
    (all_sign _ _ (stock msg _ _) hN).trans (Pr_mono fun _ hp => ⟨⟨fun j _ => hp j, rfl⟩, le_rfl, le_rfl, le_rfl, (card_fin N).ge⟩), fun h => absurd h.1 (by omega)⟩
end LowerBounds.Aggregate.MLDSA
