import LowerBounds.Aggregate.Witness.Tight
/-! # An aggregator that chooses `T` of `N` signers

The theorem lets the aggregator choose whom to name once it has seen the signatures, as for a quorum certificate, and
counts in the length what names them. In `quorum sel` any rule `sel` reads the signatures and picks `T` distinct signers.
The aggregator sends their indices, their values `w₁` and the sum of their hash values, and the verifier hashes the `T` named
points. This meets the premises of `Size65` with `QV = T` and `T (6144 + ⌈log₂ N⌉) + 384` bits. So `T` may be smaller than `N`,
and the length then grows with `T`. Like `points`, the scheme withstands only the framing party of the statement, and it
is no secure aggregate. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 7000
variable {N L : ℕ} {M : Type}

/-- What the aggregator sends: the named signers in order, their values `w₁`, and the sum of their hash values. -/
abbrev Pay (N T : ℕ) := (Fin T → Fin N) × (Fin T → W1) × Seed

/-- The number of bits that carry a payload. -/
def payBits (N T : ℕ) : ℕ := T * Nat.clog 2 N + 6144 * T + 384

theorem card_pay (N T : ℕ) : Fintype.card (Pay N T) ≤ Fintype.card (Fin (payBits N T) → Bool) := by
  have h1 : Fintype.card W1 = 2 ^ 6144 := by exact_mod_cast card_W1
  have h2 : Fintype.card Seed = 2 ^ 384 := by exact_mod_cast card_Seed
  have h3 : N ^ T ≤ (2 ^ Nat.clog 2 N) ^ T := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) N) T
  rw [Fintype.card_prod, Fintype.card_prod, h2, Fintype.card_fun, Fintype.card_fun, h1, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, payBits, pow_add, pow_add, mul_assoc,
    mul_comm T, pow_mul, pow_mul]
  exact Nat.mul_le_mul_right _ h3

/-- An injective code for payloads. -/
def payCode (N T : ℕ) : Pay N T ↪ (Fin (payBits N T) → Bool) := (Function.Embedding.nonempty_of_card_le (card_pay N T)).some

def encQ {T : ℕ} (q : Pay N T) : List Bool := List.ofFn (payCode N T q)
theorem encQ_injective {T : ℕ} : Injective (encQ (N := N) (T := T)) :=
  fun _ _ h => (payCode N T).injective (List.ofFn_injective h)
theorem encQ_length {T : ℕ} (q : Pay N T) : (encQ q).length = payBits N T := List.length_ofFn

/-- The aggregator sends the payload of the signers that `sel` picks, if they are distinct and all of them signed. -/
def sendQ {T : ℕ} (sel : (Fin N → Option Signature) → Fin T → Fin N) (p : Fin N → Pub) (σ : Fin N → Option Signature) :
    List Bool :=
  if h : Injective (sel σ) ∧ ∀ i, (σ (sel σ i)).isSome then
    encQ (sel σ, fun i => point (p (sel σ i)) ((σ (sel σ i)).get (h.2 i)), ∑ i, ((σ (sel σ i)).get (h.2 i)).ct)
  else []

/-- The verifier decodes a payload with distinct indices, hashes each named point, and compares the sum. -/
def receiveQ (T : ℕ) (mu : Fin N → Dig) (a : List Bool) : Prog3 L Bool :=
  if h : ∃ q : Pay N T, encQ q = a ∧ Injective q.1 then
    check h.choose.2.2 (List.ofFn fun i => (mu (h.choose.1 i), h.choose.2.1 i)) 0
  else .ret false

/-- The signers that a string names. -/
def namedQ (T : ℕ) (a : List Bool) : Finset (Fin N) :=
  if h : ∃ q : Pay N T, encQ q = a ∧ Injective q.1 then univ.image h.choose.1 else ∅

variable [Fintype M] (msg : Fin N → M) {T : ℕ} (sel : (Fin N → Option Signature) → Fin T → Fin N)

/-- Name `T` of the `N` signers, chosen after the signatures. -/
def quorum (L : ℕ) : Design M N L where
  Ω := World N M × Unit
  St := (Fin N → Pub) × (Fin N → Dig)
  Pub := Fin N → Pub
  R := Unit
  key ω := ω.1.key
  stored _ _ := 0
  digest ω := ω.1.digest
  msg _ := msg
  setup ω := .ret (fun j => (ω.1.key j).pub, fun j => ω.1.digest j (msg j))
  shown := Prod.fst
  agg p _ σ := .ret (sendQ sel p σ)
  ver st a := receiveQ T st.2 a
  named _ a := namedQ T a

theorem stockQ (L : ℕ) : Stock (quorum msg sel L) (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

omit [Fintype M] in
/-- What an accepted string of `sendQ` shows. -/
theorem receive_sendQ (mu : Fin N → Dig) (p : Fin N → Pub) (σ : Fin N → Option Signature) (H Tb)
    (hv : (receiveQ (L := L) T mu (sendQ sel p σ)).eval H Tb = true) :
    ∃ idx : Fin T → Fin N, ∃ s : Fin T → Signature, Injective idx ∧ (∀ i, σ (idx i) = some (s i)) ∧
      namedQ T (sendQ sel p σ) = univ.image idx ∧ ∑ i, H (mu (idx i), point (p (idx i)) (s i)) = ∑ i, (s i).ct := by
  by_cases h : Injective (sel σ) ∧ ∀ i, (σ (sel σ i)).isSome
  · let idx := sel σ
    let s : Fin T → Signature := fun i => (σ (idx i)).get (h.2 i)
    let q0 : Pay N T := (idx, fun i => point (p (idx i)) (s i), ∑ i, (s i).ct)
    have e0 : sendQ sel p σ = encQ q0 := by rw [sendQ, dif_pos h]
    have h' : ∃ q : Pay N T, encQ q = encQ q0 ∧ Injective q.1 := ⟨q0, rfl, h.1⟩
    have e1 : h'.choose = q0 := encQ_injective h'.choose_spec.1
    rw [e0] at hv ⊢
    rw [receiveQ, dif_pos h', e1, (check_spec _ H Tb _ _).1, decide_eq_true_eq, zero_add, List.map_ofFn,
      List.sum_ofFn] at hv
    refine ⟨idx, s, h.1, fun i => (Option.some_get _).symm, ?_, hv⟩
    rw [namedQ, dif_pos h', e1]
  · rw [sendQ, dif_neg h, receiveQ, dif_neg fun ⟨q, e, _⟩ => by
      have := congrArg List.length e; rw [encQ_length] at this; simp [payBits] at this] at hv
    simp [Alg3.eval] at hv

omit [Fintype M] in
/-- If all signed, `sendQ` is accepted and names `T` signers, and the verifier makes `T` calls. -/
theorem sendQ_all (hsel : ∀ σ, Injective (sel σ)) (mu : Fin N → Dig) (p : Fin N → Pub) (s : Fin N → Signature)
    {H : Dig × W1 → Seed} (hs : ∀ j, H (mu j, point (p j) (s j)) = (s j).ct) (Tb) :
    (receiveQ (L := L) T mu (sendQ sel p fun j => some (s j))).eval H Tb = true ∧
      (namedQ (N := N) T (sendQ sel p fun j => some (s j))).card = T ∧
      (asked H ((receiveQ (L := L) T mu (sendQ sel p fun j => some (s j))).fix Tb id)).length ≤ T ∧
      (receiveQ (L := L) T mu (sendQ sel p fun j => some (s j))).reads H Tb = [] ∧
      (sendQ sel p fun j => some (s j)).length = payBits N T := by
  have h : Injective (sel fun j => some (s j)) ∧ ∀ i, ((fun j => some (s j)) (sel (fun j => some (s j)) i)).isSome :=
    ⟨hsel _, fun _ => rfl⟩
  let idx := sel fun j => some (s j)
  let q0 : Pay N T := (idx, fun i => point (p (idx i)) (s (idx i)), ∑ i, (s (idx i)).ct)
  have e0 : sendQ sel p (fun j => some (s j)) = encQ q0 := by rw [sendQ, dif_pos h]; rfl
  have h' : ∃ q : Pay N T, encQ q = encQ q0 ∧ Injective q.1 := ⟨q0, rfl, h.1⟩
  have e1 : h'.choose = q0 := encQ_injective h'.choose_spec.1
  rw [e0, receiveQ, dif_pos h', e1, namedQ, dif_pos h', e1]
  obtain ⟨c1, c2, c3⟩ := check_spec (L := L) q0.2.2 H Tb (List.ofFn fun i => (mu (q0.1 i), q0.2.1 i)) 0
  refine ⟨?_, (card_image_of_injective _ h.1).trans (card_fin T), ?_, c2, encQ_length _⟩
  · rw [c1, decide_eq_true_eq, zero_add, List.map_ofFn, List.sum_ofFn]
    exact sum_congr rfl fun i _ => hs (idx i)
  · rw [c3, List.length_ofFn]

theorem acceptsQ_iff (z : Coins (quorum msg sel L).scheme.Ω (Dig × W1) Seed (quorum msg sel L).scheme.R
    Nonce Rho N L) : (quorum msg sel L).scheme.Accepts signer z ↔
      (∀ j ∈ namedQ (N := N) T (sendQ sel (fun j => (z.ω.1.1.key j).pub) ((quorum msg sel L).scheme.sigs signer z)),
        ((quorum msg sel L).scheme.sigs signer z j).isSome) ∧
      (receiveQ (L := L) T (fun j => z.ω.1.1.digest j (msg j)) (sendQ sel (fun j => (z.ω.1.1.key j).pub)
        ((quorum msg sel L).scheme.sigs signer z))).eval z.H z.ω.2 = true :=
  and_congr Iff.rfl (by rw [← show _ = (receiveQ (L := L) T _ _).eval z.H z.ω.2 from Alg3.run_fix z.H z.ω.2 id _]; rfl)

/-- The framing party wins against `quorum` only if the hash answers alike under two digests. -/
def AlikeQ (pick : Rho → M) (j : Fin N)
    (z : Coins (quorum msg sel L).scheme.Ω (Dig × W1) Seed (quorum msg sel L).scheme.R Nonce Rho N L) : Prop :=
  ∃ s, (quorum msg sel L).scheme.sigOn signer z j (z.ω.1.1.digest j (pick z.f)) = some s ∧
    z.H (z.ω.1.1.digest j (msg j), point (z.ω.1.1.key j).pub s) = s.ct

theorem alikeQ_of_framed (pick : Rho → M) (j : Fin N) (z)
    (h : (quorum msg sel L).scheme.Framed signer pick j z) : AlikeQ msg sel pick j z := by
  obtain ⟨s, h1, -, h3, h4⟩ := h
  have hv : (receiveQ (L := L) T (fun j => z.ω.1.1.digest j (msg j)) (sendQ sel (fun j => (z.ω.1.1.key j).pub)
      (update ((quorum msg sel L).scheme.sigs signer z) j (some s)))).eval z.H z.ω.2 = true :=
    (Alg3.run_fix z.H z.ω.2 id _).symm.trans h3
  obtain ⟨idx, s', hinj, hσ, hnamed, hsum⟩ := receive_sendQ sel _ _ _ _ _ hv
  have hj : j ∈ univ.image idx := by rw [← hnamed]; exact h4
  obtain ⟨i0, -, hi0⟩ := mem_image.1 hj
  have es : s' i0 = s := by
    have := hσ i0; rw [hi0, update_self] at this; exact (Option.some.inj this).symm
  rw [← add_sum_erase _ _ (mem_univ i0), ← add_sum_erase _ _ (mem_univ i0), sum_congr rfl fun i hi => ?_, es, hi0]
    at hsum
  · exact ⟨s, h1, add_right_cancel hsum⟩
  · have hne : idx i ≠ j := fun e => (ne_of_mem_erase hi) (hinj (e.trans hi0.symm))
    have := hσ i
    rw [update_of_ne hne] at this
    exact hash_at this

theorem Pr_alikeQ {pick : Rho → M} (hp : Injective pick) (j : Fin N) :
    Pr (AlikeQ (L := L) msg sel pick j) ≤ 1 / 2 ^ 255 + 1 / 2 ^ 384 := by
  let A := quorum msg sel L
  have h1 := (Coins.worldPick (X := Dig × W1) (C := Seed) (R := A.scheme.R) (Y := Nonce) (N := N) (L := L)).Pr_get
    (fun p : A.scheme.Ω × Rho => A.scheme.digest p.1 j (pick p.2) = A.scheme.mu p.1 j) |>.trans_le
      ((digests A (Equiv.refl _) (stockQ msg _ _) hp).fresh j fun ω => A.scheme.mu ω j)
  let row : Lens (Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N L) (W1 → Seed) :=
    rowAt fun ω => A.scheme.mu ω j
  have h2 : (Pr fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N L =>
      A.scheme.digest z.ω j (pick z.f) ≠ A.scheme.mu z.ω j ∧ AlikeQ msg sel pick j z) ≤ 1 / Fintype.card Seed :=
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

/-- **Witness.** For `N ≤ 2^40` and any rule that picks `T` distinct signers, `quorum` meets the premises of `Size65` with
`p ≥ 1/2`, `Q = QV = T` and `T (6144 + ⌈log₂ N⌉) + 384` bits. -/
theorem quorum_meets (hsel : ∀ σ, Injective (sel σ)) (hN : N ≤ 2 ^ 40) {pick : Rho → M} (hp : Injective pick) :
    Stock (quorum msg sel 13107) (Equiv.refl _) ∧ (quorum msg sel 13107).Reads 0 ∧
      (quorum msg sel 13107).Sound signer pick T T T (payBits N T) (N / 2 ^ 53) (1 / 2 ^ 170) ∧
      (1 : ℝ) / 2 ≤ 1 - N / 2 ^ 53 - N * (1 / 2 ^ 170 + 1 / 2 ^ 54) - N * (N + 3) * (N + T + (0 : ℕ)) / 2 ^ 255 := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have hT : T ≤ N := by simpa using Fintype.card_le_of_injective _ (hsel fun _ => none)
  have t1 : (T : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hT.trans hN
  refine ⟨stockQ msg _ _, fun ω Tb H H' r σ => ?_, ⟨(all_sign _ _ (stockQ msg _ _) hN).trans (Pr_mono fun p hp => ?_),
    fun j => ?_⟩, ?_⟩
  · show (([] ++ []) ++ (receiveQ (L := 13107) T _ _).reads H Tb).length ≤ 0
    unfold receiveQ
    split_ifs
    · rw [(check_spec _ H Tb _ _).2.1]; rfl
    · rfl
  · choose s hs using fun j => Option.isSome_iff_exists.1 (hp j)
    have hσ : (quorum msg sel 13107).scheme.sigs signer ((quorum msg sel 13107).derive p.1 p.2
        ((quorum msg sel 13107).scheme.mu p.1.ω)) = fun j => some (s j) := funext hs
    obtain ⟨a1, a2, a3, -, a5⟩ := sendQ_all (L := 13107) sel hsel (fun j => p.1.ω.1.1.digest j (msg j))
      (fun j => (p.1.ω.1.1.key j).pub) s (H := p.1.H) (fun j => hash_at (hs j)) p.1.ω.2
    refine ⟨(acceptsQ_iff msg sel _).2 ⟨fun j _ => hp j, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hσ]; exact a1
    · show (([] ++ []) ++ asked _ ((receiveQ (L := 13107) T _ _).fix _ id)).length ≤ T
      simp only [List.nil_append]; rw [hσ]; exact a3
    · show (asked _ ((receiveQ (L := 13107) T _ _).fix _ id)).length ≤ T
      rw [hσ]; exact a3
    · show (sendQ sel _ _).length ≤ payBits N T
      rw [hσ]; exact a5.le
    · show T ≤ (namedQ (N := N) T (sendQ sel _ _)).card
      rw [hσ]; exact a2.ge
  · have t := (quorum msg sel 13107).transfer
      (fun z => update ((quorum msg sel 13107).scheme.mu z.ω) j ((quorum msg sel 13107).digest z.ω.1 j (pick z.f)))
      (fun _ _ _ => rfl) (fun z => ¬ AlikeQ msg sel pick j z) (fun _ => []) (Q := 0) (fun _ => le_rfl) fun _ _ _ h => h
    rw [Pr_not, Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
    have a := Pr_alikeQ (L := 13107) msg sel hp j
    have b : (N : ℝ) * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 175 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul n1 n1 n0 (by positivity)) (by positivity)).trans (by norm_num)
    refine (Pr_mono fun p hp => alikeQ_of_framed msg sel pick j _ hp).trans ?_
    have c : (1 : ℝ) / 2 ^ 255 + 1 / 2 ^ 384 + 1 / 2 ^ 175 ≤ 1 / 2 ^ 170 := by norm_num
    exact le_trans (by linarith) c
  · have a : (N : ℝ) * (N + 3) * (N + T + (0 : ℕ)) ≤ 2 ^ 40 * 2 ^ 41 * 2 ^ 41 := by
      rw [Nat.cast_zero]
      exact mul_le_mul (mul_le_mul n1 (by linarith) (by positivity) (by positivity)) (by linarith) (by positivity)
        (by positivity)
    have b := div_le_div_of_nonneg_right a (show (0 : ℝ) ≤ 2 ^ 255 by positivity)
    have c := mul_le_mul_of_nonneg_right n1 (show (0 : ℝ) ≤ 1 / 2 ^ 170 + 1 / 2 ^ 54 by positivity)
    have d := div_le_div_of_nonneg_right n1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    refine le_trans ?_ (sub_le_sub (sub_le_sub (sub_le_sub_left d 1) c) b)
    norm_num

/-- A rule that reads the signatures: among 3 signers it names the first and, by the first signature's hash value, one of
the other two. -/
def pickTwo (σ : Fin 3 → Option Signature) : Fin 2 → Fin 3 := ![0, if (σ 0).map Signature.ct = some 0 then 1 else 2]

theorem pickTwo_injective (σ : Fin 3 → Option Signature) : Injective (pickTwo σ) := by
  unfold pickTwo; split_ifs <;> decide
end LowerBounds.Aggregate.MLDSA
