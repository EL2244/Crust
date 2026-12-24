import LowerBounds.Aggregate.Main
/-! # The bound is met within 4 bits a signer and 386 in all, and it fails without the premise on framing

`points` sends each `w₁` and the sum of the values `c~`, and its verifier hashes each point. It meets all premises of
`Size65` with `p ≥ 1/2`, `N` calls and `6144 N + 384` bits. It withstands the framing party of the statement, and it is no
secure aggregate: it proves nothing about responses. So no proof that uses this party alone can pass 6,144 bits a signer
and 384 in all.
`blind` accepts the empty string. It meets all premises but the one on framing, and the conclusion is false for it. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 14000
variable {N L : ℕ} {M : Type}

abbrev Prog3 (L : ℕ) := Alg3 (Dig × W1) Seed (Rho × Rho × Dig) Dig (Dig × Fin L) Nonce

/-- A scheme whose set-up hands out the public keys and the digests of the listed messages. -/
def design (L : ℕ) (msg : Fin N → M) (agg : (Fin N → Pub) → (Fin N → Option Signature) → List Bool)
    (ver : (Fin N → Dig) → List Bool → Prog3 L Bool) [Fintype M] : Design M N L where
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
  agg p _ σ := .ret (agg p σ)
  ver st a := ver st.2 a
  named _ _ := univ

/-- Calls the hash at each listed point, adds the answers, and compares the sum with `c`. -/
def check (c : Seed) : List (Dig × W1) → Seed → Prog3 L Bool
  | [], s => .ret (s = c)
  | x :: xs, s => .hash x fun a => check c xs (s + a)

theorem check_spec (c : Seed) (H T) : ∀ (xs : List (Dig × W1)) (s : Seed),
    (check (L := L) c xs s).eval H T = decide (s + (xs.map H).sum = c) ∧ (check (L := L) c xs s).reads H T = [] ∧
      asked H ((check (L := L) c xs s).fix T id) = xs
  | [], s => ⟨by simp only [check, Alg3.eval, List.map_nil, List.sum_nil, add_zero], rfl, rfl⟩
  | x :: xs, s => by
    obtain ⟨h1, h2, h3⟩ := check_spec c H T xs (s + H x)
    refine ⟨?_, h2, ?_⟩
    · simp only [check, Alg3.eval, h1, List.map_cons, List.sum_cons, add_assoc]
    · exact congrArg (x :: ·) h3

def bits (N : ℕ) : (Fin N → W1) × Seed ≃ (Fin (6144 * N + 384) → Bool) := Fintype.equivOfCardEq (by
  have h1 : Fintype.card W1 = 2 ^ 6144 := by exact_mod_cast card_W1
  have h2 : Fintype.card Seed = 2 ^ 384 := by exact_mod_cast card_Seed
  rw [Fintype.card_prod, Fintype.card_fun, h1, h2, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, ← pow_add])
def enc (p : (Fin N → W1) × Seed) : List Bool := List.ofFn (bits N p)
theorem enc_injective : Injective (enc (N := N)) := fun _ _ h => (bits N).injective (List.ofFn_injective h)
theorem enc_length (p : (Fin N → W1) × Seed) : (enc p).length = 6144 * N + 384 := List.length_ofFn

def send (p : Fin N → Pub) (σ : Fin N → Option Signature) : List Bool :=
  if h : ∃ s : Fin N → Signature, σ = fun j => some (s j) then
    enc (fun j => point (p j) (h.choose j), ∑ j, (h.choose j).ct) else []
def receive (mu : Fin N → Dig) (a : List Bool) : Prog3 L Bool :=
  if h : ∃ p, enc (N := N) p = a then check h.choose.2 (List.ofFn fun j => (mu j, h.choose.1 j)) 0 else .ret false

theorem send_some (p : Fin N → Pub) (s : Fin N → Signature) :
    send p (fun j => some (s j)) = enc (fun j => point (p j) (s j), ∑ j, (s j).ct) := by
  have h : ∃ s' : Fin N → Signature, (fun j => some (s j)) = fun j => some (s' j) := ⟨s, rfl⟩
  have e : h.choose = s := funext fun j => (Option.some.inj (congrFun h.choose_spec j)).symm
  rw [send, dif_pos h, e]
theorem receive_enc (mu : Fin N → Dig) (p : (Fin N → W1) × Seed) :
    receive (L := L) mu (enc p) = check p.2 (List.ofFn fun j => (mu j, p.1 j)) 0 := by
  have h : ∃ p', enc p' = enc p := ⟨p, rfl⟩
  rw [receive, dif_pos h, enc_injective h.choose_spec]
theorem receive_send (mu : Fin N → Dig) (p : Fin N → Pub) (σ : Fin N → Option Signature) (H T) :
    (receive (L := L) mu (send p σ)).eval H T = true ↔ ∃ s : Fin N → Signature, (σ = fun j => some (s j)) ∧
      ∑ j, H (mu j, point (p j) (s j)) = ∑ j, (s j).ct := by
  by_cases h : ∃ s : Fin N → Signature, σ = fun j => some (s j)
  · obtain ⟨s, rfl⟩ := h
    rw [send_some, receive_enc, (check_spec _ H T _ _).1, decide_eq_true_eq, zero_add, List.map_ofFn, List.sum_ofFn]
    refine ⟨fun h => ⟨s, rfl, h⟩, fun ⟨s', e, h⟩ => ?_⟩
    obtain rfl : s = s' := funext fun j => Option.some.inj (congrFun e j)
    exact h
  · rw [send, dif_neg h, receive, dif_neg fun ⟨q, e⟩ => by simpa [enc_length] using congrArg List.length e]
    exact ⟨fun e => by simp [Alg3.eval] at e, fun ⟨s, e, _⟩ => absurd ⟨s, e⟩ h⟩

variable [Fintype M] (msg : Fin N → M)
/-- Send each `w₁` and the sum of the `c~`. -/
def points (L : ℕ) : Design M N L := design L msg send receive
/-- Send nothing and accept. -/
def blind (L : ℕ) : Design M N L := design L msg (fun _ _ => []) fun _ _ => .ret true

theorem stock (agg ver) : Stock (design L msg agg ver) (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem first_none {S : Type} : ∀ {L : ℕ} {a : Fin L → Option S}, first a = none → ∀ i, a i = none
  | _ + 1, a, h, i => by
    rw [first_succ, Option.or_eq_none_iff] at h
    exact Fin.cases h.1 (first_none h.2) i

theorem Pr_none {K P Y W C S : Type} [Fintype Y] [Nonempty Y] (G : Signer K P Y W C S) (k : K) (h : W → C) {α : ℝ}
    (hr : α ≤ G.rate k h) (L : ℕ) : (Pr fun ys : Fin L → Y => ¬ (G.sign k h ys).isSome) ≤ (1 - α) ^ L := by
  have e : (Pr fun ys : Fin L → Y => ∀ i, ¬ (G.attempt k h (ys i)).isSome) =
      ∏ _i : Fin L, Pr fun y => ¬ (G.attempt k h y).isSome := by
    convert Pr_pi fun (_ : Fin L) y => ¬ (G.attempt k h y).isSome
  refine (Pr_mono fun ys hy i => ?_).trans (e.trans_le ?_)
  · rw [first_none (Option.not_isSome_iff_eq_none.1 hy) i]; simp
  · rw [prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (Pr_nonneg _) (by rw [Pr_not]; exact sub_le_sub_left hr 1) L

omit [Fintype M] in
/-- With hedged signers and 13,107 attempts, all signers sign except with probability `N 2^-53`. -/
theorem all_sign {Ω₀ : Type} (A : Design M N 13107) (e : A.Ω ≃ World N M × Ω₀) (h : Stock A e) (hN : N ≤ 2 ^ 40) :
    1 - N / 2 ^ 53 ≤ Pr fun p : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N 13107 × (Fin N → Rho) =>
      ∀ j, (A.scheme.sigs signer (A.derive p.1 p.2 (A.scheme.mu p.1.ω)) j).isSome := by
  have one : ∀ j, (Pr fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N 13107 =>
      ¬ (A.scheme.sigs signer z j).isSome) ≤ 1 / 2 ^ 54 + (81 / 82) ^ 13107 := fun j => by
    have h1 := A.scheme.Pr_row (F := Rho) (L := 13107) (Y := Nonce) (fun k g => signer.rate k g < 1 / 82) j
    have h2 := (((world A e).comp (World.parts j)).beside.Pr_get fun p : Parts × (W1 → Seed) =>
      ¬ Good (toKey p.1) p.2).trans_le (Pr_bad.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 54))
    have h3 := h1.trans_le (Pr_mono_inst h2 fun p hp g => absurd (rate_ge_82 (by rw [key_eq A e h]; exact g)) (not_le.2 hp))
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
end LowerBounds.Aggregate.MLDSA
