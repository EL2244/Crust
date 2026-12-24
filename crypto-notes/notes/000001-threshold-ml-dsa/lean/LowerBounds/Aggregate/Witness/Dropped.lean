import LowerBounds.Aggregate.Uncapped.Witness
/-! # Each doubling of the verifier's calls buys one bit a signer

The scheme `dropping` leaves `k` of the 6,144 bits of each `w₁` out. Aggregator and verifier hash all `2^k` candidates for each
signer, and the aggregate holds the other bits and the sum of all these hash values. It meets the premises of `Size65` with
`QV = 2^k N` and `(6144 - k) N + 384` bits, where the bound is `(6140 - k) N`. So the term `log₂(QV/T)` cannot be improved. Like
`points`, the scheme withstands only the framing party of the statement, and it is no secure aggregate. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common LowerBounds.Oracle
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 7000
variable {N L k r : ℕ} {M O : Type}

/-- Calls the hash at each listed point, adds the answers, and applies `g` to the sum. -/
def total (g : Seed → O) : List (Dig × W1) → Seed → Prog3 L O
  | [], s => .ret (g s)
  | x :: xs, s => .hash x fun a => total g xs (s + a)

theorem total_spec {O' : Type} (g : Seed → O) (f : O → O') (H T) : ∀ (xs : List (Dig × W1)) (s : Seed),
    (total (L := L) g xs s).eval H T = g (s + (xs.map H).sum) ∧ (total (L := L) g xs s).reads H T = [] ∧
      asked H ((total (L := L) g xs s).fix T f) = xs
  | [], s => ⟨by simp only [total, Alg3.eval, List.map_nil, List.sum_nil, add_zero], rfl, rfl⟩
  | x :: xs, s => by
    obtain ⟨h1, h2, h3⟩ := total_spec g f H T xs (s + H x)
    exact ⟨by simp only [total, Alg3.eval, h1, List.map_cons, List.sum_cons, add_assoc], h2, congrArg (x :: ·) h3⟩

/-- A value `w₁` as `k` dropped bits and `r` sent bits. -/
def cut (h : k + r = 6144) : W1 ≃ (Fin k → Bool) × (Fin r → Bool) := Fintype.equivOfCardEq (by
  have h1 : Fintype.card W1 = 2 ^ 6144 := by exact_mod_cast card_W1
  rw [h1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    ← pow_add, h])

/-- The sent bits and the sum, as a string. -/
def pack (N r : ℕ) : (Fin N → Fin r → Bool) × Seed ≃ (Fin (r * N + 384) → Bool) := Fintype.equivOfCardEq (by
  have h2 : Fintype.card Seed = 2 ^ 384 := by exact_mod_cast card_Seed
  rw [Fintype.card_prod, h2, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add])
def encD (q : (Fin N → Fin r → Bool) × Seed) : List Bool := List.ofFn (pack N r q)
theorem encD_injective : Injective (encD (N := N) (r := r)) := fun _ _ h => (pack N r).injective (List.ofFn_injective h)
theorem encD_length (q : (Fin N → Fin r → Bool) × Seed) : (encD q).length = r * N + 384 := List.length_ofFn

variable (h : k + r = 6144)
/-- All points that fit the sent bits. -/
def fits (mu : Fin N → Dig) (sent : Fin N → Fin r → Bool) : Finset (Dig × W1) :=
  univ.image fun x : Fin N × (Fin k → Bool) => (mu x.1, (cut h).symm (x.2, sent x.1))

theorem fits_length (mu : Fin N → Dig) (sent) : (fits h mu sent).toList.length ≤ 2 ^ k * N := by
  rw [length_toList]
  exact card_image_le.trans (by simp [mul_comm])

def sendD (p : (Fin N → Pub) × (Fin N → Dig)) (σ : Fin N → Option Signature) : Prog3 L (List Bool) :=
  if e : ∃ s : Fin N → Signature, σ = fun j => some (s j) then
    total (fun t => encD (fun j => (cut h (point (p.1 j) (e.choose j))).2, t))
      (fits h p.2 fun j => (cut h (point (p.1 j) (e.choose j))).2).toList 0
  else .ret []
def receiveD (mu : Fin N → Dig) (a : List Bool) : Prog3 L Bool :=
  if e : ∃ q : (Fin N → Fin r → Bool) × Seed, encD q = a then
    total (fun t => decide (t = e.choose.2)) (fits h mu e.choose.1).toList 0
  else .ret false

theorem calls_D (p : (Fin N → Pub) × (Fin N → Dig)) (σ a H T) :
    (sendD (L := L) h p σ).reads H T = [] ∧ (asked H ((sendD (L := L) h p σ).fix T id)).length ≤ 2 ^ k * N ∧
    ((sendD (L := L) h p σ).eval H T).length ≤ r * N + 384 ∧
    (receiveD (L := L) h p.2 a).reads H T = [] ∧ (asked H ((receiveD (L := L) h p.2 a).fix T id)).length ≤ 2 ^ k * N := by
  unfold sendD receiveD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs
  any_goals first | rfl | exact Nat.zero_le _ | exact (total_spec _ id H T _ _).2.1
  · rw [(total_spec _ id H T _ _).2.2]; exact fits_length ..
  · rw [(total_spec _ id H T _ _).1, encD_length]
  · rw [(total_spec _ id H T _ _).2.2]; exact fits_length ..

/-- The verifier on `H` accepts what the aggregator made on `H'` exactly if all signed and the two sums agree. -/
theorem receive_sendD (p : (Fin N → Pub) × (Fin N → Dig)) (σ : Fin N → Option Signature) (H H' T) :
    (receiveD (L := L) h p.2 ((sendD (L := L) h p σ).eval H' T)).eval H T = true ↔ ∃ s : Fin N → Signature,
      (σ = fun j => some (s j)) ∧ ∑ x ∈ fits h p.2 fun j => (cut h (point (p.1 j) (s j))).2, H x =
        ∑ x ∈ fits h p.2 fun j => (cut h (point (p.1 j) (s j))).2, H' x := by
  by_cases e : ∃ s : Fin N → Signature, σ = fun j => some (s j)
  · have one : ∀ s, (σ = fun j => some (s j)) → s = e.choose := fun s hs =>
      funext fun j => Option.some.inj ((congrFun hs j).symm.trans (congrFun e.choose_spec j))
    rw [sendD, dif_pos e, (total_spec _ id H' T _ _).1]
    generalize hq : ((fun j => (cut h (point (p.1 j) (e.choose j))).2, _) : (Fin N → Fin r → Bool) × Seed) = q
    have e' : ∃ q', encD q' = encD q := ⟨q, rfl⟩
    rw [receiveD, dif_pos e', encD_injective e'.choose_spec, (total_spec _ id H T _ _).1, decide_eq_true_eq, ← hq]
    simp only [zero_add, Finset.sum_map_toList]
    exact ⟨fun g => ⟨_, e.choose_spec, g⟩, fun ⟨s, hs, g⟩ => one s hs ▸ g⟩
  · rw [sendD, dif_neg e, show (Alg3.ret [] : Prog3 L (List Bool)).eval H' T = [] from rfl, receiveD,
      dif_neg fun ⟨q, g⟩ => by simpa [encD_length] using congrArg List.length g]
    exact ⟨fun g => by simp [Alg3.eval] at g, fun ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ e⟩

variable [Fintype M] (msg : Fin N → M)
/-- Drop `k` bits of each `w₁`, and hash all candidates. -/
def dropping (L : ℕ) : Design M N L where
  Ω := World N M × Unit
  St := (Fin N → Pub) × (Fin N → Dig)
  Pub := (Fin N → Pub) × (Fin N → Dig)
  R := Unit
  key ω := ω.1.key
  stored _ _ := 0
  digest ω := ω.1.digest
  msg _ := msg
  setup ω := .ret (fun j => (ω.1.key j).pub, fun j => ω.1.digest j (msg j))
  shown := id
  agg p _ σ := sendD h p σ
  ver st a := receiveD h st.2 a
  named _ _ := univ

theorem stockD : Stock (dropping h msg L) (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- What set-up hands out. -/
def listed (z : Coins (dropping h msg L).scheme.Ω (Dig × W1) Seed (dropping h msg L).scheme.R Nonce Rho N L) :
    (Fin N → Pub) × (Fin N → Dig) := (fun j => (z.ω.1.1.key j).pub, fun j => z.ω.1.1.digest j (msg j))

theorem verD (z : Coins (dropping h msg L).scheme.Ω (Dig × W1) Seed (dropping h msg L).scheme.R Nonce Rho N L) (σ H') :
    ((dropping h msg L).scheme.ver ((dropping h msg L).scheme.st z) (((dropping h msg L).scheme.agg
      ((dropping h msg L).scheme.shown ((dropping h msg L).scheme.st z)) z.r σ).run H')).run z.H =
    (receiveD (L := L) h (listed h msg z).2 ((sendD (L := L) h (listed h msg z) σ).eval H' z.ω.2)).eval z.H z.ω.2 :=
  (Alg3.run_fix z.H z.ω.2 id _).trans (congrArg (fun a => (receiveD (L := L) h (listed h msg z).2 a).eval z.H z.ω.2)
    (Alg3.run_fix H' z.ω.2 id _))

theorem succeedsD (z : Coins (dropping h msg L).scheme.Ω (Dig × W1) Seed (dropping h msg L).scheme.R Nonce Rho N L)
    (ha : ∀ j, ((dropping h msg L).scheme.sigs signer z j).isSome) :
    (dropping h msg L).scheme.Succeeds signer N (2 * (2 ^ k * N)) (2 ^ k * N) (r * N + 384) z := by
  choose s hs using fun j => Option.isSome_iff_exists.1 (ha j)
  obtain ⟨-, c1, c2, -, c3⟩ := calls_D (L := L) h (listed h msg z) ((dropping h msg L).scheme.sigs signer z)
    ((dropping h msg L).scheme.out z ((dropping h msg L).scheme.sigs signer z)) z.H z.ω.2
  refine ⟨⟨fun j _ => ha j, (verD h msg z _ z.H).trans ((receive_sendD ..).2 ⟨s, funext hs, rfl⟩)⟩, ?_, c3,
    (congrArg List.length (Alg3.run_fix z.H z.ω.2 id _)).trans_le c2, (card_fin N).ge⟩
  rw [two_mul]
  exact List.length_append.trans_le (add_le_add c1 c3)

omit [Fintype M] in
theorem eq_of_sum_update {X A : Type} [AddCommGroup A] {_ : DecidableEq X} {S : Finset X} {x : X} (hx : x ∈ S) {H : X → A}
    {c : A} (e : ∑ y ∈ S, H y = ∑ y ∈ S, update H x c y) : H x = c := by
  rw [sum_update_of_mem hx, ← add_sum_erase _ _ hx, sdiff_singleton_eq_erase] at e
  exact add_right_cancel e

theorem sameD (pick : Rho → M) (j : Fin N)
    (z : Coins (dropping h msg L).scheme.Ω (Dig × W1) Seed (dropping h msg L).scheme.R Nonce Rho N L) (hz : (dropping h msg L).scheme.Framed signer pick j z) :
    Same (dropping h msg L).scheme pick j z := by
  obtain ⟨s, h1, -, h3, -⟩ := hz
  obtain ⟨s', e, hsum⟩ := (receive_sendD ..).1 ((verD h msg z _ _).symm.trans h3)
  have ej : s' j = s := by have := congrFun e j; rw [update_self] at this; exact (Option.some.inj this).symm
  have mem : ((listed h msg z).2 j, point ((listed h msg z).1 j) s) ∈
      fits h (listed h msg z).2 fun j => (cut h (point ((listed h msg z).1 j) (s' j))).2 :=
    mem_image.2 ⟨(j, (cut h (point ((listed h msg z).1 j) s)).1), mem_univ _, by simp only [ej, Prod.mk.eta,
      Equiv.symm_apply_apply]⟩
  rw [signer_point, signer_pub, signer_hash] at hsum
  exact ⟨s, h1, eq_of_sum_update mem hsum⟩

/-- **Witness.** For `N ≤ 2^40` and `k ≤ 128`, the premises of `Size65` hold with `p ≥ 1/2`, `QV = 2^k N` and `(6144 - k) N + 384` bits. -/
theorem dropping_meets (hN : N ≤ 2 ^ 40) (hk : k ≤ 128) {pick : Rho → M} (hp : Injective pick) :
    Stock (dropping h msg 13107) (Equiv.refl _) ∧ (dropping h msg 13107).Reads 0 ∧
      (dropping h msg 13107).Sound signer pick N (2 * (2 ^ k * N)) (2 ^ k * N) (r * N + 384) (N / 2 ^ 53) (1 / 2 ^ 170) ∧
      (1 : ℝ) / 2 ≤ 1 - N / 2 ^ 53 - N * (1 / 2 ^ 170 + 1 / 2 ^ 54) -
        N * (N + 3) * (N + (2 * (2 ^ k * N) : ℕ) + (0 : ℕ)) / 2 ^ 255 := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  let A := dropping h msg 13107
  have hs : Stock A (Equiv.refl _) := stockD h msg
  have hh : Holds A.scheme (world A (Equiv.refl _)) :=
    ⟨fun ω => hs.key ω.1, fun ω => hs.digest ω.1, fun ω ω' => hs.msg ω.1 ω'.1⟩
  refine ⟨hs, fun ω T H H' r σ => ?_, ⟨(all_sign _ _ hs hN).trans (Pr_mono fun p hp => succeedsD h msg _ hp), fun j => ?_⟩, ?_⟩
  · let p : (Fin N → Pub) × (Fin N → Dig) := (fun j => (ω.1.key j).pub, fun j => ω.1.digest j (msg j))
    show ((sendD (L := 13107) h p σ).reads H' T ++
      (receiveD (L := 13107) h p.2 ((sendD (L := 13107) h p σ).eval H' T)).reads H T).length ≤ 0
    rw [(calls_D h p σ [] H' T).1, (calls_D h p σ _ H T).2.2.2.1]
    rfl
  · have t := A.transfer (fun z => update (A.scheme.mu z.ω) j (A.digest z.ω.1 j (pick z.f))) (fun _ _ _ => rfl)
      (fun z => ¬ Same A.scheme pick j z) (fun _ => []) (Q := 0) (fun _ => le_rfl) fun _ _ _ h => h
    rw [Pr_not, Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
    have a := hh.Pr_same (L := 13107) hp j
    have b : (N : ℝ) * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 175 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul n1 n1 n0 (by positivity)) (by positivity)).trans (by norm_num)
    refine (Pr_mono fun p hp => sameD h msg pick j _ hp).trans ?_
    have c : (1 : ℝ) / 2 ^ 255 + 1 / 2 ^ 384 + 1 / 2 ^ 175 ≤ 1 / 2 ^ 170 := by norm_num
    exact le_trans (by linarith) c
  · have k1 : (2 : ℝ) ^ k ≤ 2 ^ 128 := pow_le_pow_right₀ (by norm_num) hk
    have k2 : (2 : ℝ) ^ k * N ≤ 2 ^ 128 * 2 ^ 40 := mul_le_mul k1 n1 n0 (by positivity)
    have a : (N : ℝ) * (N + 3) * (N + (2 * (2 ^ k * N) : ℕ) + (0 : ℕ)) ≤ 2 ^ 40 * 2 ^ 41 * 2 ^ 170 := by
      push_cast
      exact mul_le_mul (mul_le_mul n1 (by linarith) (by positivity) (by positivity)) (by linarith) (by positivity)
        (by positivity)
    have b := div_le_div_of_nonneg_right a (show (0 : ℝ) ≤ 2 ^ 255 by positivity)
    have c := mul_le_mul_of_nonneg_right n1 (show (0 : ℝ) ≤ 1 / 2 ^ 170 + 1 / 2 ^ 54 by positivity)
    have d := div_le_div_of_nonneg_right n1 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    refine le_trans ?_ (sub_le_sub (sub_le_sub (sub_le_sub_left d 1) c) b)
    norm_num
end LowerBounds.Aggregate.MLDSA
