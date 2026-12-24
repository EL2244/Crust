import LowerBounds.Aggregate.Witness.Tight
import LowerBounds.Aggregate.Witness.Tie
import LowerBounds.Trapdoor.Mldsa.Proof.Signer
/-! # The plain list lies in the class, and two controls

`plain` sends each signature in the standard's 3,309 bytes, and its verifier runs the stock tests on each. It meets all
premises of `Size65`, so the class holds a scheme whose acceptance gives a valid signature of each signer. The bits of
the list are laid out by any bijection, and set-up hands the digests to the verifier.
`idle` makes one call for each signer at a fixed point and accepts the empty string: it meets all premises but the one on
framing, and the bound fails by length. By `points_meets`, the constant 6,140 cannot be raised to 6,145. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Finset Common LowerBounds.Oracle
open LowerBounds.Trapdoor.Mldsa (Str spelled)
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 27000
variable {N L : ℕ} {M : Type}

/-- The tests of the stock verifier that call no hash: the norm of `z` and the count of hints. -/
def Signature.Short (σ : Signature) : Prop := Common.size (centred σ.z) < 524288 - 196 ∧ weight σ.h ≤ 55
/-- The standard's encoding of a signature, and the signature that 3,309 bytes spell. -/
def write (σ : Signature) : Str 3309 := Trapdoor.Mldsa.bytes σ.toSig
def read (b : Str 3309) : Signature := ⟨fun i => (spelled b).ct.getD i 0, (spelled b).z, (spelled b).h⟩

theorem spelled_write {σ : Signature} (h : σ.Short) : spelled (write σ) = σ.toSig := by
  have v : Fips204.Derived.Valid σ.toSig := And.intro List.length_ofFn h
  have l := (Fips204.Derived.decode_of_valid v).1
  have : List.ofFn (write σ) = Fips204.encodeSig σ.toSig := List.ext_getElem (by rw [List.length_ofFn, l]) fun i h1 h2 => by
    rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h2
  rw [spelled, this, Fips204.Derived.decode_encode v]

theorem read_write {σ : Signature} (h : σ.Short) : read (write σ) = σ := by
  unfold read
  rw [spelled_write h]
  obtain ⟨c, z, g⟩ := σ
  simp only [Signature.toSig, Signature.mk.injEq, and_true]
  funext i
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

theorem short_of_sign {k : Key} {h : W1 → Seed} {ys : Fin L → Nonce} {s : Signature} (e : signer.sign k h ys = some s) :
    s.Short := by
  obtain ⟨i, a, -⟩ := signer.sign_some e
  have a' : respond k (ys i) (h (commit k (ys i))) = some s := by simpa only [Signer.attempt, signer] using a
  unfold respond at a'
  dsimp only at a'
  obtain ⟨c, a'⟩ := Option.ite_none_right_eq_some.1 a'
  rw [← Option.some.inj a']
  unfold Signature.Short
  dsimp only
  exact And.intro (And.left c) (And.right (And.right (And.right c)))

/-- Calls the hash at each listed point and compares the answer with the listed value. -/
def each : List ((Dig × W1) × Seed) → Prog3 L Bool
  | [] => .ret true
  | x :: xs => .hash x.1 fun a => if a = x.2 then each xs else .ret false

theorem each_spec (H T) : ∀ xs : List ((Dig × W1) × Seed),
    ((each (L := L) xs).eval H T = true ↔ ∀ x ∈ xs, H x.1 = x.2) ∧ (each (L := L) xs).reads H T = [] ∧
      (asked H ((each (L := L) xs).fix T id)).length ≤ xs.length
  | [] => ⟨by simp [each, Alg3.eval], rfl, le_rfl⟩
  | x :: xs => by
    obtain ⟨h1, h2, h3⟩ := each_spec H T xs
    by_cases e : H x.1 = x.2
    · refine ⟨?_, ?_, ?_⟩
      · rw [List.forall_mem_cons, ← h1, and_iff_right e]; simp only [each, Alg3.eval, if_pos e]
      · simp only [each, Alg3.reads, if_pos e, h2]
      · simp only [each, Alg3.fix, asked, Tree.tr, if_pos e, List.length_map, List.length_cons] at h3 ⊢; omega
    · refine ⟨?_, ?_, ?_⟩
      · simp [each, Alg3.eval, e]
      · simp only [each, Alg3.reads, if_neg e]
      · simp [each, Alg3.fix, asked, Tree.tr, e]

def wire (N : ℕ) : (Fin N → Str 3309) ≃ (Fin (8 * 3309 * N) → Bool) := Fintype.equivOfCardEq (by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, mul_assoc])
def sendAll (σ : Fin N → Option Signature) : List Bool := List.ofFn (wire N fun j => (σ j).elim 0 write)
/-- The signatures that a string spells, if it has the length of a list and each of them decodes. -/
def readAll (a : List Bool) : Option (Fin N → Signature) :=
  if h : ∃ b, List.ofFn (wire N b) = a ∧ ∀ j, (spelled (b j)).ct.length = 48 then some fun j => read (h.choose j) else none
/-- The stock verifier on each signature. -/
def verifyAll (p : Fin N → Pub) (mu : Fin N → Dig) (a : List Bool) : Prog3 L Bool :=
  match readAll (N := N) a with
  | some s => if ∀ j, (s j).Short then each (List.ofFn fun j => ((mu j, point (p j) (s j)), (s j).ct)) else .ret false
  | none => .ret false

theorem readAll_sendAll {σ : Fin N → Option Signature} {s} (e : readAll (sendAll σ) = some s) :
    s = fun j => read ((σ j).elim 0 write) := by
  unfold readAll at e
  split_ifs at e with h
  rw [← Option.some.inj e, (wire N).injective (List.ofFn_injective h.choose_spec.1)]

theorem readAll_some {s : Fin N → Signature} (hs : ∀ j, (s j).Short) : readAll (sendAll fun j => some (s j)) = some s := by
  have h : ∃ b, List.ofFn (wire N b) = (sendAll fun j => some (s j)) ∧ ∀ j, (spelled (b j)).ct.length = 48 :=
    ⟨_, rfl, fun j => by rw [Option.elim_some, spelled_write (hs j)]; exact List.length_ofFn⟩
  have e : readAll (sendAll fun j => some (s j)) = some fun j => read (h.choose j) := dif_pos h
  exact e.trans (congrArg some ((readAll_sendAll e).trans (funext fun j => read_write (hs j))))

/-- **Acceptance gives valid signatures.** The verifier accepts exactly if the string spells signatures that pass the
three tests of the stock verifier. -/
theorem verifyAll_iff (p : Fin N → Pub) (mu : Fin N → Dig) (a : List Bool) (H T) :
    (verifyAll (L := L) p mu a).eval H T = true ↔ ∃ s, readAll a = some s ∧
      ∀ j, (s j).Short ∧ H (mu j, point (p j) (s j)) = (s j).ct := by
  unfold verifyAll
  cases readAll (N := N) a with
  | none => simp [Alg3.eval]
  | some s =>
    dsimp only
    split_ifs with h
    · rw [(each_spec H T _).1, List.forall_mem_ofFn_iff]
      exact ⟨fun g => ⟨s, rfl, fun j => ⟨h j, g j⟩⟩, fun ⟨_, e, g⟩ j => by cases e; exact (g j).2⟩
    · exact ⟨fun e => by simp [Alg3.eval] at e, fun ⟨_, e, g⟩ => by cases e; exact absurd (fun j => (g j).1) h⟩

theorem verifyAll_calls (p : Fin N → Pub) (mu : Fin N → Dig) (a : List Bool) (H T) :
    (verifyAll (L := L) p mu a).reads H T = [] ∧ (asked H ((verifyAll (L := L) p mu a).fix T id)).length ≤ N := by
  unfold verifyAll
  cases readAll (N := N) a with
  | none => exact ⟨rfl, Nat.zero_le _⟩
  | some s =>
    dsimp only
    split_ifs
    · exact ⟨(each_spec H T _).2.1, (each_spec H T _).2.2.trans List.length_ofFn.le⟩
    · exact ⟨rfl, Nat.zero_le _⟩

variable [Fintype M] (msg : Fin N → M)
/-- Send the signatures, and verify each. -/
def plain (L : ℕ) : Design M N L :=
  { points msg L with agg := fun _ _ σ => .ret (sendAll σ), ver := fun st a => verifyAll st.1 st.2 a }

theorem plain_stock : Stock (plain msg L) (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem plain_accepts (z : Coins (plain msg L).scheme.Ω (Dig × W1) Seed (plain msg L).scheme.R Nonce Rho N L)
    (h : ∀ j, ((plain msg L).scheme.sigs signer z j).isSome) : (plain msg L).scheme.Accepts signer z := by
  choose s hs using fun j => Option.isSome_iff_exists.1 (h j)
  refine ⟨fun j _ => h j, (Alg3.run_fix z.H z.ω.2 id _).trans ((verifyAll_iff (fun j => (z.ω.1.1.key j).pub)
    (fun j => z.ω.1.1.digest j (msg j)) (sendAll ((plain msg L).scheme.sigs signer z)) z.H z.ω.2).2
      ⟨s, ?_, fun j => ⟨short_of_sign (hs j), hash_at (hs j)⟩⟩)⟩
  rw [funext hs]
  exact readAll_some fun j => short_of_sign (hs j)

theorem plain_framed (pick : Rho → M) (j : Fin N) (z) (h : (plain msg L).scheme.Framed signer pick j z) :
    Alike msg pick j z := by
  obtain ⟨s, h1, -, h3, -⟩ := h
  obtain ⟨s', e, g⟩ := (verifyAll_iff (fun j => (z.ω.1.1.key j).pub) (fun j => z.ω.1.1.digest j (msg j))
    (sendAll (update ((plain msg L).scheme.sigs signer z) j (some s))) z.H z.ω.2).1 ((Alg3.run_fix z.H z.ω.2 id _).symm.trans h3)
  have g' := (g j).2
  rw [readAll_sendAll e] at g'
  dsimp only at g'
  rw [update_self, Option.elim_some, read_write (short_of_sign h1)] at g'
  exact ⟨s, h1, g'⟩

/-- Beside hedged signers too, the hash seldom answers alike under two digests. -/
theorem Pr_alike_hedged (hN : N ≤ 2 ^ 40) {pick : Rho → M} (hp : Injective pick) (j : Fin N) :
    (Pr fun p : Coins (points msg 13107).scheme.Ω (Dig × W1) Seed (points msg 13107).scheme.R Nonce Rho N 13107 ×
      (Fin N → Rho) => Alike msg pick j ((points msg 13107).derive p.1 p.2 (update ((points msg 13107).scheme.mu p.1.ω) j
        ((points msg 13107).digest p.1.ω.1 j (pick p.1.f))))) ≤ 1 / 2 ^ 170 := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have t := (points msg 13107).transfer
    (fun z => update ((points msg 13107).scheme.mu z.ω) j ((points msg 13107).digest z.ω.1 j (pick z.f)))
    (fun _ _ _ => rfl) (fun z => ¬ Alike msg pick j z) (fun _ => []) (Q := 0) (fun _ => le_rfl) fun _ _ _ h => h
  rw [Pr_not, Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
  have a := Pr_alike (L := 13107) msg hp j
  have b : (N : ℝ) * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 175 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul n1 n1 n0 (by positivity)) (by positivity)).trans (by norm_num)
  have c : (1 : ℝ) / 2 ^ 255 + 1 / 2 ^ 384 + 1 / 2 ^ 175 ≤ 1 / 2 ^ 170 := by norm_num
  exact le_trans (by linarith) c

/-- **Witness.** The list meets the premises of `Size65` with `p ≥ 1/2`, `QV = N` and 3,309 bytes a signer. -/
theorem plain_meets (hN : N ≤ 2 ^ 40) {pick : Rho → M} (hp : Injective pick) :
    Stock (plain msg 13107) (Equiv.refl _) ∧ (plain msg 13107).Reads 0 ∧
      (plain msg 13107).Sound signer pick N N N (8 * 3309 * N) (N / 2 ^ 53) (1 / 2 ^ 170) ∧
      (1 : ℝ) / 2 ≤ 1 - N / 2 ^ 53 - N * (1 / 2 ^ 170 + 1 / 2 ^ 54) - N * (N + 3) * (N + N + (0 : ℕ)) / 2 ^ 255 := by
  refine ⟨plain_stock msg, fun ω T H H' r σ => ?_, ⟨(all_sign _ _ (plain_stock msg) hN).trans (Pr_mono fun p hp =>
    ⟨plain_accepts msg _ hp, ?_, (verifyAll_calls ..).2, List.length_ofFn.le, (card_fin N).ge⟩), fun j => ?_⟩,
    (points_meets msg hN hp).2.2.2⟩
  · exact (congrArg List.length (verifyAll_calls ..).1).le
  · exact (List.length_append.trans (zero_add _)).trans_le (verifyAll_calls ..).2
  · exact (Pr_mono fun p hp => plain_framed msg pick j _ hp).trans (Pr_alike_hedged msg hN hp j)

/-- One call for each signer, at a point that no signature fixes, and then acceptance. -/
def calls : ℕ → Prog3 L Bool
  | 0 => .ret true
  | n + 1 => .hash (0, 0) fun _ => calls n
theorem calls_spec (H T) : ∀ n, (calls (L := L) n).eval H T = true ∧ (calls (L := L) n).reads H T = [] ∧
    (asked H ((calls (L := L) n).fix T id)).length = n
  | 0 => ⟨rfl, rfl, rfl⟩
  | n + 1 => ⟨(calls_spec H T n).1, (calls_spec H T n).2.1, congrArg (· + 1) (calls_spec H T n).2.2⟩
/-- Send nothing, make `N` idle calls and accept. -/
def idle (L : ℕ) : Design M N L := design L msg (fun _ _ => []) fun _ _ => calls N

/-- **Control.** Without the premise on framing, a verifier with one call a signer accepts the empty string, and the
bound on the length fails at each `p ≥ 1/8`. -/
theorem idle_fails (hN : N ≤ 2 ^ 40) (h0 : 0 < N) {p : ℝ} (hp : 1 / 8 ≤ p) :
    Stock (idle msg 13107) (Equiv.refl _) ∧ (idle msg 13107).Reads 0 ∧
      (1 - N / 2 ^ 53 ≤ Pr fun p : Coins (idle msg 13107).scheme.Ω (Dig × W1) Seed (idle msg 13107).scheme.R Nonce Rho N
        13107 × (Fin N → Rho) => (idle msg 13107).scheme.Succeeds signer N N N 0
          ((idle msg 13107).derive p.1 p.2 ((idle msg 13107).scheme.mu p.1.ω))) ∧
      ¬ Long N N 0 6140 p :=
  ⟨stock msg _ _, fun _ _ _ _ _ _ => (congrArg List.length (calls_spec _ _ N).2.1).le,
    (all_sign _ _ (stock msg _ _) hN).trans (Pr_mono fun _ hp =>
      ⟨(accepts_iff msg _ _ _).2 ⟨fun j _ => hp j, (calls_spec _ _ N).1⟩,
        ((List.length_append.trans (zero_add _)).trans (calls_spec _ _ N).2.2).le, (calls_spec _ _ N).2.2.le, le_rfl,
        (card_fin N).ge⟩),
    fun h => by have := bytes (k := 0) h h0 hp (by norm_num) (by omega); omega⟩

/-- **Control.** At 1,000 signers the scheme of `points_meets` is shorter than 6,145 bits a signer would allow, at each
`p ≥ 1/2`. -/
theorem not_6145 {p : ℝ} (hp : 1 / 2 ≤ p) : ¬ Long 1000 1000 (6144 * 1000 + 384) 6145 p := fun h => by
  have h2 : Real.logb 2 (1 / p) ≤ 1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), div_le_iff₀ (by positivity)]
    norm_num; linarith
  have h3 := h.2
  norm_num at h3
  rw [one_div, Real.logb_inv] at h2
  linarith
end LowerBounds.Aggregate.MLDSA
