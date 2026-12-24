import Adaptive.Tables.Statement.Weak
import Adaptive.Tables.Statement.Pick
/-! # Weak tests where few encapsulations may stand in a place

If at most b encapsulations may stand in a place, as when a secret counts only beside its own ciphertext, the search
terms of WOne and WBoth take the rate r in place of n μ. A query meets a uniform key for e only in a place where e may
stand. With true keys such places number at most b ν for each query, summed over e. Two more families of reductions for
each pass show that a uniform key changes this count little. They read one slot of a layer, or one classical call, and
one place.

Limits, beside those of Adaptive.Tables.Statement.Weak. The number n stays in B, which sums n advantages. If each is
priced at a search or more, B leads the bound once n c² passes 8 b ν, for the factor c on its root. So naming removes the second term of that size, and it gains
nothing for n ≤ 2 b. The term κ = n (n - 1)/|K|, twice the birthday bound on equal secrets, stays because the reductions
and tangled coins are those of WOne. At b = 1 equal secrets do no harm, and the named form of Theorem K1 in proofs/adaptive-quantum-kem.md has no such
term. The number n also stays in the failures and in equal ciphertexts (twins), whose chance can grow as n². -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Function
variable {K G α : Type} {RG : G → Type} {M : Box K}
namespace Box
/-- Place j of the call holds a string, and e may stand there. -/
def State.Names (e : M.E) (j : ℕ) (s : M.State) : M.Call G → Prop
  | .hash p x => ∃ i : Fin M.ν, i = j ∧ (∃ k, p i = .str k) ∧ M.may s.pub x i e
  | _ => False
/-- At most b encapsulations may stand in a place, for all public data with distinct ciphertexts. A name that is settled in
the run does not serve. A name that is a short hash of the ciphertext gives b = 1 only if e may stand where its hash is
unique among the public data, and collisions of names are then charged apart. -/
def Few (M : Box K) (b : ℕ) : Prop := ∀ pub, Distinct pub → ∀ x j, {e | M.may pub x j e}.ncard ≤ b
variable [Fintype K] [Nonempty K] (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X)
/-- The reduction that plays the game of wsolver up to a uniform query among N, and outputs it. It gives up on tangled
coins. -/
def namer (A : M.Player RG α) (e : M.E) (quantum : Bool) (N : ℕ) (w : ℝ) :
    Attacker (M.EK × M.CT × K) ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two (Two RG fun _ => Option K) fun _ => M.Y)
      (Option (Set (M.Call G) × M.State)) :=
  ⟨A.S, A.start, fun i => .draw (unif M.Coins) fun z => let s := plant e i z
    if s.Tangled then .ret none else .draw (unif (Fin (N - 1 + 1))) fun n =>
    pick (host pt (fun b c s => if b = M.dest e then .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K))
        else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      quantum strings hiddenCall (fun s c => hiddenCall s c ∨ exposes e s c) w (A.tree s.pub) s n⟩
variable (E : Env G RG) (A : M.Player RG α)
/-- Its advantage against the KEM, when it accepts if a uniform place of that query holds a string and e may stand there. -/
def nadvantage (e : M.E) (quantum : Bool) (N : ℕ) (w : ℝ) : ℝ := (M.kem G RG).cca E fun i =>
  .draw (unif (Fin (M.ν - 1 + 1))) fun j =>
    Weak.Shows (State.Names e j) <$> aside (fun _ => unif M.Y) ((namer pt A e quantum N w).shadow i)
/-- B bounds the sum of the sizes of the advantages in both families at the pass w. -/
def Reads (q h : ℕ) (w B : ℝ) : Prop := ∑ e, |nadvantage pt E A e true q w| ≤ B ∧ ∑ e, |nadvantage pt E A e false h w| ≤ B
/-- A bound on the weight with which one query meets the uniform keys, summed over all encapsulations. -/
def rate (q d h μ β : ℝ) : ℝ := μ * β / (1 - (8 * d * q + h) * μ)
end Box
open Box

/-- The reductions have the player's slots and layers, one call for each query, and at most one call for each classical
call. -/
def NCounts : Prop := Box.Each fun _ _ A a q d _ => ∀ pt e quantum N w, 0 ≤ w → w ≤ 1 →
  (namer pt A e quantum N w).Meets (fun _ => false) (Law.Plain (Sum.elim (Sum.elim a fun _ => false) fun _ => true) · 1) q d 0 ∧
  ∀ m, (∀ i, Law.Calls (fun _ => true) (A.tree i).skel m) → ∀ i, Law.Calls (fun _ => true) ((namer pt A e quantum N w).tree i).skel m
/-- WOne with r in place of n μ. B' bounds the reading families and enters r alone. There are 3 J + 6 families. -/
def NOne : Prop := Box.Each fun {K _ α _ _ _} M E A _ q d h => ∀ (b : ℕ) (s : ℝ) (J : ℕ) (B B' : ℝ) P, 0 < s → M.Few b →
  Walks symbols E A s J B → AtCalls symbols E A B → (Passes s J fun y => Reads symbols E A q h (Real.tanh y) B') →
  Reads symbols E A q h 1 B' →
  let n : ℝ := Fintype.card M.E; let μ : ℝ := M.ν / Fintype.card K; let κ := n * (n - 1) / Fintype.card K
  let r := rate q d h μ (2 * (b + B') + κ); (8 * d * q + h) * μ < 1 →
  let p₀ := Weak.event (game State.entry α) E () A hiddenCall (fun _ _ => False) 0 P
  chance State.point E A P ≤ (√p₀ + reach s J d (B + κ) (q * r)) ^ 2 + B + κ + (√(h * r) + 2 * √(d * q * r)) ^ 2 +
    n * M.fails + M.twins
/-- WBoth with r in place of n μ, by 6 J + 9 families. -/
def NBoth : Prop := Box.Each fun {K _ _ _ _ _} M E A _ q d h => ∀ (b : ℕ) (s : ℝ) (J : ℕ) (B B' : ℝ) P, 0 < s → M.Few b →
  Walks symbols E A s J B → Walks State.entry E A s J B → AtCalls State.entry E A B →
  (Passes s J fun y => Reads symbols E A q h (Real.tanh y) B' ∧ Reads State.entry E A q h (Real.tanh y) B') →
  Reads State.entry E A q h 1 B' →
  let n : ℝ := Fintype.card M.E; let μ : ℝ := M.ν / Fintype.card K; let κ := n * (n - 1) / Fintype.card K
  let r := rate q d h μ (2 * (b + B') + κ); (8 * d * q + h) * μ < 1 →
  let x := reach s J d (B + κ) (q * r); let ε := B + κ + h * r + n * M.fails + M.twins
  let p := chance State.point E A P; let p' := chance State.entry E A P
  √p ≤ √(p' + ε) + 2 * x ∧ √p' ≤ √(p + ε) + 2 * x ∧ |p - p'| ≤ 2 * x + ε
/-- At q = h = 2^128, d = 2^64, keys of 256 bits and b = ν = 1, with B' and κ at most 2^-10, the premise holds, r is near
2 μ, and the square 16 d q r of the walk's search term is under 2^-58. That is the square for e^(J s) ≤ sqrt d. The term
in B + κ needs far smaller values, as NWhole shows. -/
def NSizes : Prop := ∀ B' κ : ℝ, 0 ≤ B' → B' ≤ 1 / 2 ^ 10 → 0 ≤ κ → κ ≤ 1 / 2 ^ 10 →
  let r := rate (2 ^ 128) (2 ^ 64) (2 ^ 128) (1 / 2 ^ 256) (2 * (1 + B') + κ)
  (8 * 2 ^ 64 * 2 ^ 128 + 2 ^ 128 : ℝ) * (1 / 2 ^ 256) ≤ 1 / 2 ^ 60 ∧ r ≤ 2.01 / 2 ^ 256 ∧ 16 * 2 ^ 64 * 2 ^ 128 * r ≤ 1 / 2 ^ 58
/-- The whole walk at that setting, with J = 16 and e^s = 4. For q r ≤ 2.01/2^128 it is at most 21.6 sqrt (B + κ) + 2^-29. The
two terms meet near B + κ = 2^-67, and above that the advantages lead. -/
def NWhole : Prop := ∀ B W : ℝ, 0 ≤ W → W ≤ 2.01 / 2 ^ 128 → reach (Real.log 4) 16 (2 ^ 64) B W ≤ 21.6 * √B + 1 / 2 ^ 29
/-- If a secret counts only beside its own ciphertext, which the input holds for each place, then b = 1. -/
def Beside : Prop := ∀ (K : Type) (M : Box K) (ct : M.X → Fin M.ν → M.CT),
  (∀ pub x j e, M.may pub x j e → pub.2 e = ct x j) → M.Few 1
def NClaim : Prop := Beside ∧ NCounts ∧ NOne ∧ NBoth ∧ NSizes ∧ NWhole
end Adaptive.Tables
