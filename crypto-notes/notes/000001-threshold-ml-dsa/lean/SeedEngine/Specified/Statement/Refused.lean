import SeedEngine.Specified.Statement.CipherSized

/-! # The engine as specified: the price of refused strings

`PriceAtSize` asks that refused strings cost at most `2⁻¹²⁹` in all, which on the spare strings modulo 1021 caps the calls that read (`Counters.Spares`). The claims here
carry the price of refused strings as a term. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common
open SeedEngine.Setting (Counts)
open Setup.Setting (Serves Wire Hedging Derive reorder hedged unhedged freshOpens freshSimulator wiredTerms)
open Streaming Dealing

/-- **Refused strings are one term of the price.** -/
def PriceSplits : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (X : E.Profile) (z : Sizes) (N : Counts) (p m : ℕ),
  price Y X z N p m = price Y X { z with δ := 0 } N p m + E.perStep * m * z.δ

/-- **The price at the sizes of the specification, for any `δ`.** The premises are those of `PriceAtSize` but the one on refused strings. -/
def PriceRefused : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (X : E.Profile) (l : ℕ), (E.Sized l ∨ E.Paired l) → E.Rings l X.rowed →
  ∀ (z : Sizes) (N : Counts) (p m : ℕ), z.k = q ^ 11 → z.link ≤ 1 → z.apart ≤ 1 → z.most ≤ 3 → z.η ≤ 1 / 2 ^ 260 →
  Counts.Capped { N with hashes := N.hashes + p + N.steps } X → m ≤ 2 ^ 128 →
  Fintype.card Y.Fresh = 2 ^ 512 → Y.first.keys ≤ 2 → Fintype.card E.Sets ≤ 2 ^ 31 →
  price Y X z N p m < 1 / 2 ^ 120 + 1 / 2 ^ 128 + E.perStep * m * z.δ

/-- **Both set-ups for any price.** At the sizes and caps of `WholeAtSize`, a price under `c` gives a bound under `c + 2⁻¹²⁴` beside the terms of solvers and the price
of counter mode, with `2⁻¹⁶⁹` more for each run on a KEM. -/
def WholeAtPrice : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting), P.Ok →
  ∀ (T : Serves E S.short P) (X : E.Profile) (M C z), Premises S X M C z → (∀ U ∈ C, E.corrupt ⊆ U.1) →
  ∀ (I : Intake E) (L : Form S P) (N : Counts) (p m n : ℕ) (c : ℝ), price Y X z N p m < c →
  Fintype.card P.K = 2 ^ 256 → Fintype.card P.Dg = 2 ^ 512 →
  (∀ (W : P.Wiring) (D : Hedging W) (A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop),
    Fintype.card P.Id ≤ 2 ^ 64 → Fintype.card P.H ≤ 32 → W.κ.failure ≤ 1 / 2 ^ 174 → Fintype.card D.Fresh = 2 ^ 512 →
    Counted A N p m → A.Calls (Top.mark Act.brings) n →
    A.Calls (fun | .inl (.inl (.inl (.hash _))) | .inl (.inl (.inr _)) => true | _ => false) (2 ^ 128) →
    let A' := (above T X I L.fn A).via (reorder D)
    hedged D A' < goal T X I L.fn (freshOpens D) (freshSimulator D) C M A + wiredTerms (unhedged D A') +
      |L.terms T X I (freshOpens D) (freshSimulator D) C A n| + L.squares C n + (c + 1 / 2 ^ 124) + Fintype.card P.Id / 2 ^ 169) ∧
  ∀ (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop), Fintype.card D.Fresh = 2 ^ 512 → Counted A N p m →
    A.Calls (Top.mark Act.brings) n → A.Calls (fun | .inl (.inl c) => c.deals | _ => false) (2 ^ 64) →
    A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) (2 ^ 128) →
    let A' := above T X I L.fn A
    dealtFresh D A' < goal T X I L.fn Post.opens (dealtSimulator D) C M A + dealtTerms D A' (2 ^ 64) +
      |L.terms T X I Post.opens (dealtSimulator D) C A n| + L.squares C n + (c + 1 / 2 ^ 124)

/-- **The same with prices by program,** at the sizes and caps of `SizeAtSize`. -/
def SizeAtPrice : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting), P.Ok →
  ∀ (T : Serves E S.short P) (X : E.Profile) (M C z), Premises S X M C z → (∀ U ∈ C, E.corrupt ⊆ U.1) →
  ∀ (I : Intake E) (L : Form S P) (N : L.Rules) (β : E.Program → ℝ) (γ : S.Other → ℝ), L.SparesFor X N β γ →
  ∀ (K : Counts) (p m o : ℕ) (V V' c : ℝ), 0 ≤ V + V' → price Y X z K p m < c → #C ≤ 2 →
  ∑ k, Y.first.count k ≤ 2 ^ 24 → (∀ l, ∑ k, (S.reach l).count k ≤ 2 ^ 24) → K.calls E + p ≤ 2 ^ 128 → K.salts ≤ 2 ^ 128 → m ≤ 2 ^ 128 →
  Fintype.card E.Sets ≤ 2 ^ 31 → Fintype.card E.Dg = 2 ^ 512 → Fintype.card P.K = 2 ^ 256 → Fintype.card P.Dg = 2 ^ 512 →
  (∀ (W : P.Wiring) (D : Hedging W) (A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop),
    Fintype.card P.Id ≤ 2 ^ 64 → Fintype.card P.H ≤ 32 → W.κ.failure ≤ 1 / 2 ^ 174 → Fintype.card D.Fresh = 2 ^ 512 →
    Counted A K p m → L.BringsFor X C N β γ A K.names o V V' →
    A.Calls (fun | .inl (.inl (.inl (.hash _))) | .inl (.inl (.inr _)) => true | _ => false) (2 ^ 128) →
    let A' := (above T X I L.fn A).via (reorder D)
    hedged D A' < goal T X I L.fn (freshOpens D) (freshSimulator D) C M A + wiredTerms (unhedged D A') +
      |L.sizedTerms T X I (freshOpens D) (freshSimulator D) C N A (K.names + o)| + 2 * (V + V') + (c + 1 / 2 ^ 124) +
      Fintype.card P.Id / 2 ^ 169) ∧
  ∀ (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop), Fintype.card D.Fresh = 2 ^ 512 → Counted A K p m →
    L.BringsFor X C N β γ A K.names o V V' → A.Calls (fun | .inl (.inl c) => c.deals | _ => false) (2 ^ 64) →
    A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) (2 ^ 128) →
    let A' := above T X I L.fn A
    dealtFresh D A' < goal T X I L.fn Post.opens (dealtSimulator D) C M A + dealtTerms D A' (2 ^ 64) +
      |L.sizedTerms T X I Post.opens (dealtSimulator D) C N A (K.names + o)| + 2 * (V + V') + (c + 1 / 2 ^ 124)

/-- The bound of `SparedTimed` for `a` values modulo 1021 and `b` values modulo `q`, each with 32 spares. -/
def refusedAbove (a b : ℕ) : ℝ := a * (1 - (1021 : ℝ) / 2 ^ 10) ^ 33 + b * (1 - (q : ℝ) / 2 ^ 23) ^ 33

/-- **Figures at the counts of `code/yedoma/runs/streams.txt`,** for batches of 64 among nine holders (`f = 4`, one slot) and among 25 (`f = 8`, nine slots), where a call has at
most 361 and 19,593 reads. At `2¹²⁸` calls that read, the figure of `PriceRefused` and `WholeAtPrice` is under `2⁻¹¹⁹` and `2⁻¹¹⁷`, with room for `2⁻¹³¹` more. This is
arithmetic, and no instance has these counts. They hold the values that the code reads, while `δ` in `Premises` covers all entries of the type of a stream, used or not. -/
def RefusedFigures : Prop := ∀ x ∈ [(361, 287118, 482919, 119), (19593, 291608, 485079, 117)], ∀ s ≤ x.1, ∀ δ ≤ refusedAbove x.2.1 x.2.2.1,
  1 / 2 ^ 120 + 1 / 2 ^ 128 + (s : ℕ) * 2 ^ 128 * δ + 1 / 2 ^ 124 + 1 / 2 ^ 131 < 1 / 2 ^ x.2.2.2

end SeedEngine.Specified
