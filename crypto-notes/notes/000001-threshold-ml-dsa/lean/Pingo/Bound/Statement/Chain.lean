import Pingo.Bound.Statement.Terms

/-! # Pingo: the chain of games

The file proofs/pingo.md bounds a forger's chance by a chain of games (Table 3). This file states the chain as bookkeeping. `Nested` says that
the costs of the table, as inequalities between numbers, nest to the theorem's term for one key. In `Chain` each game is an
abstract distribution of the verdict "the adversary wins and no abort has occurred", each hop is a named premise with the
costs that its game names in that file, and the claim is that the hops add up to the theorem's bound.

**Nothing here models the protocol, its adversary or a reduction.** So `Chain` is not a proof of unforgeability. It shows
that the printed bound follows from the printed costs. Six hops are written in the form in which a general theorem applies
to them (`Forms`). In each form a program stands for the adversary and for all that two games share, and it calls a host for
each draw in which they differ.

* `Masked` and `Sampled` (Games 5 and 6): bounds on the Rényi moments of single calls add along the run, if their totals are
  bounded on every path, by `Prices` and `Masks.SureTotal`. `Masks.Hop` shows that a run on real pieces has the form `Masked`.
* `Tilted` and `Scaled` (Lemmas 10 and 11): bounds on the masses of single calls multiply along the run, by `Moment` and
  `Glaze.Product`.
* `Looped` and `Capped` (Lemma 11): an abort at the first failed loop or at the 65th heavy draw is rare, by `Counts`. The loop in
  `Looped` is tied to its chance of failure only, which `Rounds` bounds.

That the games of proofs/pingo.md have these forms is a premise, as is each other hop. A form names some program and ties it to two
chances only, so as a premise it says no more about Pingo than a relation between these two numbers. A program with no call
meets each form if the first chance is at most the second and no total is negative, and one game in all places meets `Hops` if its chance is at most
`Adv_ST`, `R ≥ 1`, `η_K ≥ 1` and no term is negative. The content lies in the general theorems, which hold for all programs. Each
form ties its program to the two games by inequalities, which take in the free steps of the proof there: to drop an abort, to
draw late and to reorder draws. Hosts and draws are discrete here. Games 6 to 9 of that file keep real numbers behind
rotations and latents, which must be integrated out before these forms apply.

The costs of single lemmas, such as `2⁻²¹⁹`, `Q_h 2⁻⁴³⁹`, `Q_h 2⁻³⁸⁴`, `2⁻²⁴⁵`, `2⁻³⁵⁰` and `2⁻⁵⁷⁰`, are taken as printed. No claim here joins a hop to
the lemmas on seeds, the engine, the folding, the relation or the scores.

The advantages are numbers, taken as bounds over all `R` keys. Which problem each belongs to, and what its reduction costs,
is in section 6 of proofs/pingo.md and in sections 3 to 5 of proofs/pingo-keys.md. -/
noncomputable section
namespace Pingo.Bound
open Common Classical MeasureTheory Real
open Glaze (Run NearOne win)
open Glaze.Terms (bits es)
open Pingo.Scores (cutFactor)
open Pingo.Coin (eps)
open scoped ENNReal

/-! ## General theorems on runs -/
section General
variable {Q σ α : Type} {R : Q → Type}

/-- On each path of the program against the host `g` from the state `s`, the prices of its calls add up to at most `L`. The
price of a call reads the call and the state before it, so it is fixed by the past. -/
def Spends (g : (x : Q) → σ → PMF (R x × σ)) (price : Q → σ → ℝ) : Prog Q R α → σ → ℝ → Prop
  | .ret _, _, L => 0 ≤ L
  | .draw d k, s, L => ∀ b ∈ d.support, Spends g price (k b) s L
  | .ask x k, s, L => ∀ a ∈ (g x s).support, Spends g price (k a.1) a.2 (L - price x s)
end General

/-- **Totals of prices.** Totals add and scale, and a count of calls is a total. If the moment of order `a` of each call, first
host against second, is at most `e^{price}`, then a total of the prices meets the premise of `Masks.SureTotal`. -/
def Prices : Prop := ∀ (Q σ α : Type) (R : Q → Type) (g : (x : Q) → σ → PMF (R x × σ)) (A : Prog Q R α) (s : σ),
  (∀ (p p' : Q → σ → ℝ) (L L' c : ℝ), 0 ≤ c → Spends g p A s L → Spends g p' A s L' →
    Spends g (fun x s => p x s + c * p' x s) A s (L + c * L')) ∧
  (∀ (o : Q → Bool) (n : ℕ), Law.Calls o A n → Spends g (fun x _ => if o x then 1 else 0) A s n) ∧
  ∀ (g' : (x : Q) → σ → PMF (R x × σ)) (p : Q → σ → ℝ) (a L : ℝ),
    (∀ x s, renyi a (g x s) (g' x s) ≤ .ofReal (exp (p x s))) → Spends g p A s L → Masks.Moments a g g' A s L

/-- **The moment of one release (Lemma 9 (e), last step).** Let the density `Ξ` have mean one, lie within `2.01 e` of one and
have variance at most `1.001 e²`, for some `e ≤ ε`. Then its moment of order `2 ≤ α' ≤ 2²⁸` is at most `e^{0.51 α'² e²}`. -/
def Moment : Prop := ∀ (Y : Type) [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q] (Ξ : Y → ℝ) (a e : ℝ),
  Measurable Ξ → 2 ≤ a → a ≤ 2 ^ 28 → 0 ≤ e → e ≤ eps → NearOne Q Ξ e → ∫ y, Ξ y ^ a ∂Q ≤ exp (0.51 * a ^ 2 * e ^ 2)

/-- One program against a host that counts rare events. -/
structure Flags where
  (Q : Type) (R : Q → Type) (σ : Type)
  prog : Prog Q R Prop
  g : (x : Q) → σ → PMF (R x × σ)
  start : σ
  /-- The calls at which an event can occur. -/
  marks : Q → Bool
  /-- The number of events so far. -/
  count : σ → ℕ

namespace Flags
variable (F : Flags)

/-- The verdict and the last state. -/
def law : PMF (Prop × F.σ) := lawWith F.g F.prog F.start
/-- The verdict. -/
def free : PMF Prop := F.law.map Prod.fst
/-- The verdict, with an abort at the event number `k`. -/
def capped (k : ℕ) : PMF Prop := F.law.map fun a => a.1 ∧ F.count a.2 < k
/-- The program makes at most `n` marked calls. The count starts at zero, and only a marked call raises it, by one at most. -/
def Steps (n : ℕ) : Prop := Law.Calls F.marks F.prog n ∧ F.count F.start = 0 ∧
  ∀ x s, ∀ a ∈ (F.g x s).support, F.count a.2 ≤ F.count s + (F.marks x).toNat
/-- The chance that the call `x` raises the count in the state `s`. -/
def rises (x : F.Q) (s : F.σ) : ℝ≥0∞ := (F.g x s).toOuterMeasure {a | F.count s < F.count a.2}
end Flags

/-- **Many rare events.** Among `n` adaptive calls, `k` events of chance at most `p` each occur with chance at most
`(n choose k) p^k`. -/
def Counts : Prop := ∀ (F : Flags) (n k : ℕ) (p : ℝ≥0∞), F.Steps n → (∀ x s, F.rises x s ≤ p) →
  F.law.toOuterMeasure {a | k ≤ F.count a.2} ≤ n.choose k * p ^ k

/-- **A loop with a bound on its rounds.** If a round goes on with chance at most `p` in each state of the host, then `n`
rounds all go on with chance at most `p^n`. -/
def Rounds : Prop := ∀ (Q σ α : Type) (R : Q → Type) (g : (x : Q) → σ → PMF (R x × σ)) (round : Prog Q R (Option α))
  (p : ℝ≥0∞) (n : ℕ) (s : σ), (∀ s, (lawWith g round s).toOuterMeasure {a | a.1 = none} ≤ p) →
  (lawWith g (firstSome round n) s).toOuterMeasure {a | a.1 = none} ≤ p ^ n

/-- `2⁻¹⁰ (1 - 1/q)¹⁵³⁶ / e_s`, the least chance that a round of the pick loop stops. -/
def stops : ℝ := bits 10 * (1 - 1 / (q : ℝ)) ^ 1536 / es

/-- The bound of `Rounds` on the chance that `2¹⁸` rounds of the pick loop all go on. -/
def loopFails : ℝ := (1 - stops) ^ 2 ^ 18

/-- The number `p` is at most the chance that some loop of `2¹⁸` rounds fails, in which each round stops with chance `stops` or
more. -/
def LoopFails (p : ℝ≥0∞) : Prop := ∃ (Q σ α : Type) (R : Q → Type) (g : (x : Q) → σ → PMF (R x × σ))
  (round : Prog Q R (Option α)) (s : σ), (∀ s, (lawWith g round s).toOuterMeasure {a | a.1 = none} ≤ .ofReal (1 - stops)) ∧
  p ≤ (lawWith g (firstSome round (2 ^ 18)) s).toOuterMeasure {a | a.1 = none}

/-! ## The forms of six hops -/

/-- One program against two hosts on one type of states. -/
structure Swap where
  (Q : Type) (R : Q → Type) (σ : Type)
  prog : Prog Q R Prop
  (g g' : (x : Q) → σ → PMF (R x × σ))
  start : σ

/-- The verdict against the first host. -/
def Swap.first (w : Swap) : PMF Prop := (lawWith w.g w.prog w.start).map Prod.fst
/-- The verdict against the second host. -/
def Swap.second (w : Swap) : PMF Prop := (lawWith w.g' w.prog w.start).map Prod.fst

/-- The chance of the game `G` is at most that of the first verdict `p` of a form, and the chance of the second verdict `p'` is at most that of the game `G'`. -/
def Between (G p p' G' : PMF Prop) : Prop := win G ≤ win p ∧ win p' ≤ win G'

variable (t : Terms) (G G' : PMF Prop)

/-- Game 5. Each call reads one kept piece, at the shift `D²/W²`, and has the moment of Lemma 3 at the order `α₁`. There are
at most `2^{77.6}` calls, and the shifts add up to at most `Q_s s_block + Q_p s_pool` on every path. -/
def Masked : Prop := ∃ (w : Swap) (shift : w.Q → w.σ → ℝ) (n : ℕ), Between G w.first w.second G' ∧
  n ≤ (2 : ℝ) ^ (77.6 : ℝ) ∧ Law.Calls (fun _ => true) w.prog n ∧
  Spends w.g shift w.prog w.start (t.Qs * t.sBlock + t.Qp * t.sPool) ∧
  ∀ x s, renyi t.α₁ (w.g x s) (w.g' x s) ≤ .ofReal (exp (t.α₁ * bits 86.9 + 0.51 * t.α₁ ^ 2 * t.J * shift x s))

/-- Game 6. Each call has a Rényi divergence of order `2¹⁴` from its exact form. The divergences of the signer's programs add
up to at most `Λ_fix` (Lemma F) and those of the key's samplers to `Λ_K` (K8). At most `T'(T' - 1) + f + 1` masks and locks
of a block cost `1280 · 2^{-105.1}` each. -/
def Sampled : Prop := ∃ (w : Swap) (fix key : w.Q → w.σ → ℝ) (vector : w.Q → Bool), Between G w.first w.second G' ∧
  Spends w.g fix w.prog w.start t.Λfix ∧ Spends w.g key w.prog w.start t.ΛK ∧
  Law.Calls vector w.prog (t.Qs * (t.active * (t.active - 1) + t.f + 1)) ∧
  ∀ x s, renyi (2 ^ 14) (w.g x s) (w.g' x s) ≤
    .ofReal (exp ((2 ^ 14 - 1) * (fix x s + key x s + if vector x then 1280 * bits 105.1 else 0)))

/-- Game 8, as Lemma 10 compares it with Game 7. An attempt costs the factor `Z e_c^{T'} e_s^{T'}`, and a release the weight
`Ξ`, which meets the three bounds of Lemma 9 (e) under the draw of the second game. -/
def Tilted : Prop := ∃ (r : Run) (Ξ : (x : r.Q) → r.σ → r.R x × r.σ → ℝ), Between G r.first r.second G' ∧
  r.Steps (.ofReal (t.Z * cutFactor ^ t.active * es ^ t.active))
    (fun x s a => if r.releases x then .ofReal (Ξ x s a) else 1) t.Qa t.Qs ∧
  ∀ x s, r.releases x → mean (r.g' x s) (fun a => .ofReal (Ξ x s a)) = 1 ∧ (∀ a, |Ξ x s a - 1| ≤ 2.01 * eps) ∧
    mean (r.g' x s) (fun a => .ofReal ((Ξ x s a - 1) ^ 2)) ≤ .ofReal (1.001 * eps ^ 2)

/-- The mixture and the pick loop with no cap, as Lemma 11 compares them with Game 8: an attempt costs the factor
`e_s^{T' + 2}`. -/
def Scaled : Prop :=
  ∃ r : Run, Between G r.first r.second G' ∧ r.Steps (.ofReal (es ^ (t.active + 2))) (fun _ _ _ => 1) t.Qa t.Qs

/-- The second game aborts at the first failed loop among at most `Q_a`. -/
def Looped : Prop := ∃ F : Flags, Between G F.free (F.capped 1) G' ∧ F.Steps t.Qa ∧ ∀ x s, LoopFails (F.rises x s)

/-- The second game aborts at the 65th heavy draw among at most `Q_a` attempts, each heavy with chance at most `(Z - 1)/Z`. -/
def Capped : Prop :=
  ∃ F : Flags, Between G F.free (F.capped 65) G' ∧ F.Steps t.Qa ∧ ∀ x s, F.rises x s ≤ .ofReal ((t.Z - 1) / t.Z)

/-! ## The costs inside the games -/

namespace Terms

/-- Game 1: pairs of runs with equal bytes, old calls on fresh bytes, pairs of equal digests and late preimages. -/
def clashes : ℝ :=
  t.Qn.choose 2 * bits 256 + t.Qn * t.Qh * bits 512 + t.Qh.choose 2 * bits 512 + t.Qh * t.Qh * bits 512
/-- Game 2: a call tests two secrets of 32 bytes at most, and the inputs under the labels sample and round. -/
def guesses : ℝ := 2 * t.Qh * bits 256 + 2 ^ 79 * t.Qh * bits 512
/-- The field values, keys and blinds of step 9 in one block. -/
def values : ℕ := t.T * (t.f + 1) + 2 * (t.f + 1)
/-- The five changes of Game 4. 0: a good matrix, and the stops of Lemmas 5 (a) and 6, with the distance of field values from
uniform at the stop on a key. 1: a call on an unsent salt. 2: a failed honest proof (Lemma 2 (b)). 3: the early draw of the
digest of the toss, a false proof that passes (Lemma 4 (a)), and the exception of Glaze's Lemma R. 4: uniform field values in
honest proofs (Lemma 4 (b)) and in step 9 (Lemma 6 (d)). -/
def change : Fin 5 → ℝ := ![
  bits 219 + t.Qh * bits 254 + t.Qh * (bits 384 + bits 256 + bits 254) + t.Qs * t.values * (19 * bits 255),
  t.Qh * bits 256,
  t.Qs * t.active * bits 159,
  t.Qh * bits 439 + t.Qh * (bits 253 + bits 384) + t.Qa * t.f * bits 169.9,
  t.Qs * t.active * bits 245 + t.Qh * bits 430 + t.Qs * t.values * (19 * bits 255)]
/-- Game 7: an attempt meets one of `Q_h + 64 Q_a` old strings, with `2⁸²` ways to choose an offset and six moves and 65 of 1,024 cells
at each of 1,536 places, or its total passes 7.3 nats. -/
def stale : ℝ := t.Qa * (t.Qh + 64 * t.Qa) * (es * (2 ^ 82 * (65 / 1024) ^ 1536)) + t.Qa * bits 350
end Terms

/-! ## The hops -/

/-- The games under one key: game `r` of Lemma K, Game 2, the steps from Game 3 (`checked 0`) to Game 4 (`checked 5`), Games 5 to 8,
three steps inside Game 9, and Games 9 and 10. -/
structure KeyGames where
  (keyed two : PMF Prop)
  checked : Fin 6 → PMF Prop
  (five six seven eight near mixed looped nine ten : PMF Prop)

/-- The hops under one key, each with the lemma of proofs/pingo.md that proves it. -/
structure KeyHops (t : Terms) (G : KeyGames) : Prop where
  /-- Game 2: foreign calls on hidden seeds and fresh bytes (Lemma 1; (P3)). -/
  foreign : win G.keyed ≤ t.guesses + win G.two
  /-- Game 3: the engine's functionality (Theorem C). -/
  engine : win G.two ≤ t.coin + win (G.checked 0)
  /-- Game 4: the checks become ideal (Lemmas 2, 4, 5, 6 and 8 (a)). -/
  checks : ∀ i : Fin 5, win (G.checked i.castSucc) ≤ t.change i + win (G.checked i.succ)
  /-- Game 5: masks alone (Lemma 3). -/
  masks : Masked t (G.checked 5) G.five
  /-- Game 6: late and exact draws (Lemmas F, K, 6 (e) and 9 (a)). -/
  samplers : Sampled t G.five G.six
  /-- Game 7: fresh challenge inputs, and totals beyond 7.3 nats (Lemmas 6 (b), 8 (b) and 9 (b)). -/
  fresh : win G.six ≤ t.stale + win G.seven
  /-- Game 8: the tilted draw (Lemmas 9 and 10). -/
  tilt : Tilted t G.seven G.eight
  /-- Game 9: the terms of the lack with a score beyond `30 B`, which a heavy draw leaves out (Lemma 11). -/
  far : win G.eight ≤ t.Qa * bits 570 + win G.near
  /-- Game 9: the mixture and the pick loop (Lemma 11). -/
  simulate : Scaled t G.near G.mixed
  /-- Game 9: the abort after `2¹⁸` rounds of a loop. -/
  loops : Looped t G.mixed G.looped
  /-- Game 9: the abort at the 65th heavy draw. -/
  heavy : Capped t G.looped G.nine
  /-- Game 10: the public key becomes uniform (K7). -/
  embed : win G.nine ≤ t.ηK * (t.advK + win G.ten)
  /-- The end: SelfTargetMSIS (Rime's Lemma 12 (a)). -/
  solve : win G.ten ≤ t.advST

/-- The real game, Game 1, and the games under each of `R` keys. -/
structure Games (R : ℕ) where
  (real one : PMF Prop)
  key : Fin R → KeyGames

/-- All hops of Table 3. -/
structure Hops (t : Terms) (G : Games t.R) : Prop where
  /-- Game 1: uniform bytes in step 1, equal bytes, equal digests and late preimages ((P1), (P2)). -/
  digests : win G.real ≤ t.clashes + win G.one
  /-- Game 2: one key (Lemma K). -/
  keys : win G.one ≤ t.onceK + ∑ r, (t.runK + win (G.key r).keyed)
  each : ∀ r, KeyHops t (G.key r)

/-- The ranges of `Z`, `J`, the factors of the key and the orders. -/
structure Terms.InRange (t : Terms) : Prop where
  Z : 1 ≤ t.Z ∧ t.Qa * (t.Z - 1) ≤ 0.28
  J : 0 ≤ t.J
  key : 0 ≤ t.ηK ∧ 0 ≤ t.ΛK
  α₁ : 2 ≤ t.α₁ ∧ t.α₁ ≤ 2 ^ 12
  α' : 2 ≤ t.α' ∧ t.α' ≤ 2 ^ 28

/-- The costs of Table 3 under one key, between the chance `p 1` in game `r` of Lemma K and the chances `p 2, …, p 10` in Games 2
to 10. -/
structure Costs (t : Terms) (p : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  foreign : p 1 ≤ t.Qh * bits 254.9 + p 2
  engine : p 2 ≤ t.coin + p 3
  checks : p 3 ≤ t.chk + p 4
  masks : p 4 ≤ exp (t.α₁ * t.c₀ + bits 9) * p 5 ^ (1 - 1 / t.α₁)
  samplers : p 5 ≤ exp t.Λs * p 6 ^ (1 - bits 14)
  fresh : p 6 ≤ t.mid + p 7
  /-- Lemma 10. -/
  tilt : p 7 ≤ (t.Z * cutFactor ^ t.active * es ^ t.active) ^ t.Qa * exp (0.51 * t.Qs * t.α' * eps ^ 2) * p 8 ^ (1 - 1 / t.α')
  /-- Lemma 11. -/
  programs : p 8 ≤ es ^ ((t.active + 2) * t.Qa) * (p 9 + t.post)
  embed : p 9 ≤ t.ηK * (t.advK + p 10)
  solve : p 10 ≤ t.advST

/-- The chances of a win in the games that Table 3 numbers. -/
def KeyGames.wins (G : KeyGames) : ℕ → ℝ
  | 1 => win G.keyed | 2 => win G.two | 3 => win (G.checked 0) | 4 => win (G.checked 5) | 5 => win G.five | 6 => win G.six
  | 7 => win G.seven | 8 => win G.eight | 9 => win G.nine | 10 => win G.ten | _ => 0

/-- **The costs nest** to the theorem's term for one key. -/
def Nested : Prop := ∀ (t : Terms) (p : ℕ → ℝ), t.InRange → Costs t p → t.runK + p 1 ≤ t.perKey

/-- **The hops give the costs** of Table 3, those of Lemmas 10 and 11 among them. -/
def Forms : Prop := ∀ (t : Terms) (G : KeyGames), t.Caps → t.InRange → KeyHops t G → Costs t G.wins

/-- **The theorem's sum.** -/
def Chain : Prop := ∀ (t : Terms) (G : Games t.R), t.Caps → t.InRange → Hops t G → win G.real ≤ t.bound

end Pingo.Bound
