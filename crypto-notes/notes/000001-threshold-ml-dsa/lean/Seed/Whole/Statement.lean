import Seed.Statement.SessionHashed
/-! # The session's bounds in one line, at 25 parties

The game of Seed.Statement.SessionHashed on expanded secrets, with a random oracle for the digest of posts, read at the
sizes of the specification: committees of 25 or fewer under the premises of the session, 2^20 attempts with one process
for each member, 2^20 parties, a KEM that spreads its coins to 2^-249, 2^15 rows, values of 32 bytes, long-term secrets and key seeds of 64, and digests of 48. For q calls,
of them 2^40 rounds at most, all terms that name no scheme come to q / 2^221 + q^2 / 2^369, and to twice that for
secrecy. The other terms are one IND-CCA advantage for each link, of which there are 1,250 · 2^20 at most, one EUF-CMA
advantage for each key, collisions of session keys and failures of the KEM. The IND-CCA terms are means over H, which
the reduction reads as a table. All that is ideal in Seed.Statement.SessionHashed stays so, and adversaries are
classical.

Unique states uniqueness as two openings of one row. Unbiased reads secrecy as a bound on bias and on prediction. An adversary that has tested nothing names a run, a
view and m values. The view is closed with its seed among them with chance m / |Y| times the chance that it is closed, up
to the bound on secrecy. Letting a view fail once its seed is known is outside.

A complaint on an honest dealer opens the complainer's point, so a member whose machine fails in the check counts as
exposed. The guard below keeps back a statement with a complaint and fewer than T goods. It reads the post alone, so
the bounds hold with it. Faults themselves are not in the game. -/
noncomputable section
namespace Seed.Session.Whole
open Classical Finset Common Seed.Session.Frame Seed.Session.Real
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK X O Rn Sg Dp Gs Lg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg]
  [Nonempty Lg] [Fintype Dp] [Nonempty Dp] [Fintype X] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Dp ⊕ O) Rn Sg)
  (real : Bool) (kem : Kem Sd Cn EK DK Ct K)

variable (w Dg Dp Gs Lg) in
/-- The premises of the session's bounds, at the sizes of the specification. -/
structure Sizes : Prop where
  ok : w.Ok 25 3268760 (1 / 3329 ^ 21) (1 / 3329 ^ 36)
  once : Restarts w 1
  spread : Spread kem (1 / 2 ^ 249)
  field : Fintype.card F = 3329 ∧ p.a = 21
  fits : Fintype.card Dg ≤ Fintype.card (Point p w.τ) ∧ Fintype.card Dg ≤ Fintype.card (Col → F)
  counts : Fintype.card Pr ≤ 25 * 2 ^ 20 ∧ Fintype.card P ≤ 2 ^ 20 ∧ Fintype.card V ≤ 2 ^ 15
  short : Fintype.card K = 2 ^ 256 ∧ Fintype.card Cn = 2 ^ 256 ∧ Fintype.card Gs = 2 ^ 256
  long : Fintype.card Sd = 2 ^ 512 ∧ Fintype.card Lg = 2 ^ 512
  digests : Fintype.card Dg = 2 ^ 384 ∧ Fintype.card Dp = 2 ^ 384

/-- The chance of E in the game on expanded secrets, for a uniform H. -/
def play (𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α)
    (E : α → (w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k) → Real.Draws w' Dg Y → Real.State w' Dg → Prop) : ℝ :=
  meanH fun H => xPlay (hashing sig H) real kem (withHash H 𝒜) E
/-- The IND-CCA advantages of the reductions, summed over the links. -/
def hits (𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α) : ℝ := meanH fun H => ∑ l ∈ links w,
  |kem.cca (toCca real kem l (unsign (hashing sig H) (toSigned (withHash H 𝒜)))) true -
    kem.cca (toCca real kem l (unsign (hashing sig H) (toSigned (withHash H 𝒜)))) false|
/-- The EUF-CMA advantages of the reductions, summed over the keys. -/
def forges (𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α) : ℝ :=
  ∑ a : Pr ⊕ P, (sig (some a)).euf (toEufDrawn sig real kem a fun H => toSigned (withHash H 𝒜))
/-- All terms that name a scheme. -/
def schemes (𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α) : ℝ :=
  hits sig real kem 𝒜 + forges sig real kem 𝒜 + keysMeet sig + 1302 * 2 ^ 20 * kem.fails
/-- At most q calls, for q of 2^64 or more, and 2^40 rounds among them. -/
def Counted (𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α) (q : ℕ) : Prop := 2 ^ 64 ≤ q ∧
  𝒜.Calls (fun _ => true) q ∧ 𝒜.Calls (· matches .inl (.signed (.round ..))) (2 ^ 40)

variable (Y w Dg X Gs Lg) in
/-- True tables and fields, one value for each final table, and secrecy. -/
def Bounds : Prop := Sizes w Dg Dp Gs Lg kem → #(links w) ≤ 1250 * 2 ^ 20 ∧
  (∀ real (𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp Unit) q, Counted 𝒜 q →
    let d := schemes sig real kem 𝒜 + q / 2 ^ 221 + q ^ 2 / 2 ^ 369
    play sig real kem 𝒜 (fun _ _ z σ => Real.Untrue z σ) ≤ d ∧
    play sig real kem 𝒜 (fun _ _ z σ => Real.OtherValue z σ) ≤ d ∧
    play sig real kem 𝒜 (fun _ _ z σ => Real.FalseField z σ) ≤ d) ∧
  ∀ (𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp Bool) q, Counted 𝒜 q →
    |play sig true kem 𝒜 (fun b _ _ _ => b = true) - play sig false kem 𝒜 (fun b _ _ _ => b = true)| ≤
      schemes sig true kem 𝒜 + schemes sig false kem 𝒜 + q / 2 ^ 220 + q ^ 2 / 2 ^ 368

/-- The fields of T parties pass on row v of the table t, on keys whose pads were asked for, and open y. -/
def Opens (z : Real.Draws w Dg Y) (σ : Real.State w Dg) (t : Tab w Dg) (v : V) (y : p.Pad v) : Prop :=
  ∃ signers J ks, signers ⊆ p.committee t.s ∧ #signers = p.T t.s ∧
    (∀ j ∈ signers, Table.Passes (τ := τ w Dg) t z.pad v j (J j) (ks j) ∧ ∀ h ∈ J j, (t.run, v, j, h, ks j h) ∈ σ.asked) ∧
    Table.opened (τ := τ w Dg) t z.pad v signers J ks = y
/-- A row of a table that became final beside at most f corrupt members opens to two values. -/
def TwoValues (z : Real.Draws w Dg Y) (σ : Real.State w Dg) : Prop :=
  ∃ t, (t, true) ∈ σ.fixed ∧ ∃ v y y', y ≠ y' ∧ Opens z σ t v y ∧ Opens z σ t v y'
variable (Y w Dg X Gs Lg) in
/-- Uniqueness with no word on runs or records, so that two runs with one digest are paid for too. -/
def Unique : Prop := Sizes w Dg Dp Gs Lg kem →
  ∀ real (𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp Unit) q, Counted 𝒜 q →
    play sig real kem 𝒜 (fun _ _ z σ => TwoValues z σ) ≤ schemes sig real kem 𝒜 + q / 2 ^ 220 + q ^ 2 / 2 ^ 369

/-- Runs ℬ, tests the view that it names, and says whether the seed is among the values that it names. -/
def named {m : ℕ} (ℬ : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp (w.τ.Run × U × {A : Finset Y // #A ≤ m})) :
    HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp Bool :=
  ℬ.bind fun o => .ask (.inl (.signed (.kem (.game (.testSeed o.1 o.2.1))))) fun y : Option (Option Y) =>
    .ret (decide (∃ s ∈ y.join, s ∈ o.2.2.1))
/-- Runs ℬ, tests the view that it names, and says whether the test was answered. -/
def closed {m : ℕ} (ℬ : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp (w.τ.Run × U × {A : Finset Y // #A ≤ m})) :
    HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp Bool :=
  ℬ.bind fun o => .ask (.inl (.signed (.kem (.game (.testSeed o.1 o.2.1))))) fun y : Option (Option Y) =>
    .ret y.join.isSome
variable (Y w Dg X Gs Lg) in
/-- The named view is closed and its seed lies among the m named values with chance m / |Y| times the chance that the
view is closed, up to secrecy. Before a test of a seed, the worlds differ in tests of tails alone. -/
def Unbiased : Prop := Sizes w Dg Dp Gs Lg kem → ∀ (m : ℕ)
  (ℬ : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp (w.τ.Run × U × {A : Finset Y // #A ≤ m})) q,
  ℬ.Calls (· matches .inl (.signed (.kem (.game (.testSeed ..))))) 0 → Counted (named ℬ) q →
    play sig true kem (named ℬ) (fun b _ _ _ => b = true) ≤
      m / Fintype.card Y * play sig false kem (closed ℬ) (fun b _ _ _ => b = true) +
      (schemes sig true kem (named ℬ) + schemes sig false kem (named ℬ) + q / 2 ^ 220 + q ^ 2 / 2 ^ 368)

/-- The post is a statement with a complaint that says good on fewer than T dealers. -/
def Short (π : Pr) (y : Post p (τ w Dg)) : Prop := ∃ v, y.2.1 = .state v ∧ (∃ i a, v i = some (false, a)) ∧
  #{i ∈ p.committee (w.attempt π) | ∃ a, v i = some (true, a)} < p.T (w.attempt π)
variable (Y Ss) in
/-- Processes with a guard against faults: such a statement does not leave, and the process makes its first erasure
(all = false, as the code, which keeps what the phase of keys needs) or both. -/
def guard (all : Bool) : (x : XCall w Dg (X ⊕ O) Rn Sg Gs Lg ⊕ Signable w Dg ⊕ X) →
    HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp (Two (XCall.Reply Y Ss) (fun _ => Dp) x)
  | .inl (.signed (.round π x s c)) => .ask (.inl (.signed (.round π x s c)))
      fun o : Option (Post p (τ w Dg)) × Option Sg => if ∃ y ∈ o.1, Short π y then
        .ask (.inl (.signed (.kem (.game (.erase π all))))) fun _ => .ret (none, none) else .ret o
  | x => call x
variable (Y w Dg X O Rn Sg Ss Gs Lg Dp) in
/-- An adversary beside guarded processes is written as one of the game, by the definition above. The claim is its count:
twice the calls at most, and no more rounds. -/
def Withheld : Prop := ∀ (all : Bool) (α : Type) (𝒜 : HXAdversary w Dg Y Ss X O Rn Sg Gs Lg Dp α) q, Counted 𝒜 q →
  Counted (𝒜.via (guard Y Ss all)) (2 * q)
end Seed.Session.Whole
