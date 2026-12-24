import Refine.Freshet.Statement.Prepare.Finder
import Refine.Freshet.Statement.Prepare.Broken
import Refine.Freshet.Statement.Prepare.Opened
/-! # The bound from Hello on, with a price for failed links

Carried, Secure and SecureOpened leave the chance of a failed link as a term. The claims here bound it by games on G, ML-DSA-87 and ML-KEM-1024, under named
reductions that run the adversary once. All other limits of Prepare.Game hold. G is a fixed function in these games, so no claim here gives their terms a number. -/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Common Rust Spec Prepare _root_.Freshet
open _root_.Freshet.Dealing (Point)
section
variable [Lock] {Y : Setting}
def Move.draws : Move Y → Bool | .ask _ _ .hello | .ask _ _ (.join ..) => true | _ => false
def Move.deals : Move Y → Bool | .ask _ _ (.deal _) => true | _ => false
/-- At most D requests to Hello or Join, and S requests to deal. -/
def Started (A : Adversary Y) (D S : ℕ) : Prop := ∀ i, (A i).Calls Move.draws D ∧ (A i).Calls Move.deals S
end

/-- **A link fails with at most this chance.** -/
def FailedLinks : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (q n u D S : ℕ) (γ : ℝ), Y.Ok → Counted A q n u → Started A D S → Spread Y.O γ →
  chance A (¬ ·.2) ≤ hashing A + .ofReal (loss E A q n + price (toVault A) (.random Point.law) D S u γ)
/-- **The calls of the reductions to their games**: one value of the expansion, S seals, no decapsulation, and on one link 2 N n tags and tests and u guesses.
Each calls the model's tables as often as the run that the loss counts. -/
def LinkCalls : Prop := ∀ [Lock] (Y : Setting) (A : Adversary Y) (q n u D S : ℕ), Counted A q n u → Started A D S → let B := toVault A
  let N := hashes Y q n + moves Y n * (Y.G.perMove + 4)
  (∀ j i, (toDraw B j).Calls (·.isLeft) N ∧ (∀ pk, (toSeal B j pk).Calls (·.isLeft) N) ∧ (∀ x, (toKem B j i x).Calls (·.isLeft) N) ∧ ∀ b, (toTags B b j i).Calls (·.isLeft) N) ∧
  ∀ j i, (toDraw B j).Calls (·.isRight) 1 ∧ (∀ pk, (toSeal B j pk).Calls (·.isRight) S) ∧ (∀ x, (toKem B j i x).Calls (·.isRight) 0) ∧ ∀ b,
    (toTags B b j i).Calls (fun | .inr (.tag ..) | .inr (.test ..) => true | _ => false) (2 * Y.s.n * n) ∧
    (toTags B b j i).Calls (fun | .inr (.guess _) => true | _ => false) u
/-- **The code is unforgeable from Hello on, with no term left open**, in the ranges and with the symbols of SecureOpenedAtRows. εH bounds collisions and
preimages of zeros of G, εI forged identity keys, εG the expansion, εO forged seals, εK the games on ML-KEM, δ its failure and εT the games on hidden keys. D and S
count the adversary's requests whatever the replies (Repeats), so values below n are a premise on the adversary. At 25 parties, γ = 2^-245 and 2^127 guesses, the counts
S = 25 · 2^20 and D = 2 S of an honest run of 2^20 sessions give εK and δ the factor 2^30.3 and εT 2^31.3, and the last two terms are under 2^-88.7. At D = S = 2^64
the factors are 2^68.6 and 2^69.6, and the two terms are about 2^-49.4 (computed). -/
def SecureLinked : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (m q n u D S : ℕ) (γ : ℝ), Y.Ok → Counted A q n u → Started A D S → Spread Y.O γ →
  (∀ i, NamesAtMost Move.session m (A i) ∅) → q + u ≤ 2 ^ 127 → n ≤ 2 ^ 64 → 1 ≤ Y.U → Y.U ≤ 2 ^ 156 →
  ∀ w ∈ Rows.rows, Y.row = { w with L := Y.row.L } → ∀ εM εS εH εI εG εO εK δ εT : ℝ,
  let C j := Views.toNth j (Dealing.toViews (toModel E A)); let B := toVault A; let W := Env.random (Point.law (G := Y.G))
  0 ≤ εM → 0 ≤ εS → (∀ j < Y.K * m, World.rom.mlwe65 (Core.Late.toKey w.widths (C j)) ≤ εM ∧ ∀ guess, World.rom.stmsis65 (Core.Late.toSis w.widths guess (C j)) ≤ εS) →
  hashing A ≤ .ofReal εH → 0 ≤ εH → (∀ i, Y.scheme.euf World.rom.env (toForger E A i) ≤ εI) → failure Y.O ≤ δ →
  (∀ j < D, |prf W (fun d x => pure (expand Y d x)) (toDraw B j)| ≤ εG ∧ (onceScheme Y.O).suf W (toSeal B j) ≤ εO ∧
    ∀ i, |(kem Y.O).cca W (toKem B j i)| ≤ εK ∧ ∀ b, keyed Y.O W (toTags B b j i) ≤ εT) →
  chance A (·.1) ≤ .ofReal (m * Y.K * (1.004 * εM + 1.005 * (Y.row.L + 1) * εS + 1.001 / 2 ^ 160) + 1.1 * (q + u + 2 ^ 44 * (n + 1)) / 2 ^ 205 + 1 / 2 ^ 254 +
    εH + 2 * Y.s.n * εI + D * (εG + εO + Y.s.n * (εK + δ + 2 * εT)) + D ^ 2 * γ + S * Y.s.n * u * (γ + 1 / 2 ^ 256))
/-- The functions O with G read from a table of 32 bytes for each label and input. -/
def onTable (O : Oracles) (T : Bytes × Bytes → Key) : Oracles := { O with g := fun lab x i => (List.ofFn (T (lab, x)))[i]! }
/-- **The game on hidden keys in numbers, if G is a random table** that the player reads q times, with u guesses and t tests. The claim does not join the bounds above,
in which G is fixed. At 2^127 calls and guesses it gives εT = 2^-127.4, and for 25 parties 2 D N εT = 2^-96.1 at the honest count of SecureLinked and 2^-57.8 at D = 2^64 (computed). -/
def HiddenOnTables : Prop := ∀ (O : Oracles) (D : Tagger (Bytes × Bytes) fun _ => Key) (q u t : ℕ), D.Calls (·.isLeft) q →
  D.Calls (fun | .inr (.guess _) => true | _ => false) u → D.Calls (fun | .inr (.test ..) => true | _ => false) t →
  ∫⁻ T, .ofReal (keyed (onTable O T) (.fixed T) D) ∂MeasureTheory.Measure.infinitePi (fun _ => (unif Key).toMeasure) ≤ (2 * q + 3 * u + t : ℕ) / 2 ^ 256
/-- **The premises Started and Spread can be met.** Each adversary meets Started at the number of its requests. Some functions have the lengths that SettingMet asks, no failure and the spread 2^-256. -/
def LinksMet : Prop := (∀ [Lock] (Y : Setting) (A : Adversary Y) q n u, Counted A q n u → Started A n n) ∧
  ∃ O : Oracles, (Refine.RangeKeys.Code.Lengths O.toRange ∧ ∀ w t, O.score w t < 2 ^ 32) ∧ failure O = 0 ∧ Spread O (1 / 2 ^ 256)
/-- One move n times, whatever the replies. -/
def repeats [Lock] {Y : Setting} (x : Move Y) (o : Code.Output) : ℕ → Prog (Move Y) Move.Reply Code.Output
  | 0 => .ret o
  | n + 1 => .ask x fun _ => repeats x o n
/-- **Control: counts below n are a premise on the adversary.** One request sent n times opens at most one session, and meets Started only at D ≥ n if it is Hello
and at S ≥ n if it is to deal. At 25 parties, γ = 2^-245 and 2^127 guesses, the last two terms of SecureLinked are under 2^-88 at the counts of an honest run of 2^20
sessions, and between 2^-50 and 2^-49 at S = 2^64 and each D up to 2^64. -/
def Repeats : Prop := (∀ [Lock] (Y : Setting) κ l c o (n D S : ℕ), let A : Adversary Y := fun _ => repeats (.ask κ l c) o n
    Counted A 0 n 0 ∧ (∀ i, NamesAtMost Move.session 1 (A i) ∅) ∧ (Started A D S → (c = .hello → n ≤ D) ∧ ∀ p, c = .deal p → n ≤ S)) ∧
  let t (D S : ℝ) : ℝ := D ^ 2 * (1 / 2 ^ 245) + S * 25 * 2 ^ 127 * (1 / 2 ^ 245 + 1 / 2 ^ 256)
  t (50 * 2 ^ 20) (25 * 2 ^ 20) < 1 / 2 ^ 88 ∧ ∀ D, 0 ≤ D → D ≤ 2 ^ 64 → 1 / 2 ^ 50 < t D (2 ^ 64) ∧ t D (2 ^ 64) < 1 / 2 ^ 49
section
variable [Lock] {Y : Setting}
abbrev Alone (Y : Setting) := User Y Empty (fun _ => Unit) Unit
def use (x : Call Y) : User Y Empty (fun _ => Unit) x.Reply := call (R := Two (fun _ => Unit) Call.Reply) (.inr x)
def twice : Alone Y := use (.life []) >>= fun _ => discard (use (.life []))
/-- Both ends join, l deals to m, and x is offered as the tag on the empty string. -/
def offers (κ : Fin Y.U) (l m : Party Y) (x : Bytes) : Alone Y := do
  let _ ← use (.keys κ l []); let _ ← use (.keys κ m []); let _ ← use (.send κ l [] fun j => if j = m then some [] else none)
  discard (use (.test (κ, l, m) false [] x))
end
/-- **Controls: the vault can be broken.** If the one-time key is the same on each seed, two Hellos break it. If a tag does not read its key, one test breaks it.
If each tag is false, this test does not. -/
def VaultBreaks : Prop := ∀ [Lock] (Y : Setting), (∀ k, (∀ o, Y.O.keygen 87 o = some k) → breaks .closed (twice (Y := Y)) = 1) ∧
  ∀ κ, ∀ l ∉ Y.C, ∀ m ∉ Y.C, ∀ x, (∀ ek c, ∃ z ∈ Y.O.encaps ek c, ∀ s, Y.O.decaps s z.1 = z.2) →
    ((∀ k, echoTag Y.O k [] = x) → breaks .closed (offers κ l m x) = 1) ∧ ((∀ k, echoTag Y.O k [] ≠ x) → breaks .closed (offers κ l m x) = 0)

end Refine.Freshet.Whole.Links
