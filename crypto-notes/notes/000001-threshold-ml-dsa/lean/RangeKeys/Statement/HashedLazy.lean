import RangeKeys.Statement.HashedMore
/-! # Names that are digests: the two functions, read on demand

The solvers in the bounds of `RangeKeys.Statement.Hashed` begin with a draw of two tables of at least `2^384` entries. Here one
forger (`toLate`) takes the adversary of the game with digests to the full game with a fixed corrupt set, and keeps the two functions
as private random functions, which it reads at called points alone. It has the distribution of the forger that draws the tables
first, so each solver after it has the advantage of the solver that draws them (`Draws`). A call of a hash costs at most three calls,
and a slot of a quantum adversary six calls in the usual model (`Solves`). The other limits of `RangeKeys.Statement.Hashed` and
`RangeKeys.Statement.HashedMore` stay. -/
noncomputable section
namespace RangeKeys.Hashed.Lazy
open Common ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {Z I' α α' T : Type} {V : Z → Type} (c : Cut G) (E : Fin G.f ↪ Party G)

/-- The points of the private random functions: the first part of each digest, the function for lists and that for sessions. -/
abbrev Spot (B : Book G) := Name B ⊕ Fin c.M ⊕ Fin c.M
abbrev Spot.Ans : Spot c B → Type := Two (fun _ => Fin c.M) fun _ => Bits G
def Spot.law : (z : Spot c B) → PMF (Spot.Ans c z) | .inl _ => unif (Fin c.M) | .inr _ => unif (Bits G)
/-- The moves of the game below. -/
abbrev Down (X : Full.Dealing G) := Full.Move (bare (bare G)) (bareDealing (bareDealing X))
abbrev Reader (B : Book G) (X : Full.Dealing G) := Prog (Down X ⊕ Spot c B) (Two Full.Move.Reply (Spot.Ans c))
def pass (x : Down X) : Reader c B X x.Reply := call (Sum.inl x)
def passH (p : P α) : Reader c B X α := p.via fun x => pass c (.base (.hash x))
/-- The places that the digest `d` shows, by one read of the function that `side` names. -/
def shows (side : Fin c.M → Fin c.M ⊕ Fin c.M) (d : Dig) : Reader c B X (Finset (Party G)) :=
  (fun b : Bits G => c.show (fun _ => b) d) <$> call (Sum.inr (Sum.inr (side (c.parts d).1)))
/-- The digest at `x` that shows the places `S`, by a read of its first part and one of that function. -/
def hides (side : Fin c.M → Fin c.M ⊕ Fin c.M) (x : Name B) (S : Finset (Party G)) : Reader c B X Dig := do
  let r : Fin c.M ← call (Sum.inr (Sum.inl x)); (fun b : Bits G => c.hide (fun _ => b) S r) <$> call (Sum.inr (Sum.inr (side r)))
def answers : Name B → Reader c B X Dig
  | .session x => shows c .inl x.1 >>= hides c .inr (.session x)
  | .list x => hides c .inl (.list x) (x.elim Members.bad fun _ => ∅)
/-- The label below: the dealer's place is moved as the corrupt places of the name direct. -/
def moved (e : Label (bare G)) : Reader c B X (Label (bare G)) :=
  (fun S => label (B.inner e.1 S) e) <$> shows c .inr (B.index.symm e.1)
/-- The routine for calls of the five hashes. -/
def reads (_ : Unit) : (x : Move B X) → Reader c B X x.Reply :=
  onCalls (fun x => pass c (.base (.hash x))) (fun e op => moved c e >>= fun e' => pass c (.base (.commit e' op)))
    (fun e σ => moved c e >>= fun e' => pass c (.draw e' σ)) (answers c)
/-- The opened sessions and the true states of the steps, the replies to dealings below, and the coins of the places that the
forger fills, which it draws as they are read. -/
structure Held (B : Book G) (X : Full.Dealing G) extends Front B where
  (steps : (L : Inner B) → Full.State L.on) (notes : Notes (bare G)) (coins : (z : Full.Point (bare G) (bareDealing X)) → Option z.Ans)
/-- It follows the game's `host`, with `Lists.playTurn` for a request in a session. -/
def acts (a : Rho × Mat) (sk : Fin B.n → G.Γ.SK) : (x : Move B X) → Held B X → Reader c B X (x.Reply × Held B X)
  | .open x, u => do
    let κ := B.index (← answers c (.session (← answers c (.list (.inl x.1)), x.2)))
    pure ((), { u with toFront := u.begin κ x })
  | .turn κ S t, u => let L := B.inner κ S
      if (u.opened κ).map (·.1.bad) = some S then
        (fun y => (some y.1.1.1, { u with steps := update u.steps L y.1.1.2, notes := y.1.2, coins := y.2 })) <$>
          ((playTurn L E a κ (u.steps L) u.notes t).serve (keeps Full.Point.law) u.coins).via (pass c)
      else pure (none, u)
  | .vouch κ i pk, u => match (u.opened κ).bind fun x => (x.1.1 i).map (x, ·) with
    | some (x, j) => let L := B.inner κ x.1.bad
        if (i, pk.encode ++ B.code L) ∈ (u.steps L).1.vouched then (fun y => (y.1, { u with toFront := y.2 })) <$>
          signs (fun y => answers c (.list y)) (fun j m => passH c (G.Γ.sign (sk j) m)) u.toFront j (.inl x.1) pk x.2.1 (some (κ, i))
        else pure (none, u)
    | none => pure (none, u)
  | .other j x pk terms, u => if Foreign x then (fun y => (y.1, { u with toFront := y.2 })) <$>
        signs (fun y => answers c (.list y)) (fun j m => passH c (G.Γ.sign (sk j) m)) u.toFront j x pk terms none
      else pure (none, u)
  | .sign j m, u => if Free B m then (·, u) <$> passH c (G.Γ.sign (sk j) m) else pure (none, u)
  | x, u => (·, u) <$> reads c () x
/-- The forger in the full game with the fixed corrupt set. It holds all identity keys. -/
def toLate (𝒜 : Adversary B X) : Full.Adversary (bare (bare G)) (bareDealing (bareDealing X)) := fun i => aside (Spot.law c) do
  let k ← each B.n fun _ => passH c G.Γ.keygen
  let y ← (𝒜 (i.1, fun j => (k j).1)).serve (acts c E i.1 fun j => (k j).2)
    ⟨⟨fun _ => none, []⟩, fun _ => (.empty, ∅), fun _ _ => none, fun _ => none⟩
  pure ⟨y.1.pk, [], y.1.who, fun _ => (), y.1.msg, y.1.sigs⟩
/-- The forger in the first game. -/
abbrev start (𝒜 : Adversary B X) := Full.toBase (G := bare (bare G)) E (toLate c E 𝒜)

/-! ## The claims -/
/-- **Reading on demand changes nothing.** Under every host the forger acts as one that draws both tables first, and the terms of
the four bounds with numbers are those of one forger: MSIS, and the sums `stockFew` and `oneTarget`. -/
def Draws : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → ∀ 𝒜 : Adversary B X,
  (∀ i, Quantum.Same (toLate c E 𝒜 i) (sample (unif (Pads c)) >>= fun F => toFixed c F E 𝒜 i)) ∧
  ∀ n m, Asks 𝒜 n m → ∀ W x y, let s := if m ≤ 1 then 0 else World.rom.msis65 (toMsis (start c E 𝒜))
    lattice c E 𝒜 m W x y = x * s + y * stockFew (G := bare (bare G)) E (start c E 𝒜) B.most W ∧
    target c E 𝒜 m W x y = x * s + y * Tight.oneTarget (G := bare (bare G)) E (start c E 𝒜) B.most W
/-- The gains that the bound under the rules reads are not negative. -/
def NotNegative (v : Rules) : Prop := ∀ k n, 0 ≤ v.hideX k n (1 / q ^ 17) ∧ 0 ≤ v.hideE k n (1 / q ^ 17) ∧
  0 ≤ v.collide k n (1 / 2 ^ 512) ∧ 0 ≤ v.factor k n (2 ^ 512)
/-- **Unforgeability with digests, at one forger.** The bound of `Hashed.Unforgeable` holds with no mean, for such gains, which
those of classical and of quantum adversaries are. -/
def Unforgeable : Prop := (∀ k, NotNegative (.counted k)) ∧ (∀ k d h, NotNegative (.quantum k d h)) ∧
  ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → X.Fit → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Adversary B X) n m (v : Rules), Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 → NotNegative v →
  let v' := (v.under (max · 1) (B.added w n)).under id ((pool B fun _ => ∅).added 0 (n + 2))
  chance 𝒜 ≤ forged 𝒜 + price c v n +
    liftFew v' 0 0 (innerFew (G := bare (bare G)) E (start c E 𝒜) B.most W eS μ 0 (sent G (n + 2)) m v')
/-- The calls of hashes and of private functions in one step of `toLate`. -/
def perStep (B : Book G) (w : ℕ) : ℕ := (G.N + 4) * G.Λ + 3 * G.N + 5 + (B.n + 1) * w
/-- `Runs` for a reduction `S` of the first game after `start`, if `S` answers a call by `ans` with at most `k` calls. -/
def RunsAfter (B : Book G) (X : Full.Dealing G) (w : ℕ) (S : RangeKeys.Adversary (bare (bare G)) → I' → Prog Bytes (fun _ => Out) α')
    (fits : T → Prop) (ans : T → (x : RangeKeys.Move (bare (bare G))) → Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) x.Reply) (k n : ℕ) : Prop :=
  Runs (fun _ => true) (fun 𝒜 : Adversary B X => S (start c E 𝒜))
    (fun t : Unit × Full.Shown (bare (bare G)) (bareDealing (bareDealing X)) × T => fits t.2.2)
    (fun t x => (reads c t.1 x).via (Hop.readsBoth (Full.after ans) t.2))
    (Fin c.M :: Bits G :: (X.Bits × Op) :: Solver.kinds (bare (bare G))) 3 (perStep B w * k + (G.N + 3) * (2 * n)) 6
open Solver in
/-- **The forger and each solver after it are quantum programs** around a quantum adversary, with all reads of the two functions
counted. The cuts change nothing. -/
def Solves : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → ∀ (W : Widths) σ0 (u m : ℕ),
  let G' := bare (bare G)
  (∀ (𝒜 : Adversary B X) n, Asks 𝒜 n m → let S := start c E 𝒜
    Solver.cut m S = S ∧ (∀ j, ShortLived.cut m (toRank (G := G') E S j) = toRank (G := G') E S j) ∧
      Many.cut m (Tight.toMany (G := G') E S) = Tight.toMany (G := G') E S) ∧
  (Nonempty (RangeKeys.Forgery G') →
    Runs Full.Move.isHash (toLate (B := B) (X := X) c E) (fun _ => True) (reads c) [Fin c.M, Bits G] 3 (perStep B w) 6) ∧
  RunsAfter c E B X w (fun 𝒜 => toMsis (Solver.cut m 𝒜)) (fun _ => True) (passing fun x => call (Sum.inl x)) 1 (perMove G' 0 + 7 * m) ∧
  (∀ j, RunsAfter c E B X w
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toRank (G := G') E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G' 0 + 2 * (G.L + 7 * m + 2)) ∧
    RunsAfter c E B X w
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toRank (G := G') E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G' 0 + 2 * (G.L + 3 * m + 2)) ∧
    RunsAfter c E B X w (Tight.keySolver (G := G') E W σ0 u m j)
      (fun t : Tables G' => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 (perMove G' 0 + 3 * (G.L + 7 * m + 4))) ∧
  RunsAfter c E B X w (Tight.sisSolver (G := G') E W u m)
    (fun t : Tables G' => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 (perMove G' 0 + 3 * (G.L + 7 * m + 4))
end RangeKeys.Hashed.Lazy
