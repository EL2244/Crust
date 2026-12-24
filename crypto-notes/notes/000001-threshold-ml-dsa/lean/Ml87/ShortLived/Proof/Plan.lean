import Ml87.ShortLived.Statement.Bound
-- A copy of `ShortLived.Proof.Plan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The plan of the one-signer bound: the games between the real one and the reductions, and the steps

Each step is a proposition. Its proof lives in a module of its own, and `ShortLived.Proof.Top` joins them. The games, in
order:
1. `chance S`: the real game.
2. `setGame S`: each session sets the commitment hash at its point to a fresh uniform value (step `Sets`, the rule on set
   points, which pays `cap · n · μ`).
3. `setGame (exact S W)`: exact Gaussians in place of the sampler's distributions (step `Laws`, a factor
   `(1 + eS)^(cap + 1)`).
4. `aheadGame`: the set values are drawn at the start and each slot's challenge is read from `H` there (step `Ahead`,
   exact).
5. `fixedGame real`: the simulated signer of `simStep` with the real share and real hints `c' s + y` on the kept
   challenges (step `Keeps`, exact, since a slot that is answered keeps its challenge).
6. `fixedGame copy`: the share is drawn given a noisy copy and the hints from the copy (step `Copies`, the rounding of the
   hints at width 2).
7. `toKey` on a stock sample: the share given the copy is a stock secret plus `rest` (step `Deconvolves`). `toKey` on a
   uniform sample is then the game less the MLWE advantage.
8. `fixedGame dummy` with a uniform key: real hints on a share that the key does not hold (step `Returns`), and
   `toSis` solves SelfTargetMSIS from its wins (step `Ends`). -/
noncomputable section
namespace ShortLived.Plan
open Common Common.Ladder Classical Finset Function
open scoped ENNReal
variable (S : Signer) (W : Widths)

/-- The signer with exact Gaussians. -/
def exact : Signer := { S with share := gauss₂ W.s1 W.s2, nonce := gauss₂ W.y1 W.y2 }

/-! ## Game 2: set points -/
/-- The real signer's state and the points set so far. -/
structure Setting (S : Signer) where (st : State S) (table : Bytes → Option Out)
/-- The real signer, except that a session sets its point to a fresh uniform value, and all calls of `H` read the set
points first. -/
def setStep (a : Rho × Mat) : (x : Move S.X S.Off) → Setting S → Prg (x.Reply × Setting S)
  | .hash x, g => (·, g) <$> look g.table x
  | .open k msg rg o, g => match g.st.t, g.st.sessions k with
    | some t, none => if k < S.cap then do
        let y ← sample S.nonce
        let x := S.form (image a.2 (rotP rg y))
        let mu ← digest (look g.table) (PK.of a t) msg
        let out ← sample (unif Out)
        let table := update g.table (mu ++ w1Encode (S.point o x)) (some out)
        let c := sampleInBall (← look table (take 64 out))
        pure (some x, ⟨{ g.st with sessions := update g.st.sessions k (some ⟨mu, c, y.1, rg⟩) }, table⟩)
      else pure (none, g)
    | _, _ => pure (none, g)
  | x, g => (fun r => (r.1, ⟨r.2, g.table⟩)) <$> step S (a := a) x g.st
def setGame (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (setStep S a) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none⟩
  winsWith S (look r.2.table) a r.1 r.2.st.t r.2.st.sessions

/-! ## Games 4 to 8: the simulated signer on fixed values -/
/-- Game 4: the set values and the challenges are drawn at the start, the rest as in game 2 with exact Gaussians. -/
def aheadStep (a : Rho × Mat) (outs : ℕ → Out) (cs : ℕ → Fin 256 → ℤ) :
    (x : Move S.X S.Off) → Setting S → Prg (x.Reply × Setting S)
  | .open k msg rg o, g => match g.st.t, g.st.sessions k with
    | some t, none => if k < S.cap then do
        let y ← sample S.nonce
        let x := S.form (image a.2 (rotP rg y))
        let mu ← digest (look g.table) (PK.of a t) msg
        let table := update g.table (mu ++ w1Encode (S.point o x)) (some (outs k))
        pure (some x, ⟨{ g.st with sessions := update g.st.sessions k (some ⟨mu, cs k, y.1, rg⟩) }, table⟩)
      else pure (none, g)
    | _, _ => pure (none, g)
  | x, g => setStep S a x g
def aheadGame (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let (outs, cs) ← ahead S
  let r ← (𝒜 a).serve (aheadStep S a outs cs) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none⟩
  winsWith S (look r.2.table) a r.1 r.2.st.t r.2.st.sessions
/-- How game 5 to 8 draw the share's image part and the hints, given the kept challenges: the real share with real hints,
the share given a noisy copy with the hints from the copy, or a uniform image with real hints on another share. -/
inductive Source | real | copy | dummy
/-- The image part `Ā s` of the key and the hints, for each source. -/
def source (a : Rho × Mat) : Source → (cs' : ℕ → Fin 256 → ℤ) → Prg (Vec 8 Fq × (ℕ → Pair))
  | .real, cs' => do
    let s ← sample (gauss₂ W.s1 W.s2); let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
    pure (image a.2 s, fun k => if hk : k < S.cap then (scale (cs' k) s.1 + (ys ⟨k, hk⟩).1, scale (cs' k) s.2 + (ys ⟨k, hk⟩).2) else 0)
  | .copy, cs' => do
    let x ← sample (copiedShare W S.B fun k : Fin S.cap => cs' k)
    pure (image a.2 x.1, fun k => if hk : k < S.cap then x.2 ⟨k, hk⟩ else 0)
  | .dummy, cs' => do
    let t ← sample (unif (Vec 8 Fq)); let s ← sample (gauss₂ W.s1 W.s2)
    let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
    pure (t, fun k => if hk : k < S.cap then (scale (cs' k) s.1 + (ys ⟨k, hk⟩).1, scale (cs' k) s.2 + (ys ⟨k, hk⟩).2) else 0)
/-- Games 5, 6 and 8: the simulated signer of `simStep` on the values of a source. -/
def fixedGame (src : Source) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat))
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let (t, h) ← source S W a src cs'
  let r ← (𝒜 a).serve (simStep S a ⟨fun o => (t + o, t), outs, cs, cs', h⟩) .empty
  winsWith S (look r.2.table) a r.1 (r.2.t.map (·.1)) r.2.sessions

/-! ## The steps -/
/-- The factor of one rounding of the hints at width 2. -/
def chi (S : Signer) : ℝ := Real.exp (2 * (S.cap + 1) * 3840 / 2 ^ 100)
/-- The adversary makes at most `q` calls of `H` and outputs at most `w` signatures. -/
def Counted {S : Signer} (𝒜 : Adversary S) (q w : ℕ) : Prop :=
  (∀ a, (𝒜 a).Calls Move.isHash q) ∧ ∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)
def Sets : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (𝒜 : Adversary S) (q w : ℕ), Counted 𝒜 q w →
  chance S 𝒜 ≤ Pr (setGame S 𝒜) + S.cap * (q + 4 * S.cap + 8 * w + 4) * μ
def Laws : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ 𝒜 : Adversary S,
  Pr (setGame S 𝒜) ≤ (1 + eS) ^ (S.cap + 1) * Pr (setGame (exact S W) 𝒜)
def Ahead : Prop := ∀ (S : Signer) (W : Widths) (𝒜 : Adversary S), Pr (setGame (exact S W) 𝒜) = Pr (aheadGame (exact S W) 𝒜)
def Keeps : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ 𝒜 : Adversary S,
  Pr (aheadGame (exact S W) 𝒜) = Pr (fixedGame S W .real 𝒜)
def Copies : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ 𝒜 : Adversary S,
  Pr (fixedGame S W .real 𝒜) ≤ chi S * Pr (fixedGame S W .copy 𝒜)
def Deconvolves : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ 𝒜 : Adversary S,
  Pr (fixedGame S W .copy 𝒜) ≤ Real.exp (1792 * slack (Widths.post S.B W.s1 W.y1) + 2048 * slack (Widths.post S.B W.s2 W.y2)) *
    World.rom.Pr (do let a ← World.rom.matrix; toKey W 𝒜 a (image a.2 (← sample Stock.key)))
def Returns : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ 𝒜 : Adversary S,
  World.rom.Pr (do let a ← World.rom.matrix; toKey W 𝒜 a (← sample (unif _))) ≤ chi S * Pr (fixedGame S W .dummy 𝒜)
def Ends : Prop := ∀ (S : Signer) (W : Widths) (𝒜 : Adversary S), Pr (fixedGame S W .dummy 𝒜) ≤ World.rom.stmsis87 (toSis W 𝒜)
end ShortLived.Plan
