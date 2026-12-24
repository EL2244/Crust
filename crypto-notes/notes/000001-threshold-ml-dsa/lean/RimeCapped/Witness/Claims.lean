import RimeCapped.Statement.Bound
import RimeCapped.Statement.Counts
/-! # Witnesses: the premises can be met, the game can be played, and both wins can occur

No claim here says how often a run on a secure row signs. The setting in which a run always signs is not a secure one. -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row} {α : Type}

/-! ## The premises can be met -/
/-- **Samplers.** For positive allowances on nonces and on the test, some samplers meet the premise on draws, and a draw passes the key check with
positive chance if the check can pass at all. -/
def Samplers : Prop := ∀ (ρ : Row) (κ : Choice), 0 ≤ κ.piece → 0 < κ.nonce → 0 ≤ κ.finer → 0 < κ.d0 → ∃ D : Draws ρ, D.Near κ ∧
  ∀ x ∈ ρ.piece.support, ∀ s, (∀ i, ∃ y ∈ s i, y.2 ∈ Ball) → ρ.check x s → 0 < D.passRate
/-- A row for two parties with m refined places in each row of places. The constants ϑ make Ω ≤ B for each challenge, and the test of norms alone keeps
each shift under ν₀. -/
def small (m : ℕ) : Row :=
  { T := 2, m := m, J := 1, K := 2, ns := 2, Qa := 1024, Q := 1024, nc := 0, Z := 0, L := 32, L' := 4, L'' := 64, nK := 256
    V1 := 24000 ^ 2, VA := 16368 ^ 2, VB := 8184 ^ 2, NA := 1.001 / 16368, NA' := 1.001 / 16368, NB := 1.001 / 4092
    offset := 0, score := 0, gain := fun b => if b = 16 then 1 else 0, S0 := 0, stock := false, σ1 := 2, σ2 := 2, υ1 := 1 / 2, υ2 := 1 / 2
    M := 3, η := 1 / 4, P := 2401, pool1 := 1 / 100, pool2 := 1 / 100, χ := 10 ^ 5, ϑ1 := 0.105, ϑ2 := 0.9, B := 7000, Ω0 := 7000
    level := fun _ => 0.275, count := 0, passes := (· ∈ Ball), admits := fun _ c => c ∈ Ball
    check := fun x _ => 0.105 * energy (real x).1 + 0.9 * energy (real x).2 ≤ 7000 }
def smallChoice : Choice :=
  { ζ := 1 / 2, ε := 1 / 2 ^ 240, δ := 1 / 2 ^ 200, ζ' := 1 / 4, g0 := 1, a := 4, R := 2, Γ0 := 0, d0 := 1 / 2 ^ 57, p := 0
    piece := 0, nonce := 1 / 2 ^ 60, finer := 0 }
/-- **A small row meets the premises,** with a share of 2^-200 of bad matrices. -/
def SmallFits : Prop := ∀ m, 1 ≤ m → m ≤ 256 → Fit (small m) smallChoice

/-! ## Watching a run -/
variable (D : Draws ρ)
abbrev Lead := Prog (Move ρ) (Move.Reply D)
abbrev Host := Rho × Mat → Pair → (m : Move ρ) → State ρ → Code D (m.Reply D × State ρ)
/-- The end of a run: the matrix, the piece, the caller's result, the party's state, and all moves with the newest first. -/
structure View (ρ : Row) (α : Type) where (a : Rho × Mat) (x : Pair) (out : α) (state : State ρ) (log : List (Move ρ))
/-- The chance of the event E in the game of Statement/Game with the host h in the party's place. -/
def odds (h : Host D) (𝒜 : (Rho × Mat) × List ρ.Samples → Lead D α) (E : View ρ α → Code D Prop) : ℝ :=
  Pr <| aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) <| show Code D Prop from do
    let a ← sample (unif (Rho × Mat))
    (← sample (D.search 64)).elim (pure False) fun (x, checks) => do
      let (o, s, log) ← (𝒜 (a, checks)).serve (fun m u => (fun r => (r.1, r.2, m :: u.2)) <$> h a x m u.1) (⟨none, none, [], .empty, [], []⟩, [])
      E ⟨a, x, o, s, log⟩
/-- The verifier accepts the result, and new holds of the challenge input. -/
def Verified (new : View ρ Forgery → (input : Bytes) → Prop) (v : View ρ Forgery) : Code D Prop :=
  v.state.key.elim (pure False) fun t => forged (Code.hash D) (.of v.a t) v.out fun _ input => new v input
/-- With the party's own code as host, this is the chance of the game. -/
def Tied : Prop := ∀ (ρ : Row) (D : Draws ρ) i w (𝒜 : Adversary D), chance D i w 𝒜 =
  odds D (answer D i) 𝒜 (Verified D fun v input => if w = .approval then v.out.1 ∉ v.state.approved else input ∉ v.state.flagged)

/-! ## Public values, and Combine -/
def ask (c : Cell ρ) : Lead D (c.Ans D) := call (Move.ask c)
def hash (y : Bytes) : Lead D Out := call (Move.hash y)
/-- The requests of a session. -/
structure Asked (ρ : Row) where
  (gid : Dig) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) (sds sds' : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J))
  (live : Fin ρ.K → Option ρ.Fine)
/-- The set that the offset e gives to the attempt j, from public values. -/
def placed (A : Mat) (r : Asked ρ) (j : Fin ρ.K) : OptionT (Lead D) (Fin ρ.J → Option (Places ρ.m)) := do
  let lows ← each _ fun l => do need (← ask D (.low r.gid l (r.sds l))).2
  pure (places A (low (r.S j) - ∑ l, lows l j) (← ask D (.order (← ask D (.view r.gid r.list r.S)) r.sds j)))
/-- The offset and the high bits w₁ of the attempt j, from public values. -/
def aimed (A : Mat) (r : Asked ρ) (j : Fin ρ.K) : OptionT (Lead D) (Fin ρ.J × Vec 6 (ZMod 16)) := do
  let e ← need (r.es j); let I ← need ((← placed D A r j) e); let S' ← need (r.live j)
  let lows ← each _ fun l => do need (← ask D (.low r.gid l (r.sds l))).2
  let pads ← each _ fun l => do need (← ask D (.high r.gid l (r.sds' l))).2
  pure (e, highs A e I (r.S j - ∑ l, pad (lows l j) (pads l j).1) (S' - ∑ l, (pads l j).2))
/-- The verifier's point A z - c 2^d t₁, and the signature with a hint wherever its high bits differ from w₁. -/
def reached (k : PK) (c : Challenge) (z : Vec 5 ℤ) : Vec 6 Fq := k.A.app (modq z) - scale c (scaleUp k.t1)
def combine (k : PK) (ct : Bytes) (c : Challenge) (w : Vec 6 (ZMod 16)) (z : Vec 5 ℤ) : Sig :=
  ⟨ct, modq z, fun p => highBits (reached k c z) p ≠ w p⟩
/-- **The sums agree.** Let each party l have a nonce y l on the coarse grid and a refinement r l to the fine grid on I, each within γ. If T such
refinements cannot wrap the sum of steps, all pads cancel, and w₁ holds the high bits of a vector within 3 T + 1 of the offset's image plus all refined
points. This form serves the toy. Honest refinements at the eight rows are too long for it, and Witness/Unwrapped asks only that the sum does not wrap. -/
def Sums : Prop := ∀ ρ : Row, (ρ.L * ρ.L' : ℕ) ∣ 523776 → ∀ A e (I : Places ρ.m) (y : Fin ρ.T → Pair) (r : Fin ρ.T → Vec 6 ℤ) (γ : ℕ)
  (p : Fin ρ.T → ρ.Low) (p' : Fin ρ.T → Top) (p'' : Fin ρ.T → ρ.Fine), γ < q → 2 * ρ.T * (γ / ρ.dB + 1) < ρ.L'' → (∀ l, size (r l) ≤ γ ∧ ∀ x, OnGrid ρ.dA (image A (y l) x) ∧
    if x ∈ I.1 then OnGrid ρ.dB (image A (y l) x + r l x) else r l x = 0) →
  let k := ∑ l, (index (image A (y l)) + pad (p l) (p' l)) - ∑ l, pad (p l) (p' l)
  let s := ∑ l, (steps I (r l) + p'' l) - ∑ l, p'' l
  ∃ a, highs A e I k s = highBits a ∧
    size (centred (a - (A.app (modq (ρ.offset e)) + ∑ l, image A ((y l).1, (y l).2 + r l)))) ≤ 3 * ρ.T + 1
/-- **Combine passes.** For refined nonces y and key parts s, the verifier's point is the offset's image plus all refined points, less the noise, less
c s₂, plus c t₀. If z is short and the point lies within γ₂ - 1 of a, the verifier accepts at the input with the high bits of a. -/
def Passes : Prop := ∀ (T : ℕ) (H : Bytes → Out) (b : Rho × Mat) (u : Vec 5 ℤ) (y s : Fin T → Pair) (a : Vec 6 Fq) msg,
  let t := ∑ l, image b.2 (s l); let k := PK.of b t; let hash x : P Out := pure (H x)
  let mu := take 64 (H (take 64 (H k.encode) ++ msg)); let ct := take 48 (H (mu ++ w1Encode (highBits a))); let c := sampleInBall (H ct)
  let z := u + ∑ l, ((y l).1 + scale c (s l).1); let σ := combine k ct c (highBits a) z
  reached k c z = b.2.app (modq u) + ∑ l, image b.2 (y l) - modq (∑ l, ((y l).2 + scale c (s l).2)) + scale c (modq (Common.low t)) ∧
  (size z < 524288 - 196 → size (centred (a - reached k c z)) < 261888 →
    recompute hash k msg σ = pure (mu, highBits a, c) ∧ verify hash k msg σ = pure True)

/-! ## An honest run -/
/-- A party's code, run by the caller. Its one call of F gets a fresh value. -/
def byCode (p : Code D α) : Lead D α := p.via fun | .inl y => hash D y | .inr (.inl c) => ask D c | .inr (.inr _) => sample (unif Dig)
abbrev Crew := StateT (Fin ρ.T → State ρ) (Lead D)
variable (i : Fin ρ.T)
/-- One request to each party. The game answers for i, and the code of the party l with the piece x l answers for each other. -/
def round (a : Rho × Mat) (x : Fin ρ.T → Pair) (m : Move ρ) : Crew D (Fin ρ.T → m.Reply D) := each _ fun l s =>
  if l = i then (·, s) <$> call m else (fun r => (r.1, update s l r.2)) <$> byCode D (answer D l a (x l) m (s l))
/-- The result that is no signature. -/
def nothing : Forgery := ([], ⟨[], 0, fun _ => false⟩)
/-- One session on msg. The coordinator names an offset that passes, calls live the attempts that all kept, and asks for one that all flagged. It gives
out a signature if z is short, the hints lead to w₁, and at most ω are set. -/
def session (ω : ℕ) (a : Rho × Mat) (x : Fin ρ.T → Pair) (t : Vec 6 Fq) (gid : Dig) (msg : Bytes) : OptionT (Crew D) Forgery := do
  let all {β : Type} [Inhabited β] (p : Crew D (Fin ρ.T → Option β)) : OptionT (Crew D) (Fin ρ.T → β) := do need (every (← p))
  let c ← all (round D i a x .commit)
  let r : Asked ρ := ⟨gid, fun l => ((c l).1, (c l).2.1), ∑ l, (c l).2.2, 0, 0, fun _ => none, fun _ => none⟩
  let r := { r with sds := ← all (round D i a x (.open 0 r.list r.S)) }
  let sets ← (each _ fun j => (placed D a.2 r j).run : Lead D _)
  let r := { r with es := fun j => (sets j).bind fun f => if h : ∃ e, (f e).isSome then some h.choose else none }
  let kept ← all (round D i a x (.refine 0 r.sds r.es))
  let r := { r with live := fun j => (every fun l => kept l j).map fun v : Fin ρ.T → ρ.Fine => ∑ l, v l }
  let r := { r with sds' := ← all (round D i a x (.reveal 0 msg r.live)) }
  let flags ← all (round D i a x (.sign 0 r.sds'))
  let j ← need (if h : ∃ j, ∀ l, flags l j then some h.choose else none)
  let z ← all (round D i a x (.respond 0 j))
  let (e, w) ← need (← ((aimed D a.2 r j).run : Lead D _))
  let k := PK.of a t; let z := ρ.offset e + ∑ l, z l
  let (ct, c) ← (do challengeOf (hash D) (← digest (hash D) k msg) w : Lead D _)
  let σ := combine k ct c w z
  test (size z < 524288 - 196 ∧ (∀ p, useHint (σ.h p) (reached k c z p) = w p) ∧ weight σ.h ≤ ω)
  pure (msg, σ)
/-- The whole run. The caller draws the other pieces by the search, deals the sum of their images, and plays one session. It also gives the last states
of the other parties. -/
def crew (ω : ℕ) (gid : Dig) (msg : Bytes) (inp : (Rho × Mat) × List ρ.Samples) : Lead D (Forgery × (Fin ρ.T → State ρ)) := do
  let x ← each _ fun _ => (·.elim 0 (·.1)) <$> sample (D.search 64)
  let rest := ∑ l ∈ univ.erase i, image inp.1.2 (whole (x l))
  let t := (← call (Move.deal rest)).getD 0 + rest
  call (Move.name gid)
  (fun r => (r.1.getD nothing, r.2)) <$> (session D i ω inp.1 x t gid msg).run.run fun _ => ⟨some t, some gid, [], .empty, [], []⟩
def honest (ω : ℕ) (gid : Dig) (msg : Bytes) : Adversary D := fun inp => Prod.fst <$> crew D i ω gid msg inp
/-- The verifier with at most ω hints accepts a signature on msg. The party approved msg, flagged the input and gave one response. -/
def Signed (ω : ℕ) (msg : Bytes) : View ρ Forgery → Code D Prop := Verified D fun v input =>
  weight v.out.2.h ≤ ω ∧ v.out.1 = msg ∧ v.state.approved = [msg] ∧ input ∈ v.state.flagged ∧ v.state.books.res = 1
/-- **All compute one input.** The game's party and another party of an honest run never flag an attempt on different sets, inputs or challenges. Each result is nothing or a
signature at a flagged input, so the honest run wins neither way. -/
def Agrees : Prop := ∀ (ρ : Row) (D : Draws ρ) i ω gid msg,
  odds D (answer D i) (crew D i ω gid msg) (fun v => pure (∃ l ≠ i, ∃ f f' ready ready' j, ∃ r ∈ ready j, ∃ r' ∈ ready' j,
    v.state.sessions = [.flagged f ready] ∧ (v.out.2 l).sessions = [.flagged f' ready'] ∧ (r.I, r.input, r.c) ≠ (r'.I, r'.input, r'.c))) = 0 ∧
  odds D (answer D i) (honest D i ω gid msg) (fun v => do pure (v.out ≠ nothing ∧ ¬ (← Signed D ω msg v))) = 0 ∧
  ∀ w, chance D i w (honest D i ω gid msg) = 0
/-- No draw and no test fails, and the books have room for n sessions. This contradicts the premise on draws (NearClaims). -/
structure Steady (n : ℕ) : Prop where
  piece : ∀ o ∈ D.piece.support, ∃ x ∈ o, ∀ s, ρ.check x s
  draws : (∀ A v, (D.nonce A v).isSome) ∧ (∀ A y I v, (D.finer A y I v).isSome) ∧ D.short = pure false ∧ D.short' = pure false
  tests : (∀ θ v, D.accept θ v) ∧ ∀ I o, ρ.admits I (sampleInBall o) ∧ Peak ρ.P (sampleInBall o)
  room : ρ.Ledgered ∧ 1 ≤ ρ.J ∧ 1 ≤ ρ.ns ∧ ρ.ns ≤ ρ.K ∧ n * ρ.K ≤ ρ.Qa ∧ n ≤ ρ.Q ∧ (Books.empty : Books ρ).Holds (n * ρ.ns)
/-- Draws lie on the grids, and keys (η), nonces (γ₁, γ₂), refinements (γ) and offsets (β) are so short that no test of Combine can fail. -/
structure Short (η γ1 γ2 γ β : ℕ) : Prop where
  grids : (ρ.L * ρ.L' : ℕ) ∣ 523776 ∧ γ < q ∧ 2 * ρ.T * (γ / ρ.dB + 1) < ρ.L''
  piece : ∀ x, some x ∈ D.piece.support → size (whole x).1 ≤ η ∧ size (whole x).2 ≤ η
  draws : ∀ A v, ∀ y ∈ D.nonce A v, size y.1 ≤ γ1 ∧ (∀ p, OnGrid ρ.dA (image A y p)) ∧ ∀ I v', ∀ r ∈ D.finer A y I v',
    size r ≤ γ ∧ size (y.2 + r) ≤ γ2 ∧ ∀ p, if p ∈ I.1 then OnGrid ρ.dB (image A y p + r p) else r p = 0
  sizes : (∀ e, size (ρ.offset e) ≤ β) ∧ β + ρ.T * (γ1 + 49 * η) < 524288 - 196 ∧ ρ.T * (γ2 + 49 * η + 3) + 200705 < 261888
/-- The small row with tests that always pass, and samplers that draw a stock key, one byte for each coefficient of y, and the grid point below. -/
def toy (m : ℕ) : Row := { small m with passes := fun _ => True, admits := fun _ _ => True, check := fun _ _ => True }
def down (d : ℕ) (a : Fq) : ℤ := if a.val = q - 1 then 1 else -(a.val % d : ℕ)
def toyDraws (m : ℕ) : Draws (toy m) :=
  { piece := (fun s => some ((1024 : ℤ) • s)) <$> Stock.key, pair := pure none, Coins := Vec 5 (Fin 256), coins := unif _
    nonce A v := some (fun i => (v i).val, fun p => down 16368 (A.app (fun i => (v i).val) p))
    finer A y I _ := some fun p => if p ∈ I.1 then down 4092 (A.app (modq y.1) p) - y.2 p else 0
    accept _ _ := true, short := pure false, short' := pure false }
/-- **The protocol signs.** If nothing can fail, the honest run surely gives a signature, up to the limit on hints. The toy meets these conditions when
all places are refined. At the small row, some samplers that meet the premise on draws give a signature for the stock verifier with positive chance. -/
def Signs : Prop :=
  (∀ (ρ : Row) (D : Draws ρ) η γ1 γ2 γ β, Steady D 1 → Short D η γ1 γ2 γ β → (∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) →
    ∀ i gid msg, odds D (answer D i) (honest D i 1536 gid msg) (Signed D 1536 msg) = 1) ∧
  ((∀ m, Steady (toyDraws m) 2 ∧ Short (toyDraws m) 4 255 16368 16368 0) ∧ ∀ A x keys e, (places (ρ := toy 256) A x keys e).isSome) ∧
  ∀ m, 1 ≤ m → m ≤ 256 → ∃ D : Draws (small m), D.Near smallChoice ∧ ∀ i gid msg, 0 < odds D (answer D i) (honest D i 55 gid msg) (Signed D 55 msg)

/-! ## Both wins can occur -/
/-- The caller guesses the piece x, deals minus its image, and signs under the key t = 0 with z = 0. -/
def guess (x : Pair) (msg : Bytes) : Adversary D := fun (a, _) => do
  discard (call (Move.deal (-image a.2 (whole x))))
  pure (msg, ⟨(← challengeOf (hash D) (← digest (hash D) (.of a 0) msg) 0).1, 0, fun _ => false⟩)
/-- **A known piece loses the game.** Both wins have at least the chance that the search gives x, and they are sure if the sampler always gives x. -/
def Wins : Prop := ∀ (ρ : Row) (D : Draws ρ) i w x msg,
  ((D.search 64).toOuterMeasure {r | ∃ l, r = some (x, l)}).toReal ≤ chance D i w (guess D x msg) ∧
  (D.piece = pure (some x) → (∀ s, ρ.check x s) → chance D i w (guess D x msg) = 1)
end RimeCapped.Wit
