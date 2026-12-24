import RimeCapped.Levers.Statement.Rows
import RimeCapped.Witness.Claims
/-! # Witnesses and controls: the premises can be met, the game can be played and won, and four of the new rules carry a step of the proof

No claim here says how often a run on a secure row signs, and no control but Wins is a win in the game. reached, combine and nothing are those of RimeCapped/Witness/Claims. -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function Common Levers.Row
open RimeCapped.Wit (reached combine nothing)
variable {ρ : Row} {α : Type}

/-! ## The premises can be met -/
/-- **Samplers.** For positive allowances on nonces and on the test, some samplers meet the premise on draws, and a draw passes the key check with
positive chance if the check can pass on samples of fit challenges. -/
def Samplers : Prop := ∀ (ρ : Row) (κ : Choice), 0 ≤ κ.piece → 0 < κ.nonce → 0 ≤ κ.finer → 0 < κ.d0 → ∃ D : Draws ρ, D.Near κ ∧
  ∀ x ∈ ρ.piece.support, ∀ s, (∀ i, ∃ y ∈ s i, y.2 + ρ.fixed ∈ fits ρ) → ρ.check x s → 0 < D.passRate
/-- The row with programs that do nothing. It serves to read the values that do not depend on them. -/
def bare (r : Ints) : Row := r.row ⟨0, 0, fun _ => False, fun _ _ => False, fun _ _ => False⟩
/-- The widest sound tests beside any Off and any score: each test passes just what the premises allow. -/
def widest (r : Ints) (off : Public → Bytes → Fin (2 ^ 16) → (Fin 256 → ZMod r.L0.toPNat') → Vec 5 ℤ)
    (rate : Public → Sets true r.m → Vec 6 ℤ → (Fin 256 → Challenge) → Fin 256 → ℕ) : Programs r where
  off := off
  rate := rate
  passes c := c + (bare r).fixed ∈ Ball ∧ Peak 490 c
  admits I c := (bare r).Admissible I c
  check x s := (bare r).excess (real x) ≤ 0 ∧ ∀ z < r.counts.length, #{i | ∀ y ∈ s i,
    (bare r).Admissible y.1 y.2 ∧ (bare r).level z < nu (ρ := bare r) y.1 y.2 (real x)} ≤ r.counts.getD z 0
/-- **The rows are live.** At each row the widest tests are sound, some samplers meet the premise on draws within the allowance of Figures, a draw
passes the key check with positive chance, and empty books have room for a session. -/
def RowsLive : Prop := ∀ r ∈ rows, ∀ off rate, (widest r off rate).Sound ∧ (1 / 2 ^ 60 + 0 : ℝ) ≤ 1 / 2 ^ 59 ∧
  (∃ D : Draws (r.row (widest r off rate)), D.Near (r.choice (1 / 2 ^ 60) 0) ∧ 0 < D.passRate) ∧
  r.K ≤ r.Qa ∧ (Books.empty : Books (r.row (widest r off rate))).Holds r.ns
/-- A vector c' of 48 terms, with 0 at place 0, whose products with its own shifts are small. -/
def flat (k : Fin 256) : ℤ :=
  if k.val ∈ [3, 4, 10, 17, 32, 49, 51, 53, 66, 74, 77, 102, 108, 124, 135, 137, 145, 148, 157, 188, 189, 195, 201, 213, 227, 231, 234, 253] then 1
  else if k.val ∈ [1, 56, 59, 64, 73, 79, 91, 94, 96, 151, 169, 171, 197, 212, 216, 221, 222, 230, 232, 249] then -1 else 0
/-- **The widest tests admit a pair.** At each row the challenge flat + c° is fit, and flat is admitted on the first m places of each scored row. -/
def RowsAdmit : Prop := ∀ r ∈ rows, ∀ off rate, let ρ := r.row (widest r off rate)
  ρ.Fits (flat + ρ.fixed) ∧ ∃ I : ρ.Places, (∀ p, p ∈ I.1 ↔ p.divNat ≠ 0 ∧ p.modNat.val < r.m) ∧ ρ.admits I flat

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

/-! ## The sums, and Combine -/
/-- **The sums agree.** Each party l has a nonce y l on the coarse grid of each place and a refinement r l to the fine grid on I. If the sum of steps lies
within L''/2 at each place of I, all pads cancel, and a lies in [0, q - 1) within 3 T + 1 of o plus all refined points. How often honest sums meet this is not claimed. -/
def Sums : Prop := ∀ ρ : Row, (ρ.L * ρ.L' : ℕ) ∣ 523776 → (ρ.L0 : ℕ) ∣ 523776 → ∀ A o (I : ρ.Places) (y : Fin ρ.T → Pair) (r : Fin ρ.T → Vec 6 ℤ)
  (p : Fin ρ.T → ρ.Low) (p' : Fin ρ.T → Top) (p'' : Fin ρ.T → ρ.Fine), (∀ x ∈ I.1, 2 * |∑ l, (r l x + ρ.dB / 2) / ρ.dB| < ρ.L'') →
  (∀ l, size (r l) < q ∧ ∀ x, OnGrid (ρ.dA x) (image A (y l) x) ∧ if x ∈ I.1 then OnGrid ρ.dB (image A (y l) x + r l x) else r l x = 0) →
  let a := position o I (∑ l, (index (image A (y l)) + pad (p l) (p' l)) - ∑ l, pad (p l) (p' l)) (∑ l, (steps I (r l) + p'' l) - ∑ l, p'' l)
  (∀ n, candidate I a n = highBits (modq a) + ρ.moves I a n) ∧ size (centred (modq a - (o + ∑ l, image A ((y l).1, (y l).2 + r l)))) ≤ 3 * ρ.T + 1
/-- **Combine passes on c'.** Parties answer with c' = c - c°, and z is the offset u plus all responses. The verifier's point A z - c 2^d t₁ is then
o = A u - c° 2^d t₁ plus all refined points, less the noise and c' s₂, plus c' t₀. If z is short and this point lies within γ₂ - 1 of a vector with the
high bits of the pick, the verifier accepts at the input of the pick. -/
def Passes : Prop := ∀ (T : ℕ) (H : Bytes → Out) (b : Rho × Mat) (c₀ : Challenge) (u : Vec 5 ℤ) (y s : Fin T → Pair) (a : Vec 6 Fq) msg,
  let t := ∑ l, image b.2 (s l); let k := PK.of b t; let hash x : P Out := pure (H x)
  let mu := take 64 (H (take 64 (H k.encode) ++ msg)); let ct := take 48 (H (mu ++ w1Encode (highBits a))); let c := sampleInBall (H ct)
  let z := u + ∑ l, ((y l).1 + scale (c - c₀) (s l).1); let σ := combine k ct c (highBits a) z
  reached k c z = b.2.app (modq u) - scale c₀ (scaleUp (high t)) + ∑ l, image b.2 (y l) - modq (∑ l, ((y l).2 + scale (c - c₀) (s l).2)) +
    scale (c - c₀) (modq (Common.low t)) ∧
  (size z < 524288 - 196 → size (centred (a - reached k c z)) < 261888 →
    recompute hash k msg σ = pure (mu, highBits a, c) ∧ verify hash k msg σ = pure True)

/-- **The signs agree with the verifier.** With the offset u of the program Off in z, the verifier's point starts from the image that Row.offsets gives, and each move
of a candidate at rows 33 to 36 is the move of UseHint at a. -/
def Signs : Prop := (∀ (ρ : Row) (T : ℕ) (b : Rho × Mat) (y s : Fin T → Pair) (c : Challenge) F e β,
    let t := ∑ l, image b.2 (s l)
    reached (PK.of b t) c (ρ.off (b, t) F e β + ∑ l, ((y l).1 + scale (c - ρ.fixed) (s l).1)) = ρ.offsets (b, t) F e β + ∑ l, image b.2 (y l) -
      modq (∑ l, ((y l).2 + scale (c - ρ.fixed) (s l).2)) + scale (c - ρ.fixed) (modq (Common.low t))) ∧
  ∀ (r : Ints) (t : Programs r) o I k f n p, (r.row t).moves I (position o I k f) n p ≠ 0 →
    candidate (ρ := r.row t) I (position o I k f) n p = useHint true (modq (position o I k f) p)

/-! ## An honest run -/
def ask (c : Cell ρ) : Lead D (c.Ans D) := call (Move.ask c)
def hash (y : Bytes) : Lead D Out := call (Move.hash y)
/-- The requests of a session, with the key that programs read. -/
structure Asked (ρ : Row) where
  (gid : Dig) (pk : Public) (file : Bytes) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) (sds sds' : Fin ρ.T → Seed)
  (es : Fin ρ.K → Option (Fin ρ.J)) (live : Fin ρ.K → Option ρ.Fine)
def viewed (r : Asked ρ) : Lead D Dig := do let fd : Dig ← ask D (.file r.gid r.file); ask D (.view r.gid fd r.list r.S)
/-- The sum less all pads and the keys of the attempt j, from public values. -/
def placed (r : Asked ρ) (j : Fin ρ.K) : OptionT (Lead D) (ρ.Low × ρ.Keys) := do
  let lows ← each _ fun l => do need (← ask D (.low r.gid l (r.sds l))).2
  let vw ← viewed D r
  pure (low (r.S j) - ∑ l, lows l j, ← ask D (.order vw r.sds j))
/-- The offset u and the high bits of the pick of the attempt j, from public values. -/
def aimed (r : Asked ρ) (mu : Bytes) (j : Fin ρ.K) : OptionT (Lead D) (Vec 5 ℤ × Top) := do
  let e ← need (r.es j); let x ← placed D r j; let v ← need (offer (ρ.offsets r.pk r.file) x.1 x.2 e); let S' ← need (r.live j)
  let lows ← each _ fun l => do need (← ask D (.low r.gid l (r.sds l))).2
  let pads ← each _ fun l => do need (← ask D (.high r.gid l (r.sds' l))).2
  let a := position v.1 v.2 (r.S j - ∑ l, pad (lows l j) (pads l j).1) (S' - ∑ l, (pads l j).2)
  let cs ← (challenges (hash D) mu v.2 a : Lead D _); let vw ← viewed D r
  let n ← need (pick cs (ρ.rate r.pk v.2 a cs) (← ask D (.rank vw r.sds' j)))
  pure (ρ.off r.pk r.file e (beta x.1), candidate v.2 a n)
/-- A party's code, run by the caller. Its one call of F gets a fresh value. -/
def byCode (p : Code D α) : Lead D α := p.via fun | .inl y => hash D y | .inr (.inl c) => ask D c | .inr (.inr _) => sample (unif Dig)
abbrev Crew := StateT (Fin ρ.T → State ρ) (Lead D)
variable (i : Fin ρ.T)
/-- One request to each party. The game answers for i, and the code of the party l with the piece x l answers for each other. -/
def round (a : Rho × Mat) (x : Fin ρ.T → Pair) (m : Move ρ) : Crew D (Fin ρ.T → m.Reply D) := each _ fun l s =>
  if l = i then (·, s) <$> call m else (fun r => (r.1, update s l r.2)) <$> byCode D (answer D l a (x l) m (s l))
/-- One session on msg with the file F. The coordinator names an index that passes, calls live the attempts that all kept, and asks for one that all flagged.
It gives out a signature on the pick if z is short, the hints lead to its high bits, and at most ω are set. -/
def session (ω : ℕ) (a : Rho × Mat) (x : Fin ρ.T → Pair) (t : Vec 6 Fq) (gid : Dig) (F msg : Bytes) : OptionT (Crew D) Forgery := do
  let all {β : Type} [Inhabited β] (p : Crew D (Fin ρ.T → Option β)) : OptionT (Crew D) (Fin ρ.T → β) := do need (every (← p))
  let c ← all (round D i a x .commit)
  let r : Asked ρ := ⟨gid, (a, t), F, fun l => ((c l).1, (c l).2.1), ∑ l, (c l).2.2, 0, 0, fun _ => none, fun _ => none⟩
  let r := { r with sds := ← all (round D i a x (.open 0 F r.list r.S)) }
  let sets ← (each _ fun j => (placed D r j).run : Lead D _)
  let r := { r with es := fun j => (sets j).bind fun v => if h : ∃ e, (offer (ρ.offsets r.pk F) v.1 v.2 e).isSome then some h.choose else none }
  let kept ← all (round D i a x (.refine 0 r.sds r.es))
  let r := { r with live := fun j => (every fun l => kept l j).map fun v : Fin ρ.T → ρ.Fine => ∑ l, v l }
  let r := { r with sds' := ← all (round D i a x (.reveal 0 msg r.live)) }
  let flags ← all (round D i a x (.sign 0 r.sds'))
  let j ← need (if h : ∃ j, ∀ l, flags l j then some h.choose else none)
  let z ← all (round D i a x (.respond 0 j))
  let k := PK.of a t; let mu ← (digest (hash D) k msg : Lead D _)
  let (u, w) ← need (← ((aimed D r mu j).run : Lead D _))
  let z := u + ∑ l, z l
  let (ct, c) ← (challengeOf (hash D) mu w : Lead D _)
  let σ := combine k ct c w z
  test (size z < 524288 - 196 ∧ (∀ p, useHint (σ.h p) (reached k c z p) = w p) ∧ weight σ.h ≤ ω)
  pure (msg, σ)
/-- The whole run. The caller draws the other pieces by the search, deals the sum of their images, and plays one session. -/
def crew (ω : ℕ) (gid : Dig) (F msg : Bytes) (inp : (Rho × Mat) × List ρ.Samples) : Lead D (Forgery × (Fin ρ.T → State ρ)) := do
  let x ← each _ fun _ => (·.elim 0 (·.1)) <$> sample (D.search 64)
  let rest := ∑ l ∈ univ.erase i, image inp.1.2 (whole (x l))
  let t := (← call (Move.deal rest)).getD 0 + rest
  call (Move.name gid)
  (fun r => (r.1.getD nothing, r.2)) <$> (session D i ω inp.1 x t gid F msg).run.run fun _ => ⟨some t, some gid, [], .empty, [], []⟩
def honest (ω : ℕ) (gid : Dig) (F msg : Bytes) : Adversary D := fun inp => Prod.fst <$> crew D i ω gid F msg inp
/-- The verifier with at most ω hints accepts a signature on msg. The party approved msg, flagged the input and gave one response. -/
def Signed (ω : ℕ) (msg : Bytes) : View ρ Forgery → Code D Prop := Verified D fun v input =>
  weight v.out.2.h ≤ ω ∧ v.out.1 = msg ∧ v.state.approved = [msg] ∧ input ∈ v.state.flagged ∧ v.state.books.res = 1
/-- **All reach one pick.** The game's party and another party of an honest run never flag an attempt on different sets, inputs or vectors c'. Each result is
nothing or a signature at a flagged input, so the honest run wins neither way. -/
def Agrees : Prop := ∀ (ρ : Row) (D : Draws ρ) i ω gid F msg,
  odds D (answer D i) (crew D i ω gid F msg) (fun v => pure (∃ l ≠ i, ∃ f f' ready ready' j, ∃ r ∈ ready j, ∃ r' ∈ ready' j,
    v.state.sessions = [.flagged f ready] ∧ (v.out.2 l).sessions = [.flagged f' ready'] ∧ (r.I, r.input, r.c) ≠ (r'.I, r'.input, r'.c))) = 0 ∧
  odds D (answer D i) (honest D i ω gid F msg) (fun v => do pure (v.out ≠ nothing ∧ ¬ (← Signed D ω msg v))) = 0 ∧
  ∀ w, chance D i w (honest D i ω gid F msg) = 0
/-- **The honest run can sign at each row,** for each score and each Off that is short on the file at the key 0 and β = 0 (Witness/Offset). The path in the proof has the matrix 0, which is not good, keys and
nonces 0 and a constant hash, so no rate follows. -/
def RowsSign : Prop := ∀ r ∈ rows, ∀ off rate F, (∀ e, size (off ((0, 0), 0) F e 0) < 524288 - 196) →
  ∃ D : Draws (r.row (widest r off rate)), D.Near (r.choice (1 / 2 ^ 60) 0) ∧
    ∀ i gid msg, 0 < odds D (answer D i) (honest D i 55 gid F msg) (Signed D 55 msg)
/-- The caller guesses the piece x, deals minus its image, and signs under the key t = 0 with z = 0. -/
def guess (x : Pair) (msg : Bytes) : Adversary D := fun (a, _) => do
  discard (call (Move.deal (-image a.2 (whole x))))
  pure (msg, ⟨(← challengeOf (hash D) (← digest (hash D) (.of a 0) msg) 0).1, 0, fun _ => false⟩)
/-- **A known piece loses the game.** Both wins have at least the chance that the search gives x, and they are sure if the sampler always gives x. -/
def Wins : Prop := ∀ (ρ : Row) (D : Draws ρ) i w x msg,
  ((D.search 64).toOuterMeasure {r | ∃ l, r = some (x, l)}).toReal ≤ chance D i w (guess D x msg) ∧
  (D.piece = pure (some x) → (∀ s, ρ.check x s) → chance D i w (guess D x msg) = 1)

/-! ## Controls -/
/-- **Candidates must agree off I.** If they do, a uniform index gives a named string as candidate n with a chance of at most 16^(n_R - 1536). Without this rule,
each list w of distinct strings is the list of candidates of some distinct moves, whatever the index, so all inputs are known before Reveal. -/
def Named : Prop := ∀ ρ : Row, (ρ.L : ℕ) ∣ 523776 → (ρ.L0 : ℕ) ∣ 523776 → ∀ o (I : ρ.Places) r,
  ((∀ a n, ∀ p ∉ I.1, ρ.moves I a n p = 0) → ∀ n w,
    ((unif ρ.Index).toOuterMeasure {k | candidate I (position o I k r) n = w}).toReal ≤ 16 ^ (ρ.nR - 1536 : ℤ)) ∧
  ∀ w : Fin ρ.G → Top, Injective w → ∃ moves, (∀ I a, Injective (moves I a)) ∧
    ∀ k n, candidate (ρ := { ρ with moves := moves }) I (position o I k r) n = w n
/-- **Offsets must not read the scored rows.** At each row, and on some keys of the order, a fixed image passes (C4) and gives a set with a chance of at most 2^-14,
while some image that reads the whole sum always does. -/
def Steered : Prop := ∀ r ∈ rows, ∀ t : Programs r, ∃ keys : (r.row t).Keys,
  (∀ o, ((unif (r.row t).Low).toOuterMeasure {x | (places o x keys).isSome}).toReal ≤ 1 / 2 ^ 14) ∧
  ∃ o : (r.row t).Low → Vec 6 Fq, ∀ x, (places (o x) x keys).isSome
/-- The chance that the simulator arms and plants at the candidate of rank u, for the list cs that shows and the scores s. -/
def planted (cs : Fin ρ.G → Challenge) (s : Fin ρ.G → ℕ) (u : Fin ρ.k) : ℝ :=
  (((coin (ρ.g / ρ.k / ρ.M)).bind fun b => (unif (Fin ρ.g)).map fun n : Fin ρ.g => b ∧ (among cs (earlier cs) n).bind (Sim.ranked cs s) = some u) True).toReal
/-- **g/k must not pass M.** With g fit values this chance is 1/(M k), as in the ideal game, if g/k ≤ M, and it is less if not. -/
def Armed : Prop := ∀ ρ : Row, 0 < ρ.M → ρ.k ≤ ρ.g → ∀ (cs : Fin ρ.G → Challenge) s u, #(firsts cs) = ρ.g →
  (ρ.g / ρ.k ≤ ρ.M → planted cs s u = 1 / (ρ.M * ρ.k)) ∧ (ρ.M < ρ.g / ρ.k → planted cs s u < 1 / (ρ.M * ρ.k))
/-- **The rank must stay hidden until the scores are named.** A uniform rank gives a candidate n with a chance of at most 1/k. For a known rank, some scores
give any of the first g fit candidates, the worst among them. -/
def Known : Prop := ∀ ρ : Row, ρ.k ≤ ρ.g → ∀ (cs : Fin ρ.G → Challenge) n, #(firsts cs) = ρ.g →
  (∀ s, ((unif (Fin ρ.k)).toOuterMeasure {u | pick cs s u = some n}).toReal ≤ 1 / ρ.k) ∧ (n ∈ firsts cs → ∀ u, ∃ s, pick cs s u = some n)
end RimeCapped.Levers.Wit
