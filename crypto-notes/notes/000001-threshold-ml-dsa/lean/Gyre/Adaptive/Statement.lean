import Gyre.Engine.Statement.Sharing
/-! # Gyre's engine under adaptive corruption

The game is that of `Gyre/Engine` with no party corrupt at the start. The adversary may corrupt a party at any time, and the party
then *falls*. At most `f` parties fall, where `2f + 1 ≤ T`, so 17 of 25 bears 8. A fall shows the coins of all the party's
processes, its points from every dealing, its stored shares and all its pads, old and new. Nothing is erased. After the fall the
adversary speaks for the party. There is one committee, with key generation and signing.

The five ideal parts of the static game stay, and coins are independent and uniform. This assumes more than it does there. At a fall
the reduction changes points that were sent, coins and pads, and real ciphertexts, streams and seeds would fix them. The ideal parts
stand for outputs of a hash on secret keys that is programmed at a fall, and that step is proved in proofs/adaptive-gyre.md alone.

The target is ordinary forgery in the stock game with `t` given. `G` is called classically, and the mean over `ρ` is an assumption on
a fixed ExpandA. Left out: resharing, the strong form, quantum calls of `G`, progress, and the common game of `Common.Threshold`.

The reduction knows no corrupt set ahead. It runs on coins of its own and moves each release by a polynomial that vanishes at
the fallen parties. At a fall it first changes its coins and pads, so that they explain all that was shown. This solves a linear
system, at about `2^55` steps for each attempt and fall, so `2^122` at 17 of 25 and `2^64` attempts. The figure is an estimate, and no
claim counts steps. -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
open scoped BigOperators
variable {p : Setup} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- A move of the static game, a fall, or a statement of a fallen party. -/
inductive Move (p : Setup)
  | old (mv : Engine.Move p) | fall (j : Party p) | say (j : Party p) (sid : Sid p) (y : Statement p)
abbrev Adversary (p : Setup) := Prog (Move p) (fun _ => List Fq) (Name p × Bytes × Sig)
/-- The fallen parties, the coins in use, and what is added to each pad. In the real game the last two never change. -/
structure Inner (p : Setup) where (fallen : Finset (Party p)) (coins : Coins p) (extra : PadIn p → Fq)

section Host
variable {Q σ : Type} {R : Q → Type}
/-- The points of party `j` in the dealing of process `n`, with `r` rows. -/
def pointsFrom (ω : Coins p) (r n : ℕ) (j : Party p) : List Fq := List.ofFn fun t => (trim r (ω.of n) t).at j
/-- The history of party `j`: its coins, its points from each process that has dealt, and its stored shares. -/
def history (ω : Coins p) (s : State p) (j : Party p) : List Fq :=
  (s.procs.zipIdx.flatMap fun x => (if x.1.party = j then (List.ofFn (ω.of x.2)).flatMap List.ofFn else []) ++
    x.1.own.elim [] fun k => pointsFrom ω k.rows x.2 j) ++
  s.disk.flatMap fun x => if x.1 = j then List.ofFn x.2.2 else []
/-- Each pad is read with its addition. -/
def withExtra {α : Type} (e : PadIn p → Fq) (c : Act p Q R α) : Act p Q R α := c.via fun
  | .inr (.inr x) => (· + e x) <$> padOf x
  | .inr (.inl x) => hashG x
  | .inl a => call (R := Two R Ask.Reply) (.inl a)
/-- Dealing, as in the static game with the fallen parties as the corrupt ones. -/
def deal (u : Inner p) (n : ℕ) (x : Proc p) (M : Members p) (s : State p) : Act p Q R (List Fq × State p) :=
  if x.members = none ∧ M x.party = some n ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      ∀ i ∉ u.fallen, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task then do
    let r := rowsOf (x.task, M)
    let k := header r (u.coins.of n) (← hashG ((x.task, M), .inl (x.party, none)))
    pure (u.fallen.toList.flatMap (pointsFrom u.coins r n) ++ (List.ofFn k.sigma).flatMap List.ofFn,
      { s with procs := s.procs.set n { x with members := some M, own := some k } })
  else pure ([], s)
/-- The test of the dealings. A header is one that its dealer made while honest, or a fallen dealer's with points of its choice. -/
def test (u : Inner p) (n : ℕ) (x : Proc p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (s : State p) :
    Act p Q R (State p) := x.members.elim (pure s) fun M => if x.halted ∨ x.view ≠ [] then pure s else do
  let γ ← each p.N fun i => hashG ((x.task, M), .inl (i, (h i).bind (·.points)))
  let fine (i : Party p) (k : Header p) := (i ∈ u.fallen ∧ k.points.isSome ∧ k.gamma = γ i ∨
      ∃ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task ∧ y.members = some M ∧ y.own = some k) ∧
    ∑ e, point x.party ^ e.val • k.sigma e = total k.gamma (pointsOf u.coins M h i x.party)
  let x' : Proc p := if x.party ∈ D ∧ p.T ≤ #D ∧ ∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i, fine i k else h i = none
    then { x with view := [.dealt D h] } else { x with halted := true }
  pure { s with procs := s.procs.set n x' }
/-- The answer to every move. `hook` acts at a release after a lock, and `mend` at a fall. -/
def answer (hook : Inner p → Hook p Q R σ) (mend : Party p → State p → Inner p → σ → State p × Inner p) :
    Move p → (State p × Inner p) × σ → Act p Q R (List Fq × (State p × Inner p) × σ)
  | .fall j, ((s, u), z) => pure <| if j ∉ u.fallen ∧ #u.fallen < p.f then
      let (s, u) := mend j s u z; (history u.coins s j, (s, { u with fallen := insert j u.fallen }), z) else ([], (s, u), z)
  | .say j sid y, ((s, u), z) => pure ([], (if j ∈ u.fallen ∧ (sid.2 j).isSome then { s with said := (j, sid, y) :: s.said } else s, u), z)
  | .old mv, ((s, u), z) =>
    let run := (fun y => (y.1, (y.2.1, u), y.2.2)) <$> withExtra u.extra (Engine.answer Γ H E (hook u) u.coins mv (s, z))
    let skip := pure ([], (s, u), z)
    match mv with
    | .hash _ => run
    | .pad x => if x.2.2.2.2.1 ∈ u.fallen ∨ x.2.2.2.2.2 ∈ u.fallen then (fun r => ([r + u.extra x], (s, u), z)) <$> padOf x else run
    | .start i _ => if i ∈ u.fallen then skip else run
    | mv => match s.procs[mv.proc]? with
      | none => skip
      | some x => if x.party ∈ u.fallen then skip else match mv with
        | .deal n M => (fun y => (y.1, (y.2, u), z)) <$> deal u n x M s
        | .test n D h => (fun y => ([], (y, u), z)) <$> test u n x D h s
        | _ => run
/-- Runs the adversary on fresh coins, with `G` and the pads as private random oracles. -/
def play (hook : Inner p → Hook p Q R σ) (mend : Party p → State p → Inner p → σ → State p × Inner p) (z : σ) (𝒜 : Adversary p) :
    Prog Q R ((Name p × Bytes × Sig) × (State p × Inner p) × σ) := do
  let ω ← sample (unif (Coins p))
  aside Ask.law (𝒜.serve (answer Γ H E hook mend) ((⟨[], [], [], [], []⟩, ⟨∅, ω, 0⟩), z))
end Host

/-- At one place of one batch under this name, `T` listed members have fallen by the end or vouched for the message. -/
def Excused (s : State p) (F : Finset (Party p)) (name : Name p) (m : Bytes) : Prop :=
  ∃ w B, ∃ M : Members p, ∃ V, p.T ≤ #{j | (M j).isSome ∧ (j ∈ F ∨ (j, (Task.sign name w B, M), Statement.vouch (V ++ [.message m])) ∈ s.said)}
/-- The win of the static game, with a narrower excuse that is read at the end. Only a process that is honest stores a share. -/
def game (NG N : ℕ) (𝒜 : Adversary p) : (World.plain H E).Prog Prop := do
  let ((name, m, σ), (s, u), _) ← play Γ H E (fun _ _ _ _ _ _ v z => pure (v, z)) (fun _ s u _ => (s, u)) () 𝒜
  pure ((← accepts (World.plain H E).hash 55 (.of (name.rho, E name.rho) name.t) m σ) ∧ (∃ i, (s.stored i name).isSome) ∧
    ¬ Excused s u.fallen name m ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)

/-! ## The reduction
It runs the program on the sharings of its own coins (`sharing`, `keyPoly`), also at a transcript that a read of a pad names. By
`OnShares` this is the program that the parties run on their shares. -/
section Reduction
variable {Q : Type} {R : Q → Type}
abbrev Cache (p : Setup) := List (Sid p × View p × List Fq)
/-- The polynomial that is 1 at 0 and vanishes on `F`. -/
def bump (F : Finset (Party p)) : Fq[X] := ∏ c ∈ F, (1 - C (point c)⁻¹ * X)
/-- The coefficients of `bump F - bump (insert j F)`, which vanishes at 0 and on `F`. -/
def dent (F : Finset (Party p)) (j : Party p) : Poly p := fun k => (C (point j)⁻¹ * X * bump F).coeff k
/-- Each row gains a multiple of `c`. -/
def plus (ω : Coins p) (U : Fin p.procs → Rows p Fq) (c : Poly p) : Coins p := fun n r => ω n r + U n r • c
/-- The sharings that the batch opens at its next step after the transcript `V`, and their values. -/
def held (ω : Coins p) (sid : Sid p) (V : View p) : List Fq[X] := (sharing Γ H E ω sid V).1.front.2.1
def values (ω : Coins p) (sid : Sid p) (V : View p) : List Fq := (held Γ H E ω sid V).map (eval 0)
/-- The batch is key generation number `g`, or signs under it. -/
def Chosen (g : ℕ) (s : State p) (sid : Sid p) : Prop := match sid.1 with
  | .keygen => (s.born ++ [sid.2])[g]? = some sid.2 ∧ sid.2 ∉ s.born.take g
  | .sign name .. => s.born[g]? = some name.members
/-- The vector that a chosen batch opens after its lock, at the transcript `V`. -/
def target (rho : Rho) (t : Vec 6 Fq) (z : Cache p) (sid : Sid p) (V : View p) : List Fq := match sid.1 with
  | .keygen => if V.getLast? = some .echoed then
      List.ofFn fun k : Fin 16 => ((nth rho (2 * k)).val + 256 * (nth rho (2 * k + 1)).val : ℕ) else List.ofFn t
  | .sign .. => (z.find? fun y => y.1 = sid ∧ y.2.1 = V).elim [] (·.2.2)
/-- As in the static reduction: shares move so that they open to the target and keep their values at the fallen parties. -/
def planted (g N : ℕ) (rho : Rho) (t : Vec 6 Fq) (attempt : List Fq × Bytes → Prog Q R (List (List Fq))) (u : Inner p) :
    Hook p Q R (Cache p × ℕ) := fun s sid j V note v z =>
  if ¬ Chosen g s sid then pure (v, z) else do
    let z ← if note = [] ∨ (∃ o, (sid, V, o) ∈ z.1) ∨ N < z.2 + note.length then pure z
      else (fun os => (script Γ sid os z.1 Γ.joint V, z.2 + note.length)) <$> note.mapM attempt
    pure (v.mapIdx fun i x => x + (bump u.fallen).eval (point j) *
      ((target rho t z.1 sid V).getD i 0 - (values Γ H E u.coins sid V).getD i 0), z)
/-- A chosen batch that has released a share after its lock. -/
def Spent (g : ℕ) (s : State p) (sid : Sid p) : Prop := Chosen g s sid ∧ ∃ V k, (sid, V, k) ∈ s.first
/-- A system of linear equations in `U`, one number for each row. `U` is zero outside the dealings of parties that have not fallen in
spent batches, and it keeps each header. Added to the values at 0, it gives each release its target and keeps the ends of checks. -/
def Solves (g : ℕ) (aim : Sid p → View p → List Fq) (F : Finset (Party p)) (ω : Coins p) (s : State p)
    (U : Fin p.procs → Rows p Fq) : Prop :=
  (∀ n, U n = 0 ∨ ∃ x ∈ s.procs[n.val]?, x.party ∉ F ∧ ∃ M ∈ x.members, Spent g s (x.task, M) ∧
    ∀ k ∈ x.own, total k.gamma (trim k.rows (U n)) = 0) ∧
  ∀ i sid V v, (i, sid, .shares V v) ∈ s.said → i ∉ F → Spent g s sid → (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4} : Set ℕ) →
    values Γ H E (plus ω U (Pi.single 0 1)) sid V = if ∃ k, (sid, V, k) ∈ s.first then aim sid V else values Γ H E ω sid V
/-- The first solution in lexicographic order, or 0. The system is affine (`Linear`), so elimination finds it, with pivots from the last
unknown. Batches share the change of the key alone (`Linear` and `Apart`), so elimination runs batch by batch. At 17 of 25 with 25
dealers, an attempt adds `m` = 3,124 equations (3,764 if it is accepted) in `n` = 201,600 unknowns. A batch of `B` attempts costs
`m^2 n B^3` steps at each fall, or about `2^41 B^2` for each attempt. The check takes `16^6` claims at most and an attempt has 138,613,
so `B ≤ 121` and the cost is at most about `2^55`. Band opening has up to 3,244 equations (4,524) in 229,100 unknowns and
`B ≤ 106`, which gives the same figure within a bit. A read of a pad costs up to `2f` runs of a batch's program on polynomials,
each with a run of key generation. These are estimates, and no claim counts steps. -/
def least (P : (Fin p.procs → Rows p Fq) → Prop) : Fin p.procs → Rows p Fq :=
  let digits (U : Fin p.procs → Rows p Fq) : List ℕ := (List.ofFn U).flatMap fun v => List.ofFn fun r => (v r).val
  if ∃ U, P U then epsilon fun U => P U ∧ ∀ U', P U' → digits U ≤ digits U' else 0
/-- The addition to a pad that keeps each part when the coins change from `ω` to `ω'`: each member's change goes to its pad with the
first member of the group that has not fallen. -/
def shift (F : Finset (Party p)) (ω ω' : Coins p) : PadIn p → Fq := fun (sid, V, G, v, a, b) =>
  if a < b ∧ b ∈ G \ F ∧ (G \ F).min = a then
    weight G b * ((held Γ H E ω' sid V).getD v 0 - (held Γ H E ω sid V).getD v 0).eval (point b) else 0
/-- At the fall of `j` each row gains a multiple of `dent`, and stored shares and pads follow. -/
def mend (g : ℕ) (rho : Rho) (t : Vec 6 Fq) (j : Party p) (s : State p) (u : Inner p) (z : Cache p × ℕ) : State p × Inner p :=
  let U := least (Solves Γ H E g (target rho t z.1) u.fallen u.coins s)
  let ω := plus u.coins U (dent u.fallen j)
  ({ s with disk := s.disk.map fun x => (x.1, x.2.1, fun i => x.2.2 i +
      (keyPoly Γ H E ω x.2.1 i - keyPoly Γ H E u.coins x.2.1 i).eval (point x.1)) },
    ⟨u.fallen, ω, fun x => u.extra x + if Spent g s x.1 then shift Γ H E u.fallen u.coins ω x else 0⟩)
end Reduction
/-- The forger of the online game. -/
def toOnline (g N : ℕ) (𝒜 : Adversary p) : Online.Forger (.plain H E) := fun pk =>
  (·.1.2) <$> play gyre H E (planted gyre H E g N pk.1.1 pk.2 fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (d, x.2))) (mend gyre H E g pk.1.1 pk.2) ([], 0) 𝒜

/-! ## The claims -/
/-- The adversary calls `G` at most `qG` times and makes at most `a` other moves, reads of pads apart. -/
def Bounded (𝒜 : Adversary p) (qG a : ℕ) : Prop :=
  𝒜.Calls (· matches .old (.hash _)) qG ∧ 𝒜.Calls (fun x => !(x matches .old (.hash _) || x matches .old (.pad _))) a
/-- `U` and `U'` agree at the processes that `M` lists for the dealers of `D` whose headers have no points. -/
def SameAt (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (U U' : Fin p.procs → Rows p Fq) : Prop :=
  ∀ i ∈ D, (h i).bind (·.points) = none → nth U ((M i).getD 0) = nth U' ((M i).getD 0)
/-- The equations of `Solves` are linear, and each reads few unknowns. The number of values at a node is fixed. At a node that shows or tells, each
value is affine in `U`, and it reads the batch's dealers whose headers have no points and the change of the key alone. The change of
the key is affine in `U` too, and it reads such dealers of its key generation alone. -/
def Linear (Γ : Suite) : Prop := ∀ (p : Setup) H E (ω : Coins p) (sid : Sid p),
  let val (U : Fin p.procs → Rows p Fq) := values Γ H E (plus ω U (Pi.single 0 1)) sid
  let key (U : Fin p.procs → Rows p Fq) (c) := (sid.1.keyPoly Γ H E (plus ω U (Pi.single 0 1)) c).eval 0
  let Opens (V : View p) := (skeleton Γ H E sid V).1.front.1 ∈ ({3, 4} : Set ℕ)
  (∀ V U U', (val U V).length = (val U' V).length) ∧
  (∀ V U U' (a : Fq) j, Opens V →
    (val (U + a • (U' - U)) V).getD j 0 = (val U V).getD j 0 + a * ((val U' V).getD j 0 - (val U V).getD j 0)) ∧
  (∀ D h V U U', Opens (.dealt D h :: V) → SameAt sid.2 D h U U' → key U = key U' → val U (.dealt D h :: V) = val U' (.dealt D h :: V)) ∧
  (∀ U U' (a : Fq) c, key (U + a • (U' - U)) c = key U c + a * (key U' c - key U c)) ∧
  ∀ M D h V rho t w B U U', sid.1 = .sign ⟨M, .dealt D h :: V, rho, t⟩ w B → SameAt M D h U U' → key U = key U'
/-- Each dealer of `V` whose header has no points is listed with a process of its own, which joined the batch `sid`. -/
def Joined (s : State p) (sid : Sid p) (V : View p) : Prop := ∀ D h W, V = .dealt D h :: W → ∀ i ∈ D, (h i).bind (·.points) = none →
  ∃ y ∈ s.procs[(sid.2 i).getD 0]?, y.party = i ∧ y.task = sid.1 ∧ y.members = some sid.2
/-- Wherever a run of the reduction stops, the dealers that an equation of `Solves` reads joined its batch, and those that the change of
its key reads joined that key generation. A process holds one task and one list, so batches share the change of the key alone. -/
def Apart (Γ : Suite) : Prop := ∀ (p : Setup) H E (Q : Type) (R : Q → Type) g N rho t (attempt : _ → Prog Q R _) (𝒜 : Adversary p),
  play Γ H E (planted Γ H E g N rho t attempt) (mend Γ H E g rho t) ([], 0) 𝒜 |> Leaves fun (_, (s, u), _) =>
    ∀ i sid V v, (i, sid, .shares V v) ∈ s.said → i ∉ u.fallen →
      Joined s sid V ∧ ∀ name w B, sid.1 = .sign name w B → Joined s (.keygen, name.members) name.view
/-- A program on polynomials, with each value read at the point `y`. -/
def readAt (y : Fq) : Plan Fq[X] → Plan Fq
  | .sum v k => .sum (v.map (eval y)) fun o => readAt y (k o)
  | .coin k => .coin fun r => readAt y (k r)
  | .echo k => .echo (readAt y k)
  | .show v n k => .show (v.map (eval y)) n fun o => readAt y (k o)
  | .tell v k => .tell (v.map (eval y)) (readAt y k)
  | .lock k => .lock (readAt y k)
  | .ask k => .ask fun m => readAt y (k m)
  | .store rho t s1 => .store rho t fun i => (s1 i).eval y
  | .stop => .stop
/-- The program on shares is the program on polynomials, read at a point. After each transcript, the rest of the program, with the share
that it stores, and the mark of the lock agree. -/
def OnShares (Γ : Suite) : Prop := ∀ (p : Setup) H E n (s1 : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (task : Task p) (V : View p) (y : Fq),
  let c := (programIn Γ H E n s1 τ task).run V
  (program Γ H E n (fun i => (s1 i).eval y) (fun x => (τ x).eval y) task).run V = (readAt y c.1, c.2)
/-- The bound of the static game holds as it stands. `N` caps attempts, and `p.N` is the number of parties. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), p.Ok → p.C = ∅ → Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.game W false (toOnline H E g N 𝒜)) + (qG + p.N * a) * luck p ∧
  ∀ g, Online.Starts W (toOnline H E g N 𝒜) N
/-- From the engine under adaptive corruption to the stock signer and ML-DSA-65's own MLWE instance. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), p.Ok → p.C = ∅ → Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N 𝒜)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N 𝒜) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (qG + p.N * a) * luck p
end Gyre.Adaptive
