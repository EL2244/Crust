import ExactSeeds.Prep.Statement.Ideal
import ExactSeeds.Statement.KeyBatch
/-! # Key generation as an ideal step, against the functionality of the engine

The ideal step has the engine's side for honest parties, and runs no program. When the adversary asks, it draws a seed and a key, once
for each name, and shows the seed and `t`. The seed is uniform and the coefficients of the key are uniform in `[-4, 4]` and independent,
in place of the standard's expansion by hashes. Then the step gives points to the parties that pass, or it shows the key and lets nobody
pass. The claim is that the engine's functionality, on programs that compute a run of `Statement.KeyBatch`, is this step with a
simulator, exactly.

The link and the reading are free here. So the claim alone does not say that the points are those of the key, that the places from the
round of the seed on show only the seed and `t`, or that the link is easy to compute. `Statement.KeyEngine` states it at the written link
and reading.

The simulator asks for the draw in the first call that shows a place of the round of the seed or a later one, or that gives a verdict
of *pass* after the last round, also if this verdict fails. A spoil or a false tie before that shows a key that nobody gets. The adversary
sees the seed and `t` before it lets a key pass, and may start many names, so it chooses among draws. `Statement.KeyDraws` counts them.

**Not covered.** Pieces of parties, keys for tags and covers, own keys, the name `kid`, `K` and `tr`, the work of the simulator, and
one game in which these points serve as the lasting wires of a preparation on the same seeds. ExpandA is any fixed function. -/
noncomputable section
namespace ExactSeeds.Prep.Key
open Classical Finset Function Common KeyBatch
open SeedEngine (Setting)
open SeedEngine.Setting (put known User Adv Both Hash user adversary func)

variable {G : Setting} [G.Chosen] {c g : ℕ}

/-! ## The ideal step -/

/-- How the profile reads a program: the value of each output from the residues of the key, and the seed and `t` from the public
values. -/
structure Reading (G : Setting) where
  wire : G.Program → Sharings → (s : G.S) → G.Out s → (G.kind s).P
  shows : G.Program → G.Replies → Rho × Vec 6 Fq
/-- Calls of the adversary. `look` shows the state without its hidden parts. A spoil shows the seed, the key and the private values. -/
inductive Ask (G : Setting)
  | hash (z : G.Hash)
  | fix (known : G.Program → G.Dg → G.Sets → G.Stream)
  | points
  | go (i : G.H) (n : ℕ)
  | look
  | take (i : G.H) (n : ℕ)
  | draw (rid : G.Dg)
  | spoil (rid : G.Dg)
  | judge (i : G.H) (n : ℕ) (o : Option (G.Dg × G.Replies × G.Outs))
@[reducible] def Ask.Ans : Ask G → Type
  | .hash z => Hash.Ans G z
  | .points => G.H → G.Lass
  | .look => G.Func
  | .draw _ => Option (Rho × Vec 6 Fq)
  | .spoil _ => Option (Rho × Pair × (G.H → Option G.Priv))
  | _ => Unit
/-- The state of the engine's functionality, of which honest parties use their side, and the seed and key of each name. -/
abbrev State (G : Setting) := G.Func × (G.Dg → Option (Rho × Pair))
section Step
variable (X : G.Profile) (M : G.Program → G.Matching) (L : Reading G) (expandA : Rho → Mat)
/-- The side of the adversary. A key is drawn once, after all honest targets have joined. A spoil needs that nobody has passed, and a
pass needs that the key is drawn and not spoiled. All that pass take one digest, and public values that hold the seed and `t`.
Other public values may differ between parties, so honest code outside reads the seed and `t` only. The adversary names the digest,
which must be new in this step alone. After it has seen the seed and `t`, it also names the points of all members of `C⁺`, honest ones
too, and these fix all other points. It may let one holder alone pass. -/
def generating : (c : Ask G) → State G → Prog G.Hash (Hash.Ans G) (c.Ans × State G)
  | .hash z, s => (·, s) <$> call z
  | .fix k, (s, v) => (fun a => (a.1, a.2, v)) <$> adversary M (.fix k) s
  | .points, (s, v) => (fun a => (a.1, a.2, v)) <$> adversary M .points s
  | .go i n, (s, v) => (fun a => (a.1, a.2, v)) <$> adversary M (.go i n) s
  | .look, (s, v) => pure (bare s, s, v)
  | .take i n, (s, v) => pure ((), match s.stand i n with
    | .going rid r => { s with stand := put s.stand i n (.going rid (r + 1)), entry := put s.entry i n none }
    | _ => s, v)
  | .draw rid, (s, v) => if ∃ R ∈ s.records rid, R.Joined then do
      let k ← (v rid).elim (do pure (← sample (unif Rho), ← sample Stock.key)) pure
      pure (some (k.1, image (expandA k.1) k.2), s, update v rid (some k))
    else pure (none, s, v)
  | .spoil rid, (s, v) => match s.records rid with
    | some R => if R.Joined ∧ R.first = none then do
        let k ← (v rid).elim (do pure (← sample (unif Rho), ← sample Stock.key)) pure
        pure (some (k.1, k.2, R.priv), s.note rid { R with spoiled := True }, update v rid (some k))
      else pure (none, s, v)
    | none => pure (none, s, v)
  | .judge i n o, (s, v) => pure ((),
    let fail := { s with stand := put s.stand i n .over }
    match s.stand i n, o with
    | .going rid _, some (d, shown, y) =>
      match s.records rid, v rid with
      | some R, some k =>
        if ¬ R.spoiled ∧ L.shows R.req.prog shown = (k.1, image (expandA k.1) k.2) ∧
            (R.first.elim (s.made d = none) fun a => a.1 = d) then
          let P := R.req.prog
          let y := (R.first.map (·.2)).getD y
          let value := L.wire P (sharings k.2)
          let address {k} (u : G.Output k) := u.tag.map fun a => (⟨rid, a, u.wire.slot, u.knows⟩ : G.Address)
          { s.note rid { R with first := some (d, y) } with
            stand := put s.stand i n (.passed ⟨d, shown, fun k o => (P.out k o).map fun u => ⟨address u,
              (G.kind k).pts.fill ((G.kind k).slot u.wire.slot) G.plus.1 (value k o) (y k o) i, none⟩⟩)
            made := update s.made d (some fun k o => (P.out k o).map fun u => (address u, value k o))
            holds := fun j d' => s.holds j d' ∨ (j = i ∧ d' = d) }
        else fail
      | _, _ => fail
    | .going .., none | .joined _, _ => fail
    | _, _ => s, v)
/-- The ideal step over the random oracle. -/
def step : Env (G.User ⊕ Ask G) (Two (User.Ans G) Ask.Ans) where
  σ := State G × G.oracle.σ
  start := G.oracle.start.map fun T => ((⟨fun _ => Classical.arbitrary _, none, fun _ _ => none, 0, fun _ => none,
    fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none, fun _ _ => False,
    fun _ _ _ => none⟩, fun _ => none), T)
  answer := under G.oracle.answer fun
    | .inl c => fun (s, v) => (fun a => (a.1, a.2, v)) <$> user X c s
    | .inr c => generating M L expandA c
end Step

/-! ## Programs that generate a key -/

/-- The hidden stream from residues and a rest, the round in which the seed begins to open, the test of the ties that are entered
after some rounds, and the values of open places. -/
structure Link (G : Setting) (c g : ℕ) where
  Rest : Type
  rest : G.Program → PMF Rest
  build : G.Program → (G.Sets → Option G.Stream) → Residues c g → Rest → G.Stream
  seed : G.Program → ℕ
  Ties : G.Program → (G.Sets → Option G.Stream) → G.Replies → ℕ → Early c g → Prop
  read : G.Program → Opened c g → G.Replies
variable (K : Link G c g) (L : Reading G) (expandA : Rho → Mat)
/-- **The program computes a run of key generation.** It is plain but for its public tests, and has no sum and no carried wire. -/
structure Generates (P : G.Program) : Prop where
  plain : Plain { P with test := fun _ _ => True }
  alone : (∀ p S term ws cut fixed, P.role p ≠ .sum S term ws cut fixed) ∧ ∀ s x, P.reads s x = none
  streams : ∀ t, unif G.Stream = do pure (K.build P t (← draw c g) (← K.rest P))
  first : ∀ t e o, K.Ties P t e 0 o
  stay : ∀ t e e' r r' o, r ≤ r' → (∀ p, P.round p ≤ r → e p = e' p) → K.Ties P t e' r' o → K.Ties P t e r o
  early : ∀ o rho t rho' t' p, P.round p < K.seed P → K.read P ⟨o, rho, t⟩ p = K.read P ⟨o, rho', t'⟩ p
  values : ∀ (h : G.Hand) x e r (y : Run c g) κ, P.Values h → y.expandA = expandA → (∀ F, y.True F) →
    h.t G.plus = K.build P (known h.t) y.ξ κ →
    let run := P.run h x e r
    let ties := K.Ties P (known h.t) e r y.early
    (ties → ∀ p how, P.Opens p how → P.round p ≤ r + 1 → P.truth h x run p = K.read P y.opened p) ∧
    (P.depth ≤ r → ((P.Linked → P.gap h run = 0) ↔ ties) ∧ (ties →
      ((∀ ρ, 1 ≤ ρ → ρ ≤ P.depth → P.test ρ (P.pub (P.before (ρ + 1) run))) ↔ y.early.Full) ∧
      ∀ k ∈ y.key, (L.shows P (P.pub run)).1 = y.rho ∧ some (L.shows P (P.pub run)).2 = y.opened.t ∧
        ∀ s o u, P.out s o = some u → P.wire u.wire none h run = L.wire P k s o))

/-! ## The simulator -/

/-- What the simulator keeps of a name: the openings before the seed, a record of its own, the seed and `t` once they are drawn,
and the hidden stream after a spoil. -/
structure Page (G : Setting) (c g : ℕ) where
  (o : Early c g) (R : G.Record) (seen : Option (Rho × Vec 6 Fq)) (a : Option G.Stream)
abbrev Acts (G : Setting) := Prog (Ask G) Ask.Ans
abbrev Book (G : Setting) (c g : ℕ) := G.Dg → Option (Page G c g)
section Simulator
variable (M : G.Program → G.Matching) (s : G.Func) (rid : G.Dg)
/-- The values of all open places, and zeros elsewhere. -/
def Page.values (y : Page G c g) : G.Replies := fun p => if ∃ how, y.R.req.prog.Opens p how then
  K.read y.R.req.prog ⟨y.o, (y.seen.map (·.1)).getD 0, if y.o.Full then y.seen.map (·.2) else none⟩ p else 0
def Page.Ties (y : Page G c g) : Prop := K.Ties y.R.req.prog (known (s.streams y.R.req.prog rid)) y.R.named y.R.stage y.o
/-- It asks for the seed and `t`, if it has not seen them. -/
def asks (y : Page G c g) : Acts G (Page G c g) :=
  if y.seen = none then (fun a => { y with seen := a }) <$> call (R := Ask.Ans) (.draw rid) else pure y
/-- It spoils the run, and draws the hidden stream from the key. -/
def mends (y : Page G c g) : Acts G (Page G c g) := do
  match ← call (R := Ask.Ans) (.spoil rid) with
  | none => pure y
  | some (rho, key, priv) =>
    let ξ ← sample (redraw y.o rho (y.o.gives key)); let κ ← sample (K.rest y.R.req.prog)
    pure { y with a := some (K.build y.R.req.prog (known (s.streams y.R.req.prog rid)) ξ κ), R := { y.R with priv := priv } }
/-- It plays the engine's functionality on its record, and hands on each round taken and each verdict of *fail*. -/
def plays (x : G.Adv) (s' : G.Func) : Acts G (Adv.Ans G x × G.Func) := do
  let r ← (adversary M x s').via fun z => call (R := Ask.Ans) (.hash z)
  match x with
  | .enter i n .. => if r.2.stand i n = s.stand i n then pure () else call (R := Ask.Ans) (.take i n)
  | .judge i n _ => call (R := Ask.Ans) (.judge i n none)
  | _ => pure ()
  pure r
def onPage (x : G.Adv) (y : Page G c g) : Acts G (Adv.Ans G x × Page G c g) :=
  (fun r => (r.1, { y with R := (r.2.records rid).getD y.R })) <$>
    plays M s x { s.note rid y.R with hid := fun _ => y.a.getD (Classical.arbitrary _) }
/-- The test of a pass, on the values of open places. -/
def Page.Passes (y : Page G c g) (i : G.H) (d : G.Dg) (e : G.Replies) : Prop :=
  let P := y.R.req.prog
  (y.R.priv i).isSome ∧ ¬ y.R.spoiled ∧ P.pub e = y.values K ∧ y.o.Full ∧
  (∀ j ∈ P.preparers, j ∉ G.corrupt → ∀ r, 1 ≤ r → r ≤ P.depth + 1 →
    ∃ e', y.R.given j r = some e' ∧ P.pub (P.before r e') = P.before r (y.values K)) ∧
  (∀ p v, y.R.own p = some v → y.R.named p = v) ∧ y.R.first.elim (s.made d = none) fun a => a.1 = d
/-- Before a spoil it answers for open places and verdicts from the openings. -/
def unspoiled : (x : G.Adv) → Page G c g → Acts G (Adv.Ans G x × Page G c g)
  | .show _ places, y => do
    let due (p : G.Place) : Prop := p ∈ places ∧ y.R.req.prog.round p ≤ y.R.stage + 1 ∧ ∃ j, (y.R.priv j).isSome
    let y ← if ∃ p how, due p ∧ y.R.req.prog.Opens p how ∧ K.seed y.R.req.prog ≤ y.R.req.prog.round p then asks rid y else pure y
    pure (fun p => if due p then y.values K p else 0, y)
  | .judge i n (some (d, e, _, z)), y => if y.R.req.prog.span ≤ y.R.stage then do
      let y ← asks rid y
      if y.Passes K s i d e then do
        call (R := Ask.Ans) (.judge i n (some (d, y.values K, z)))
        pure ((), { y with R := { y.R with first := some (d, (y.R.first.map (·.2)).getD z) } })
      else (·, y) <$> call (R := Ask.Ans) (.judge i n none)
    else (·, y) <$> call (R := Ask.Ans) (.judge i n none)
  | x, y => onPage M s rid x y
def simulator : (x : G.Adv) → Book G c g → Acts G (Adv.Ans G x × Book G c g)
  | .hash z, book => (·, book) <$> call (R := Ask.Ans) (.hash z)
  | .fix k, book => (·, book) <$> call (R := Ask.Ans) (.fix k)
  | .points, book => (·, book) <$> call (R := Ask.Ans) .points
  | .go i n, book => (·, book) <$> call (R := Ask.Ans) (.go i n)
  | x, book => call (R := Ask.Ans) .look >>= fun s : G.Func =>
    match (about s x).bind fun rid => (s.records rid).bind fun R => if R.Joined then some (rid, R) else none with
    | none => (fun r => (r.1, book)) <$> plays M s x s
    | some (rid, R) =>
      (book rid).elim ((⟨·, R, none, none⟩) <$> sample (openings c g)) pure >>= fun y =>
      (if x = .spoil rid ∧ y.R.first = none ∧ y.a = none then mends K s rid y else pure y) >>= fun y =>
      (if y.a = none then unspoiled K M s rid x y else onPage M s rid x y) >>= fun r =>
      (if ¬ r.2.Ties K s rid ∧ r.2.a = none then mends K s rid r.2 else pure r.2) >>= fun y =>
      pure (r.1, update book rid (some y))
end Simulator
/-- The ideal step with the simulator, on the calls of the engine's functionality. -/
def simulated (M : G.Program → G.Matching) (X : G.Profile) : Env G.Both (Both.Ans G) :=
  (step X M L expandA).served (σ := Book G c g) (fun
    | .inl x, book => (·, book) <$> call (R := Two (User.Ans G) Ask.Ans) (.inl x)
    | .inr x, book => (simulator K M x book).via fun y => call (R := Two (User.Ans G) Ask.Ans) (.inr y)) fun _ => none

/-! ## The claims -/

/-- **The functionality of the engine realizes the ideal step exactly,** if all programs of the profile meet the rules and compute
runs of key generation under some link and reading. What the outputs hold and what opens is fixed only by the reading and the link
of `Statement.KeyProgram`. -/
def Realizes : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (c g : ℕ) (K : Link G c g) (L : Reading G)
    (expandA : Rho → Mat), G.Ok → X.Ok M → (∀ x y, X.parse x = some y → Generates K L expandA y.prog) →
  ∀ (α : Type) (E : Prog G.Both (Both.Ans G) α), (func X M).law E = (simulated K L expandA M X).law E
/-- **Draws are counted in each call.** Only a call that shows places or gives a verdict of *pass* asks for a draw, and for one at most. A page that
has seen the seed asks for none, and neither does a show of places before the round of the seed. -/
def Counted : Prop := ∀ (G : Setting) [G.Chosen] (M : G.Program → G.Matching) (c g : ℕ) (K : Link G c g) (x : G.Adv) (book : Book G c g),
  let draws : Ask G → Bool := fun | .draw _ => true | _ => false
  (simulator K M x book).Calls draws 1 ∧
  ((match x with | .show .. | .judge _ _ (some _) => False | _ => True) → (simulator K M x book).Calls draws 0) ∧
  (∀ s rid (y : Page G c g), y.seen ≠ none → (unspoiled K M s rid x y).Calls draws 0) ∧
  ∀ s rid places (y : Page G c g), (∀ p ∈ places, y.R.req.prog.round p < K.seed y.R.req.prog) →
    (unspoiled K M s rid (.show rid places) y).Calls draws 0
end ExactSeeds.Prep.Key
