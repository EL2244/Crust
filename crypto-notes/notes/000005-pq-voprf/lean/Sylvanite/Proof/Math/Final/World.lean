import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Spec.Final.RedForger
/-!
The hybrid worlds between the real and the ideal POPRF game, the probabilities compared across them, and the laws that
they need.
-/
open ENNReal
namespace Sylvanite.Final
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type}

/-- The adversary with its classical hash queries turned into calls of the game. -/
def Model.expose {M : Model Q R} {G α : Type} {RG : G → Type} (A : M.Adv G RG α) :
    M.Adv (Q ⊕ G) (SumR R RG) α :=
  A.subst fun
    | .inl (.inl e) => alone (Comp.ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inl e))
    | .inl (.inr q) => call (RG := SumR R RG) (.inl q)
    | .inr g => call (RG := SumR R RG) (.inr g)

/-- Where outputs come from. `real`: from the hash function. `inf`: from the random function,
without limit. `lim`: with the limit. `out`: the same, and last queries are told by their
outputs. -/
inductive Mode | real | inf | lim | out
  deriving DecidableEq

namespace Scheme
variable (S : Scheme Q R Leak) (L : S.Last) (X : S.ClientSim) {M : Model Q R} {α : Type}

/-- Secret key, public key, name. -/
abbrev Key := S.SK × Bytes × Bytes
abbrev Drawn := Leak × Option S.Key

noncomputable def gen : Comp Q R S.Drawn := do
  let (l, k) ← Comp.coin S.seed >>= S.keyGen
  k.elim (pure (l, none)) fun k => (fun n => (l, some (k.1, k.2, n))) <$> L.name (S.ref k.1)

/-- `u` independent keys. -/
noncomputable def tape : ℕ → Comp Q R (List S.Drawn)
  | 0 => pure []
  | u + 1 => do let ks ← tape u; (fun k => ks ++ [k]) <$> S.gen L

/-- No two keys have one name. -/
def Distinct (all : List S.Drawn) : Prop := (all.filterMap fun k => k.2.map (·.2.2)).Nodup

structure World where
  book : Book := {}
  keys : List (Option S.Key) := []
  labels : List (ℕ × Bytes) := []
  sessions : List (Option X.St) := []
  /-- The points at which an output was shown or tested. -/
  claims : List Triple := []
  fn : Fn := {}
  /-- Some query that is not the last one of an evaluation had the output in its answer. -/
  fp : Bool := false

/-- The mode, whether false positives are looked for, where key number `n` comes from, and the keys that last queries are matched with. -/
structure Cfg where
  mode : Mode
  watch : Bool
  draw : ℕ → Comp Q R (Option S.Drawn)
  search : List (Option S.Key) → List (Option S.Key)

/-- Keys are made when asked for. -/
noncomputable def late (m : Mode) : S.Cfg := ⟨m, false, fun _ => some <$> S.gen L, id⟩
/-- Keys come from `all`, and only those given out are searched. -/
def own (m : Mode) (all : List S.Drawn) : S.Cfg := ⟨m, false, fun n => pure all[n]?, id⟩
/-- Keys come from `all`, and all are searched. -/
def ahead (m : Mode) (w : Bool) (all : List S.Drawn) : S.Cfg :=
  ⟨m, w, fun n => pure all[n]?, fun _ => all.map Prod.snd⟩

variable {S} in
def look (K : List (Option S.Key)) (nm : Bytes) : Option (S.SK × ℕ) :=
  S.find (K.map (·.map fun k => (k.1, k.2.1))) (K.map (·.map (·.2.2))) nm

variable {X} in
/-- Pays for a point, or records a refusal. -/
def pay (s : S.World X) (p : Triple) : Bool × Fn :=
  if (s.keys.getD p.1 none).isNone then (false, { s.fn with refused := true })
  else if p.1 ∈ s.book.corrupt ∨ p ∈ s.fn.used then (true, s.fn)
  else if (s.fn.used.countP fun u => (u.1, u.2.1) = (p.1, p.2.1)) < s.book.cnt p.1 p.2.1 * S.nOut then
    (true, { s.fn with used := p :: s.fn.used })
  else (false, { s.fn with refused := true })

variable (c : S.Cfg)

open Classical in
noncomputable def hashW (q : Q) (s : S.World X) : Comp Q R (R q × S.World X) := do
  let some (nm, t, x) := L.parse q | (·, s) <$> Comp.ask q
  let some (sk, i) := look (c.search s.keys) nm | (·, s) <$> Comp.ask q
  let some q' ← L.point sk t x | (·, s) <$> Comp.ask q
  let y' ← if c.watch then (fun r' => some (L.out q' r')) <$> Comp.ask q' else pure none
  let r ← Comp.ask q
  let same := y' = some (L.out q r)
  let s := { s with fp := s.fp || decide (q' ≠ q ∧ same) }
  if ¬ (if c.mode = .out then same else q' = q) then pure (r, s) else
  let (ok, f) := S.pay s (i, t, x)
  if c.mode = .real ∨ (c.mode ≠ .inf ∧ !ok) then pure (r, { s with fn := f }) else
  (fun o => (L.patch q r o.1, { s with fn := o.2 })) <$> Comp.coin (S.rand (i, t, x) f)

/-- The output at a point. -/
noncomputable def valW (K : List (Option S.Key)) (p : Triple) (f : Fn) : Comp Q R (Bytes × Fn) := do
  let some k := K.getD p.1 none | Comp.coin (S.rand p f)
  let some q' ← L.point k.1 p.2.1 p.2.2 | Comp.coin (S.rand p f)
  let r' ← Comp.ask q'
  if c.mode = .real then pure (L.out q' r', f) else Comp.coin (S.rand p f)

noncomputable def valsW (K : List (Option S.Key)) (i : ℕ) (t : Bytes) :
    List Bytes → Fn → Comp Q R (List Bytes × Fn)
  | [], f => pure ([], f)
  | x :: xs, f => do
    let (y, f) ← S.valW L c K (i, t, x) f
    Prod.map (y :: ·) id <$> valsW K i t xs f

variable {X} in
def onW {β} (s : S.World X) (i : ℕ) (d : β) (k : S.Key → Comp Q R (β × S.World X)) :
    Comp Q R (β × S.World X) := (s.keys.getD i none).elim (pure (d, s)) k

def requestW (k : S.Key) (t : Bytes) (lens : List ℕ) :
    Comp Q R (List Leak × Option (Bytes × X.St)) := do
  let (l₀, ck) ← S.validate k.2.1 (some (S.ref k.1))
  let some ck := ck | pure ([l₀], none)
  (fun r => ([l₀, r.1], r.2)) <$> X.start ck t lens

noncomputable def callW : ∀ q : Srv, S.World X → Comp Q R (q.Ans Leak × S.World X)
  | .key src, s =>
    if src.any (· ∈ s.labels) then pure (([], none), { s with keys := s.keys ++ [none] }) else do
    let k ← c.draw s.keys.length
    pure (((k.map Prod.fst).toList, (k.bind Prod.snd).map fun k => (k.2.1, S.ref k.1)),
      { s with keys := s.keys ++ [k.bind Prod.snd], labels := src.toList ++ s.labels })
  | .corrupt i, s => S.onW s i none fun k => pure (some (S.secret k.1), s)
  | .upkeep i, s => S.onW s i ([], none) fun k => (fun l => (([l.1], l.2), s)) <$> S.upkeep k.1
  | .eval i t req, s => S.onW s i ([], none) fun k =>
      (fun r => (([r.1], r.2), s)) <$> S.blindEval k.1 t req
  | .value i t x, s => S.onW s i ([], none) fun k => do
    let (l, ok) ← L.permit (S.ref k.1) t x.length
    if !ok then pure (([l], none), s) else
    (fun o => (([l], some o.1), { s with fn := o.2, claims := (i, t, x) :: s.claims })) <$>
      S.valW L c (c.search s.keys) (i, t, x) s.fn
  | .check i t x y, s => do
    let (y', f) ← S.valW L c (c.search s.keys) (i, t, x) s.fn
    S.onW { s with fn := f } i ([], false) fun k => do
      let (_, ok) ← L.permit (S.ref k.1) t x.length
      let v := ok && decide (y' = y)
      (fun l => (([l], v), { s with fn := f, claims := (if ok then [(i, t, x)] else []) ++ s.claims }))
        <$> L.verdict (S.ref k.1) t x.length y.length v
  | .session i t xs shown, s => S.onW s i ([], none, none, none) fun k => do
    let (l, o) ← S.requestW X k t (xs.map List.length)
    let some (req, st) := o | pure ((l, none, none, none), s)
    let (l₂, resp) ← S.blindEval k.1 t req
    let some resp := resp | pure ((l ++ [l₂], some req, none, none), s)
    let ((l₃, d), _) ← X.finish st resp
    if !(d.isSome && shown) then pure ((l ++ [l₂, l₃], some req, some resp, none), s) else
    (fun o => ((l ++ [l₂, l₃], some req, some resp, some o.1),
      { s with fn := o.2, claims := xs.map (i, t, ·) ++ s.claims })) <$>
      S.valsW L c (c.search s.keys) i t xs s.fn
  | .start i t xs, s => (fun o => ((o.1.1, o.1.2.map Prod.fst),
      { s with sessions := s.sessions ++ [o.1.2.map Prod.snd] })) <$>
    S.onW s i ([], none) fun k => (·, s) <$> S.requestW X k t (xs.map List.length)
  | .finish j resp, s =>
    match s.sessions[j]? with
    | some (some st) => (fun o => (([o.1.1], o.1.2.isSome),
        { s with sessions := s.sessions.set j (some o.2) })) <$> X.finish st resp
    | _ => pure (([], false), s)

noncomputable def stepW : ∀ q : Q ⊕ Srv, S.World X → Comp Q R (SumR R (Srv.Ans Leak) q × S.World X)
  | .inl q, s => S.hashW L X c q s
  | .inr q, s => (fun o => (o.1, { o.2 with book := S.note s.book q o.1 })) <$> S.callW L X c q s

noncomputable def world (A : M.Adv Srv (Srv.Ans Leak) α) : M.Prog (α × S.World X) :=
  serve (S.stepW L X c) (expose A) {}

open Classical in
/-- `u` keys are made first; the game is played if their names differ. -/
noncomputable def guarded (u : ℕ) (cfg : List S.Drawn → S.Cfg) (A : M.Adv Srv (Srv.Ans Leak) α) :
    M.Prog (Option (α × S.World X)) :=
  hon (S.tape L u) >>= fun all => if S.Distinct all then some <$> S.world L X (cfg all) A else pure none

/-- No point that was shown or tested lacks a last query. -/
def defined (s : S.World X) : Comp Q R Bool :=
  every (s.claims.map fun p => (s.keys.getD p.1 none).elim (pure true) fun k =>
    Option.isSome <$> L.point k.1 p.2.1 p.2.2)

/-- The probability that direct evaluation fails at a permitted point. -/
noncomputable def zeroAdv (A : M.Adv Srv (Srv.Ans Leak) α) : ℝ≥0∞ :=
  M.run (S.world L X (S.late L .real) A >>= fun o => hon (S.defined L X o.2)) false

/-- The probability that two of `u` keys have one name. -/
noncomputable def clashAdv (M : Model Q R) (u : ℕ) : ℝ≥0∞ :=
  Pr (M.run (hon (S.tape L u))) fun all => ¬ S.Distinct all

/-- The probability of a refusal, and of a false positive, in mode `m`. -/
noncomputable def refusedAdv (m : Mode) (w : Bool) (u : ℕ) (A : M.Adv Srv (Srv.Ans Leak) α) : ℝ≥0∞ :=
  Pr (M.run (S.guarded L X u (S.ahead m w) A)) fun o => ∃ a, o = some a ∧ a.2.fn.refused
noncomputable def fpAdv (m : Mode) (u : ℕ) (A : M.Adv Srv (Srv.Ans Leak) α) : ℝ≥0∞ :=
  Pr (M.run (S.guarded L X u (S.ahead m true) A)) fun o => ∃ a, o = some a ∧ a.2.fp

/-- What is compared across modes: the adversary's output and whether there was a refusal. -/
noncomputable def outcome (m : Mode) (w : Bool) (u : ℕ) (A : M.Adv Srv (Srv.Ans Leak) α) :
    PMF (Option (α × Bool)) :=
  (M.run (S.guarded L X u (S.ahead m w) A)).map (Option.map fun o => (o.1, o.2.fn.refused))

/-! ### Laws -/

/-- A key that KeyGen may return under `H`. -/
def Honest (H : ∀ q, R q) (sk : S.SK) (pk : Bytes) : Prop :=
  ∃ s ∈ S.seed.support, ∃ l, May H (S.keyGen s) (l, some (sk, pk))

/-- The outputs of a simulated session with the honest server are those of direct evaluation. -/
def SessionLaw (exact : Bool) (H : ∀ q, R q) : Prop :=
  ∀ sk pk, S.Honest H sk pk → ∀ l₀ ck, May H (S.validate pk (some (S.ref sk))) (l₀, some ck) →
    ∀ t lens l₁ req st, May H (X.start ck t lens) (l₁, some (req, st)) →
    ∀ l₂ resp, May H (S.blindEval sk t req) (l₂, some resp) →
    ∀ l₃ d st', May H (X.finish st resp) ((l₃, some d), st') → d.length = lens.length ∧
      ∀ a ∈ d, ∀ x, (X.fn ck (if exact then X.one else a) t x).eval H =
        ((S.evaluate sk t x).eval H).map Prod.snd

/-- The server's answers to a simulated request and its repetitions are public. -/
def EchoLaw (E : S.Echo X) (H : ∀ q, R q) : Prop :=
  ∀ sk pk, S.Honest H sk pk → ∀ l₀ ck, May H (S.validate pk (some (S.ref sk))) (l₀, some ck) →
    ∀ t lens l₁ req st, May H (X.start ck t lens) (l₁, some (req, st)) →
    ∀ resp, May H (E.reply st) resp → ∀ req', S.reqId req' = S.reqId req →
      (S.blindEval sk t req').eval H = (E.again pk t req' resp).eval H

/-- A session starts only on `nOut` inputs of permitted lengths. -/
def StartLaw (H : ∀ q, R q) : Prop :=
  ∀ ck t lens l o, May H (X.start ck t lens) (l, some o) → lens.length = S.nOut ∧
    ∀ n ∈ lens, ∃ l', Gives H (L.permit (S.cref ck) t n) (l', true)

/-- The weight of queries that parse, and of those in `twin`. -/
def touch (twin : Q → Bool) (q : Q) : ℕ := if (L.parse q).isSome || twin q then 1 else 0

/-- The programs that the hybrid worlds run ask no query that parses or is in `twin`, and no query is both. The
scheme's `finalize`, `evaluate`, `verify` and `fn` do ask such queries; the worlds do not run them. -/
structure Apart (twin : Q → Bool) : Prop where
  keyGen : ∀ s, (S.keyGen s).Cost (S.touch L twin) 0
  name : ∀ r, (L.name r).Cost (S.touch L twin) 0
  upkeep : ∀ k, (S.upkeep k).Cost (S.touch L twin) 0
  blindEval : ∀ k t r, (S.blindEval k t r).Cost (S.touch L twin) 0
  validate : ∀ pk r, (S.validate pk r).Cost (S.touch L twin) 0
  start : ∀ k t l, (X.start k t l).Cost (S.touch L twin) 0
  finish : ∀ st r, (X.finish st r).Cost (S.touch L twin) 0
  point : ∀ k t x, (L.point k t x).Cost (S.touch L twin) 0
  permit : ∀ r t n, (L.permit r t n).Cost (S.touch L twin) 0
  verdict : ∀ r t n m b, (L.verdict r t n m b).Cost (S.touch L twin) 0
  parse : ∀ q, (L.parse q).isSome → twin q = false

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The output is an independent part of a uniform answer, and takes each value with probability at most `ε`. -/
structure Patch (ε : ℝ≥0∞) : Prop where
  law : ∀ q, (L.parse q).isSome →
    ((unif R q).bind fun r => S.out.map (L.patch q r)) = unif R q
  out : ∀ q r, (L.parse q).isSome → ∀ y ∈ S.out.support, L.out q (L.patch q r y) = y
  rare : ∀ q, (L.parse q).isSome → ∀ y, Pr (unif R q) (L.out q · = y) ≤ ε

end Scheme

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- Answers the queries in `D` from a table of its own. -/
noncomputable def Model.apart (M : Model Q R) (D : Q → Bool) :
    ∀ q : M.E ⊕ Q, Log Q R → M.Prog (SumR M.RE R q × Log Q R)
  | .inl e, T => (·, T) <$> Comp.ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inl e)
  | .inr q, T => if D q then Comp.coin (ro (unif R) q T) else (·, T) <$> hon (Comp.ask q)

/-- For programs that ask nothing in `twin`, the answers in `D` are uniform and independent of
all others. -/
def Model.Local (M : Model Q R) (D twin : Q → Bool) : Prop :=
  ∀ {α : Type} (c : M.Prog α), c.Cost (Sum.elim (fun _ => 0) fun q => if twin q then 1 else 0) 0 →
    M.run c = M.run (Prod.fst <$> c.sim (M.apart D) [])

end Sylvanite.Final
