import SeedEngine.Statement.Simulator
import SeedEngine.Statement.Plain

/-! # The engine on seeds: the draw after a spoil, written out

After a spoil the simulator of `Statement.Simulator` draws the hidden stream from a conditional distribution. For plain programs
this file writes the draw as a sampler. It draws a uniform piece for each matched place, takes the pieces of the other masks from the rest, and then goes through the rounds once. In each
round it sets the piece of each recorded input and kept place so that the true reply is the value in the record. So it evaluates
each place at most once for each round. The last claim puts this sampler into the simulator.

**What stays free.** The sampler calls two tools, `reset` and `base`, which are any functions that fit the program. They invert the
map from a stream to its sources and masks and the map `pack`. Where masks are positions of the stream they are writes and reads,
but the claims count no work, and the part `gap` of the matching is free too. Programs with lifted bits are not plain, so those
that are not sealed keep the conditional draw. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable (G : Setting) [G.Chosen]

/-- The values in the record at the places of the program. -/
abbrev Entries := (p : G.Place) → Option (G.kind (G.sort p)).V

/-- A draw of the hidden stream. It reads the program, the rest, the known streams with the carried values, the private values,
the replies of the main view and the record. -/
abbrev Draw := G.Program → G.Rest → G.Hand → (G.H → G.Priv) → G.Replies → G.Entries → PMF G.Stream

/-- Two ways to write a stream: with new pieces of masks, and from a rest. -/
structure Tools where
  reset : G.Stream → G.Replies → G.Stream
  base : G.Rest → G.Stream

variable {G}

/-- The hand with the hidden stream `a`. -/
def Hand.hiding (h : G.Hand) (a : G.Stream) : G.Hand := { h with t := pick a h.t }

/-- `reset` keeps the sources and sets the pieces of masks. `base` gives a stream with the sources and the unused pieces that
the rest holds. -/
structure Tools.Fit (J : G.Tools) (P : G.Program) (L : G.Layout) : Prop where
  src : ∀ a m, L.src (J.reset a m) = L.src a
  mask : ∀ a m p, P.Masked p → P.mask p (J.reset a m) = m p
  base : ∀ a m, L.src (J.base (L.pack (L.src a, m))) = L.src a ∧
    ∀ p, P.Masked p → ¬ P.Matched p → P.mask p (J.base (L.pack (L.src a, m))) = m p

/-- The test in `spoils`: the stream has the shown rest and makes the record true, loose places aside. -/
def Program.Fulfils (P : G.Program) (M : G.Matching) (rest : G.Rest) (h : G.Hand) (x : G.H → G.Priv) (e : G.Replies)
    (record : G.Entries) (a : G.Stream) : Prop :=
  M.rest (h.hiding a).t = rest ∧ ∀ p b, record p = some b → ¬ P.Loose p → P.truth (h.hiding a) x e p = b

/-- The draw in `spoils`. -/
def conditioned (M : G.Program → G.Matching) : G.Draw := fun P rest h x e record =>
  given (unif G.Stream) (P.Fulfils (M P) rest h x e record)

/-- The pieces after `r` rounds, from the pieces `m`. A true reply is a value less the piece of its mask, so the piece moves by the
true reply less the value in the record. -/
def Program.solve (P : G.Program) (W : G.Replies → G.Hand) (x : G.H → G.Priv) (e : G.Replies) (record : G.Entries)
    (m : G.Replies) : ℕ → G.Replies
  | 0 => m
  | r + 1 =>
    let m' := solve P W x e record m r
    fun p => if P.round p = r + 1 ∧ P.Matched p ∧ ¬ P.Loose p then
      m' p + ((record p).map fun b => P.truth (W m') x e p - b).getD 0 else m' p

/-- **The written sampler.** -/
def sampler (J : G.Program → G.Tools) : G.Draw := fun P rest h x e record =>
  let a := (J P).base rest
  (unif G.Replies).map fun u => (J P).reset a (P.solve (fun m => h.hiding ((J P).reset a m)) x e record
    (fun p => if P.Matched p then u p else P.mask p a) P.depth)

/-! ## The ideal world with another draw -/
section Worlds
variable (X : G.Profile) (M : G.Program → G.Matching) (D : G.Draw)

/-- `spoils` with the draw `D`. -/
def spoilsBy (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) : G.Acts G.Track :=
  if T.doomed ∧ ¬ P.Sealed ∧ T.spoil = none then do
    match ← call (Adv.spoil rid) with
    | none => pure T
    | some (rest, car, priv) =>
      if k : ∃ j x, priv j = some x then
        let x (j : G.H) := (priv j).getD k.choose_spec.choose
        let h : G.Hand := ⟨t.src rid, fun s c => (P.reads s c).map fun _ => car s c, car, 0⟩
        (fun a => { T with spoil := some (h.hiding a, x) }) <$>
          sample (D P rest h x (P.replies T.main.seen) fun p => T.record (.prog p))
      else pure T
  else pure T

/-- The simulator with the draw `D`. Only the reply to a round can bring a spoil. -/
def simulatorBy : (c : G.Bare) → G.Sim → G.Acts (Bare.Ans G c × G.Sim)
  | .reply i n e, s =>
    match s.runs i n with
    | .live L =>
      match s.tracks L.view.rid with
      | some T =>
        if L.view.len < L.req.prog.last then do
          match ← advance (fun c => call (Adv.hash c)) X L.req.prog i L.view L.sent e with
          | none => (.stop, ·) <$> fails s i n
          | some v =>
            let T ← if i ∈ L.req.prog.preparers then follows L.req.prog v T >>= spoilsBy D L.req.prog (s.table L.req.prog) v.rid
              else pure T
            sends X (M L.req.prog) s i n { L with view := v } T
        else (.stop, ·) <$> fails s i n
      | none => pure (.stop, s)
    | _ => pure (.stop, s)
  | c, s => simulator X M c s

/-- The answers of the ideal world with this simulator. -/
def frontBy : (c : G.Call) → G.Sim → Prog G.Both (Both.Ans G) (Call.Ans G c × G.Sim)
  | .reply i n e entry, s => do
    let _ ← call (Sum.inl (User.give i n fun _ => entry))
    acts (simulatorBy X M D (.reply i n e) s)
  | c, s => front X M c s

/-- The ideal world with the draw `D`. -/
def idealBy : Env G.Call (Call.Ans G) :=
  (func X M).served (frontBy X M D)
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩
end Worlds

end Setting
open Setting

/-- **The same world.** With the conditional draw this is the ideal world of `Statement.Simulator`. -/
def SameWorld : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching), idealBy X M (conditioned M) = ideal X M

/-- **The sampler gives the conditional distribution.** Take a plain program with the natural matching. Let some stream meet the
test, and let the record hold all matched inputs and kept places of the rounds before each place that it holds, loose ones
aside. -/
def SamplerLaw : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (J : G.Program → G.Tools) (P : G.Program)
  (L : G.Layout) gap, P.Shape X → P.Plain L → (J P).Fit P L → M P = P.natural L gap →
  ∀ rest h x e (record : G.Entries), (∃ a, P.Fulfils (M P) rest h x e record a) →
    (∀ p p', (record p).isSome → ¬ P.Loose p → P.Matched p' → ¬ P.Loose p' → P.round p' < P.round p → (record p').isSome) →
    sampler J P rest h x e record = conditioned M P rest h x e record

/-- **Theorem 1 with the written sampler.** If all programs of the profile that are not sealed are also plain and have their natural
matchings, the engine and the simulator with the written sampler lie within the same bound. -/
def RealizesSampled : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ J : G.Program → G.Tools,
  (∀ x y, X.parse x = some y → ¬ y.prog.Sealed →
    ∃ L gap, y.prog.Plain L ∧ (J y.prog).Fit y.prog L ∧ M y.prog = y.prog.natural L gap) →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((real X).law A) ((idealBy X M (sampler J)).law A) ≤ bound X N k link

end SeedEngine
