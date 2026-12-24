import SeedEngine.Specified.Statement.Parties

/-! # The engine as specified: the step to the plain worlds

With random functions in place of all hidden keys, both worlds of `Statement.Parties` lie near the worlds of `SeedEngine.Statement.Real` and `Simulator`, with
the environment behind a written layer. So a claim on all environments of `SeedEngine.Setting.real` or `ideal` can be carried to the engine as specified.

The layer makes keys of first coins, pages and salts itself. When the keys of a first coin are asked, it calls the hash for this coin and lays the
stream of the answer out as the pages under these keys. It names known streams as the pages stand when the keys are named. It follows each run from
public values, with one more call of the chain for each reply, and answers for time from these named streams, or under a hidden key from the
uniform streams that it holds. Its tables are drawn at the start, which is cheap only entry by entry. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common Setting Streaming

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

variable (Y) in
/-- What the layer draws: the keys of each first coin, and all pages. -/
abbrev Lots := (G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) × Y.Book

variable (Y) in
/-- The pages as they stand, and the answers for salts. -/
abbrev Shelf := Y.Book × (Y.Fresh × Y.Beside → Option G.Dg)

/-- The answers to calls of `H'`, where `d` holds the keys of first coins. -/
def shelve (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) : (z : Y.Raw) → Shelf Y → Prog G.Hash (Hash.Ans G) (Y.Ans z × Shelf Y)
  | .inl x, s => (·, s) <$> call (Hash.name x)
  | .inr (.chain r g e), s => (fun a : G.Dg × G.Coins × G.Tail => ((a.1, a.2.2), s)) <$> call (Hash.chain r g e)
  | .inr (.first rid o), s => (fun a : G.Expansion × G.Tail => (d (rid, o), (fun y =>
      if h : ∃ x : Σ k, Fin (Y.first.count k), y = (d (rid, o) x.1, Y.first.number x.1 x.2) then Y.join.symm a.2 h.choose.1 h.choose.2
      else s.1 y), s.2)) <$> call (Hash.coin rid false o)
  | .inr (.second rid o), s => (fun a : G.Expansion × G.Tail => (a.2, s)) <$> call (Hash.coin rid true o)
  | .inr (.link g j i h b), s => (·, s) <$> call (Hash.link g j i h b)
  | .inr (.page κ p), s => pure (s.1 (κ, p), s)
  | .inr (.salt b z), s => (fun r => (r.1, s.1, r.2)) <$> Keyed.fetch (fun _ => unif G.Dg) (b, z) s.2

variable (G) in
/-- What is public of a run that goes on: its stage, the number of its replies, whether it has passed Join, and the places of its private replies. -/
structure Trail where
  stage : Stage G
  len : ℕ
  live : Bool
  got : Set G.Place

variable (G) in
/-- The number of salts of each party, and the runs that go on. -/
structure Watch where
  count : G.H → ℕ
  runs : G.H → ℕ → Option (Trail G)

/-- Moves run `n` of party `i` by `f`, if its mark for Join is `b`. -/
def Watch.move (w : Watch G) (i : G.H) (n : ℕ) (b : Bool) (f : Trail G → Option (Trail G)) : Watch G :=
  { w with runs := put w.runs i n ((w.runs i n).bind fun t => if t.live = b then f t else some t) }

variable (X : G.Profile) (I : Intake G) (C : Finset G.Sets) (F : S.short.Fn)

/-- Hands each call on and follows the runs. After a reply that a run has taken, it calls the chain for the new digest. -/
def watch : (c : G.Call) → Watch G → Prog G.Call (Call.Ans G) (Call.Ans G c × Watch G)
  | .draw i, w => (fun a => (a, if a.isSome then { w with count := update w.count i (w.count i + 1) } else w)) <$> call (Call.draw i)
  | .start i x priv, w => (fun a => (a, match a, X.parse x with
      | some a, some y => { w with runs := put w.runs i (w.count i) (some ⟨⟨y.prog, a.1, a.1⟩, 0, false, ∅⟩) }
      | _, _ => w)) <$> call (Call.start i x priv)
  | .join i n y entry, w => (fun a => (a, w.move i n false fun t => if a = .stop then none else some { t with live := true })) <$>
      call (Call.join i n y entry)
  | .reply i n e entry, w => do
    let a : G.Sent ← call (Call.reply i n e entry)
    match w.runs i n with
    | some t =>
      if t.live ∧ a ≠ .stop then
        (fun h : G.Dg × G.Coins × G.Tail => (a, w.move i n true fun t => some { t with stage.now := h.1, len := t.len + 1 })) <$>
          call (Call.hash (.chain (t.len + 1) t.stage.now e))
      else pure (a, w.move i n true fun _ => none)
    | none => pure (a, w)
  | .aside i n p y, w => (·, w.move i n true fun t =>
      if t.stage.prog.target p = some i ∧ p ∉ t.got then some { t with got := insert p t.got } else none) <$> call (Call.aside i n p y)
  | .verdict i n y, w => (·, w.move i n true fun _ => none) <$> call (Call.verdict i n y)
  | c, w => (·, w) <$> call c

variable (S) in
/-- The state of the layer: strings and runs, pages and salts, and the named keys with the pages as they stood then. -/
abbrev Notes := (G.Desk × Watch G) × Shelf Y × Option (S.short.Named × Y.Book)

/-- The layer, with the streams `g` under hidden keys. -/
def layer (d : G.Dg × G.K.Λ → Fin Y.first.keys → G.Dg) (g : S.long.Streams) (c : S.Act) (s : Notes S) :
    Prog G.Call (Call.Ans G) (c.Ans × Notes S) :=
  let hash {β : Type} (p : Y.Code β) : Prog G.Call (Call.Ans G) (β × Notes S) :=
    (fun r => (r.1, s.1, r.2, s.2.2)) <$> (p.serve (shelve d) s.2.1).via fun z => call (Call.hash z)
  let step (c : G.Call) := (fun r => (r.1.1, (r.1.2, r.2), s.2)) <$> (intake X I c s.1.1).serve (watch X) s.1.2
  match c with
  | .run (.fix _) => pure ((), s)
  | .run (.draw _) => pure (none, s)
  | .run (.hash z) => hash (Y.expand z)
  | .run c => step c
  | .draw i _ => step (.draw i)
  | .fix k => (fun _ => ((), s.1, s.2.1, some (s.2.2.getD (k, s.2.1.1)))) <$>
      call (Call.fix fun P => Answers.table fun u => S.read P u (given C F s.2.1.1 g k (.inl u)))
  | .read a x => pure (given C F s.2.1.1 g ((s.2.2.map Prod.fst).getD (Classical.arbitrary _)) (.inr (a, x)), s)
  | .hash z => hash (call z)
  | .clock i n u => (·, s) <$> clocked S ((s.1.2.runs i n).map (·.stage)) i u
      (pure (s.2.2.elim (Classical.arbitrary _) fun k => given C F k.2 g k.1 (.inl u)))

/-- The environment behind the layer. -/
def layered (ω : Lots Y) (g : S.long.Streams) (A : S.Holder α) : Prog G.Call (Call.Ans G) α :=
  Prod.fst <$> A.serve (layer X I C F ω.1 g) ((⟨0, fun _ _ => none⟩, ⟨0, fun _ _ => none⟩), (ω.2, fun _ => none), none)

/-- A world of `SeedEngine.Statement.Real` behind the layer. -/
def behind (W : Env G.Call (Call.Ans G)) (A : S.Holder α) : PMF α :=
  (unif (Lots Y)).bind fun ω => (unif S.long.Streams).bind fun g => W.law (layered X I C F ω g A)

variable (Y) in
/-- The price of streams that run out and of keys of pages that meet, in one world. -/
def layerCost (z : Sizes) (N : Counts) (p m : ℕ) : ℝ :=
  let N' : Counts := { N with hashes := N.hashes + p + N.steps }
  let n : ℝ := (1 + Y.first.keys + 3 * z.most * Fintype.card G.Sets) * (N'.hashes + N.steps + m)
  N'.calls G * z.η + 3 * n ^ 2 / Fintype.card G.Dg

/-- **The real world lies near the plain engine behind the layer.** -/
def ToPlain : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile), X.Shaped →
  ∀ (C : Finset G.Sets) (z : Sizes), S.long.Reads X z.δ z.apart → S.Timed X z.δ z.apart → Suffices X z.η →
  (∀ l, (S.reach l).keys ≤ z.most) → G.plus ∈ C →
  ∀ (I : Intake G) (F : S.short.Fn) (α : Type) (A : S.Holder α) (N : Counts) (p m : ℕ), Keeps A N p m →
    statDist (keyed X I C F (hiddenKeys C) A) (behind X I C F (real X) A) ≤ layerCost Y z N p m +
      G.readCost { N with hashes := N.hashes + p + N.steps } m z.δ z.apart + N.salts * (p + N.salts) / Fintype.card Y.Fresh

/-- **The ideal world lies near the plain ideal world behind the layer.** -/
def FromPlain : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile), X.Shaped →
  ∀ (M : G.Program → G.Matching) (C : Finset G.Sets) (z : Sizes), Suffices X z.η → (∀ l, (S.reach l).keys ≤ z.most) →
  ∀ (I : Intake G) (F : S.short.Fn) (α : Type) (A : S.Holder α) (N : Counts) (p m : ℕ), Keeps A N p m →
    statDist (ideal X I C F M A) (behind X I C F (Setting.ideal X M) A) ≤ layerCost Y z N p m

/-- **The environment behind the layer keeps to the counts,** with the `p` calls and one more call for each step among the calls of the hash. -/
def LayerKeeps : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G) (C : Finset G.Sets)
  (F : S.short.Fn) (ω : Lots Y) (g : S.long.Streams) (α : Type) (A : S.Holder α) (N : Counts) (p m : ℕ), Keeps A N p m →
  Counts.Bound { N with hashes := N.hashes + p + N.steps } (layered X I C F ω g A)

end SeedEngine.Specified
