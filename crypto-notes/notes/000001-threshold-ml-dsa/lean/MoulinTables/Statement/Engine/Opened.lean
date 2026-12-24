import SeedEngine.Specified.Statement.Whole

/-! # The streams of known seeds under an oracle

Lemma 4 of proofs/frazil.md reads `F` as an oracle on known seeds. This file states this step in the terms of the engine alone. In the ideal world of
`SeedEngine/Specified` the streams of known seeds are pages under keys that `F` gives. In the *late* world they are uniform, and show name by name. A written
layer (`opened`) stands between an environment and the late world. It has two parts. The *clerk* is the code of the ideal world, which asks for each
answer of `F` under a seed and for each page. The *binder* gives these answers. When a seed is first read under a name that the hash has given, the binder looks
at the name and lays out pages that the program of this name reads as the values shown. Masks of the check and blinds are read from the pages that are laid out.
Pads and covers under known keys stay as they are named. A call for time reads one stream. Under a known seed it reads the pages that are laid out, and under a hidden key a
uniform stream that the layer draws itself.

**Cost.** Running time is not counted. The layer runs the environment once. Its first two draws, `F` and the hidden streams, can be read entry by entry, which is a remark, and no claim
bounds the entries read. Its third draw is the first state of the set-up's simulator. On a KEM this makes one encapsulation for each run and honest party, used or not, up to `2^69` at the caps of `Engine/Solvers`, and the simulator
searches them at each decapsulation. The layer sums over the seeds as honest
parties do, and draws one stream with given values for each seed that is read under a name. This draw is cheap for the samplers of specs/seed-engine.md,
where each value has strings of its own, by reading, and no witness shows it. A call for time costs one stream of at most `b` pages and one run of `shown`, which must be cheap too. -/
noncomputable section
namespace MoulinTables.Opened
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Serves Gate Look Draw Wire Hedging Derive naming setName reorder hedged unhedged freshOpens freshSimulator wiredBound)
open Streaming Dealing
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α : Type}

/-! ## The late world -/
variable (G) in
/-- Calls of the functionality, the act that names the known streams (`none`), and a look at the streams under a name. -/
abbrev Late := G.Both ⊕ Option G.Dg
abbrev Late.Ans : Late G → Type := Two (Both.Ans G) fun o => o.elim Unit fun _ => G.Sets → G.Stream
/-- The answers, where `k` holds the known streams. All programs read this one table. -/
def showing (k : G.Dg → G.Sets → G.Stream) : (c : Late G) → Prog G.Both (Both.Ans G) c.Ans
  | .inl c => call c
  | .inr none => call (R := Both.Ans G) (.inr (.fix fun _ => k))
  | .inr (some rid) => pure (k rid)
/-- The chance of a true result with uniform streams of known seeds. -/
def late (X : G.Profile) (M : G.Program → G.Matching) (A : Prog (Late G) Late.Ans Prop) : ℝ :=
  ((unif (G.Dg → G.Sets → G.Stream)).bind (fun k => (func X M).law (A.via (showing k))) True).toReal

/-! ## The binder -/
variable (S P) in
/-- An input of `F` on the label of a seed: the name of a set-up, a key, the name of a batch and a set. -/
abbrev Cell := P.Dg × S.Key × G.Dg × G.Sets
/-- Its label. -/
abbrev Cell.label (c : Cell S P) : S.short.Label := .inl (.seed c.2.2.1 c.2.2.2)
variable (G) in
/-- What a program reads under a seed. -/
abbrev Seeded := G.Stream × G.Side × (G.H → (c : G.Rg) → G.Tested → (G.ring c).Λ)
variable (S P) in
/-- The calls of the clerk: the functionality, the admitted set-up with its seeds, `F`, a page, all that a program reads under a name, and a read of the admitted set-up with its seeds. -/
inductive Ask
  | func (c : G.Both) | admit (x : P.Dg) (κ : G.Sets → S.Key) | seed (c : Cell S P) | page (y : G.Dg × Y.No) | values (Q : G.Program) (rid : G.Dg)
  | keys
@[reducible] def Ask.Ans : Ask S P → Type
  | func c => Both.Ans G c | admit .. => Unit | seed c => S.short.Ans c.label | page _ => Y.Page | values .. => G.Sets → Seeded G
  | keys => P.Dg × (G.Sets → S.Key)
variable (S P) in
/-- The answers so far, the admitted set-up with its seeds, whether a salt was drawn, and the program of each name that the hash has given. -/
structure Notes where
  fn : (c : Cell S P) → Option (S.short.Ans c.label) := fun _ => none
  book : G.Dg × Y.No → Option Y.Page := fun _ => none
  keys : Option (P.Dg × (G.Sets → S.Key)) := none
  salted : Prop := False
  noted : G.Dg → Option G.Program := fun _ => none
namespace Notes
variable (n : Notes S P) {Q : Type} {R : Q → Type}
/-- `F` and pages are random functions, apart from the entries that are laid out. -/
def cell (c : Cell S P) : Prog Q R (S.short.Ans c.label × Notes S P) :=
  (fun r => (r.1, { n with fn := r.2 })) <$> Keyed.fetch (fun c : Cell S P => unif (S.short.Ans c.label)) c n.fn
@[inherit_doc cell] def leaf (y : G.Dg × Y.No) : Prog Q R (Y.Page × Notes S P) :=
  (fun r => (r.1, { n with book := r.2 })) <$> Keyed.fetch (fun _ => unif Y.Page) y n.book
/-- The cell holds the admitted set-up and the seed of a set other than `C⁺`, and it is new. -/
def Open (c : Cell S P) : Prop := (∃ κ, n.keys = some (c.1, κ) ∧ κ c.2.2.2 = c.2.1) ∧ c.2.2.2 ≠ G.plus ∧ n.fn c = none
/-- Lays out new keys of pages, and a stream that the program of the name reads as `v`. -/
def lay (c : Cell S P) (v : G.Stream) : Prog Q R (Notes S P) := match n.noted c.2.2.1 with
  | some p => if n.Open c then do
      let r := S.reach (.inl (.seed c.2.2.1 c.2.2.2))
      let κ ← sample (unif (Fin r.keys → G.Dg))
      let w ← sample (Common.given (unif (S.long.Ans c.label)) fun w => (S.read p (.seed c.2.2.1 c.2.2.2) w).1 = v)
      pure { n with
        fn := update n.fn c (some (κ, w.2))
        book := fun y => if h : ∃ x : Σ k, Fin (r.count k), y = (κ x.1, r.number x.1 x.2) then some (w.1 h.choose.1 h.choose.2) else n.book y }
    else pure n
  | none => pure n
/-- The stream under a cell. -/
def stream (c : Cell S P) : Prog Q R (S.long.Ans c.label × Notes S P) := do
  let (a, n) ← n.cell c
  (S.lengthen c.label a).serve (σ := Notes S P) (fun
    | .inr (.page κ p), n => n.leaf (κ, p)
    | .inr z, n => pure (Classical.arbitrary z.Ans, n)
    | .inl _, n => pure (Classical.arbitrary G.Dg, n)) n
/-- What the program `p` reads under the name and these sets. The part for the program is the one that the look `t` has shown. -/
def gather (p : G.Program) (rid : G.Dg) (t : G.Sets → G.Stream) : List G.Sets → Notes S P → Prog Q R ((G.Sets → Seeded G) × Notes S P)
  | [], n => pure (Classical.arbitrary _, n)
  | U :: l, n => do
    let k := n.keys.getD (Classical.arbitrary _); let c : Cell S P := (k.1, k.2 U, rid, U)
    let (w, n) ← (← n.lay c (t U)).stream c
    (fun r => (update r.1 U (t U, (S.read p (.seed rid U) w).2), r.2)) <$> gather p rid t l n
end Notes
/-- **The binder.** It looks at a name only after a salt was drawn. -/
def binder (X : G.Profile) (c : Ask S P) (n : Notes S P) : Prog (Late G) Late.Ans (c.Ans × Notes S P) :=
  let look (rid : G.Dg) : Prog (Late G) Late.Ans (G.Sets → G.Stream) := call (R := Late.Ans) (.inr (some rid))
  match c with
  | .func (.inr (.hash (.name x))) => (fun rid : G.Dg => (rid, { n with noted := update n.noted rid ((X.parse x).map (·.prog)) })) <$>
      call (R := Late.Ans) (.inl (.inr (.hash (.name x))))
  | .func (.inl (.draw i)) => (fun a : Option G.Dg => (a, { n with salted := n.salted ∨ a.isSome })) <$> call (R := Late.Ans) (.inl (.inl (.draw i)))
  | .func c => (·, n) <$> call (R := Late.Ans) (.inl c)
  | .admit x κ => (·, { n with keys := some (x, κ) }) <$> call (R := Late.Ans) (.inr none)
  | .seed c => if n.salted ∧ (n.noted c.2.2.1).isSome ∧ n.Open c then do (← n.lay c ((← look c.2.2.1) c.2.2.2)).cell c else n.cell c
  | .page y => n.leaf y
  | .values p rid => if n.salted then do Notes.gather p rid (← look rid) (univ.erase G.plus).toList n else pure (Classical.arbitrary _, n)
  | .keys => pure (n.keys.getD (Classical.arbitrary _), n)

/-! ## The clerk -/
variable (Y P) in
/-- The random functions of the ideal set-up, and the calls of `H'` beside names and pages. -/
abbrev Own := P.Draw ⊕ Y.Other
abbrev Own.Ans : Own Y P → Type := Two (Draw.Ans P) Hashing.Other.Ans
def Own.law : (z : Own Y P) → PMF z.Ans | .inl z => Draw.law P z | .inr z => unif z.Ans
variable (S P) in
abbrev Code := Prog (Ask S P ⊕ Own Y P) (Two Ask.Ans Own.Ans)
def ask (c : Ask S P) : Code S P c.Ans := call (R := Two Ask.Ans Own.Ans) (.inl c)
/-- A call of `H'`. -/
def raw : (z : Y.Raw) → Code S P (Y.Ans z)
  | .inl x => ask (.func (.inr (.hash (.name x))))
  | .inr (.page κ p) => ask (.page (κ, p))
  | .inr z => call (R := Two Ask.Ans Own.Ans) (.inr (.inr z))
section Layer
variable {B : Type} {RB : B → Type} (T : Serves G S.short P) (X : G.Profile) (I : Intake G) (M : G.Program → G.Matching)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (F : P.Dg → S.short.Fn) (g : S.long.Streams)
/-- `Specified.inward`, with these calls. -/
def inner (c : G.Call) (s : G.Desk × G.Sim) : Code S P (Call.Ans G c × G.Desk × G.Sim) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c s.1).serve (front X M) s.2).via fun
    | .inr (.hash z) => (Y.expand z).via raw
    | c => ask (.func c)
/-- The seeds that `naming` reads. -/
def seeds (v hid : P.S → P.K) (U : G.Sets) : S.Key :=
  T.key (if ∀ j, Has j (setName (.inl U)) → j ∉ G.corrupt then hid (T.set (.inl U)) else v (T.set (.inl U)))
/-- The table of the program `p` with the values `a` under the name and all sets but `C⁺`. -/
def patch (p : G.Program) (rid : G.Dg) (a : G.Sets → Seeded G) (k : G.Program → G.Table) : G.Program → G.Table := update k p { k p with
  src := update (k p).src rid (pick ((k p).src rid G.plus) fun U => (a U).1)
  side := update (k p).side rid (pick ((k p).side rid G.plus) fun U => (a U).2.1)
  blind := update (k p).blind rid (pick ((k p).blind rid G.plus) fun U => (a U).2.2) }
/-- A start asks for the name first, and fills the entries under this name when the party has taken it. A party with no salt refuses. -/
def begins (i : G.H) (x : G.Name) (priv : G.Priv) (s : G.Desk × G.Sim) : Code S P (Option (G.Dg × (G.H → G.Mac)) × G.Desk × G.Sim) :=
  if s.1.count i = 0 then pure (none, s) else do
    let _ ← raw (.inl x)
    let o : Option (G.Dg × (G.H → G.Mac)) × G.Desk × G.Sim ← inner X I M (.start i x priv) s
    match o.1, X.parse x with
    | some b, some y => (fun a => (o.1, o.2.1, { o.2.2 with known := o.2.2.known.map (patch y.prog b.1 a) })) <$> ask (.values y.prog b.1)
    | _, _ => pure o
/-- The stream that a call for time reads, for the named keys `k`. Only labels of seeds have pages, so the last case reads no page. -/
def timed (k : S.short.Named) : (u : G.Use) → Code S P (S.long.Raw u)
  | .seed rid U => if U = G.plus then pure (g (.inl (.seed rid U))) else do
      let κ : P.Dg × (G.Sets → S.Key) ← ask .keys
      (S.lengthen (.inl (.seed rid U)) (← ask (.seed (κ.1, κ.2 U, rid, U)))).via raw
  | u => pure (given {G.plus} (Classical.arbitrary _) (Classical.arbitrary _) g k (.inl u))
variable (S) in
/-- The ideal set-up with its simulator, the simulator of the engine, and the named keys. -/
abbrev Clerk := (Z.σ × P.Func) × (G.Desk × G.Sim) × Option S.short.Named
/-- **The clerk** does what `Specified.beneath` and `Specified.simulator` do, for `F` on labels of other kinds and the hidden streams `g`. The entries of known seeds in
the first table serve nothing. -/
def clerk : (c : (B ⊕ P.Look) ⊕ Down S P) → Clerk S Z → Code S P (Two (Two RB Look.Ans) Down.Ans c × Clerk S Z)
  | .inl c, s => (fun r => (r.1.1, (r.1.2, r.2), s.2)) <$> ((Setup.Setting.front opens Z c s.1.1).serve Setup.Setting.step s.1.2).via fun w =>
      call (R := Two Ask.Ans Own.Ans) (.inr (.inl w))
  | .inr (.fix x), s => if s.2.2.isSome then pure ((), s) else do
      let hid : P.S → P.K ← call (R := Two Ask.Ans Own.Ans) (.inr (.inl (.inl x)))
      let v := (s.1.2.named x).getD (Classical.arbitrary _); let k := naming T F x v hid
      let t (p : G.Program) := Answers.table fun u => S.read p u (given {G.plus} (Classical.arbitrary _) (Classical.arbitrary _) g k (.inl u))
      (·, s.1, (s.2.1.1, { s.2.1.2 with known := some t }), some k) <$> ask (.admit x (seeds T v.1 hid))
  | .inr (.run (.fix _) _), s => pure ((), s)
  | .inr (.run (.draw _) _), s => pure (none, s)
  | .inr (.run (.start i x priv) _), s => (fun o => (o.1, s.1, o.2, s.2.2)) <$> begins X I M i x priv s.2.1
  | .inr (.run c _), s => (fun o => (o.1, s.1, o.2, s.2.2)) <$> inner X I M c s.2.1
  | .inr (.draw i _), s => (fun o => (o.1, s.1, o.2, s.2.2)) <$> inner X I M (.draw i) s.2.1
  | .inr (.stream _ _ a x), s => (·, s) <$> if a ∈ hiddenKeys {G.plus} then pure (g (.inr (a, x))) else
      (S.lengthen (.inr (a, x)) ((s.2.2.getD (Classical.arbitrary _)).at (Classical.arbitrary _) (.inr (a, x)))).via raw
  | .inr (.hash z), s => (·, s) <$> raw z
  | .inr (.clock i n u _), s => (·, s) <$> clocked S (simStage s.2.1.2 i n) i u (s.2.2.elim (pure (Classical.arbitrary _)) (timed g · u))
variable (S P B) in
/-- The calls of an environment that also calls `F`. -/
abbrev Outer := ((B ⊕ P.Look) ⊕ Top S P) ⊕ P.Dg × S.short.Key × S.short.Label
variable (RB) in
abbrev Outer.Ans : Outer S P B → Type := Two (Two (Two RB Look.Ans) Top.Ans) fun y => S.short.Ans y.2.2
/-- The answer to each call: the code between the levels, then the clerk. Calls of `F` on the label of a seed go to the binder. -/
def counter : (c : Outer S P B) → Gate G P × Clerk S Z → Code S P (c.Ans RB × Gate G P × Clerk S Z)
  | .inl c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (Specified.gate T c s.1).serve (clerk T X I M opens Z F g) s.2
  | .inr (x, κ, .inl (.seed rid U)), s => (·, s) <$> ask (.seed (x, κ, rid, U))
  | .inr y, s => pure (F y.1 y.2.1 y.2.2, s)

/-! ## The layer -/
variable (S) in
/-- Its state. -/
abbrev State := (Gate G P × Clerk S Z) × Notes S P
/-- The answer to one call. -/
def host (c : Outer S P B) (s : State S Z) : Prog (Late G ⊕ Own Y P) (Two Late.Ans Own.Ans) (c.Ans RB × State S Z) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (counter T X I M opens Z F g c s.1).serve (σ := Notes S P) (fun
    | .inl a, n => (binder X a n).via fun l => call (R := Two Late.Ans Own.Ans) (.inl l)
    | .inr z, n => (·, n) <$> call (R := Two Late.Ans Own.Ans) (.inr z)) s.2
variable (S) in
/-- The first draws (`F`, the hidden streams and the first state of the set-up's simulator), and the first state of the layer. -/
def first : PMF ((P.Dg → S.short.Fn) × S.long.Streams × State S Z) := do
  let F ← unif (P.Dg → S.short.Fn); let g ← unif S.long.Streams; let z ← Z.first
  pure (F, g, (⟨none, fun _ => none, fun _ => False⟩, (z, blank P), (⟨0, fun _ _ => none⟩,
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩), none), {})
/-- **The environment behind the layer.** -/
def opened (A : Caller S P B RB α) : Prog (Late G) Late.Ans α := do
  let u ← sample (first S Z); aside Own.law (Prod.fst <$> A.serve (host T X I M opens Z u.1 u.2.1) u.2.2)
end Layer

/-! ## The two set-ups -/
variable (P) in
/-- Algorithm 6 of specs/seed-engine.md on a KEM, or the dealer of its section 7. -/
inductive Origin | kem (W : P.Wiring) (D : Hedging W) | dealer (D : Dealing P)
namespace Origin
/-- The messages of the set-up, with their answers. -/
@[reducible] def Post : Origin P → Type | kem W D => Wire W ⊕ Derive D | dealer D => D.Post
@[reducible] def Ans : (O : Origin P) → O.Post → Type | kem _ D => Two Wire.Ans (Derive.Ans D) | dealer _ => Dealing.Post.Ans
def opens : (O : Origin P) → O.Post → Option (P.Id × P.H × P.Terms) | kem _ D => freshOpens D | dealer _ => Dealing.Post.opens
def simulator : (O : Origin P) → P.Simulator O.Post O.Ans | kem _ D => freshSimulator D | dealer D => dealtSimulator D
/-- The chance of a true result on the real set-up. -/
def real : (O : Origin P) → Prog (O.Post ⊕ P.Look) (Two O.Ans Look.Ans) Prop → ℝ
  | kem _ D, A => hedged D (A.via (reorder D)) | dealer D, A => dealtFresh D A
/-- Two classes of messages: calls of the hash for pair keys and of those for salts and coins, or deals and calls of the hashes of the dealer. -/
def mark : (O : Origin P) → Bool → O.Post → Bool
  | kem .., false, .inl (.hash _) | kem .., true, .inr _ => true | kem .., _, _ => false
  | dealer _, false, c => c.deals | dealer _, true, c => c.hashes
/-- The terms of the set-up in `Specified.WholeOracle`, for `d` and `e` messages of these classes. -/
def terms : (O : Origin P) → Prog (O.Post ⊕ P.Look) (Two O.Ans Look.Ans) Prop → ℕ → ℕ → ℝ
  | kem _ D, A, d, e => wiredBound (unhedged D (A.via (reorder D))) d + (e + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh
  | dealer D, A, d, e => dealtTerms D A d + dealtCost D d e
end Origin

/-! ## The data of a signer on this engine -/
variable (G) in
/-- The hash, the streams, the set-up, the strings of rounds, and what a salt hashes beside fresh bytes. -/
structure Build where
  (Y : Hashing G) (S : Streaming Y) (P : Setup.Setting) (T : Serves G S.short P) (I : Intake G) (beside : G.H → P.Dg → Y.Beside) (O : Origin P)
namespace Build
variable (V : Build G)
/-- The calls of set-up, engine and `F`, and programs that make them. -/
abbrev Call := Outer V.S V.P V.O.Post
@[inherit_doc Call] abbrev Game := Caller V.S V.P V.O.Post V.O.Ans
/-- The calls that an adversary makes itself. -/
inductive Post
  | setup (c : V.O.Post ⊕ V.P.Look) | admit (j : G.H) (m : V.P.Id) | join (j : G.H) (n : ℕ) (y : G.Mac) (entry : G.Read → G.Entry)
  | reply (j : G.H) (n : ℕ) (e : G.Str) (entry : G.Entry) | verdict (j : G.H) (n : ℕ) (y : G.Ver)
  | stream (j : G.H) (a : G.KeyName) (x : V.S.Other) | hash (z : V.Y.Raw) | fn (y : V.P.Dg × V.S.short.Key × V.S.short.Label)
  | clock (j : G.H) (n : ℕ) (u : G.Use)
variable {V} in
def Post.call : V.Post → V.Call
  | setup c => .inl (.inl c) | admit j m => .inl (.inr (.admit j m)) | join j n y e => .inl (.inr (.run (.join j n y e)))
  | reply j n y e => .inl (.inr (.run (.reply j n y e))) | verdict j n y => .inl (.inr (.run (.verdict j n y)))
  | stream j a x => .inl (.inr (.stream j a x)) | hash z => .inl (.inr (.hash z)) | fn y => .inr y
  | clock j n u => .inl (.inr (.clock j n u))
variable {V} in
abbrev Post.Ans (z : V.Post) : Type := z.call.Ans V.O.Ans
/-- A call at the level of the engine. -/
def top (c : Top V.S V.P) : V.Game c.Ans := call (R := Outer.Ans V.O.Ans) (.inl (.inr c))
variable (X : G.Profile)
/-- The chance of a true result with the real set-up and the engine as specified, in the mean over `F`. -/
def chance (A : V.Game Prop) : ℝ := overF V.S V.P fun f => V.O.real (above V.T X V.I f (A.at f))
/-- The terms of the set-up, in the mean over `F`. -/
def terms (A : V.Game Prop) (d e : ℕ) : ℝ := overF V.S V.P fun f => V.O.terms (above V.T X V.I f (A.at f)) d e
end Build

/-! ## The claims -/
variable (S) in
/-- At most `b` pages are read for a first coin or under a label. -/
def Paged (b : ℕ) : Prop := ∑ k, Y.first.count k ≤ b ∧ ∀ l, ∑ k, (S.reach l).count k ≤ b
/-- The counts of `Specified.Counted`, on all paths of an environment that also calls `F`. -/
def Tallied {B : Type} {RB : B → Type} (A : Caller S P B RB α) (N : Counts) (p m : ℕ) : Prop :=
  N.Under (fun o => Sum.elim (Top.mark (Act.mark o)) fun _ => false) (fun | .inl c, a => Top.taken c a | .inr _, _ => none) A ∧
  A.Calls (Sum.elim (Top.mark Act.hashes) fun _ => false) p ∧ A.Calls (Sum.elim (Top.mark Act.reads) fun _ => false) m
variable (G) in
/-- The price for these counts and `n` calls of `F`, where at most `l` streams are laid out. The `m` calls that read include the calls for time. The first term pays for a new name that meets an earlier
name or the name in an earlier call of `F`, for a new salt that stands in a request that was hashed before, and for new keys of pages that meet a key in use.
It stands for the second term of Lemma 4 of proofs/frazil.md and is larger. The second term pays for values that are not exactly uniform. That lemma has no such term. -/
def cost (z : Specified.Sizes) (b : ℕ) (N : Counts) (p m n : ℕ) : ℝ :=
  let l : ℕ := n + m + Fintype.card G.Sets * N.steps
  ((1 + b) * (N.hashes + p + 2 * N.steps + m) + N.salts + n + (z.most + b) * l : ℕ) ^ 2 / Fintype.card G.Dg + l * z.δ

/-- The premises on a build: the set-up is in bounds, programs read values within `δ` of uniform from uniform streams, also beside what time shows, all but a share `η` of the streams of `H'` hold
enough strings, and a label has at most `most` keys and `b` pages. -/
structure Build.Ok (V : Build G) (X : G.Profile) (z : Specified.Sizes) (b : ℕ) : Prop where
  (setup : V.P.Ok) (reads : V.S.long.Reads X z.δ z.apart) (timed : V.S.Timed X z.δ z.apart) (suffices' : Suffices X z.η) (most : ∀ l, (V.S.reach l).keys ≤ z.most) (pages : Paged V.S b)
/-- All terms beside those of the set-up, for `p` calls of `H'`, `n` calls of `F` and `m` steps, calls for time among them: the price of the engine, guessed seeds, and `cost`. -/
def Build.error (V : Build G) (X : G.Profile) (z : Specified.Sizes) (b p n m : ℕ) : ℝ := let N : Counts := ⟨0, m, m, m, m⟩
  price V.Y X z N p m + n / Fintype.card V.S.Key + cost G z b N p m n
/-- Calls of `H`, `Hash`, `H'` and `F`, steps of the engine with calls for time, other moves, moves on items, and two classes of messages of the set-up. -/
structure Tally where (h h' raw fn steps moves items d e : ℕ)

/-- **With `F` as an oracle, the streams of known seeds are uniform and show name by name.** -/
def Opens : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (P : Setup.Setting) (T : Serves G S.short P) (X : G.Profile)
  (M z b), Premises S X M {G.plus} z → Paged S b → ∀ (I : Intake G) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (A : Caller S P B RB Prop) (N p m n), Tallied A N p m → A.Calls Sum.isRight n →
  overF S P (fun F => goal T X I F opens Z {G.plus} M (A.at F)) ≤ late X M (opened T X I M opens Z A) + cost G z b N p m n
/-- **From the real set-up and the engine as specified to the late world.** -/
def ToLate : Prop := ∀ (G : Setting) [G.Chosen] (V : Build G), V.P.Ok → ∀ (X : G.Profile) (M z b), Premises V.S X M {G.plus} z → Paged V.S b →
  ∀ (A : V.Game Prop) (N p m n d e), Tallied A N p m → A.Calls Sum.isRight n →
  (∀ o, A.Calls (fun | .inl (.inl (.inl c)) => V.O.mark o c | _ => false) (if o then e else d)) →
  V.chance X A ≤ late X M (opened V.T X V.I M V.O.opens V.O.simulator A) + V.terms X A d e + price V.Y X z N p m + n / Fintype.card V.S.Key +
    cost G z b N p m n
/-- **The layer looks once at most for each call of `F`, each start and each call for time.** -/
def Looks : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (P : Setup.Setting) (T : Serves G S.short P) (X : G.Profile)
  (I : Intake G) (M) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (α : Type)
  (A : Caller S P B RB α) (n : ℕ), A.Calls (fun | .inl (.inr (.run (.start ..))) | .inl (.inr (.clock ..)) | .inr _ => true | _ => false) n →
  (opened T X I M opens Z A).Calls (fun | .inr (some _) => true | _ => false) n
/-- **Figures.** Take at most 25 holders and `2^23` sets, no tree, no link, requests of at most 27 fields, `apart ≤ 1`, at most two keys for the first coin,
three rings with residue fields of `2^256` elements or more, digests and fresh strings of 64 bytes, keys and
MACs of 32, four keys and `2^32` pages under a label, `2^16` keys for covers, `δ = 2^-247` and `η = 2^-260`. At `2^128` calls of `H'` and of `F` and `2^100` steps of honest
parties, reads and calls for time together, all terms beside those of the set-up are under `2^-118`. The largest is `n δ`. The samplers of specs/frazil.md give `δ < 2^-249` at 512 kits, and the same bound serves `Timed` (`Specified.SparedTimed`). 
`Witness/Engine/Sampled` meets the premises on reads and on time at batches of 128, and no witness does at 512. -/
def Figures : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (z : Specified.Sizes) (b : ℕ) (N : Counts) (p m n : ℕ),
  Fintype.card G.H ≤ 25 → Fintype.card G.Sets ≤ 2 ^ 23 → G.deep = 0 → X.width ≤ 27 → #X.rowed ≤ 3 → (∀ c ∈ X.rowed, 2 ^ 256 ≤ residues (G.ring c).Λ) →
  Fintype.card G.Dg = 2 ^ 512 → Fintype.card Y.Fresh = 2 ^ 512 → Fintype.card S.Key = 2 ^ 256 → Fintype.card G.Mac = 2 ^ 256 → #G.family ≤ 2 ^ 16 →
  z.k = 2 ^ 256 → z.link = 0 → z.apart ≤ 1 → z.most ≤ 4 → Y.first.keys ≤ 2 → b ≤ 2 ^ 32 → z.δ ≤ 1 / 2 ^ 247 → z.η ≤ 1 / 2 ^ 260 →
  N.hashes + p ≤ 2 ^ 128 → n ≤ 2 ^ 128 → N.steps ≤ 2 ^ 100 → N.salts ≤ 2 ^ 100 → N.tests ≤ 2 ^ 100 → m ≤ 2 ^ 100 →
  price Y X z N p m + n / Fintype.card S.Key + cost G z b N p m n < 1 / 2 ^ 118

end MoulinTables.Opened
