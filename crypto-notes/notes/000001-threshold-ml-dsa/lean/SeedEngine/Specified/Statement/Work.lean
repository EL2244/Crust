import SeedEngine.Specified.Statement.Parties
import SeedEngine.Statement.Straight

/-! # The engine as specified: what the simulator reads and calls

Running time is no part of a program, so work is counted here in calls, draws and reads. The simulator and the functionality hold
tables of streams under all names, and the simulator holds the free function `gap` of a matching. Three claims say that a step asks for few
entries of such a table, whatever the table holds. They give this program by existence and do not write it. The others count calls and draws, and the last two say what the simulator does not see.

**Not counted.** The arithmetic of a step, which evaluates forms on the points of corrupt holders as honest parties do on their own,
the cost of one call of `gap`, and the conditional draw after a spoil (`SeedEngine.Statement.Sampler` writes it out for plain programs). -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common Setting

/-- The programs `p t` read the table `t` at `n` entries at most: they are one program that asks for these entries. -/
def Reads {Q L α : Type} {R : Q → Type} {V : L → Type} (n : ℕ) (p : ((l : L) → V l) → Prog Q R α) : Prop :=
  ∃ a : Prog (Q ⊕ L) (Two R V) α, a.Calls Sum.isRight n ∧ ∀ t, p t = a.via (Keyed.answering t)

/-- On each path the program draws at most `n` times. -/
def Draws {Q α : Type} {R : Q → Type} : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => 1 ≤ n ∧ ∀ b, Draws (k b) (n - 1)
  | .ask _ k, n => ∀ r, Draws (k r) n

variable {G : Setting} [G.Chosen]

/-- The number of replies that the run of a call has taken in the simulator. -/
def taken (s : G.Sim) : G.Call → ℕ
  | .join i n .. | .reply i n .. | .verdict i n _ =>
    match s.runs i n with
    | .joining L | .live L => L.view.len
    | _ => 0
  | _ => 0

variable (G) in
/-- The labels under one name and the digests of a view with `r` replies: all seeds, all MACs, the pads of Verdict, and the pads and covers
of each round. -/
def labels (r : ℕ) : ℕ :=
  Fintype.card G.Sets + Fintype.card G.H ^ 2 + Fintype.card G.H * Fintype.card (Sym2 G.H) + (r + 1) * (Fintype.card (Sym2 G.H) + #G.family)

/-- **The simulator reads few streams.** After the streams are named, a step reads the labels under the name and the digests of its run. -/
def TableReads : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (c : G.Call) (s : G.Sim),
  Reads (V := fun y : G.Program × G.Use => Use.Ans G y.2) (labels G (taken s c + 1)) fun t =>
    (fun r => (r.1, { r.2 with known := none })) <$> front X M c { s with known := some fun P => Answers.table fun u => t (P, u) }

/-- **So does the functionality:** a call reads the streams of all seeds under one name at most. -/
def StreamReads : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (c : G.Both) (s : G.Func),
  Reads (V := fun _ : G.Program × G.Dg => G.Sets → G.Stream) 1 fun t =>
    (fun r => (r.1, { r.2 with known := none })) <$>
      (match c with
        | .inl c => user X c { s with known := some fun P n => t (P, n) }
        | .inr c => adversary M c { s with known := some fun P n => t (P, n) } :
        Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func))

/-- **One call of `gap`.** A step evaluates it at one point at most, and only at a Join, a reply or a test of Verdict. -/
def GapOnce : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (c : G.Call) (s : G.Sim),
  Reads (V := fun _ : G.Program × (G.Sets → Option G.Stream) × G.Vals × G.Replies × G.Replies => G.PerTie)
    (match c with | .join .. | .reply .. | .verdict .. => 1 | _ => 0) fun t =>
    front X (fun P => { M P with gap := fun a b c d => t (P, a, b, c, d) }) c s

/-- **Few calls and draws.** Beside calls of the hash, which `SimulatorCalls` counts, a step makes at most eight calls of the functionality. It draws at
most four times, and once for each part of a tree, if no tree is deeper than the setting allows. -/
def FewActs : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (c : G.Call) (s : G.Sim),
  (front X M c s).Calls (fun | .inr (.hash _) => false | _ => true) 8 ∧
  ((∀ i n L, s.runs i n = .joining L ∨ s.runs i n = .live L → ∀ j ∈ L.req.prog.dealers, L.req.prog.layers j ≤ G.deep) →
    Draws (front X M c s) (4 + parts G.deep))

/-- **The calls of the simulator of the specified engine.** Let a string hold at most `a` private replies. For an environment with `n` calls of the
engine, the simulator makes at most `(8 + 2 a) n` calls of the functionality beside names. It asks for names at most once for each call of the hash. -/
def SimulatedCalls : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G)
  (C : Finset G.Sets) (F : S.short.Fn) (M : G.Program → G.Matching) (τ : Y.Book) (g : S.long.Streams) (α : Type) (A : S.Holder α)
  (a n h p : ℕ), (∀ P j r e, (I.split P j r e).length ≤ a) → A.Calls (fun | .read .. | .hash _ | .clock .. => false | _ => true) n →
  A.Calls (Streaming.Act.mark fun | .hash _ => true | _ => false) h → A.Calls Streaming.Act.hashes p →
  (simulated X I C F M τ g A).Calls (fun | .inr (.hash _) => false | _ => true) ((8 + 2 * a) * n) ∧
  (simulated X I C F M τ g A).Calls (fun | .inr (.hash _) => true | _ => false) (h + p)

/-- The call on the side of honest parties that a call holds. -/
def Streaming.Act.user {Y : Hashing G} {S : Streaming Y} : S.Act → Option G.User
  | .run (.fix _) | .run (.draw _) => none
  | .run c => c.user
  | .draw i _ => some (.draw i)
  | _ => none

/-- **The simulator stays on its side.** It makes one call on the side of honest parties at most, the one that the environment asked for, and it
reads streams of other steps only to answer a read. -/
def OwnSide : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G)
  (C : Finset G.Sets) (F : S.short.Fn) (M : G.Program → G.Matching) (τ : Y.Book) (g : S.long.Streams) (c : S.Act) s,
  (simulator X I C F M τ g c s).Calls (fun | .inl (.inl _) => true | _ => false) 1 ∧
  (simulator X I C F M τ g c s).Calls (fun | .inl (.inl u) => decide (c.user ≠ some u) | _ => false) 0 ∧
  ∀ g', (∀ u, g (.inl u) = g' (.inl u)) → (∀ a x, c ≠ .read a x) → simulator X I C F M τ g c s = simulator X I C F M τ g' c s

/-- Puts fixed values in place of private values and entries on the side of honest parties, and hands all other calls on. -/
def scrub {Y : Hashing G} (p₀ : G.Priv) (e₀ : G.Read → G.Entry) : (c : G.Both ⊕ Y.Other) → Acting Y (Two (Both.Ans G) Hashing.Other.Ans c)
  | .inl (.inl (.start i x _)) => call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl (.inl (.start i x p₀)))
  | .inl (.inl (.give i n _)) => call (R := Two (Both.Ans G) Hashing.Other.Ans) (.inl (.inl (.give i n e₀)))
  | c => call c

/-- **The simulator is blind to what honest parties hand in and get.** Private values and entries go into the call on the side of honest
parties and nowhere else: behind `scrub` a step is the same program for all of them. A stored wire, a result or a known value is handed on and leaves no trace. -/
def Blind : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G)
  (C : Finset G.Sets) (F : S.short.Fn) (M : G.Program → G.Matching) (τ : Y.Book) (g : S.long.Streams) s p₀ e₀,
  let step (c : G.Call) := simulator X I C F M τ g (.run c) s
  (∀ i x p p', (step (.start i x p)).via (scrub p₀ e₀) = (step (.start i x p')).via (scrub p₀ e₀)) ∧
  (∀ i n y e e', (step (.join i n y e)).via (scrub p₀ e₀) = (step (.join i n y e')).via (scrub p₀ e₀)) ∧
  (∀ i n y e e', (step (.reply i n y e)).via (scrub p₀ e₀) = (step (.reply i n y e')).via (scrub p₀ e₀)) ∧
  (∀ k l v y, step (.store k l v y) = .ask (.inl (.inl (.store k l v y))) fun a => .ret (a, s)) ∧
  (∀ i n, step (.result i n) = .ask (.inl (.inl (.result i n))) fun a => .ret (a, s)) ∧
  ∀ i n b, step (.peek i n b) = .ask (.inl (.inl (.peek i n b))) fun a => .ret (a, s)

end SeedEngine.Specified
