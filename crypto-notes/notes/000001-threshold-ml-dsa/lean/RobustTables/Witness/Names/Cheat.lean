import RobustTables.Statement.Progress

/-! # Cheaters that follow the steps, but for chosen values

The cheaters name zero as each point, key and seed of the holders whose points they name. So their shares, their points and their terms are zero. They read their
noise keys, term keys, pads and masks, and form Commits, leaves, roots, messages, tags and sketches from these as honest code does. A *twist* lists values that they add
at five places. With the zero twist they follow all steps. -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
variable {p : Profile} (X : Firm p)

/-- What a cheater adds to each term key that it shows in (A1), to each Commit that it sends, to each term toward a seed, to each sketch, and to each point of a
response. The last value may read the signers and the sender. -/
structure Twist where
  (keys : X.R.K := 0) (commit : Sent := 0) (seed : X.R.K := 0) (sketch : X.Both := 0)
  point : Finset p.Party → p.Party → Vec 5 Fq := 0
/-- The memory: the view of the last list, its challenges, and the pads of each party toward each party up to this view. -/
structure Memory where (view : View p) (chals : List Chal := []) (pads : p.Party → p.Party → X.Opens := 0)
/-- The code of the cheaters. -/
abbrev Code := Prog (Bytes ⊕ X.Peep) (Two (fun _ => Out) Peep.Reply)
variable {X}
/-- A call of the cheaters beside the hash. -/
def peek (x : X.Peep) : Code X x.Reply := call (R := Two (fun _ => Out) Peep.Reply) (.inr x)
/-- A call of the hash. -/
def hashes (z : Bytes) : Code X Out := call (R := Two (fun _ => Out) (Peep.Reply (X := X))) (.inl z)
/-- The values of (A1) from the keys `κ`, with zero shares and points. -/
def shows (a : Name) (j : p.Party) (κ : X.Keys) : X.Claimed := ⟨κ (.inl j), fun l => if l ∈ (members a).erase j then κ (.inr s(j, l)) else 0, 0, 0⟩
/-- The values of (A1) and the Commit of a member. -/
def forms (A : Mat) (a : Name) (j : p.Party) : Code X (X.Claimed × Sent) := do
  let c := shows a j (← peek (.keys a))
  pure (c, ← remake (fun z => peek (.early z)) A a j c)
/-- The root over the leaves of these Commits, with zero salts. -/
def rooted (A : Mat) (b : Name) (j : p.Party) : Code X Dig := do
  let leaves : List Dig ← (X.leaves b j).mapM fun a => do peek (.early (.leaf a j 0 (← forms A a j).2))
  peek (.early (.root b j leaves))
/-- The Commits and the values of (A1). -/
def openings (t : Twist X) (A : Mat) (b : Name) (j : p.Party) : Code X ((Name → Salt × Sent) × (Name → Salt × X.Claimed)) :=
  (X.leaves b j).foldlM (fun o a => (fun x : X.Claimed × Sent =>
    (update o.1 a (0, x.2 + t.commit), update o.2 a (0, { x.1 with keys := fun l => x.1.keys l + t.keys }))) <$> forms A a j) (0, fun _ => (0, default))
/-- The pads of `j` under a label. -/
def padding (l : Label p) (π : Sym2 p.Party → l.Msg X.R) (j : p.Party) : l.Msg X.R := l.gather j fun O => ∑ i ∈ O.erase j, signed j i (π s(j, i))
/-- The pads of `j` toward `i` under a label, at their places. -/
def toward (l : Label p) (π : Sym2 p.Party → l.Msg X.R) (j i : p.Party) : X.Opens := spread l (l.gather j fun _ => π s(j, i))
/-- The public values where all named points are zero. -/
def zeros (X : Firm p) : Setting X.R := ⟨0, {}, fun _ => {}, []⟩
/-- The message under a later request: pads, the streams under the chain of zero keys, the locks under the zero seed, and the tags. -/
def message (t : Twist X) (v : View p) (π : Sym2 p.Party → Terms X.R) (j : p.Party) : Code X ((Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags) := do
  let b : Fin 16 → (p.Party → X.R.K) × Vec 5 Fq ← each 16 fun i => if Released v i then peek (.hash (.body v i j ((zeros X).chain univ v 0 i j))) else pure 0
  let lock : Fin 16 → Vec 5 Fq ← each 16 fun i => if Released v i then peek (.hash (.lock v i j 0)) else pure 0
  let m : Terms X.R := padding (.step v) π j
  pure (((m.1, m.2.1, m.2.2.1, fun i l => m.2.2.2 i l + (b i).1 l + t.seed), fun i => lock i + (b i).2 + t.point v.list.signers j),
    ← tags univ (fun v i k => peek (.late (.tag v i j k))) (zeros X) 0 j (.step v))
/-- Pick at the positions from `s` on. -/
def picks (k : Public) (l : Listing p) (toss : Toss) (s n : ℕ) : Code X (List Chal) := List.filterMap id <$> (List.range' s (min n 16)).mapM fun i => do
  let y : Plus ← peek (.plus toss l i); let mu ← digest hashes k.pk l.msg
  firstAdmitted <$> each 16 fun r => Prod.snd <$> challengeOf hashes mu (p.candidate k.1.2 (position { list := l } i).commit y r)
variable (C : Finset p.Party) (k : Public) (t : Twist X)
/-- One answer for each cheater. -/
def each' {β : Type} (f : p.Party → Code X β) : Code X (p.Party → Option β) := each p.N fun j => if j ∈ C then some <$> f j else pure none
/-- The answers in a round, and the memory after it. -/
def answer : (r : X.Round) → Memory X → Code X ((p.Party → Option r.Answer) × Memory X)
  | .lock b, M => (·, M) <$> each' C (rooted k.1.2 b)
  | .opens b _, M => (·, M) <$> each' C (openings t k.1.2 b)
  | .list l, _ => (fun π : Sym2 p.Party → X.R.K × X.R.K => (fun j => some (padding (.list l) π j), ⟨{ list := l }, [], toward (.list l) π⟩)) <$> peek (.late (.known (.list l)))
  | .step _ toss D more, M => do
    let v : View p := ⟨M.view.list, toss, M.view.steps ++ [(D, more)]⟩
    let π : Sym2 p.Party → Terms X.R ← peek (.late (.known (.step v))); let c ← picks k v.list toss M.chals.length more
    pure (← each' C (message t v π), ⟨v, M.chals ++ c, M.pads + toward (.step v) π⟩)
  | .dispute _ h dl _, M => do
    let d : X.Dispute := ⟨M.view, M.chals, h, dl⟩
    let ω : X.Weights ← peek (.late (.weights d)); let r : Sym2 p.Party → X.Both ← peek (.masks d)
    pure (fun j => some fun l => if l ∈ M.view.list.signers.erase j then sketch d ω (M.pads j l) (r s(j, l)) + t.sketch else 0, M)
  | .sums .., M | .single _, M | .lanes .., M | .places .., M => pure (fun _ => some 0, M)
  | .sign .., M => pure (fun _ => some (), M)
/-- The cheaters `C` under the public key `k`, with the twist `t`. They end no batch, answer each round and are judged in each account. -/
def cheat : X.Cheats where
  σ := Memory X
  start := ⟨{ list := ⟨∅, [], 0, []⟩ }, [], 0⟩
  act
    | .round _ r _, M => answer C k t r M
    | .name _, M => pure (({}, 0), M)
    | .cover _, M | .pool _, M => pure (0, M)
    | .hear .., M | .notice .., M | .pair .., M => pure ((), M)
    | .settle .., M => pure (none, M)
    | .account .., M => pure (fun _ => some true, M)

end RobustTables.Witness.Names
