import KeyMoves.Statement.Engine

/-! # Moves of a key on rows: Frazil on messages, the game

The *gates* stand between the adversary and all honest code. They read public values and the replies to acts alone. Behind them each working key has the
preparers of `MoulinTables/Engine/Game` around the engine, and all their reads of streams are acts of the moves. A working key *serves* once a call of an
honest party has passed the gates under it. No course with such a call is shown. -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open SeedEngine.Setting (asks)
open MoulinTables (KeyTest)
open MoulinTables.Run.Frame (turn)
variable {T : Sorts} {D : Design T} (C : Picks T) {g : ℕ} (π : Plan D g) (Q : ℕ)
namespace Plan

/-! ## The adversary and the gates -/
abbrev Job := (w : Serving D g) × (π.at' w).Move
/-- The adversary calls the hash, the steps of the moves, and the signer under any working key. -/
abbrev Player (α : Type) := Prog ((Bytes ⊕ Act T) ⊕ π.Job) (Two (Two (fun _ => Out) fun _ => Reply T) fun x => (π.at' x.1).Reply x.2) α
/-- What a party has loaded: shift and pieces, or the named points of the first key. -/
abbrev Loaded (w : Serving D g) := (π.at' w).p.Party × (T.V × ((π.at' w).G.Sets → T.V) ⊕ (π.at' w).Named)
/-- A call that has passed the gates. -/
abbrev Order := (x : π.Job) × Option (π.Loaded x.1)
abbrev Gated (α : Type) := Prog ((Bytes ⊕ Act T) ⊕ π.Order) (Two (Two (fun _ => Out) fun _ => Reply T) fun x => (π.at' x.1.1).Reply x.1.2) α
/-- The key is born, the working keys that have served, the named points of first keys, and the attempts that were committed. -/
structure Gates where
  born : Prop := False
  served : Set (Serving D g) := ∅
  named : (w : Serving D g) → Option (π.at' w).Named := fun _ => none
  used : Finset (Serving D g × ℕ) := ∅
def act (x : Act T) : π.Gated (Reply T) := call (R := Two (Two _ _) _) (.inl (.inr x))
/-- The acts `x U` for all sets without `j`, if none is refused. -/
def all (w : Serving D g) (j : (π.at' w).p.Party) (x : Finset ℕ → (π.at' w).G.Sets → Act T) : π.Gated (Option ((π.at' w).G.Sets → List (Val T))) :=
  ((π.at' w).without j).foldlM (fun r U => (fun y : Reply T => do pure (update (← r) U (← y).1)) <$> π.act (x ((π.at' w).lines U) U)) (some fun _ => [])
/-- Party `j` holds all its seeds and the working key. -/
def load (s : π.Gates) (w : Serving D g) (j : (π.at' w).p.Party) : π.Gated (Option (π.Loaded w)) := do
  let p := π.place w j
  if (← π.all w j fun X U => .stream p (w.1.su D) X (.other (π.label w (.probe U)))).isNone then pure none else match w.1.origin with
    | .first => (fun y : Reply T => y.bind fun _ => (s.named w).map fun n => (j, .inr n)) <$> π.act (.point p (w.1.kid D g))
    | _ => Option.map (fun y => (j, .inl (((y (((π.at' w).without j).headD (π.at' w).C')).headD 0).1.1, fun U => ((y U).getD 1 0).1.1))) <$>
        π.all w j fun X _ => .piece p (w.1.kid D g) X
/-- The acts of the signer's own code, and early looks at pieces `υ_U`. -/
def Barred (s : π.Gates) : Act T → Prop
  | .point .. | .piece .. | .link .. | .stream _ _ _ (.other _) => True
  | .look _ x => ∃ w ∉ s.served, ∃ rid U, x = π.word w (.round rid U)
  | _ => False
/-- One call of the adversary, where key number `g` is `v`. A party moves only if the key is born and it loads the working key. At most `Q` attempts are
committed under all working keys. -/
def gates (v : T.V) (pub : Public) : (x : (Bytes ⊕ Act T) ⊕ π.Job) → π.Gates →
    π.Gated (Two (Two (fun _ => Out) fun _ => Reply T) (fun x => (π.at' x.1).Reply x.2) x × π.Gates)
  | .inl (.inl z), s => (·, s) <$> call (R := Two (Two _ _) _) (.inl (.inl z))
  | .inl (.inr (.bear g' b key)), s => (fun r => (r, { s with born := s.born ∨ g' = g ∧ r.isSome })) <$> π.act (.bear g' b (if g' = g then v else key))
  | .inl (.inr x), s => if π.Barred s x then pure (none, s) else (·, s) <$> π.act x
  | .inr ⟨w, .key a b⟩, s => pure (some pub, { s with named := update s.named w (some ((s.named w).getD (a (some pub), b (some pub)))) })
  | .inr ⟨_, .fix _⟩, s => pure ((), s)
  | .inr ⟨_, .read _⟩, s => pure (none, s)
  | .inr ⟨w, x⟩, s =>
    let pass (y : Option (π.Loaded w)) : π.Gated ((π.at' w).Reply x) := call (R := Two (Two _ _) fun x : π.Order => (π.at' x.1.1).Reply x.1.2) (.inr ⟨⟨w, x⟩, y⟩)
    match (π.at' w).gate x with
    | none => (·, s) <$> pass none
    | some (none, no) => if w ∈ s.served then (·, s) <$> pass none else pure (no, s)
    | some (some j, no) => if s.born ∧ ∀ i a, x = .commit i a → (w, a) ∈ s.used ∨ #s.used < Q then do
        match ← π.load s w j with
        | none => pure (no, s)
        | some y => (fun r => (r, { s with
            served := insert w s.served
            used := match x, r with | .commit _ a, some _ => insert (w, a) s.used | _, _ => s.used })) <$> pass (some y)
      else pure (no, s)

/-! ## Honest code -/
abbrev Own := (w : Serving D g) × (π.at' w).Own
abbrev Own.Val (z : π.Own) : Type := Team.Own.Val _ z.2
/-- Code that calls the hash, the steps of the moves and the oracles of working keys. -/
abbrev Low := Prog ((Bytes ⊕ Act T) ⊕ π.Own) (Two (Two (fun _ => Out) fun _ => Reply T) (Own.Val π))
def pass (x : Bytes ⊕ Act T) : π.Low (Two (fun _ => Out) (fun _ => Reply T) x) := call (R := Two (Two _ _) (Own.Val π)) (.inl x)
def own (w : Serving D g) (z : (π.at' w).Own) : π.Low (Team.Own.Val _ z) := call (R := Two (Two _ _) (Own.Val π)) (.inr ⟨w, z⟩)
/-- Party `j` reads a label under one of its seeds, or under its pair key with a member of the set-up. A refused read gives the string 0. -/
def fetch (w : Serving D g) (j : (π.at' w).p.Party) (m : (π.at' w).Mark) : π.Low m.Val :=
  let got (x : Act T) : π.Low m.Val := (fun r : Reply T => (π.split w m (r.elim 0 fun r => (r.1.headD 0).2)).1) <$> π.pass (.inr x)
  match m.key with
  | .inl U => got (.stream (π.place w j) (w.1.su D) ((π.at' w).lines U) (.other (π.label w m)))
  | .inr (.inl a) => if h : ∃ l, a = s(j, l) ∧ l ≠ j ∧ l.val + 1 ∈ w.1.L then got (.link (π.place w j) (w.1.su D) (h.choose.val + 1) (π.label w m))
      else π.own w (.inr m)
  | _ => π.own w (.inr m)
/-- A label of the engine. The stream of a seed takes its pieces `υ_U` from their own label. -/
def stream (w : Serving D g) (j : (π.at' w).p.Party) : (u : (π.at' w).G.Use) → π.Low (u.Ans _)
  | .seed rid U => do
    let a ← π.fetch w j (.engine (.seed rid U)); let υ ← π.fetch w j (.round rid U)
    pure (({ a.1.1 with round := υ }, a.1.2), a.2)
  | u => π.fetch w j (.engine u)
/-- The memory of the preparers and of the engine under one working key. -/
abbrev Held (w : Serving D g) := (π.at' w).F.Home × (π.at' w).G.Real
def first (pub : Public) (w : Serving D g) : π.Held w :=
  ({ desk := { book := { key := some pub, keyed := True, made := Set.univ } }, fixed := True },
    { SeedEngine.Setting.Real.first (Classical.arbitrary _) with known := some (Classical.arbitrary _) })
/-- One move. The party that moves forms its points first. The key serves the points of the first key and the public matrix. -/
def move (key : KeyOnly.Key) (x : π.Order) (s : π.Held x.1.1) : π.Low ((π.at' x.1.1).Reply x.1.2 × π.Held x.1.1) :=
  let w := x.1.1; let t := π.at' w
  let y := x.2.map fun y => (y.1, y.2.elim (fun d => π.forms.share t d.1 d.2 y.1) fun n => t.filled key n y.1)
  let h := y.elim s.1 fun y => { s.1 with mine := update s.1.mine y.1 { s.1.mine y.1 with s₁ := y.2.s₁, gram := y.2.gram } }
  (fun r => (r.1.1, r.1.2, r.2)) <$> (turn Q (t.F.mailPorts t.C t.C') key 0 x.1.2 h).serve (fun
    | .inl (.inl c), e => (asks t.X.profile c e).via fun | .inl z => π.own w (.inl (.inl z)) | .inr r => π.stream w r.1 r.2.2
    | .inl (.inr z), e => (·, e) <$> π.pass (.inl z)
    | .inr (.pads l), e => y.elim (pure (0, e)) fun y =>
        (fun v => (fun a => if h : y.1 ∈ a then v (Sym2.Mem.other h) else 0, e)) <$> each t.p.N fun i => π.fetch w y.1 (.pad l s(y.1, i))
    | .inr z, e => (·, e) <$> π.own w (.inl (.inr z))) (y.elim s.2 fun y => { s.2 with store := y.2.store })
/-- All working keys side by side. -/
def honest (key : KeyOnly.Key) : (x : (Bytes ⊕ Act T) ⊕ π.Order) → ((w : Serving D g) → π.Held w) →
    π.Low (Two (Two (fun _ => Out) fun _ => Reply T) (fun x => (π.at' x.1.1).Reply x.1.2) x × ((w : Serving D g) → π.Held w))
  | .inl x, s => (·, s) <$> π.pass x
  | .inr x, s => (fun r => (r.1, update s x.1.1 r.2)) <$> π.move Q key x (s x.1.1)
/-- The adversary behind the gates, with all honest code of the signer around it. The result holds the messages that are signed under each working key. -/
def signers {α : Type} (key : KeyOnly.Key) (A : π.Player α) : Prog (Bytes ⊕ Act T) (Two (fun _ => Out) fun _ => Reply T) (α × (Serving D g → List Bytes)) :=
  aside (fun z : π.Own => Team.Own.law _ z.2) do
    let r ← (A.serve (π.gates Q (π.forms.of key.2) key.pub) {}).serve (π.honest Q key) (π.first key.pub)
    pure (r.1.1, fun w => (r.2 w).1.desk.book.signed)
/-- **The game.** The moves run for real, on a uniform table. The adversary wins with a valid signature, under a key that passes its test, on a message that is
signed under no working key. -/
def game (A : Public → π.Player (Bytes × Sig)) : P Prop := do
  let key ← sample (KeyOnly.ideal Stock.key)
  let ask := call (R := Two (fun _ : Bytes => Out) fun _ : Pos T => Val T)
  let (((msg, σ), signed), _) ← aside (fun _ => unif (Val T)) ((π.signers Q key (A key.pub)).serve (σ := State T × (ℕ → T.V)) (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr x, s => (keyed (real D C) x s).via fun z => ask (.inr z)) ({}, 0))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ KeyTest key.2 ∧ ∀ w, msg ∉ signed w)
end Plan

end KeyMoves.OnEngine
