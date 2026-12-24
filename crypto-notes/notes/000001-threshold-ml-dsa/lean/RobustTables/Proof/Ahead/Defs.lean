import RobustTables.Statement.Claims
import RobustTables.Proof.Ahead.Rematch

/-! # Ahead of the message: cells, operations and one caller in three modes

The real game and the simulation are written as callers of one family of operations. The first host reads tables at true points. The second holds the
value at each true point in a cell, answers a call on a key or salt that is shut from the table, and logs the guess. -/
noncomputable section
namespace RobustTables.Ahead
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open scoped ENNReal
variable {p : Profile} (X : Firm p)

/-! ## Cells -/
abbrev Pad := Vec 5 Fq × Vec 6 Fq
/-- The oracles of Frazil on messages and those after the message. -/
abbrev Low := Table X.R ⊕ X.After
inductive Kind | base (z : Low X) | key | salt | noise (c : Centres) | pad | dig | blend
variable {X} in
abbrev Kind.Val : Kind X → Type
  | base z => Two Table.Val After.Val z | key => X.R.K | salt => Salt | noise _ => Pair | pad => Pad | dig => Dig | blend => X.Blend
variable {X} in
def Kind.law (ν : Shares → PMF Pair) : (k : Kind X) → PMF k.Val
  | base (.inl z) => Table.law z | base (.inr z) => After.law z
  | noise c => ν (fun i => some (c.1 i).val, fun i => some (c.2 i).val)
  | key | salt | pad | dig | blend => unif _
/-- A point of the tables ahead of the message, a key, a salt, the value at a true point, or a pad of Commit on messages. -/
inductive Spot
  | unit | table (z : X.Early) | key (a : Name) (o : Owner p) | salt (j : p.Party) (a : Name)
  | noise (j : p.Party) (a : Name) | pad (a : Name) (e : Sym2 p.Party) | leaf (j : p.Party) (a : Name) (m : Sent) | wire (a : Name) (e : Sym2 p.Party)
abbrev Cell := Kind X × Spot X
abbrev Code := Prog (Cell X) fun c => c.1.Val
abbrev Values := (c : Cell X) → c.1.Val
variable {X}
instance (k : Kind X) : Countable k.Val := by
  rcases k with (⟨(⟨_ | _⟩ | ⟨_ | _ | _⟩ | _ | _)⟩ | ⟨(_ | _ | _ | ⟨_ | _ | _⟩) | _⟩) | _ | _ | _ | _ | _ | _ <;> infer_instance
def cell (k : Kind X) (i : Spot X) : Code X k.Val := call (R := fun c : Cell X => c.1.Val) (k, i)
/-- The kind of a point. -/
abbrev kindOf : X.Early → Kind X | .noise _ _ _ c => .noise c | .pad .. => .pad | .leaf .. | .root .. => .dig | .blend .. => .blend
def cast : (z : X.Early) → (kindOf z).Val → z.Val | .noise .., v | .pad .., v | .leaf .., v | .root .., v | .blend .., v => v
def table (z : X.Early) : Code X z.Val := cast z <$> cell (kindOf z) (.table z)
/-- The cell for the value at a true point. -/
def homeOf : X.Early → Spot X
  | .noise a j .. => .noise j a | .pad a e _ => .pad a e | .leaf a j _ m => .leaf j a m | z => .table z
def home (z : X.Early) : Code X z.Val := cast z <$> cell (kindOf z) (homeOf z)
/-- All values of a finite family. -/
def every {Q O β : Type} {R : Q → Type} [Fintype O] (f : O → Prog Q R β) : Prog Q R (O → β) :=
  (fun v o => v (Fintype.equivFin O o)) <$> each _ fun i => f ((Fintype.equivFin O).symm i)

/-! ## Keys and salts -/
inductive Secret (p : Profile) | key (a : Name) (o : Owner p) | salt (j : p.Party) (a : Name)
abbrev Secret.kind (X : Firm p) : Secret p → Kind X | key .. => .key | salt .. => .salt
def Secret.spot (X : Firm p) : Secret p → Spot X | key a o => .key a o | salt j a => .salt j a
abbrev Guess (X : Firm p) := (c : Secret p) × (c.kind X).Val
def secret (c : Secret p) : Code X (c.kind X).Val := cell (c.kind X) (c.spot X)
/-- The key or salt that a call holds. -/
def place : X.Early → Option (Guess X)
  | .noise a j η _ => some ⟨.key a (.inl j), η⟩ | .pad a e k => some ⟨.key a (.inr e), k⟩ | .leaf a j s _ => some ⟨.salt j a, s⟩ | _ => none
/-- Some guess is true. -/
def anyTrue : List (Guess X) → Code X Prop
  | [] => pure False
  | γ :: l => do let a ← (· = γ.2) <$> secret γ.1; let b ← anyTrue l; pure (a ∨ b)

/-! ## The operations and their hosts -/
variable (X) in
/-- `known` gives the keys of corrupt owners, `keys` opens all keys of an attempt and `salt` opens a salt. `noise`, `pad` and `leaf` read at true points. `draw`, `wire` and
`fresh` stand for the noise, the pads and the leaves of the simulation. -/
inductive Op
  | base (z : Low X) | known (a : Name) | keys (a : Name) | salt (j : p.Party) (a : Name) | ask (z : X.Early)
  | noise (j : p.Party) (a : Name) (c : Centres) | pad (a : Name) (e : Sym2 p.Party) | leaf (j : p.Party) (a : Name) (m : Sent)
  | draw (j : p.Party) (a : Name) (c : Centres) | wire (a : Name) (e : Sym2 p.Party) | fresh (j : p.Party) (a : Name) (m : Sent)
abbrev Op.Val : Op X → Type
  | base z => Two Table.Val After.Val z | known _ | keys _ => X.Keys | salt .. => Salt | ask z => z.Val
  | noise .. | draw .. => Pair | pad .. | wire .. => Pad | leaf .. | fresh .. => Dig
variable (X) in
abbrev Ops := Prog (Op X) Op.Val
def op (x : Op X) : Ops X x.Val := call (R := Op.Val) x
variable (ν : Shares → PMF Pair) (C C' : Finset p.Party) (Q : ℕ)
def knownKeys (a : Name) : Code X X.Keys := every fun o => if o.Known C then cell .key (.key a o) else pure 0
def allKeys (a : Name) : Code X X.Keys := every fun o => cell .key (.key a o)
/-- The operations on the tables. -/
def onTables : (x : Op X) → Code X x.Val
  | .base z => cell (.base z) .unit
  | .known a => knownKeys C a
  | .keys a => allKeys a
  | .salt j a => cell .salt (.salt j a)
  | .ask z => table z
  | .noise j a c => do table (.noise a j (← cell .key (.key a (.inl j))) c)
  | .pad a e => do table (.pad a e (← cell .key (.key a (.inr e))))
  | .leaf j a m => do table (.leaf a j (← cell .salt (.salt j a)) m)
  | .draw _ _ c => sample (Kind.law (X := X) ν (.noise c))
  | .wire a e => cell .pad (.wire a e)
  | .fresh .. => sample (unif Dig)
variable (X) in
/-- The attempts whose keys are open, the salts that were sent, and the guesses. -/
structure Side where
  opened : Set Name := ∅
  sent : Set (p.Party × Name) := ∅
  log : List (Guess X) := []
def Side.Shut (S : Side X) : Secret p → Prop | .key a o => ¬ o.Known C ∧ a ∉ S.opened | .salt j a => (j, a) ∉ S.sent
/-- The operations on cells. With `one` the noise and the pads of the simulation are the values at true points, and with `two` its leaves are too. -/
def onCells (one two : Bool) : (x : Op X) → Side X → Code X (x.Val × Side X)
  | .base z, S => (·, S) <$> cell (.base z) .unit
  | .known a, S => (·, S) <$> knownKeys C a
  | .keys a, S => (·, { S with opened := insert a S.opened }) <$> allKeys a
  | .salt j a, S => (·, { S with sent := insert (j, a) S.sent }) <$> cell .salt (.salt j a)
  | .ask z, S => (place z).elim ((·, S) <$> table z) fun γ => if S.Shut C γ.1 then (·, { S with log := γ :: S.log }) <$> table z else do
      let v ← secret γ.1
      (·, S) <$> if v = γ.2 then home z else table z
  | .noise j a c, S => (·, S) <$> cell (.noise c) (.noise j a)
  | .pad a e, S => (·, S) <$> cell .pad (.pad a e)
  | .leaf j a m, S => (·, S) <$> cell .dig (.leaf j a m)
  | .draw j a c, S => (·, S) <$> if one then cell (.noise c) (.noise j a) else sample (Kind.law (X := X) ν (.noise c))
  | .wire a e, S => (·, S) <$> if one then cell .pad (.pad a e) else cell .pad (.wire a e)
  | .fresh j a m, S => (·, S) <$> if two then cell .dig (.leaf j a m) else sample (unif Dig)
/-- The law of a program on cells. -/
abbrev drawn {α : Type} (q : Code X α) : PMF α := lazy (fun c : Cell X => c.1.law ν) q fun _ => none
/-- The result, and whether a guess was true. -/
def second (one two : Bool) (D : Ops X Prop) : Code X (Prop × Prop) := do
  let r ← D.serve (onCells ν C one two) {}; let b ← anyTrue r.2.log; pure (r.1, b)
def win (D : Ops X Prop) : ℝ≥0∞ := mean (drawn ν (D.via (onTables ν C))) ind
def good (one two : Bool) (D : Ops X Prop) : ℝ≥0∞ := mean (drawn ν (second ν C one two D)) fun r => ind (r.1 ∧ ¬ r.2)
def lose (D : Ops X Prop) : ℝ≥0∞ := mean (drawn ν (second ν C false false D)) fun r => ind r.2
/-- Calls that hold a key or a salt. -/
def placed : Op X → Bool | .ask z => (place z).isSome | _ => false

/-! ## The caller -/
/-- The simulation forms a Commit when it leaves. In the second mode it is formed at the lock, and the third is the real game. -/
inductive Mode | late | early | real
variable {τ : Type} (h : (x : Bytes) → τ → PMF (Out × τ))
abbrev St (X : Firm p) (τ : Type) := X.Grove × X.Held × Vault p × τ
/-- Code after the message, with `H` answered by the host `h`. -/
def rear {β : Type} (c : X.Rear β) (t : τ) : Ops X (β × τ) := c.serve (fun
  | .inl (.inl x), t => sample (h x t) | .inl (.inr z), t => (·, t) <$> op (.base (.inl z)) | .inr z, t => (·, t) <$> op (.base (.inr z))) t
def centres (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) : Centres := let m := F.at' (some (.attempt a))
  (m.share₁ C' a (V.nonces a).x.1 j, m.share₂ C' a (V.nonces a).x.2 j)
def shaped (key : Key) (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) (y : Pair) (π : p.Party → Pad) : Sent :=
  X.cut (X.commitTerms key.1.2 a j ((F.at' (some (.attempt a))).atZero C' (V.nonces a).mask j) y π)
/-- The Commit from the values at true points. -/
def form (key : Key) (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) : Ops X Sent := do
  let y : Pair ← op (.noise j a (centres C' F V a j))
  let π : p.Party → Pad ← each p.N fun l => if l ∈ (members a).erase j then op (.pad a s(j, l)) else pure 0
  pure (shaped C' key F V a j y π)
/-- The Commit of the simulation. -/
def feign (key : Key) (F : X.Front) (V : Vault p) (a : Name) (j : p.Party) : Ops X Sent := do
  let y : Pair ← op (.draw j a (centres C' F V a j))
  let π : p.Party → Pad ← each p.N fun l => if l ∈ (members a).erase j then (if l ∈ C then op (.pad a s(j, l)) else op (.wire a s(j, l))) else pure 0
  pure (shaped C' key F V a j y π)
/-- The Commit and the leaf of a member at its lock. -/
def row (key : Key) (F : X.Front) (V : Vault p) (j : p.Party) (a : Name) : Mode → Ops X (Name × Sent × Dig)
  | .late => (fun L : Dig => (a, 0, L)) <$> op (.fresh j a 0)
  | .early => do let m ← form C' key F V a j; (fun L : Dig => (a, m, L)) <$> op (.fresh j a m)
  | .real => do let m ← form C' key F V a j; (fun L : Dig => (a, m, L)) <$> op (.leaf j a m)
/-- The salt leaves. The simulation sets the leaf. -/
def leave (mode : Mode) (G : X.Grove) (j : p.Party) (a : Name) (m : Sent) : Ops X (Salt × X.Grove) :=
  (fun s : Salt => (s, match mode with | .real => G | _ => { G with set := update G.set (.leaf a j s m) (some (G.leaf j a)) })) <$> op (.salt j a)
/-- One move. -/
def host (mode : Mode) (key : Key) : (x : X.Move) → St X τ → Ops X (x.Reply × St X τ)
  | .ask z, s => (·, s) <$> (s.1.set z).elim (op (.ask z)) pure
  | .keys a, s => (·, s) <$> op (.known a)
  | .shown y, (G, W, V, t) => pure (if X.batch y ∈ G.front.spoiled ∧ y ∈ W.desk.book.made ∧ ∀ n, y ≠ .coin n then some (hidden V y) else none, G, W, V, t)
  | .lock j b, (G, W, V, t) => if G.front.MayLock C j b then do
      let rows ← (X.leaves b j).mapM fun a => row C' key G.front V j a mode
      let r : Dig ← op (.ask (.root b j (rows.map (·.2.2))))
      pure (some r, { G with
        front := { G.front.move j b .locked with
          formed := update G.front.formed j (rows.foldl (fun g x => update g x.1 (0, x.2.1)) (G.front.formed j)) }
        leaf := update G.leaf j (rows.foldl (fun g x => update g x.1 x.2.2) (G.leaf j)) }, W, V, t)
    else pure (none, G, W, V, t)
  | .hold j y, (G, W, V, t) => if G.front.MayHold j y then
      (fun r => ((), G, r.1.2.1, r.1.2.2, r.2)) <$> rear h (step C C' Q key (.call (.hold j y) G.front.at') (W, V)) t else pure ((), G, W, V, t)
  | .commit j a, (G, W, V, t) => if G.front.MayHold j (.attempt a) ∧ W.desk.Waits j a then do
      let (((_, B), _), t) ← rear h (lift (booked C Q key C' (.commit a ((W.desk.at' (some (.attempt a))).split C' a)) (W.desk, V))) t
      if a ∈ B.committed then
        let W := { W with desk := { W.desk with book := B, committed := insert (j, a) W.desk.committed } }
        if j ∈ members a then do
          let m ← match mode with | .late => feign C C' key G.front V a j | _ => pure (G.front.formed j a).2
          (fun r => (some (some (r.1, m)), r.2, W, V, t)) <$> leave mode G j a m
        else pure (some none, G, W, V, t)
      else pure (none, G, W, V, t)
    else pure (none, G, W, V, t)
  | .audit j a, (G, W, V, t) => if G.front.Audits j a ∧ j ∈ members a then do
      let k : X.Keys ← op (.keys a)
      let m ← match mode with | .late => form C' key G.front V a j | _ => pure (G.front.formed j a).2
      (fun r => (some (r.1, claimed C' (G.front.at' (some (.attempt a))) a (V.nonces a).x (V.nonces a).mask k j), r.2, W, V, t)) <$> leave mode G j a m
    else pure (none, G, W, V, t)
  | .sums j a s, (G, W, V, t) => let F := G.front; if F.Audits j a ∧ (j, a) ∉ F.summed then do
      let K := (F.chosen (X.batch (.attempt a))).getD ∅
      let k : X.Keys ← op (.keys a); let w : X.Blend ← op (.ask (.blend a K s))
      let y := sums C' (F.at' (some (.attempt a))) (F.points a) a (V.nonces a).x (V.nonces a).mask k w j
      pure (some y, { G with front := { F.tell j (.sums a K s y) with summed := insert (j, a) F.summed } }, W, V, t)
    else pure (none, G, W, V, t)
  | .single j a, (G, W, V, t) => if G.front.Audits j a then
      (fun k : X.Keys => let y := keyPoints C' (G.front.points a) a k j; (some y, { G with front := G.front.tell j (.keys a y) }, W, V, t)) <$> op (.keys a)
    else pure (none, G, W, V, t)
  | .judge j c, s => let F := s.1.front; if j ∈ C then match c with
      | .sums a K u y => (fun w : X.Blend => (y = sums C' (F.at' (some (.attempt a))) (F.points a) a 0 0 0 w j, s)) <$> op (.ask (.blend a K u))
      | .keys a y => pure (y = keyPoints C' (F.points a) a 0 j, s)
    else pure (c ∈ F.told j, s)
  | .late (.call (.hold ..) _), s => pure (((), none), s)
  | .late x, (G, W, V, t) => (fun r => (r.1.1, { G with front := G.front.note ∅ (.late x) }, r.1.2.1, r.1.2.2, r.2)) <$> rear h (step C C' Q key x (W, V)) t
  | .name y m n, s => pure ((), { s.1 with front := s.1.front.note s.2.1.desk.book.made (.name y m n) }, s.2)
  | .spoil b, s => pure ((), { s.1 with front := s.1.front.note ∅ (.spoil b) }, s.2)
  | .ready j b, s => pure ((), { s.1 with front := s.1.front.note ∅ (.ready j b) }, s.2)
  | .pass j b K, s => pure ((), { s.1 with front := s.1.front.note ∅ (.pass j b K) }, s.2)
  | .dismiss j b, s => pure ((), { s.1 with front := s.1.front.note ∅ (.dismiss j b) }, s.2)
/-- The host beside `H`. -/
def beside (mode : Mode) (key : Key) : (x : Bytes ⊕ X.Move) → St X τ → Ops X (Two (fun _ => Out) Firm.Move.Reply x × St X τ)
  | .inl z, s => (fun r => (r.1, s.1, s.2.1, s.2.2.1, r.2)) <$> sample (h z s.2.2.2)
  | .inr x, s => host C C' Q h mode key x s
/-- The adversary, the host and the last test. -/
def caller {α : Type} (mode : Mode) (key : Key) (A : X.Player α) (test : X.Test α) (t : τ) : Ops X Prop := do
  let r ← A.serve (Ahead.beside C C' Q h mode key) ({}, {}, {}, t)
  Prod.fst <$> sample (lawWith h (test r.1 r.2.2.1.toCore r.2.2.2.1) r.2.2.2.2)

end RobustTables.Ahead
