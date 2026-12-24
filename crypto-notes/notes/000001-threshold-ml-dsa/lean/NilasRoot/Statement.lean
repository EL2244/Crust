import Common.Layer
/-! # Short-lived keys under a root key

A lasting threshold key, the *root*, signs a certificate for each short-lived key. A verifier holds the root's public key
alone. It checks the root's signature on a certificate string, reads a key from the string, and checks signatures under
that key. This file treats both schemes as black boxes, and claims

  Pr[the composition is broken] ≤ Pr[the root is forged] + Pr[the short-lived scheme is forged].

The root's own game says how many honest approvals excuse a signature: one at its weakest notion, or more. Both schemes
run side by side on shared random oracles, and each may have oracles of its own. The adversary has all moves of both
games, corruptions among them, so the claim holds for static and adaptive corruption alike, as each game has it.

**What the model takes as given.** The two schemes share no key, seed or coin. The approver of an honest party of the root
runs its tests, by a policy on member lists that is a fixed function of the public inputs. The verifier's key is one that
the root's game protects at the end, and commands that name no string, such as those that make or move a key of the root,
need no approver. There is no clock: dates are data that the verifier compares, and nothing is revoked. Calls and moves
are counted and time is not, and the reductions also run the approvers' tests. -/
noncomputable section
namespace NilasRoot
open Classical Function Common
variable {α : Type}

/-! ## Games on random oracles -/
/-- Independent random oracles: the points, the type of the value at each point, and its distribution. A fixed function is
the case of point masses. -/
structure Oracles where (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z))
abbrev Oracles.sum (A B : Oracles) : Oracles := ⟨A.Z ⊕ B.Z, Two A.V B.V, fun | .inl z => A.ν z | .inr z => B.ν z⟩
/-- A program that calls the oracles. -/
abbrev Oracles.Code (O : Oracles) := Prog O.Z O.V
variable {O : Oracles}
/-- A challenger: its first step gives the adversary's input, and it answers each move from its state. -/
structure Challenger (O : Oracles) where
  (I Q σ : Type) (R : Q → Type) (first : O.Code (I × σ)) (host : (x : Q) → σ → O.Code (R x × σ))
/-- The adversary calls the oracles and makes moves. -/
abbrev Challenger.Adversary (G : Challenger O) (α : Type) := G.I → Prog (O.Z ⊕ G.Q) (Two O.V G.R) α
def Challenger.answer (G : Challenger O) : (x : O.Z ⊕ G.Q) → G.σ → O.Code (Two O.V G.R x × G.σ)
  | .inl z, s => (·, s) <$> call z
  | .inr x, s => G.host x s
/-- The probability that the output and the last state pass the test `win`. -/
def Challenger.adv (G : Challenger O) (win : α → G.σ → O.Code Prop) (A : G.Adversary α) : ℝ :=
  (Env.random O.ν).Pr (G.first >>= fun y => (A y.1).serve G.answer y.2 >>= fun r => win r.1 r.2)

/-! ## The two schemes -/
/-- A root. Some moves ask an honest party to approve a string under a key, which `names` gives, and `took` reads from the
reply whether the party took the request. A witness holds a signature and whatever shows that the game protects the key.
`enough` says that the requests taken for the key and string excuse the signature. -/
structure Root (O : Oracles) extends Challenger O where
  (Key Witness : Type) (names : Q → Option (Key × Bytes)) (took : (x : Q) → R x → Bool)
  (valid : Key → Bytes → Witness → σ → O.Code Prop) (enough : Witness → σ → List Q → Prop)
/-- The root's game with a list of the requests that were taken. -/
abbrev Root.logged (T : Root O) : Challenger O where
  I := T.I
  Q := T.Q
  σ := T.σ × List T.Q
  R := T.R
  first := (fun y => (y.1, y.2, [])) <$> T.first
  host x s := (fun y => (y.1, y.2, if T.took x y.1 then x :: s.2 else s.2)) <$> T.host x s.1
/-- The requests of a list that name the key and the string. -/
def Root.asked (T : Root O) (k : T.Key) (m : Bytes) (l : List T.Q) : List T.Q := l.filter (T.names · = some (k, m))
/-- The advantage against the root: a valid signature that the approvals of honest parties do not excuse. -/
def Root.forge (T : Root O) : T.logged.Adversary (T.Key × Bytes × T.Witness) → ℝ :=
  T.logged.adv fun f s => do pure ((← T.valid f.1 f.2.1 f.2.2 s.1) ∧ ¬ T.enough f.2.2 s.1 (T.asked f.1 f.2.1 s.2))

/-- A scheme of short-lived keys. `Cert` is a member list with the vouches for a key, and `check` tests them and returns the
fields that a root certifies (the list's hash, the key and its dates). `Signed` is a message with signatures, which
`passes` verifies under the fields (it reads the state for public parameters). `unapproved` says that an honest signer of
the key did not approve them. -/
structure Leaf (O : Oracles) extends Challenger O where
  (Cert Fields Signed : Type) (check : Cert → O.Code (Option Fields)) (passes : Fields → Signed → σ → O.Code Prop)
  (unapproved : Cert → Fields → Signed → σ → Prop)
/-- The advantage against the short-lived scheme, for a verifier that checks the vouches itself. -/
def Leaf.forge (L : Leaf O) : L.Adversary (L.Cert × L.Signed) → ℝ :=
  L.adv fun f s => do
    (← L.check f.1).elim (pure False) fun x => do pure ((← L.passes x f.2 s) ∧ L.unapproved f.1 x f.2 s)

/-! ## The composition -/
/-- Both schemes, over the shared oracles `S` and their own. The approver of the party that the root's move `x` addresses
accepts the certificates that `holds i x` names, where `i` holds the public inputs of both games, and `forms x` is its test that a string is the certificate string of given
fields. The verifier parses a string by `read` into a view, which may hold less than the fields, and tests signatures
by `verify`. Honest parties of the root approve `free` strings with no approver. -/
structure Join where
  (S Z₀ Z₁ : Oracles) (root : Root (S.sum Z₀)) (leaf : Leaf (S.sum Z₁))
  (holds : root.I × leaf.I → root.Q → leaf.Cert → Prop) (forms : root.Q → leaf.Fields → Bytes → S.Code Prop)
  (View : Type) (view : leaf.Fields → View) (read : Bytes → Option View)
  (verify : View → leaf.Signed → leaf.σ → (S.sum Z₁).Code Prop) (free : Bytes → Prop)
variable (Y : Join)
/-- The two conditions on the format, a test of vouches that draws no coins, and a view that suffices to verify. -/
structure Join.Ok : Prop where
  /-- The verifier reads from a string the view of the fields for which an approver formed it. -/
  parses : ∀ x f m, Leaves (fun ok => ok → Y.read m = some (Y.view f)) (Y.forms x f m)
  /-- No free string reads as a certificate. -/
  reserved : ∀ m, Y.free m → Y.read m = none
  plain : ∀ c, NoDraw (Y.leaf.check c)
  views : ∀ f, Y.verify (Y.view f) = Y.leaf.passes f
/-- All oracles of the composition. -/
abbrev Join.all : Oracles := Y.S.sum (Y.Z₀.sum Y.Z₁)
/-- A move of either game, or a move of the root's game that goes through an approver with a certificate. -/
inductive Move | root (x : Y.root.Q) | leaf (x : Y.leaf.Q) | approve (x : Y.root.Q) (c : Y.leaf.Cert)
variable {Y}
abbrev Move.Reply : Move Y → Type
  | root x => Option (Y.root.R x) | leaf x => Y.leaf.R x | approve x _ => Option (Y.root.R x)
/-- A request that an approver passed and its party took, with the certificate and the fields that its test gave. -/
structure Pass (Y : Join) where (move : Y.root.Q) (cert : Y.leaf.Cert) (fields : Y.leaf.Fields)
/-- What the approvers keep: the public inputs of both games, and the passes. -/
structure Desk (Y : Join) where (input : Y.root.I × Y.leaf.I) (passes : List (Pass Y))
/-- What the approvers call: oracles of the short-lived scheme, and moves of either game. -/
abbrev Below (Y : Join) : (Y.S.sum Y.Z₁).Z ⊕ Y.root.Q ⊕ Y.leaf.Q → Type := Two (Y.S.sum Y.Z₁).V (Two Y.root.R Y.leaf.R)
/-- The approver's tests: it holds the list, the vouches pass, and `m` is the string of the fields. -/
def approves (i : Y.root.I × Y.leaf.I) (x : Y.root.Q) (c : Y.leaf.Cert) (m : Bytes) :
    (Y.S.sum Y.Z₁).Code (Option Y.leaf.Fields) :=
  if Y.holds i x c then do
    (← Y.leaf.check c).elim (pure none) fun f =>
      (fun ok => if ok then some f else none) <$> (Y.forms x f m).via fun z => call (Sum.inl z)
  else pure none
/-- How moves reach the two games. A direct approval passes only for a free string. -/
def desk : (x : Move Y) → Desk Y → Prog _ (Below Y) (x.Reply × Desk Y)
  | .root x, u => if ∀ a ∈ Y.root.names x, Y.free a.2 then (some ·, u) <$> call (Sum.inr (Sum.inl x)) else pure (none, u)
  | .leaf x, u => (·, u) <$> call (Sum.inr (Sum.inr x))
  | .approve x c, u => (Y.root.names x).elim (pure (none, u)) fun a => do
    (← (approves u.input x c a.2).via fun z => call (Sum.inl z)).elim (pure (none, u)) fun f =>
      (fun r => (some r, if Y.root.took x r then ⟨u.input, ⟨x, c, f⟩ :: u.passes⟩ else u)) <$> call (Sum.inr (Sum.inl x))
def onRoot (p : (Y.S.sum Y.Z₀).Code α) : Y.all.Code α :=
  p.via fun | .inl z => call (Sum.inl z) | .inr z => call (Sum.inr (Sum.inl z))
def onLeaf (p : (Y.S.sum Y.Z₁).Code α) : Y.all.Code α :=
  p.via fun | .inl z => call (Sum.inl z) | .inr z => call (Sum.inr (Sum.inr z))
/-- Both challengers, each on its own state. -/
def both : (y : (Y.S.sum Y.Z₁).Z ⊕ Y.root.Q ⊕ Y.leaf.Q) → Y.root.σ × Y.leaf.σ → Y.all.Code (Below Y y × Y.root.σ × Y.leaf.σ)
  | .inl z, s => (·, s) <$> onLeaf (call z)
  | .inr (.inl x), s => (fun y => (y.1, y.2, s.2)) <$> onRoot (Y.root.host x s.1)
  | .inr (.inr x), s => (fun y => (y.1, s.1, y.2)) <$> onLeaf (Y.leaf.host x s.2)
variable (Y) in
abbrev Join.game : Challenger Y.all where
  I := Y.root.I × Y.leaf.I
  Q := Move Y
  σ := Desk Y × Y.root.σ × Y.leaf.σ
  R := Move.Reply
  first := do
    let a ← onRoot Y.root.first; let b ← onLeaf Y.leaf.first; pure ((a.1, b.1), ⟨(a.1, b.1), []⟩, a.2, b.2)
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (desk x s.1).serve both s.2
/-- A key of the root, a certificate string with its witness, and a message with its signatures. -/
structure Output (Y : Join) where (key : Y.root.Key) (m : Bytes) (w : Y.root.Witness) (signed : Y.leaf.Signed)
/-- The verifier's tests, and then the event `E` on the state. -/
def accepted (E : Output Y → Y.game.σ → Prop) (o : Output Y) (s : Y.game.σ) : Y.all.Code Prop :=
  (Y.read o.m).elim (pure False) fun f => do
    let a ← onRoot (Y.root.valid o.key o.m o.w s.2.1); let b ← onLeaf (Y.verify f o.signed s.2.2)
    pure (a ∧ b ∧ E o s)
def Pass.For (u : Pass Y) (o : Output Y) : Prop := Y.root.names u.move = some (o.key, o.m)
/-- The passes for this key and string are enough, by the root's own count. -/
def Certified (o : Output Y) (s : Y.game.σ) : Prop :=
  Y.root.enough o.w s.2.1 (Y.root.asked o.key o.m (s.1.passes.map (·.move)))
/-- An approver passed the certificate `c` for the string, and an honest signer did not approve what is signed. -/
def Forged (c : Y.leaf.Cert) (o : Output Y) (s : Y.game.σ) : Prop :=
  ∃ u ∈ s.1.passes, u.cert = c ∧ u.For o ∧ Y.leaf.unapproved c u.fields o.signed s.2.2

/-! ## The two reductions -/
/-- Code on oracles `S + Z`, run by a reduction whose own game has `S + Z'`: the shared points go to that game, and the
points of `Z` to private tables. -/
def above {S Z Z' : Oracles} {Q : Type} {R : Q → Type} (p : (S.sum Z).Code α) :
    Prog (((S.sum Z').Z ⊕ Q) ⊕ Z.Z) (Two (Two (S.sum Z').V R) Z.V) α :=
  p.via fun | .inl z => call (Sum.inl (Sum.inl (Sum.inl z))) | .inr z => call (Sum.inr z)
/-- Below the approvers, moves of the root go to the root's game, and the reduction plays the other challenger. -/
def playLeaf : (y : (Y.S.sum Y.Z₁).Z ⊕ Y.root.Q ⊕ Y.leaf.Q) → Y.leaf.σ →
    Prog _ (Two (Two (Y.S.sum Y.Z₀).V Y.root.R) Y.Z₁.V) (Below Y y × Y.leaf.σ)
  | .inl z, t => (·, t) <$> above (call z)
  | .inr (.inl x), t => .ask (.inl (.inr x)) fun r => .ret (r, t)
  | .inr (.inr x), t => above (Y.leaf.host x t)
variable (Y) in
/-- The adversary against the root. It plays the short-lived scheme and the approvers, and outputs key, string and witness.
Calls of shared oracles and of the root's go to the root's game, and calls of the other scheme's to private tables. -/
abbrev toRoot {β : Type} (out : β → Output Y) : Layer Y.game.I (Two Y.all.V Y.game.R) β Y.root.I
    (Two (Y.S.sum Y.Z₀).V Y.root.R) (Y.root.Key × Bytes × Y.root.Witness) where
  σ := Desk Y × Y.leaf.σ
  Z := Y.Z₁.Z
  V := Y.Z₁.V
  ν := Y.Z₁.ν
  first i := (fun b => ((i, b.1), ⟨(i, b.1), []⟩, b.2)) <$> above Y.leaf.first
  host
    | .inl (.inl z), s => .ask (.inl (.inl (.inl z))) fun v => .ret (v, s)
    | .inl (.inr (.inl z)), s => .ask (.inl (.inl (.inr z))) fun v => .ret (v, s)
    | .inl (.inr (.inr z)), s => .ask (.inr z) fun v => .ret (v, s)
    | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (desk x s.1).serve playLeaf s.2
  last o _ := pure ((out o).key, (out o).m, (out o).w)
/-- The other way round: the reduction plays the root's challenger. -/
def playRoot : (y : (Y.S.sum Y.Z₁).Z ⊕ Y.root.Q ⊕ Y.leaf.Q) → Y.root.σ →
    Prog _ (Two (Two (Y.S.sum Y.Z₁).V Y.leaf.R) Y.Z₀.V) (Below Y y × Y.root.σ)
  | .inl z, t => .ask (.inl (.inl z)) fun v => .ret (v, t)
  | .inr (.inl x), t => above (Y.root.host x t)
  | .inr (.inr x), t => .ask (.inl (.inr x)) fun r => .ret (r, t)
variable (Y) in
/-- The adversary against the short-lived scheme. It plays the root and the approvers, and outputs the certificate that
`pick` names, from the adversary's output and its own state. Here the root's own oracles are private tables. -/
abbrev toLeaf {β : Type} (out : β → Output Y) (pick : β → Desk Y × Y.root.σ → Y.leaf.Cert) :
    Layer Y.game.I (Two Y.all.V Y.game.R) β Y.leaf.I (Two (Y.S.sum Y.Z₁).V Y.leaf.R) (Y.leaf.Cert × Y.leaf.Signed) where
  σ := Desk Y × Y.root.σ
  Z := Y.Z₀.Z
  V := Y.Z₀.V
  ν := Y.Z₀.ν
  first i := (fun a => ((a.1, i), ⟨(a.1, i), []⟩, a.2)) <$> above Y.root.first
  host
    | .inl (.inl z), s => .ask (.inl (.inl (.inl z))) fun v => .ret (v, s)
    | .inl (.inr (.inl z)), s => .ask (.inr z) fun v => .ret (v, s)
    | .inl (.inr (.inr z)), s => .ask (.inl (.inl (.inr z))) fun v => .ret (v, s)
    | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (desk x s.1).serve playRoot s.2
  last o s := pure (pick o s, (out o).signed)

/-! ## The claims -/
section
variable (Y) (A : Y.game.Adversary (Output Y × Y.leaf.Cert))
/-- The adversary names a certificate. It wins if the verifier accepts while the passes for the string are not enough,
or an approver passed the named certificate and an honest signer of it did not approve. -/
def Join.broken : ℝ := Y.game.adv (fun o => accepted (fun o' s => ¬ Certified o' s ∨ Forged o.2 o' s) o.1) A
def Join.rootTerm : ℝ := Y.root.forge ((toRoot Y Prod.fst).run A)
def Join.leafTerm : ℝ := Y.leaf.forge ((toLeaf Y Prod.fst fun o _ => o.2).run A)
end
/-- The composition theorem. -/
def Composes : Prop := ∀ Y : Join, Y.Ok → ∀ A, Y.broken A ≤ Y.rootTerm A + Y.leafTerm A
/-- The newest pass for the key and string among those that `counts` accepts, such as passes at members of the key's committee. -/
def recorded (counts : Output Y → Y.root.σ → Y.root.Q → Prop) (o : Output Y) (d : Desk Y) (s : Y.root.σ) : Option (Pass Y) :=
  d.passes.find? fun u => u.For o ∧ counts o s u.move
/-- What a verifier learns. If it accepts then, except with the same probability, the approvers of enough honest parties
passed a certificate for this key and string. The recorded one, if any, met its approver's policy, has fields whose view the
verifier read, and its honest signers approved what is signed. -/
def Learns : Prop := ∀ Y : Join, Y.Ok → ∀ [Inhabited Y.leaf.Cert] counts (A : Y.game.Adversary (Output Y)),
  Y.game.adv (accepted fun o s => ¬ (Certified o s ∧ ∀ u ∈ recorded counts o s.1 s.2.1, Y.holds s.1.input u.move u.cert ∧
      Y.read o.m = some (Y.view u.fields) ∧ ¬ Y.leaf.unapproved u.cert u.fields o.signed s.2.2)) A ≤
    Y.root.forge ((toRoot Y id).run A) +
    Y.leaf.forge ((toLeaf Y id fun o s => ((recorded counts o s.1 s.2).map (·.cert)).getD default).run A)

/-- The program makes at most `n` calls that `c` marks and its result meets `P`, on every path if `all` holds, and else on the
paths that can occur. Theorems on schemes use either way of counting. -/
def Within {Q : Type} {R : Q → Type} (all : Bool) (c : Q → Bool) (p : Prog Q R α) (n : ℕ) (P : α → Prop := fun _ => True) :
    Prop := if all then p.Calls c n ∧ Leaves P p else Law.Spends c p n fun a _ => P a
/-- The first step and the answer to each move make at most `w` calls that `c` marks, on states that the game reaches. -/
def Challenger.Works (G : Challenger O) (all : Bool) (c : O.Z → Bool) (w : ℕ) : Prop := ∃ Inv : G.σ → Prop,
  Within all c G.first w (Inv ·.2) ∧ ∀ x s, Inv s → Within all c (G.host x s) w (Inv ·.2)
/-- A step of the root makes at most `w₀` calls of shared oracles (of all its oracles, if `own` holds), a step of the other
game `w₁`, and an approver `w` calls. -/
def Join.Costs (Y : Join) (all : Bool) (w₀ w₁ w : ℕ) (own : Bool := false) : Prop :=
  Y.root.toChallenger.Works all (own || ·.isLeft) w₀ ∧ Y.leaf.toChallenger.Works all (own || ·.isLeft) w₁ ∧
  ∀ i x c m, Within all (fun _ => true) (approves (Y := Y) i x c m) w
def Move.toRoot (p : Y.root.Q → Bool) : Y.all.Z ⊕ Move Y → Bool | .inr (root x) | .inr (approve x _) => p x | _ => false
def Move.toLeaf (p : Y.leaf.Q → Bool) : Y.all.Z ⊕ Move Y → Bool | .inr (leaf x) => p x | _ => false
/-- The cost of the reductions. For `q` oracle calls and `N` moves, each adds the other part's honest calls and the approvers' tests, and each cap on
a kind of move carries over unchanged. -/
def Counts : Prop := ∀ (Y : Join) (β : Type) (out : β → Output Y) (pick : β → Desk Y × Y.root.σ → Y.leaf.Cert)
  (A : Y.game.Adversary β) (all : Bool),
  (∀ w₀ w₁ w q N, Y.Costs all w₀ w₁ w → (∀ i, Within all Sum.isLeft (A i) q ∧ Within all Sum.isRight (A i) N) →
    (∀ i, Within all Sum.isLeft ((toRoot Y out).run A i) (q + (w₁ + w) * (N + 1))) ∧
    ∀ i, Within all Sum.isLeft ((toLeaf Y out pick).run A i) (q + (w₀ + w) * (N + 1))) ∧
  (∀ p n, (∀ i, Within all (Move.toRoot p) (A i) n) →
    ∀ i, Within all (Sum.elim (fun _ => false) p) ((toRoot Y out).run A i) n) ∧
  ∀ p n, (∀ i, Within all (Move.toLeaf p) (A i) n) →
    ∀ i, Within all (Sum.elim (fun _ => false) p) ((toLeaf Y out pick).run A i) n
end NilasRoot
