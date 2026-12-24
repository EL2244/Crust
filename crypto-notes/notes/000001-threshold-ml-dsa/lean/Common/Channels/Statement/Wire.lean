import Common.Channels.Statement.Board
/-! # The same protocol on real messages

Each pair of parties holds a key. A party pads what it sends by a zero-share on its *view*, which is the place with the
history of the run. For a check it pads its share, commits to it by a hash, echoes the commitment under tags, and echoes
the opening once it holds all commitments. If the check passes, it sends an empty echo to the parties that watch. The
history then is that at the commitment, with the check's lists of commitments and openings. The coordinator's reply
carries these lists beside the protocol's own message. A step first tests them, then runs the protocol's code, and then
makes the messages of its acts.

*Ideal here:* the keys and the coins. Two honest parties share a uniform key for each key name. The adversary names, at
any time, the key that an honest party uses with a corrupt peer, and it computes the streams of corrupt parties itself,
so the resource gives them nothing. The opening of a commitment is drawn fresh. The hash `G` of commitments is a random
oracle with classical calls. A stream is read as uniform values.
*Enforced by refusal:* a party sends once at a place, commits once in a context, and drops a check whose tags, openings
or sum have failed once. It ignores openings that misstate its own.
*Left out:* echoes of other values, tosses, encryption to one receiver, and tags on listed values. The tags on openings
cover the place of the commitment, so a reply that carries commitments should carry nothing else. -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold

/-- A list of commitments or of openings, in the order of the parties. -/
abbrev Listed (Fp W Rnd : Type) := List (Fp × W) ⊕ List Rnd
/-- What a stream serves: a pad, the pad of a check share, or the tag on a commitment, an opening or a passed check. -/
inductive Label (Fp W Rnd : Type) | pad | check | commitment (c : Fp × W) | opening (r : Rnd) | passed
/-- The primitives. Check shares are encoded in the group `W`, `digest` hashes a view, and `F` is the PRF, whose stream
is read as a pad, the pad of a check share or a tag. `keyOf` names the keys that serve a place. The digest can resist
collisions only if places have an injective encoding in bytes, which an instance must give. -/
structure Suite {Id : Type} (ρ : Rounds Id) : Type 1 where
  (KN W Dig K Tag Rnd Fp : Type) [addW : AddCommGroup W] [finW : Fintype W]
  [finK : Fintype K] [finT : Fintype Tag] [finR : Fintype Rnd] [finF : Fintype Fp]
  [neK : Inhabited K] [neT : Inhabited Tag] [neR : Inhabited Rnd] [neF : Inhabited Fp]
  (keyOf : ρ.Pl → KN) (enc : ρ.D → W) (dec : W → Option ρ.D) (dec_enc : ∀ x, dec (enc x) = some x)
  digest : ρ.At × List (Listed Fp W Rnd) → Dig
  F : K → Label Fp W Rnd × Id × Id × Dig → ρ.V × ρ.D × Tag
attribute [instance] Suite.addW Suite.finW Suite.finK Suite.finT Suite.finR Suite.finF Suite.neK
  Suite.neT Suite.neR Suite.neF
variable {Id : Type} [LinearOrder Id] {ρ : Rounds Id} (Γ : Suite ρ)
namespace Suite
abbrev Com := Γ.Fp × Γ.W
abbrev Hist := List (Listed Γ.Fp Γ.W Γ.Rnd)
abbrev View := ρ.At × Γ.Hist
/-- The input of a stream, with the view not yet hashed. -/
abbrev Input := Label Γ.Fp Γ.W Γ.Rnd × Id × Id × Γ.View
abbrev Stream := ρ.V × ρ.D × Γ.Tag
/-- The input that the PRF reads. -/
def hashed (x : Γ.Input) : Label Γ.Fp Γ.W Γ.Rnd × Id × Id × Γ.Dig := (x.1, x.2.1, x.2.2.1, Γ.digest x.2.2.2)

/-- A party reads a stream under its key with a peer, or calls `G`. The adversary calls `G` and names keys. -/
inductive Prim | stream (peer : Id) (x : Γ.Input) | G (c : ρ.Cx) (j : Id) (r : Γ.Rnd) | key (n : Γ.KN) (i c : Id) (k : Γ.K)
abbrev Prim.Ans : Γ.Prim → Type | .stream .. => Γ.Stream | .G .. => Γ.Fp × Γ.W | .key .. => Unit
abbrev Code := Prog Γ.Prim (Prim.Ans Γ)
/-- What the coordinator adds to a reply: the commitments of a check or its openings, each with tags, or for a party that
watches, the tags of the empty echo with the history that they cover. -/
inductive Proof
  | none | commitments (a : ρ.At) (L : Id → Γ.Com) (tags : Id → Γ.Tag)
  | openings (a : ρ.At) (r : Id → Γ.Rnd) (tags : Id → Γ.Tag) | passed (a : ρ.At) (tags : Id → Γ.Tag) (past : Γ.Hist)
inductive Msg | none | padded (m : ρ.V) | commitment (c : Γ.Com) (tags : List Γ.Tag) | opening (r : Γ.Rnd) (tags : List Γ.Tag)
  | passed (tags : List Γ.Tag)
/-- A party's state for its channels: the history of each run, what it has sent and used, its own commitments with the
history at that time, the lists that it accepted, and the checks that failed. -/
structure Local where
  (hist : ℕ → Γ.Hist) (sent : ρ.At → Prop) (used : ρ.Cx → Prop) (own : ρ.At → Option (Γ.Hist × Γ.Com × Γ.Rnd))
  (got : ρ.At → Option (Id → Γ.Com)) (dead : ρ.At → Prop)
def Local.init : Γ.Local := ⟨fun _ => [], fun _ => False, fun _ => False, fun _ => none, fun _ => none, fun _ => False⟩
variable {Γ}
def listOf {β : Type} (S : Finset Id) (f : Id → β) : List β := (S.sort (· ≤ ·)).map f

/-! ## The code of party `i` -/
variable (i : Id)
def stream (j : Id) (x : Γ.Input) : Γ.Code Γ.Stream := .ask (.stream j x) .ret
def hashG (c : ρ.Cx) (j : Id) (r : Γ.Rnd) : Γ.Code (Γ.Fp × Γ.W) := .ask (.G c j r) .ret
/-- The part of the zero-share that comes from the peers in `T`. The lesser party of a pair adds, and the other subtracts. -/
def zeroShare {M : Type} [AddCommGroup M] (read : Γ.Stream → M) (l : Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) (T : Finset Id) :
    Γ.Code M := List.sum <$> ((T.erase i).sort (· ≤ ·)).mapM fun j =>
  (fun y => if i < j then read y else -read y) <$> stream j (l, min i j, max i j, v)
/-- The tags of an echo to the receivers `T`. -/
def tagsTo (l : Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) (T : Finset Id) : Γ.Code (List Γ.Tag) :=
  ((T.erase i).sort (· ≤ ·)).mapM fun j => (·.2.2) <$> stream j (l, i, j, v)
/-- Each sender of `S` has the right tag on its entry. -/
def tagged (l : Id → Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) (tags : Id → Γ.Tag) : Γ.Code Prop :=
  (fun ts => ts = listOf (v.1.2.erase i) tags) <$>
    ((v.1.2.erase i).sort (· ≤ ·)).mapM fun j => (·.2.2) <$> stream j (l j, j, i, v)
/-- The value that `r` opens, if it opens the commitment `c` of party `j`. -/
def opened (a : ρ.At) (j : Id) (c : Γ.Com) (r : Γ.Rnd) : Γ.Code (Option ρ.D) :=
  (fun y => if y.1 = c.1 then Γ.dec (c.2 - y.2) else none) <$> hashG (ρ.ctx a.1) j r
/-- The history and the commitments on which party `i` tests the openings. -/
def Local.basis (l : Γ.Local) (a : ρ.At) (r : Id → Γ.Rnd) : Option (Γ.Hist × (Id → Γ.Com)) :=
  if ρ.N < #(a.2 ∪ ρ.watchers a.1) then none else (l.own a).bind fun o => if r i = o.2.2 then (l.got a).map (o.1, ·) else none
/-- The tests on a reply: the party's own entry, the tags, the openings, and the sum. -/
def hear (l : Γ.Local) : Γ.Proof → Γ.Code (Prop × Γ.Local)
  | .none => pure (False, l)
  | .commitments a L tags => match l.own a with
    | some (h, c, _) => if l.dead a ∨ (l.got a).isSome then pure (False, l) else do
      let ok ← tagged i (fun j => .commitment (L j)) (a, h) tags
      pure (ok ∧ L i = c, { l with dead := fun b => l.dead b ∨ b = a ∧ ¬ (ok ∧ L i = c) })
    | none => pure (False, l)
  | .openings a r tags => match l.basis i a r with
    | some (h, L) => if l.dead a then pure (False, l) else do
      let ok ← tagged i (fun j => .opening (r j)) (a, h ++ [.inl (listOf a.2 L)]) tags
      let xs ← (a.2.sort (· ≤ ·)).mapM fun j => opened a j (L j) (r j)
      let ok := ok ∧ (∀ x ∈ xs, x.isSome) ∧ (xs.map (·.getD 0)).sum = 0
      pure (ok, { l with dead := fun b => l.dead b ∨ b = a ∧ ¬ ok })
    | none => pure (False, l)
  | .passed a tags past => if i ∈ a.2 ∨ i ∉ ρ.watchers a.1 ∨ ρ.N < #(a.2 ∪ ρ.watchers a.1) ∨ l.dead a then pure (False, l) else
      (fun ok => (ok, { l with dead := fun b => l.dead b ∨ b = a ∧ ¬ ok })) <$> tagged i (fun _ => .passed) (a, past) tags
/-- The history of run `n` after an act that follows the reply `e`. -/
def Local.after {V D : Type} (l : Γ.Local) (n : ℕ) (e : Γ.Proof) : Act ρ V D → Γ.Local
  | .send a _ => { l with sent := fun b => l.sent b ∨ b = a }
  | .commit .. => l
  | .release a => match l.own a, e with
    | some (h, _), .commitments _ L _ =>
      { l with got := update l.got a (some L), hist := update l.hist n (h ++ [.inl (listOf a.2 L)]) }
    | _, _ => l
  | .passes a => match e with
    | .openings _ r _ => match l.basis i a r with
      | some (h, L) => { l with hist := update l.hist n (h ++ [.inl (listOf a.2 L), .inr (listOf a.2 r)]) }
      | none => l
    | .passed _ _ past => { l with hist := update l.hist n past }
    | _ => l
  | .follow m => { l with hist := update l.hist n (l.hist m) }
/-- The state after a commitment `c` with the opening `r`. -/
def Local.vow (l : Γ.Local) (n : ℕ) (a : ρ.At) (c : Γ.Com) (r : Γ.Rnd) : Γ.Local :=
  { l with own := update l.own a (some (l.hist n, c, r)), used := fun x => l.used x ∨ x = ρ.ctx a.1 }
/-- The message for an act in run `n`. -/
def emit (n : ℕ) (e : Γ.Proof) (l : Γ.Local) : (x : Act ρ ρ.V ρ.D) → Γ.Code (Γ.Msg × Γ.Local)
  | .send a x => if ρ.Member i a ∧ ¬ l.sent a then
      (fun z => (.padded (x + z), l.after i n e (.send a x : Act ρ ρ.V ρ.D))) <$> zeroShare i (·.1) .pad (a, l.hist n) a.2
    else pure (.none, l)
  | .commit a δ => if ρ.Member i a ∧ ¬ l.used (ρ.ctx a.1) then do
      let z ← zeroShare i (·.2.1) .check (a, l.hist n) a.2
      let r ← sample (unif Γ.Rnd); let y ← hashG (ρ.ctx a.1) i r
      let c := (y.1, y.2 + Γ.enc (δ + z))
      pure (.commitment c (← tagsTo i (.commitment c) (a, l.hist n) a.2), l.vow n a c r)
    else pure (.none, l)
  | x@(.release a) => match l.own a with
    | some (_, _, r) => let l' := l.after i n e x
      (fun ts => (.opening r ts, l')) <$> tagsTo i (.opening r) (a, l'.hist n) a.2
    | none => pure (.none, l)
  | x@(.passes a) => let l' := l.after i n e x
    if i ∈ a.2 then (fun ts => (.passed ts, l')) <$> tagsTo i .passed (a, l'.hist n) (ρ.watchers a.1) else pure (.none, l')
  | x => pure (.none, l.after i n e x)
/-- The messages for a list of acts, where `f` makes each. -/
def emitAll {M : Type → Type _} [Monad M] {A σ : Type} (f : σ → A → M (Γ.Msg × σ)) : List A → σ → M (List Γ.Msg × σ)
  | [], l => pure ([], l)
  | x :: xs, l => do let (m, l) ← f l x; let (ms, l) ← emitAll f xs l; pure (m :: ms, l)
/-- The place at which a reply that passed its tests allows a release, or a pass. -/
def Proof.releases : Γ.Proof → Option ρ.At | .commitments a .. => some a | _ => .none
def Proof.passes : Γ.Proof → Option ρ.At | .openings a .. | .passed a .. => some a | _ => .none
/-- The answer to an act, from the verdict `ok` on the reply `e`. The act joins the list of those to carry out. -/
def answer (ok : Prop) (e : Γ.Proof) : (x : Act ρ ρ.V ρ.D) → List (Act ρ ρ.V ρ.D) → x.Ans × List (Act ρ ρ.V ρ.D)
  | .release a, t => if ok ∧ e.releases = some a ∧ .release a ∉ t then (True, t ++ [.release a]) else (False, t)
  | .passes a, t => if ok ∧ e.passes = some a then (True, t ++ [.passes a]) else (False, t)
  | .send a x, t => ((), t ++ [.send a x])
  | .commit a δ, t => ((), t ++ [.commit a δ])
  | .follow n, t => ((), t ++ [.follow n])

/-! ## Keys and the hash -/
variable (Γ) {O' : Type} {RO' : O' → Type}
/-- The key of a pair is named by its key name and the pair. -/
abbrev Handle := Γ.KN × Id × Id
def handle (i j : Id) (x : Γ.Input) : Γ.Handle := (Γ.keyOf x.2.2.2.1.1, min i j, max i j)
/-- What answers the streams of honest pairs. -/
structure Source (O' : Type) (RO' : O' → Type) where
  (κ : Type) (init : κ) (read : Γ.Handle → Γ.Input → κ → Prog O' RO' (Γ.Stream × κ))
/-- The value at `x` of a table that is drawn as it is read. -/
def lookup {X Y : Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X) : Prog O' RO' (Y × (X → Option Y)) :=
  match T x with
  | some y => pure (y, T)
  | none => (fun y => (y, update T x (some y))) <$> sample (unif Y)
/-- The PRF under a uniform key for each handle. -/
def keyed : Γ.Source O' RO' := ⟨Γ.Handle → Option Γ.K, fun _ => none, fun h x T =>
  (fun r => (Γ.F r.1 (Γ.hashed x), r.2)) <$> lookup T h⟩
/-- The table of `G`, and the keys that the adversary named. -/
structure Net where (G : ρ.Cx × Id × Γ.Rnd → Option (Γ.Fp × Γ.W)) (named : Γ.KN → Id → Id → Γ.K)
def Net.init : Γ.Net := ⟨fun _ => none, fun _ _ _ => default⟩
variable {Γ}
def serve (src : Γ.Source O' RO') (bad : Id → Prop) (c : Option Id) : (x : Γ.Prim) → Γ.Net × src.κ → Prog O' RO' (x.Ans × Γ.Net × src.κ)
  | .stream j x, z => match c with
    | some i => if bad i then pure ((0, 0, default), z) else
      if bad j then pure (Γ.F (z.1.named (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x), z)
      else (fun r => (r.1, z.1, r.2)) <$> src.read (Γ.handle i j x) x z.2
    | none => pure ((0, 0, default), z)
  | .G a j r, z => (fun y => (y.1, { z.1 with G := y.2 }, z.2)) <$> lookup z.1.G (a, j, r)
  | .key n i j k, z => pure ((), { z.1 with named := update z.1.named n (update (z.1.named n) i (update (z.1.named n i) j k)) }, z.2)
end Suite

/-! ## The compiled scheme -/
variable {τ : Types} [LinearOrder τ.Id] {O O' : Type} {RO : O → Type} {RO' : O' → Type} {ρ : Rounds τ.Id}
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (ora : (x : O) → Prog O' RO' (RO x)) (src : Γ.Source O' RO')
abbrev Protocol.Wired := Prog (O' ⊕ P.Ask ⊕ Γ.Prim) (Two RO' (Two P.Ans (Suite.Prim.Ans Γ)))
/-- Runs the party's channel code in a step. -/
def Protocol.code {α : Type} (p : Γ.Code α) : P.Wired Γ (RO' := RO') α := p.via fun y => .ask (.inr (.inr y)) .ret
/-- The calls of the protocol's own code: oracles and resources pass on, and acts are answered and listed. -/
def Protocol.inStep (ok : Prop) (e : Γ.Proof) : (y : (O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) → List (Act ρ ρ.V ρ.D) →
    P.Wired Γ (RO' := RO') (Two (Two RO P.Ans) (Act.Ans ρ) y × List (Act ρ ρ.V ρ.D))
  | .inl (.inl y), t => (·, t) <$> (ora y).via fun x => .ask (.inl x) .ret
  | .inl (.inr y), t => .ask (.inr (.inl y)) fun r => .ret (r, t)
  | .inr y, t => pure (Suite.answer ok e y t)
/-- **The protocol on real messages.** `ora` reaches the oracles and `src` answers the streams of honest pairs. In the
real game these are the oracles themselves and `Γ.keyed`, and the solvers put their challenge there. -/
@[reducible] def Protocol.onWire : Scheme τ O' RO' where
  In := P.In × Γ.Proof
  Out := P.Out × List Γ.Msg
  State := P.State × Γ.Local
  Coins := P.Coins
  Shared := P.Shared × Γ.Net × src.κ
  Ask := P.Ask ⊕ Γ.Prim
  Ans := Two P.Ans (Suite.Prim.Ans Γ)
  setup := (fun r => (r.1, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, src.init)) <$> P.setup.via ora
  card := P.card
  given := P.given
  coins := P.coins
  step i n x c s := do
    let e := x.elim (fun _ => .none) (·.2)
    let (ok, l) ← P.code Γ (Suite.hear i s.2 e)
    let ((y, s'), acts) ← (P.step i n (x.map id (·.1)) c s.1).serve (P.inStep Γ ora ok e) []
    let (msgs, l) ← P.code Γ (Suite.emitAll (Suite.emit i n e) acts l)
    pure (((y.1, msgs), y.2), s', l)
  ideal bad c
    | .inl y, z => (fun r => (r.1, r.2, z.2)) <$> (P.ideal bad c y z.1).via ora
    | .inr y, z => (fun r => (r.1, z.1, r.2)) <$> Suite.serve src bad c y z.2
  verify k m s σ := (P.verify k m s σ).via ora
  echo := P.echo
end Common.Channels
