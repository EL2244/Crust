import RangeKeys.Statement.Few
/-! # Range keys: lists chosen during the game

Honest parties are a pool of identity keys. The adversary opens each session on a member list and terms of its choice:
each of the `N` places holds an honest identity, all distinct, or a corrupt party, at most `f` of them. Such a list is sound.
The steps are those of `RangeKeys.Statement.Full`, with the corrupt places of the session's list. A vouch names list, terms
and key. A request counts as held once an honest party has passed the test of echoes at that index, to open or to answer.

What is taken as given. An identity is honest or not from the start. The verifier takes its list from a source that it
trusts to name sound lists alone, since it cannot test this. Honest keys sign freely all strings that are no vouch for a
sound list of `N` places, so the adversary itself plays sessions on unsound lists and on lists of other sizes. A forgery
names a list of `N` places, and a claim for all sizes adds the bounds for each size. Lists are compared as values, in place
of their hashes, and so are the names of sessions: each of the `U` names, which may be very many, fixes its list and terms. The
two hashes of lots may be called under any name at any time, and at most `most` names are opened. The bound reads `most` alone.
The reductions read the list off a called name, as if the name held it. In the specification the name is a digest of the list,
and no term here prices that step (`RangeKeys.Statement.Hashed` does). All sessions share one shape (`L`, `Λ`, `ks`, `ny`).

The forger for one fixed corrupt set (`toFull`) fills the corrupt places of a list up to `f`, moves them to the set `C`, plays the
filled parties, and turns each share at a moved point into the share at the true point. -/
noncomputable section
namespace RangeKeys.Lists
open Common ShortLived Classical Finset Function

/-- The number of honest identities, the most sessions that are opened, the list and terms that each name fixes, and the string
of a vouch for a list with its terms and a key. -/
structure Pool (G : Setting) where
  (n most : ℕ) (named : Fin G.U → (Party G → Option (Fin n)) × Bytes × Bytes)
  (str : (Party G → Option (Fin n)) × Bytes × Bytes → PK → Bytes)
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {α : Type}
/-- A list gives each place an honest identity or none. It holds bytes for all else, such as the keys of corrupt parties,
and the terms of the key. -/
abbrev Listing (Y : Pool G) := (Party G → Option (Fin Y.n)) × Bytes × Bytes
def Listing.bad (L : Listing Y) : Finset (Party G) := {i | L.1 i = none}
def Listing.Sound (L : Listing Y) : Prop := #L.bad ≤ G.f ∧ ∀ i j x, L.1 i = some x → L.1 j = some x → i = j
/-- A scheme that tests nothing. Identity keys are handled outside the steps. -/
abbrev blank : SigScheme Bytes fun _ => Out :=
  ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
/-- The setting of the steps on the list `L`. A vouch takes its terms from the list. -/
abbrev Listing.on (L : Listing Y) : Setting := { G with C := L.bad, Γ := blank, str := fun pk _ => Y.str L pk }
abbrev dealing (X : Full.Dealing G) (L : Listing Y) : Full.Dealing L.on := ⟨X.repeats, X.Bits, X.shape⟩
/-- A request in one session: a step of a party, or the points, seeds and scores of the full game. -/
inductive Turn (G : Setting) (X : Full.Dealing G)
  | ask (l : Party G) (x : Ask G) | points (i : Party G) | seeds (l : Party G) | scores (i : Party G) (φ : Full.Weights G X)
abbrev Turn.move : Turn G X → Fin G.U → Full.Move G X
  | ask l x, κ => .base (.ask κ l x) | points i, κ => .points κ i | seeds l, κ => .seeds κ l | scores i φ, κ => .scores κ i φ
inductive Move (Y : Pool G) (X : Full.Dealing G)
  | hash (x : Bytes) | commit (e : Label G) (op : Op) | draw (e : Label G) (σ : Op) | «open» (κ : Fin G.U) (L : Listing Y)
  | turn (L : Listing Y) (κ : Fin G.U) (t : Turn L.on (dealing X L)) | sign (j : Fin Y.n) (m : Bytes)
abbrev Move.Reply : Move Y X → Type
  | hash _ => Out | commit .. => Dig × Cover G | draw .. => X.Bits × Op | «open» .. => Unit
  | turn _ κ t => Option (t.move κ).Reply | sign .. => Option G.Γ.Sig
def Move.isHash : Move Y X → Bool | hash _ | commit .. | draw .. => true | _ => false
/-- The request asks an honest party to open or to answer at index `v`, and the party holds the request there. -/
def Turn.Passes (s : RangeKeys.State G) (κ : Fin G.U) : Turn G X → ℕ → Prop
  | ask l (.open u), v | ask l (.answer u _), v => u = v ∧ l ∉ G.C ∧ ∃ π r, s.HoldsRequest κ l π v r
  | _, _ => False
/-- The list of each opened session, the state of the steps for each list, and the indexes at which a hold was tested and met. -/
structure State (Y : Pool G) where
  (opened : Fin G.U → Option (Listing Y)) (steps : (L : Listing Y) → Full.State L.on) (passed : Set (Fin G.U × ℕ))
def State.empty : State Y := ⟨fun _ => none, fun _ => (.empty, ∅), ∅⟩
def State.after (s : State Y) (L : Listing Y) (κ : Fin G.U) (t : Turn L.on (dealing X L)) (u : Full.State L.on) : State Y :=
  { s with steps := update s.steps L u, passed := s.passed ∪ {x | x.1 = κ ∧ t.Passes (s.steps L).1 κ x.2} }
def State.begin (s : State Y) (κ : Fin G.U) (L : Listing Y) : State Y :=
  if s.opened κ = none ∧ L = Y.named κ ∧ L.Sound ∧ #{k | s.opened k ≠ none} < Y.most then
    { s with opened := update s.opened κ (some L) } else s
def State.MaySign (s : State Y) (j : Fin Y.n) (m : Bytes) : Prop :=
  (∃ L i, L.1 i = some j ∧ (i, m) ∈ (s.steps L).1.vouched) ∨ ∀ (L : Listing Y) pk, L.Sound → m ≠ Y.str L pk
/-- All lists read the same oracles. -/
def common (L : Listing Y) : (z : Full.Point L.on (dealing X L)) → Full.Code G X z.Ans
  | .h x => Full.read (.h x) | .g e op => Full.read (G := G) (.g e op) | .draw e σ => Full.read (G := G) (.draw e σ)
  | .seed e => Full.read (G := G) (.seed e) | .coef e => Full.read (G := G) (.coef e)
  | .mask κ i => Full.read (G := G) (.mask κ i)
/-- The challenger's calls: oracles, and signatures under identity keys. -/
abbrev Below (Y : Pool G) (X : Full.Dealing G) : Full.Point G X ⊕ Fin Y.n × Bytes → Type :=
  Two Full.Point.Ans fun _ => Option G.Γ.Sig
def up (p : Full.Code G X α) : Prog _ (Below Y X) α := p.via fun z => call (Sum.inl z)
def host (a : Rho × Mat) : (x : Move Y X) → State Y → Prog _ (Below Y X) (x.Reply × State Y)
  | .hash x, s => (·, s) <$> up (Full.read (.h x))
  | .commit e op, s => (·, s) <$> up (Full.read (.g e op))
  | .draw e σ, s => (·, s) <$> up (Full.read (.draw e σ))
  | .open κ L, s => pure ((), s.begin κ L)
  | .turn L κ t, s => if s.opened κ = some L then (fun y => (some y.1, s.after L κ t y.2)) <$>
        up ((Full.host a (fun _ => ()) (t.move κ) (s.steps L)).via (common L))
      else pure (none, s)
  | .sign j m, s => if s.MaySign j m then (·, s) <$> call (Sum.inr (j, m)) else pure (none, s)
/-- A list with its terms, a card against it, a formatted message and signatures. -/
structure Forgery (Y : Pool G) where
  (L : Listing Y) (pk : PK) (who : Fin G.D ↪ Party G) (vouches : Fin G.D → G.Γ.Sig) (msg : Bytes) (sigs : List Sig)
abbrev Adversary (Y : Pool G) (X : Full.Dealing G) := (Rho × Mat) × (Fin Y.n → G.Γ.PK) → Prog (Move Y X) Move.Reply (Forgery Y)
/-- The verifier's tests. Vouches of corrupt places pass untested. -/
def passes (a : Rho × Mat) (pub : Fin Y.n → G.Γ.PK) (f : Forgery Y) : P Prop := do
  let card ← each G.D fun i => (f.L.1 (f.who i)).elim (pure True) fun j =>
    G.Γ.verify (pub j) (Y.str f.L f.pk) (f.vouches i)
  let ok ← f.sigs.mapM (accepts call 55 f.pk f.msg)
  pure (f.L.Sound ∧ (∀ i, card i) ∧ (f.pk.rho = a.1 → f.pk.A = a.2) ∧ f.sigs.Nodup ∧ ∀ b ∈ ok, b)
def onH (p : P α) : Full.Code G X α := p.via fun x => Full.read (.h x)
def below (sk : Fin Y.n → G.Γ.SK) : (y : Full.Point G X ⊕ Fin Y.n × Bytes) → Full.Code G X (Below Y X y)
  | .inl z => Full.read z | .inr y => onH (G.Γ.sign (sk y.1) y.2)
/-- The indexes of sessions on this list and terms at which a hold was met, with a request on the message under the key. -/
def State.held (s : State Y) (a : Rho × Mat) (f : Forgery Y) : Finset (Fin G.U × ℕ) :=
  {x ∈ (s.steps f.L).1.heldOn a f.pk f.msg | x ∈ s.passed}
/-- The adversary wins with more valid signatures than held requests. -/
def game (𝒜 : Adversary Y X) : Full.Code G X Prop := do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.n fun _ => onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
  let ok ← onH (passes a (fun j => (k j).1) y.1)
  pure (ok ∧ #(y.2.held a y.1) < y.1.sigs.length)
def chance (𝒜 : Adversary Y X) : ℝ := (lazy Full.Point.law (game 𝒜) (fun _ => none) True).toReal

/-! ## A forged vouch -/
/-- The identity key `j` is the challenge. The output is its vouch in the card. -/
def toEuf (𝒜 : Adversary Y X) (j : Fin Y.n) : G.Γ.Forger (Bytes × G.Γ.Sig) := fun pk => aside Full.Point.law do
  let route : (z : Full.Point G X) → Prog ((Bytes ⊕ Bytes) ⊕ _) (Two (Two (fun _ => Out) fun _ => Option G.Γ.Sig) Full.Point.Ans) z.Ans
    | .h x => call (Sum.inl (Sum.inl x)) | z => call (Sum.inr z)
  let a ← sample (unif (Rho × Mat)); let k ← (each Y.n fun _ => onH G.Γ.keygen).via route
  let y ← ((𝒜 (a, update (fun i => (k i).1) j pk)).serve (host a) .empty).via fun
    | .inr (i, m) => if i = j then call (Sum.inl (Sum.inr m)) else (onH (G.Γ.sign (k i).2 m)).via route
    | .inl z => route z
  pure (Y.str y.1.L y.1.pk, y.1.vouches (if e : ∃ i, y.1.L.1 (y.1.who i) = some j then e.choose else 0))

/-! ## The forger for one fixed corrupt set -/
/-- The setting with the fixed corrupt set `C` and no identity keys. -/
abbrev bare (G : Setting) : Setting := { G with Γ := blank, str := fun pk _ => pk.encode }
abbrev bareDealing (X : Full.Dealing G) : Full.Dealing (bare G) := ⟨X.repeats, X.Bits, X.shape⟩
/-- The places in an order that begins with those of `S`. -/
def leading (S : Finset (Party G)) : Equiv.Perm (Party G) := Tuple.sort fun i => if i ∈ S then 0 else 1
/-- A renaming of places that takes the corrupt places of a sound list into `C`. -/
@[irreducible] def Listing.perm (L : Listing Y) : Equiv.Perm (Party G) := (leading L.bad).symm.trans (leading G.C)
/-- The first party with a property. -/
@[irreducible] def firstWith (p : Party G → Prop) : Option (Party G) := (List.finRange G.N).find? (p ·)
/-- The corrupt places and the honest places that fill them up. -/
def Listing.Filled (L : Listing Y) (i : Party G) : Prop := L.perm i ∈ G.C
variable (L : Listing Y)
def label (e : Label G) : Label G := (e.1, L.perm e.2.1, e.2.2)
def movedDeal (d : Deal L.on) : Deal (bare G) :=
  ⟨d.counted.map L.perm.toEmbedding, d.cm ∘ L.perm.symm, d.key ∘ L.perm.symm, d.kept ∘ L.perm.symm⟩
def movedPlan (π : Plan L.on) : Plan (bare G) :=
  ⟨movedDeal L π.deal, π.r, π.P.trans L.perm.toEmbedding, π.K.trans L.perm.toEmbedding, π.sum⟩
abbrev Lower (G : Setting) (X : Full.Dealing G) :=
  Prog (Full.Move (bare G) (bareDealing X) ⊕ Full.Point G X) (Two Full.Move.Reply Full.Point.Ans)
def send (x : Full.Move (bare G) (bareDealing X)) : Lower G X x.Reply := call (Sum.inl x)
def keep (z : Full.Point G X) : Lower G X z.Ans := call (Sum.inr z)
def tell (κ : Fin G.U) (l : Party G) (x : Ask (bare G)) : Lower G X (Option x.Value) := send (.base (.ask κ (L.perm l) x))
/-- The code of filled dealers: hashes go to the game below at the moved labels, and coins are the forger's own. -/
def mine : (z : Full.Point L.on (dealing X L)) → Lower G X z.Ans
  | .h x => send (.base (.hash x)) | .g e op => send (.base (.commit (label (G := G) L e) op)) | .draw e σ => send (.draw (label (G := G) L e) σ)
  | .seed e => keep (G := G) (.seed e) | .coef e => keep (G := G) (.coef e) | .mask κ i => keep (G := G) (.mask κ i)
def ownCode (p : O L.on α) : Lower G X α := (p.via Full.route).via (mine L)
variable (E : Fin G.f ↪ Party G)
/-- From the value `w` at the place `l'` below and the values `u` at `E`, the value at 0, and then the value at the true place `l`
of the polynomial that has the values `u` at the filled places. -/
def shift {M : Type} [AddCommGroup M] [Module Fq M] (l' : Party G) (w : M) (u : Fin G.f → M) (l : Party G) : M :=
  through (E.trans L.perm.symm.toEmbedding) ((through E (1 : Fq) 0 l')⁻¹ • (w - through E 0 u l')) u l
/-- The replies to dealings below, by session and true place. -/
abbrev Notes (G : Setting) := Fin G.U → Party G → Option ((Lot G → Dig × Cover G) × (Lot G → Party G → Dealt))
def Notes.at (n : Notes G) (e : Label G) (k : Fin G.f) : Dealt := (n e.1 e.2.1).elim 0 (·.2 e.2.2 (E k))
/-- What the game below released for this step. -/
structure Got (G : Setting) where (spares : Party G → Lot G → Dealt × Pair × Op) (ops : Fin G.D → Op) (z : Vec 5 Fq)
variable (a : Rho × Mat) (s : RangeKeys.State L.on) (κ : Fin G.U) (l : Party G)
/-- Requests reach the game below once they are held. -/
def flush (v : ℕ) (π : Plan L.on) (r : Request L.on) : Lower G X Unit := discard <| each G.N fun j =>
  if ¬ L.Filled j ∧ s.Echoed κ π v r j then
    ((s.proc κ j).req v).elim (pure none) fun r' => tell L κ j (.request v r'.msg r'.sum) else pure none
def onHold (v : ℕ) (p : Lower G X (Got G)) : Lower G X (Got G) := match (s.proc κ l).plan, (s.proc κ l).req v with
  | some π, some r => if s.HoldsRequest κ l π v r then flush L s κ v π r >>= fun _ => p else pure ⟨0, 0, 0⟩
  | _, _ => pure ⟨0, 0, 0⟩
/-- A step of a party that is not filled is sent below if its hold is met. Spares are asked of any such party with the deal. -/
def forward (n : Notes G) : Ask L.on → Lower G X (Got G × Notes G)
  | .deal => if ¬ L.Filled l ∧ ¬ s.dealt κ l then (fun y => (⟨0, 0, 0⟩, update n κ (update (n κ) l y))) <$> tell L κ l .deal
      else pure (⟨0, 0, 0⟩, n)
  | .spares => (firstWith fun j => ¬ L.Filled j ∧ (s.proc κ j).deal = (s.proc κ l).deal).elim (pure (⟨0, 0, 0⟩, n)) fun j =>
      (fun y => (⟨y.getD 0, 0, 0⟩, n)) <$> tell L κ j .spares
  | x => (·, n) <$> if L.Filled l then pure ⟨0, 0, 0⟩ else match x with
    | .take i => (fun _ => ⟨0, 0, 0⟩) <$> if i ∉ L.bad ∧ s.dealt κ i then
        if L.Filled i then do
          let o ← each G.Λ fun b => ownCode L (sealed a.2 (κ, i, b)); tell L κ l (.give (L.perm i) fun b => (o b).1)
        else tell L κ l (.take (L.perm i)) else pure none
    | .give i cm => (fun _ => ⟨0, 0, 0⟩) <$> if i ∈ L.bad then tell L κ l (.give (L.perm i) cm) else pure none
    | .echoDeal d => (fun _ => ⟨0, 0, 0⟩) <$> tell L κ l (.echoDeal (movedDeal L d))
    | .echoPlan π => (fun _ => ⟨0, 0, 0⟩) <$> if s.HoldsDeal κ l π.deal then tell L κ l (.echoPlan (movedPlan L π)) else pure none
    | .openKey => (fun y => ⟨0, y.getD 0, 0⟩) <$> tell L κ l .openKey
    | .vouch ops terms => (fun _ => ⟨0, 0, 0⟩) <$> if ∃ π ∈ (s.proc κ l).plan, s.HoldsPlan κ l π then tell L κ l (.vouch ops terms) else pure none
    | .open v => onHold L s κ l v ((fun y => ⟨0, y.getD 0, 0⟩) <$> tell L κ l (.open v))
    | .answer v ops => onHold L s κ l v ((fun y => ⟨0, 0, y.getD 0⟩) <$> tell L κ l (.answer v ops))
    | _ => pure ⟨0, 0, 0⟩
/-- Party `l`'s shares of the lots of filled honest dealers at the places of the key or of a nonce. -/
def filledShares (π : Plan L.on) (w : Option ℕ) : Lower G X (Fin G.D → Dealt) := each G.D fun i =>
  if (π.place w i).1 ∉ L.bad ∧ L.Filled (π.place w i).1 then (·.share l) <$> ownCode L (coins (κ, π.place w i)) else pure 0
/-- The sum of the noted points of the other honest dealers' lots. -/
def noted (n : Notes G) (π : Plan L.on) (w : Option ℕ) (k : Fin G.f) : Vec 5 Fq :=
  ∑ i, if L.Filled (π.place w i).1 then 0 else (n.at E (κ, π.place w i) k).2
/-- How the forger meets the needs of a step. -/
def meet (n : Notes G) (y : Got G) : (x : Need L.on) → Lower G X x.Ans
  | .sealed e => if L.Filled e.2.1 then ownCode L (sealed a.2 e) else pure ((n e.1 e.2.1).elim 0 (·.1 e.2.2))
  | .points e => if L.Filled e.2.1 then ownCode L (real a.2 (.points e))
      else pure (through (E.trans L.perm.symm.toEmbedding) 0 (n.at E e))
  | .spare e l => if L.Filled e.2.1 then ownCode L (real a.2 (.spare e l)) else let c := (y.spares (L.perm e.2.1) e.2.2).2
      pure (through (E.trans L.perm.symm.toEmbedding) (c.2, modq c.1.1) (n.at E e) l, c)
  | .openings κ π w l => (fun o i => let e := π.place (w.map (·.1)) i
      if L.Filled e.1 then (o i).1 else shift L E (L.perm l) (y.ops i) (fun k => (n.at E (κ, e) k).1) l) <$>
        filledShares L κ l π (w.map (·.1))
  | .response κ π v l c => do
    let o ← filledShares L κ l π (some v); let o' ← filledShares L κ l π none
    pure (∑ i, (o i).2 + scale c (∑ i, (o' i).2) +
      shift L E (L.perm l) y.z (fun k => noted L E κ n π (some v) k + scale c (noted L E κ n π none k)) l)
  | x => ownCode L (real a.2 x)
/-- One request in a session on `L`. The forger keeps the true state. -/
def playTurn (s : Full.State L.on) (n : Notes G) :
    (t : Turn L.on (dealing X L)) → Lower G X (((t.move κ).Reply × Full.State L.on) × Notes G)
  | .ask l x => if l ∈ L.bad then pure ((none, s), n) else do
      let y ← forward L a s.1 κ l n x
      (fun r => ((r.1, r.2, s.2), y.2)) <$> (act s.1 κ l a x).via (meet L E a y.2 y.1)
  | .points i => if s.1.dealt κ i ∧ ¬ L.Filled i then
        (fun y => ((y.map fun w j => if j ∈ L.bad then w (L.perm j) else 0, s), n)) <$> send (.points κ (L.perm i))
      else (·, n) <$> (Full.host (G := L.on) a (fun _ => ()) (.points κ i) s).via (mine L)
  | .seeds l => match (s.1.proc κ l).deal, firstWith fun j => ¬ L.Filled j ∧ (s.1.proc κ j).deal = (s.1.proc κ l).deal with
    | some d, some j => if l ∉ L.bad ∧ s.1.HoldsDeal κ l d then do
        let j := L.perm j; let y ← send (.seeds κ j); let u ← each G.N fun i => send (.points κ (L.perm i))
        (fun v => ((some v, s), n)) <$> each G.N fun i => each G.Λ fun b => if i ∉ L.bad ∧ d.Spare i b then
          if L.Filled i then (Full.poly · l) <$> mine L (.seed (κ, i, b))
          else pure (shift L E j (y.getD 0 (L.perm i) b) (fun k => (((u i).getD 0) (E k)).1 b) l) else pure 0
      else pure ((none, s), n)
    | _, _ => pure ((none, s), n)
  | .scores i φ => if s.1.dealt κ i ∧ (κ, i) ∉ s.2 ∧ ¬ L.Filled i then
        (fun y => ((y.map fun w => shift L E (L.perm i) (w (L.perm i)) fun k => w (E k), s.1, insert (κ, i) s.2), n)) <$>
          send (.scores κ (L.perm i) φ)
      else (·, n) <$> (Full.host (G := L.on) a (fun _ => ()) (.scores κ i φ) s).via (mine L)
def lowH (p : P α) : Lower G X α := p.via fun x => send (.base (.hash x))
def plays (sk : Fin Y.n → G.Γ.SK) : (x : Move Y X) → State Y × Notes G → Lower G X (x.Reply × State Y × Notes G)
  | .hash x, u => (·, u) <$> send (.base (.hash x))
  | .commit e op, u => (·, u) <$> send (.base (.commit (label (G := G) (Y := Y) (Y.named e.1) e) op))
  | .draw e σ, u => (·, u) <$> send (.draw (label (G := G) (Y := Y) (Y.named e.1) e) σ)
  | .open κ L, u => pure ((), u.1.begin κ L, u.2)
  | .turn L κ t, u => if u.1.opened κ = some L then
        (fun y => (some y.1.1, u.1.after L κ t y.1.2, y.2)) <$> playTurn L E a κ (u.1.steps L) u.2 t
      else pure (none, u)
  | .sign j m, u => if u.1.MaySign j m then (·, u) <$> lowH (G.Γ.sign (sk j) m) else pure (none, u)
/-- The forger in the full game with the fixed corrupt set. It holds all identity keys. -/
def toFull (𝒜 : Adversary Y X) : Full.Adversary (bare G) (bareDealing X) := fun i => aside Full.Point.law do
  let k ← each Y.n fun _ => lowH G.Γ.keygen
  let y ← (𝒜 (i.1, fun j => (k j).1)).serve (plays E i.1 fun j => (k j).2) (.empty, fun _ _ => none)
  pure ⟨y.1.pk, [], y.1.who, fun _ => (), y.1.msg, y.1.sigs⟩

/-! ## The claims -/
/-- `C` is any set of `f` places, listed by `E`, which the forger alone reads. A vouch names its list, terms and key. -/
structure Pool.Fit (Y : Pool G) (E : Fin G.f ↪ Party G) (w : ℕ) : Prop where
  base : G.Fit E w
  full : #G.C = G.f
  names : ∀ L pk L' pk', Y.str L pk = Y.str L' pk' → L = L' ∧ pk.encode = pk'.encode
def Asks (𝒜 : Adversary Y X) (n m : ℕ) : Prop := Sends Move.isHash 𝒜 n ∧ ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)
/-- The calls of hashes that `toFull` adds, with the making of identity keys counted at each move, and the requests that it sends. -/
def Pool.added (Y : Pool G) (w n : ℕ) : ℕ := ((G.N + 4) * G.Λ + 3 * G.N + 4 + (Y.n + 1) * w) * (n + 2)
def sent (G : Setting) (n : ℕ) : ℕ := (G.N + 2) * (n + 2)
def forged (𝒜 : Adversary Y X) : ℝ := ∑ j, G.Γ.euf World.rom.env (toEuf 𝒜 j)
/-- **Lists do not help**, beyond a forged vouch of any identity. -/
def Reduces : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → ∀ (𝒜 : Adversary Y X) n m (v : Rules),
  Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 →
  chance 𝒜 ≤ forged 𝒜 + Full.chance (toFull E 𝒜) InSession ∧ Full.Asks (toFull E 𝒜) (sent G n) m ∧
    (v.under id (Y.added w n)).Bounds Full.Move.isHash (toFull E 𝒜) ∧ ∀ i, Names askedFull (toFull E 𝒜 i) Y.most
/-- The bound of the first game with no term for identity keys. -/
def inner (𝒜 : RangeKeys.Adversary G) (W : Widths) (eS μ : ℝ) (w n m : ℕ) (v : Rules) : ℝ := let c := G.extra w n m
  (if m ≤ 1 then 0 else World.rom.msis65 (toMsis 𝒜)) +
    G.lift v c (G.U * v.set 2 (4 * G.L + 8 * m + 4 + c) G.L (G.L * μ) + lattice E 𝒜 W eS)
/-- With a fixed corrupt set, a forgery counted by session needs no forged vouch. -/
def OneList : Prop := ∀ (G : Setting) (X : Full.Dealing G) E w, G.Fit E w → X.Fit → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Full.Adversary G X) n m (v : Rules), Full.Asks 𝒜 n m → v.Bounds Full.Move.isHash 𝒜 →
  Full.chance 𝒜 InSession ≤ Full.lift G v (inner E (Full.toBase E 𝒜) W eS μ w n m v)
/-- The forger in the first game. -/
def toFirst (𝒜 : Adversary Y X) : RangeKeys.Adversary (bare G) := Full.toBase (G := bare G) E (toFull E 𝒜)
def bound (𝒜 : Adversary Y X) (W : Widths) (eS μ : ℝ) (w n m : ℕ) (v : Rules) : ℝ := let v' := v.under id (Y.added w n)
  forged 𝒜 + liftFew v' 0 0 (innerFew (G := bare G) E (toFirst E 𝒜) Y.most W eS μ 0 (sent G n) m v')
/-- **Unforgeability with lists chosen during the game**, under the rules on oracles. -/
def Unforgeable : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → X.Fit → ∀ W eS μ,
  G.signer.Fit W eS μ → ∀ (𝒜 : Adversary Y X) n m (v : Rules), Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 →
  chance 𝒜 ≤ bound E 𝒜 W eS μ w n m v
/-- **Quantum adversaries**, at the classical shadow. `RangeKeys.Statement.ListsQuantum` shows that the reductions are quantum
programs. -/
def Quantumly : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → X.Fit → ∀ W eS μ,
  G.signer.Fit W eS μ → ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin Y.n → G.Γ.PK)) (Move Y X) Move.Reply (Forgery Y))
  (k d h n m : ℕ), 𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m →
  chance 𝒜.shadow ≤ bound E 𝒜.shadow W eS μ w n m (.quantum k d h)
/-- A bound on all calls of hashes, for a classical adversary with `k` calls. -/
def Pool.calls (Y : Pool G) (w k n m : ℕ) : ℕ := 2 * (k + Y.added w n) + (bare G).extra 0 (sent G n) m
/-- **Classical adversaries** with at most `k` calls of the three hashes. -/
def Classically : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → X.Fit → ∀ W eS μ,
  G.signer.Fit W eS μ → ∀ (𝒜 : Adversary Y X) (k n m : ℕ), Asks 𝒜 n m → (∀ i, Law.Calls Move.isHash (𝒜 i) k) →
  let c : ℝ := Y.calls w k n m
  chance 𝒜 ≤ forged 𝒜 + (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E 𝒜)))
    + latticeFew (G := bare G) E (toFirst E 𝒜) Y.most W eS + c ^ 2 / 2 ^ 512 + 2 * c / q ^ 17
    + Y.most * G.L * (c + 4 * G.L + 8 * m + 4) * μ
/-- **The bound with numbers**, for classical adversaries on ideal channels, up to `2^40` opened sessions among any number of
names and `2^130` calls in all, with the adversary's counted twice. `stockFew` sums over the opened sessions, and `forged` over the pool. -/
def AtRows : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → X.Fit → ∀ row, G.OnRow row →
  Y.most ≤ 2 ^ 40 → ∀ (𝒜 : Adversary Y X) (k n m : ℕ), Asks 𝒜 n m → (∀ i, Law.Calls Move.isHash (𝒜 i) k) →
  Y.calls w k n m ≤ 2 ^ 130 → chance 𝒜 ≤ forged 𝒜 + (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E 𝒜))) +
    1.004 * stockFew (G := bare G) E (toFirst E 𝒜) Y.most row.widths + 1 / 2 ^ 249
end RangeKeys.Lists
