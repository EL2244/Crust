import Common.Hops.Gains
import Rime.Model.OpenForm
import Rime.Model.Rows
open Common Common.Hop
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {α : Type}

inductive Rule | handle | cm | range | sig | seed | nonce | idle | short | opens | floor | sum | echo | gid | load
  deriving DecidableEq
abbrev Request (ℓ : Line) (W : World ℓ.n) := Req ℓ W × Key
inductive Value (ℓ : Line) (W : World ℓ.n)
  | offer (u : Dig) | commit (v : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig) | reveal (v : Seed × List Seed × W.identity.Sig)
  | sign (v : Fin ℓ.K → Outcome)
def Value.of : (x : Req ℓ W) → x.Rep → Value ℓ W
  | .offer, v => .offer v | .commit .., v => .commit v | .reveal .., v => .reveal v | .sign .., v => .sign v
abbrev Point (ℓ : Line) (W : World ℓ.n) := Ora (signer ℓ W) ⊕ Dig × Request ℓ W
abbrev Answer (ℓ : Line) (W : World ℓ.n) : Point ℓ W → Type := Two Ora.Ans fun _ => Dig
def law : (z : Point ℓ W) → PMF (Answer ℓ W z) | .inl z => z.law | .inr _ => unif Dig
abbrev N (ℓ : Line) (W : World ℓ.n) := Prog (Point ℓ W) (Answer ℓ W)
def up (p : X (signer ℓ W) α) : N ℓ W α := p.via fun z => call (Sum.inl z)
def echo (gid : Dig) (r : Request ℓ W) : N ℓ W Dig := call (Sum.inr (gid, r))
def hash (x : Open.Point ℓ W) : X (signer ℓ W) x.Ans := call (Ora.s (T := signer ℓ W) x)
def stock (y : Bytes) : X (signer ℓ W) Out := call (Ora.f y)

structure Asked (ℓ : Line) where (pick : Key) (cms : Fin ℓ.n → Dig) (sealed : Fin ℓ.K → Wrap ℓ.t) (ctx M : Bytes)
structure Batch (ℓ : Line) (W : World ℓ.n) where
  (u : Dig) (salt : Key) (S : SignerSet (setting ℓ W)) (kept : Option (Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ))
  (asked : Option (Asked ℓ)) (sd : Option Seed)
variable (off : Option Rule) (g : Group (setting ℓ W)) (i : Fin ℓ.n)
def Holds (r : Rule) (p : Prop) : Prop := off = some r ∨ p
def content (S : SignerSet (setting ℓ W)) (c : Asked ℓ) : X (signer ℓ W) (Content ℓ) := do
  let mu ← digest stock g.pk (format c.ctx c.M)
  pure ⟨mu, c.pick, ← hash (.ct g.gid mu S c.pick (c.cms ·) c.sealed), c.cms, c.sealed⟩
def judge : Req ℓ W → Option (Batch ℓ W) → Value ℓ W → X (signer ℓ W) Prop
  | .offer, _, .offer _ => pure True
  | .commit u .., _, .commit v => do pure (Holds off .handle ((← hash (.handle v.2.2.1)) = u))
  | .reveal .., some ⟨u, salt, S, some (cm, sw, list), some c, _⟩, .reveal (sd, ns, sig) => do
    let o ← hash (.cm g.gid i S sd); let ct := (← content g S c).ct; let tau ← hash (.tau g.gid i u salt S)
    let audit ← ((audited ℓ.K c.pick).zip ns).mapM fun (k, x) => do
      let d ← hash (.ns g.gid i k x); let m ← hash (.nonce tau k)
      pure (Holds off .seed (d.1 = (list k).1) ∧ Holds off .nonce (∃ y ∈ nonceOf (W := W) (placeOf ℓ i S.1)
        (xor d.2.1 m.1, xor d.2.2 m.2), (encodeHigh (Common.image g.A y)).wrap = sw k - o.2 k))
    pure (ns.length = 4 ∧ Holds off .cm (o.1 = cm) ∧ Holds off .range (∀ k, (unwrap (sw k - o.2 k)).isSome) ∧
      Holds off .sig (∃ v ∈ g.vs i, W.identity.verify v (ascii "rime/open-65/session") (signed g.gid (number (G := setting ℓ W) i) ct) sig) ∧
      ∀ p ∈ audit, p)
  | .sign _ sd _, some ⟨_, _, S, some (_, sw, list), some c, _⟩, .sign v => do
    let c ← content g S c; let P := placeOf ℓ i S.1
    let o ← each ℓ.n fun j => if j ∈ S.1 then hash (.cm g.gid j S (sd j)) else pure (c.cms j, 0)
    let p ← picks g stock c (∑ j, (o j).2)
    let res (m : Fin ℓ.K) (x : Pick) (z : Vec 5 ℤ) := let k := live ℓ.K c.pick m
      centred (g.A.app (modq z) - scale x.c (rowImage g i S) - decodeHigh ((unwrap (sw k - (o i).2 k)).getD 0))
    let per ← each ℓ.K fun m => let k := live ℓ.K c.pick m; match p m, v m with
      | none, y => pure (Holds off .idle (y = .idle))
      | some _, .idle => pure (Holds off .idle False)
      | some x, .answer z => pure (Holds off .short (short P z (res m x z)))
      | some _, .excuse cs => do
        let d ← hash (.cs g.gid i k cs); let f ← hash (.floor c.ct i k)
        pure (Holds off .opens (d.1 = (list k).2) ∧ Holds off .floor (P.Phi ≤ le (xor d.2 f)))
      | some _, .mark => pure True
    pure ((∀ m, per m) ∧ Holds off .sum (sumTest P ((List.finRange ℓ.K).filterMap fun m => match p m, v m with
      | some x, .answer z => some (x.c, z, res m x z) | _, _ => none)))
  | _, _, _ => pure False

structure Wire (ℓ : Line) (W : World ℓ.n) where
  (i : Fin ℓ.n) (origin : Description (setting ℓ W) × RecoveryData (setting ℓ W)) (g : Group (setting ℓ W)) (a : Held (setting ℓ W))
  (state : Open.Link ℓ W) (out : List (Request ℓ W)) (back : List (Dig × Value ℓ W)) (opened : Option (Request ℓ W))
  (u : Option Dig) (batch : Option (Batch ℓ W)) (drawn : List Seed)
structure State (ℓ : Line) (W : World ℓ.n) where
  (group : Option ((Description (setting ℓ W) × RecoveryData (setting ℓ W)) × Group (setting ℓ W))) (links : List (Wire ℓ W)) (guilty : Bool)
inductive Order (ℓ : Line) (W : World ℓ.n)
  | offer (fresh : Key) | commit (salt : Key) (S : SignerSet (setting ℓ W)) | reveal (c : Asked ℓ)
  | sign (sd : Fin ℓ.n → Seed) (sig : Fin ℓ.n → W.identity.Sig)
def Wire.order (l : Wire ℓ W) : Order ℓ W → Option (Request ℓ W × Wire ℓ W)
  | .offer x => some ((.offer, x), l)
  | .commit salt S => l.u.map fun u => ((.commit u salt S, 0), { l with u := none, batch := some ⟨u, salt, S, none, none, none⟩ })
  | .reveal c => do
    let b ← l.batch; let k ← b.kept; guard (b.asked = none); let c : Asked ℓ := { c with cms := update c.cms l.i k.1 }
    pure ((.reveal b.u c.pick c.cms c.sealed c.ctx c.M, 0), { l with batch := some { b with asked := c } })
  | .sign sd sig => do let b ← l.batch; let x ← b.sd; pure ((.sign b.u (update sd l.i x) sig, 0), l)
def Wire.keep (l : Wire ℓ W) : Value ℓ W → Wire ℓ W
  | .offer u => { l with u := u }
  | .commit v => { l with u := v.2.2.2, batch := l.batch.map ({ · with kept := some (v.1, v.2.1, v.2.2.1) }) }
  | .reveal v => { l with batch := l.batch.map ({ · with sd := v.1 }) }
  | .sign _ => { l with batch := none }
inductive Call (ℓ : Line) (W : World ℓ.n)
  | ora (z : Point ℓ W) | start (p : Description (setting ℓ W)) (r : RecoveryData (setting ℓ W))
  | link (i : Fin ℓ.n) (p : Description (setting ℓ W)) (r : RecoveryData (setting ℓ W)) (secret : List Key) (other : Held (setting ℓ W))
  | ask (l : ℕ) (o : Order ℓ W) | carry (l n : ℕ) (room : Room) | bring (l n : ℕ) | close (l : ℕ)
  | drop (l : ℕ) (offer other : Bool)
abbrev Call.Reply : Call ℓ W → Type
  | ora z => Answer ℓ W z | carry .. => Option (Dig × Value ℓ W) | start .. | link .. | ask .. | bring .. | close _ | drop .. => Unit
def Call.isOra : Call ℓ W → Bool | ora _ => true | _ => false
abbrev Lie (ℓ : Line) (W : World ℓ.n) := Value ℓ W → Value ℓ W
variable (lie : Lie ℓ W)
def State.put (s : State ℓ W) (n : ℕ) (l : Wire ℓ W) : State ℓ W := { s with links := s.links.set n l }
def answer : (x : Call ℓ W) → State ℓ W → N ℓ W (x.Reply × State ℓ W)
  | .ora z, s => (·, s) <$> call z
  | .start p r, s => (fun g => ((), if s.group = none then { s with group := g.map ((p, r), ·) } else s)) <$> up (check p r).run
  | .link i p r secret other, s => do
    let g' ← up (check p r).run; let a ← if off = some .load then pure (some { other with i := i }) else up (load r.publicValues i secret).run
    pure ((), match s.group, g', a with
      | some (_, g), some g', some a => if Holds off .gid (g'.gid = g.gid) then
          { s with links := s.links ++ [⟨i, (p, r), g', a, ⟨none, none⟩, [], [], none, none, none, []⟩] } else s
      | _, _, _ => s)
  | .ask n o, s => pure ((), match s.links[n]? with
    | some l => match l.opened, l.order o with
      | none, some (r, l') => s.put n { l' with out := l.out ++ [r], opened := r }
      | _, _ => s
    | none => s)
  | .carry n k room, s => match s.links[n]? with
    | some l => match l.out[k]? with
      | some r => do
        let y ← up ((step l.g l.a.toShare room r.1 l.state).via l.a.answer); let e ← echo l.g.gid r
        let frame := y.1.map fun v => (e, lie (.of r.1 v))
        let new := if y.2.2.any (· matches .offer) then (y.2.1.offer.map (·.1)).toList else []
        pure (frame, s.put n { l with state := y.2.1, back := l.back ++ frame.toList, drawn := new ++ l.drawn })
      | none => pure (none, s)
    | none => pure (none, s)
  | .bring n k, s => match s.group, s.links[n]? with
    | some (_, g), some l => match l.opened, l.back[k]? with
      | some r, some (e, v) => do
        if Holds off .echo (e = (← echo g.gid r)) then do
          let ok ← up (judge off g l.i r.1 l.batch v)
          pure ((), if ok then s.put n { l.keep v with opened := none } else { s with guilty := true })
        else pure ((), s)
      | _, _ => pure ((), s)
    | _, _ => pure ((), s)
  | .close n, s => pure ((), match s.links[n]? with
    | some l => s.put n { l with opened := none, batch := none }
    | none => s)
  | .drop n offer other, s => pure ((), match s.links[n]? with
    | some l => s.put n { l with state := ⟨if offer then none else l.state.offer, if other then none else l.state.other⟩ }
    | none => s)
def State.empty : State ℓ W := ⟨none, [], false⟩
abbrev Attacker (ℓ : Line) (W : World ℓ.n) := Unit → Prog (Call ℓ W) Call.Reply Unit
def game (E : State ℓ W → N ℓ W Bool) : Game Unit (Call.Reply (ℓ := ℓ) (W := W)) Unit where
  σ := State ℓ W
  Z := Point ℓ W
  V := Answer ℓ W
  ν := law
  first _ := pure ((), .empty)
  host x s := lower (answer off lie x s)
  last _ s := lower (E s)
def Ends (τ : (z : Point ℓ W) → Answer ℓ W z) (A : Attacker ℓ W) (s : State ℓ W) : Prop :=
  ((), s) ∈ (fixed τ ((A ()).serve (answer off lie) .empty)).support

variable (τ : (z : Point ℓ W) → Answer ℓ W z)
def mark : (z : Point ℓ W) → Answer ℓ W z → Option Dig
  | .inr _, d => some d
  | .inl (.h (.group ..)), d | .inl (.h (.publicValues _)), d | .inl (.s (.offer ..)), d | .inl (.s (.handle _)), d => some d
  | .inl (.s (.ns ..)), d => some d.1
  | .inl (.s (.cs ..)), d => some d.1
  | _, _ => none
def label (l : Wire ℓ W) (f : Seed) : Dig := τ (.inl (.s (.offer l.g.gid l.i f)))
def seedsAt (ℓ : Line) (F : Prf) (K : Key) (lab : Dig) (k : Index ℓ) : Seed × Seed := F.use K (.seeds lab) (.ofNat _ k)
def ofRec (x : Description (setting ℓ W) × RecoveryData (setting ℓ W)) : List (Point ℓ W) :=
  [.inl (.h (.publicValues x.2.publicValues)), .inl (.h (.group (τ (.inl (.h (.description x.1)))) x.2.view (τ (.inl (.h (.publicValues x.2.publicValues))))))]
def ofOffer (l : Wire ℓ W) (f : Seed) : List (Point ℓ W) :=
  let s := seedsAt ℓ W.prf l.a.rootKey (label τ l f)
  let ns (k : Index ℓ) : Point ℓ W := .inl (.s (.ns l.g.gid l.i k (s k).1))
  let cs (k : Index ℓ) : Point ℓ W := .inl (.s (.cs l.g.gid l.i k (s k).2))
  .inl (.s (.offer l.g.gid l.i f)) :: .inl (.s (.handle fun k =>
    ((τ (.inl (.s (.ns l.g.gid l.i k (s k).1)))).1, (τ (.inl (.s (.cs l.g.gid l.i k (s k).2)))).1))) :: List.ofFn ns ++ List.ofFn cs
def named (s : State ℓ W) : List (Point ℓ W) := (s.group.toList.flatMap fun x => ofRec τ x.1) ++
  s.links.flatMap fun l => ofRec τ l.origin ++ l.out.map (fun r => .inr (l.g.gid, r)) ++ l.drawn.flatMap (ofOffer τ l)
def Clash (s : State ℓ W) : Prop := ∃ x ∈ named τ s, ∃ y ∈ named τ s, x ≠ y ∧ ∃ d, mark x (τ x) = some d ∧ mark y (τ y) = some d
def Twice (s : State ℓ W) : Prop := ∃ l ∈ s.links, ¬ l.drawn.Nodup
def Twin (s : State ℓ W) : Prop := ∃ l ∈ s.links, ∃ f ∈ l.drawn, ∃ f' ∈ l.drawn,
  label τ l f ≠ label τ l f' ∧ seedsAt ℓ W.prf l.a.rootKey (label τ l f) = seedsAt ℓ W.prf l.a.rootKey (label τ l f')
def twin (s : State ℓ W) : N ℓ W Bool := s.links.anyM fun l => do
  let lab ← l.drawn.mapM fun f => up (hash (.offer l.g.gid l.i f))
  pure (decide (∃ x ∈ lab, ∃ y ∈ lab, x ≠ y ∧ seedsAt ℓ W.prf l.a.rootKey x = seedsAt ℓ W.prf l.a.rootKey y))
def guilty (s : State ℓ W) : N ℓ W Bool := pure s.guilty

def Correct (L : Scheme) : Prop := ∀ xi ctx m rnd, ∀ s ∈ L.sign (L.gen xi).2 ctx m rnd, L.verify (L.gen xi).1 ctx m s
def Sure : Prop := ∀ (ℓ : Line) (W : World ℓ.n), Correct W.identity → ∀ τ (A : Attacker ℓ W) s,
  Ends none id τ A s → s.guilty → Clash τ s ∨ Twice s ∨ Twin τ s
def work (ℓ : Line) : ℕ := 65 * 2 ^ ℓ.n + 2 * ℓ.n + 24 * ℓ.K + 51
def Bound : Prop := ∀ (ℓ : Line) (W : World ℓ.n), Correct W.identity → ∀ (A : Attacker ℓ W) (v : Gains) (m : ℕ),
  v.Bounds Call.isOra A → Sends Call.isOra A m → (game none id guilty).chance A ≤
    v.collide 1 (work ℓ * (m + 1)) (1 / 2 ^ 512) + m ^ 2 / 2 ^ 385 + (game none id twin).chance A
def Apart : Prop := ∀ (ℓ : Line) (W : World ℓ.n), (∀ K, Injective (seedsAt ℓ W.prf K)) →
  ∀ A : Attacker ℓ W, (game none id twin).chance A = 0
def Packs : Prop := ∀ ℓ ∈ lines, ∀ j z res, short (ℓ.place j) z res → size z < 2 ^ 19
end Rime.OpenForm.Blame
