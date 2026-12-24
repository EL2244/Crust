import Rime.Proof.Sessions.Plan
import Rime.Turns.Statement.Signer
/-! # Rime in turns: the two new layers

Both layers stand between an adversary of turns and Rime's game after key generation (Rime/Model/Dealer.lean), where the
adversary has handed in its keys with honest parties and honest pairs hold random functions. Each runs the adversary once
and draws the approval keys of honest pairs, the labels ap and the gates from tables of its own.

* plain passes each request on at once. It serves the released and the strong win (part (b) of Theorem 1).
* late serves the quorum win. With gates it answers a Reveal by a random string, and passes the request on only when the
  state opens, that is when each honest approver has sent its key. Then it sets the gate. With tags it passes a Sign on
  only if each key of an honest approver was sent. -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open Rime.Masked (setting Wraps Session)
variable {ρ : Row} {W : World ρ.n} {T : ℕ}

/-- The honest approvers of a gate's input, if the worker is honest. -/
def Gate.needs (x : Gate ρ W T) : Finset (Fin ρ.n) := if x.i ∈ W.C then ∅ else ((x.S.1 \ x.Wk.1).erase x.i) \ W.C
/-- The input with k at the places of the honest approvers. -/
def Gate.fill (x : Gate ρ W T) (k : Fin ρ.n → Key) : Gate ρ W T := { x with keys := fun p => if p.1 ∈ x.needs then k p else x.keys p }
/-- The layers' own tables: labels, gates, gates under keys that were sent (shade), and the key of p for i on a label. -/
inductive Side (ρ : Row) (W : World ρ.n) (T : ℕ)
  | ap (gid : Dig) (mu : Bytes) | gate (x : Gate ρ W T) | shade (x : Gate ρ W T) | key (p i : Fin ρ.n) (ap : Dig)
abbrev Side.Ans : Side ρ W T → Type | ap .. => Dig | gate _ => Seed | shade _ => Seed | key .. => Key
def Side.law : (z : Side ρ W T) → PMF z.Ans | ap .. => unif _ | gate _ => unif _ | shade _ => unif _ | key .. => unif _
abbrev Place (ρ : Row) := Fin ρ.n × ℕ × ℕ
/-- A session that a worker bound: the Reveal request, the label ap, and the gate's input with zeros for honest keys. -/
structure Held (ρ : Row) (W : World ρ.n) (T : ℕ) where
  (u : Dig) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx M : Bytes) (ap : Dig) (x : Gate ρ W T)
def Held.request (b : Held ρ W T) : Masked.Req ρ W := .reveal b.u b.x.Wk b.cms b.sum b.ctx b.M
/-- What a layer keeps of a link: whether a Commit was served, its handle and digest, and the bound session. -/
structure Slot (ρ : Row) (W : World ρ.n) (T : ℕ) where (used : Bool) (made : Option (Dig × Dig)) (held : Option (Held ρ W T))
/-- A layer's state: the public values, the keys with corrupt parties, the log of turns, the links, the keys that were
sent, the states that wait with their replies, the gates that were set, and an opening that came too early. -/
structure Above (ρ : Row) (W : World ρ.n) (T : ℕ) where
  (rho : Key) (A : Mat) (img : Option (PieceSet (setting ρ W) → Vec 6 Fq)) (keys : Fin ρ.n → Option (Fin ρ.n → Key))
  (group : Option (Group (setting ρ W))) (log : List (Fin ρ.n × Note (setting ρ W))) (slots : Place ρ → Slot ρ W T)
  (sent : Fin ρ.n × Fin ρ.n × Dig → Option Key) (waiting : List (Place ρ × Held ρ W T × Seed))
  (gates : Gate ρ W T → Option Seed) (early : Option (Place ρ × Seed))
abbrev U (ρ : Row) (W : World ρ.n) (T : ℕ) :=
  Prog (Dealt.Call (Masked.signer ρ W) ⊕ Side ρ W T) (Two Dealt.Call.Reply Side.Ans)
def below (x : Dealt.Call (Masked.signer ρ W)) : U ρ W T x.Reply := call (Sum.inl x)
def side (z : Side ρ W T) : U ρ W T z.Ans := call (Sum.inr z)
def hash (y : Bytes) : U ρ W T Out := below (.f y)
/-- A link with an opening, written as a string that is not empty. The code is unary and far too long to build. It serves the
proof alone: the next layer drops the field, so a solver never computes it. -/
def earlyCode (p : Place ρ × Seed) : Bytes := List.replicate (Encodable.encode (α := Place ρ × List ℕ) (p.1, List.ofFn fun j => (p.2 j).val) + 1) 0
/-- Each honest approver of x has sent a key on the label ap. -/
def Above.Sent (s : Above ρ W T) (x : Gate ρ W T) (ap : Dig) : Prop := ∀ p ∈ x.needs, (s.sent (p, x.i, ap)).isSome
/-- The keys of x at the honest approvers are the keys that they sent. -/
def Above.Right (s : Above ρ W T) (x : Gate ρ W T) (ap : Dig) : Prop :=
  ∀ p : ↥(x.S.1 \ x.Wk.1), p.1 ∈ x.needs → s.sent (p.1, x.i, ap) = some (x.keys p)
/-- The key that i shares with the corrupt party j gives the approval key of the sender p. -/
def known (W : World ρ.n) (k : Fin ρ.n → Key) (j p : Fin ρ.n) (ap : Dig) : Key :=
  B.take 32 (W.prf.use (k j) (.tag (4 + number (G := setting ρ W) p) ap) : B 80)
abbrev Reply (x : Req ρ W T) := Option x.Rep × List (Note (setting ρ W))

section
variable (form : Form) (g : Group (setting ρ W)) (i : Fin ρ.n) (l : ℕ × ℕ) (free : Bool) (k : Fin ρ.n → Key)
/-- Offer and Commit go down at once. -/
def passOffer (s : Above ρ W T) : U ρ W T (Reply (.offer : Req ρ W T) × Above ρ W T) := (·, s) <$> below (.request i l free .offer)
def passCommit (u : Dig) (salt : Key) (s : Above ρ W T) : U ρ W T (Reply (.commit u salt : Req ρ W T) × Above ρ W T) :=
  if (s.slots (i, l)).used then pure ((none, []), s) else
    (fun r => (r, { s with slots := update s.slots (i, l) ⟨!r.2.isEmpty, r.1.map fun y => (u, y.1), none⟩ })) <$>
      below (.request i l free (.commit u salt))
/-- The keys of Approve: from the own table for an honest worker, and by F for a corrupt one. -/
def approval (Wk : Workers ρ W) (ctx M : Bytes) : U ρ W T (Dig × (Fin ρ.n → Key)) := do
  let mu ← digest hash g.pk (format ctx M); let ap ← side (.ap g.gid mu)
  (ap, ·) <$> each ρ.n fun j => if j ∈ Wk.1 then (if j ∈ W.C then pure (known W k j i ap) else side (.key i j ap)) else pure 0
/-- The tests of Reveal, from the replies seen so far. none is a refusal that keeps the state, some none one that uses it up. -/
def binding (s : Above ρ W T) (u : Dig) (S : Signers ρ T) (Wk : Workers ρ W) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx M : Bytes) :
    U ρ W T (Option (Option (Held ρ W T))) := match (s.slots (i, l)).made with
  | some (u', cm) => if Wk.1 ⊆ S.1 ∧ u' = u ∧ i ∈ Wk.1 ∧ ctx.length < 256 then
      if cms i = cm then do
        let mu ← digest hash g.pk (format ctx M); let ct ← below (.s (.session g.gid mu Wk (cms ·) sum))
        if (room (G := setting ρ W) (s.log.map (g.gid, ·)) g.gid).bind ct then do
          let ap ← side (.ap g.gid mu)
          pure (some (some ⟨u, cms, sum, ctx, M, ap, g.gid, mu, ct, i, S, Wk, fun p => if p.1 ∈ W.C then known W k p p ap else 0⟩))
        else pure (some none)
      else pure (some none)
    else pure none
  | none => pure none
def Held.note (b : Held ρ W T) : Note (setting ρ W) := .bind b.x.Wk b.x.ssid (format b.ctx b.M)
def Above.put (s : Above ρ W T) (b : Option (Held ρ W T)) : Above ρ W T := { s with slots := update s.slots (i, l) ⟨true, none, b⟩ }
/-- The opening sd, from Rime's Reveal. -/
def opened (p : Place ρ) (b : Held ρ W T) : U ρ W T Seed :=
  (fun r : Option Seed × _ => r.1.getD 0) <$> below (.request p.1 p.2 true b.request)
/-- The keys of a Sign request, as an input of the gate. -/
def Held.given (b : Held ρ W T) (ak : Fin ρ.n → Key) : Gate ρ W T := { b.x with keys := (ak ·) }

/-! ## The layer plain -/
/-- The gate's input with the keys of the honest approvers, from the own table. -/
def filled (b : Held ρ W T) : U ρ W T (Gate ρ W T) :=
  b.x.fill <$> each ρ.n fun p => if p ∈ b.x.needs then side (.key p b.x.i b.ap) else pure 0
def plainStep (s : Above ρ W T) : (x : Req ρ W T) → U ρ W T (Reply x × Above ρ W T)
  | .offer => passOffer i l free s
  | .commit u salt => passCommit i l free u salt s
  | .approve Wk ctx M => if i ∉ Wk.1 ∧ ctx.length < 256 then
      (fun r => ((some r.2, [approved (format ctx M)]), s)) <$> approval g i k Wk ctx M else pure ((none, []), s)
  | .reveal u S Wk cms sum ctx M => do match ← binding g i l k s u S Wk cms sum ctx M with
    | none => pure ((none, []), s)
    | some none => pure ((none, []), s.put i l none)
    | some (some b) => do
      let sd ← opened (i, l) b; let gate ← (if form = .gates then filled b >>= fun x => side (.gate x) else pure 0)
      pure ((some (xor sd gate), [b.note]), s.put i l (some b))
  | .sign u sd ak => match (s.slots (i, l)).held with
    | some b => if b.u = u then do
        let ok ← (if form = .tags then (fun x => decide (b.given ak = x)) <$> filled b else pure true)
        (·, s.put i l none) <$> if ok then below (.request i l free (.sign u sd)) else pure (none, [])
      else pure ((none, []), s)
    | none => pure ((none, []), s)

/-! ## The layer late -/
/-- The gate under keys that were sent: the value that was set, or the table shade. -/
def shaded (s : Above ρ W T) (x : Gate ρ W T) : U ρ W T Seed := (s.gates x).elim (side (.shade x)) pure
/-- Opens each waiting state whose approvers have all sent their keys: Rime's Reveal gives sd, and the gate is set to the
reply xor sd. As written each Approve walks all waiting states, and an index by the label ap would spare this. -/
def release : List (Place ρ × Held ρ W T × Seed) → Above ρ W T → U ρ W T (Above ρ W T)
  | [], s => pure s
  | w :: ws, s => if s.Sent w.2.1.x w.2.1.ap then do
      let sd ← opened w.1 w.2.1; release ws { s with gates := update s.gates w.2.1.x (some (xor w.2.2 sd)) }
    else (fun s => { s with waiting := w :: s.waiting }) <$> release ws s
def lateStep (s : Above ρ W T) : (x : Req ρ W T) → U ρ W T (Reply x × Above ρ W T)
  | .offer => passOffer i l free s
  | .commit u salt => passCommit i l free u salt s
  | .approve Wk ctx M => if i ∉ Wk.1 ∧ ctx.length < 256 then do
      let r ← approval g i k Wk ctx M
      let s' := { s with waiting := [], sent := fun z => if z.1 = i ∧ z.2.1 ∈ Wk.1 \ W.C ∧ z.2.2 = r.1 then some (r.2 z.2.1) else s.sent z }
      ((some r.2, [approved (format ctx M)]), ·) <$> release s.waiting s'
    else pure ((none, []), s)
  | .reveal u S Wk cms sum ctx M => do match ← binding g i l k s u S Wk cms sum ctx M with
    | none => pure ((none, []), s)
    | some none => pure ((none, []), s.put i l none)
    | some (some b) =>
      if form = .tags ∨ s.Sent b.x b.ap then
        let sd ← opened (i, l) b
        let gate ← (if form = .tags then pure 0 else if b.x.needs = ∅ then side (.gate b.x) else shaded s b.x)
        pure ((some (xor sd gate), [b.note]), s.put i l (some b))
      else (fun r => ((some r, [b.note]), { s.put i l (some b) with waiting := ((i, l), b, r) :: s.waiting })) <$> side (.shade b.x)
  | .sign u sd ak => match (s.slots (i, l)).held with
    | some b => if b.u = u then
        if (i, l) ∈ s.waiting.map (·.1) then (fun y : Dig × Wraps ρ => ((none, []),
          { s.put i l none with early := if y.1 = b.cms i then some ((i, l), sd i) else none })) <$> below (.s (.commit g.gid i (sd i)))
        else (·, s.put i l none) <$> if form = .tags → (b.given ak).fill 0 = b.x ∧ s.Right (b.given ak) b.ap then
          below (.request i l free (.sign u sd)) else pure (none, [])
      else pure ((none, []), s)
    | none => pure ((none, []), s)
/-- A call of the hash gate: the table shade, at the input with zeros for honest keys, if these keys are those that were
sent, and else the table gate. -/
def lateGate (s : Above ρ W T) (x : Gate ρ W T) : U ρ W T Seed := do
  let ap ← side (.ap x.gid x.mu); if x.needs ≠ ∅ ∧ s.Right x ap then shaded s (x.fill 0) else side (.gate x)
end

variable (form : Form) (C' : PieceSet (setting ρ W))
/-- The common part of both layers: calls of the hashes, and the moves that end key generation, which go down unchanged. -/
def relay {quorum : Bool} (gate : Above ρ W T → Gate ρ W T → U ρ W T Seed)
    (step : Group (setting ρ W) → (i : Fin ρ.n) → ℕ × ℕ → Bool → (Fin ρ.n → Key) → Above ρ W T → (x : Req ρ W T) → U ρ W T (Reply x × Above ρ W T)) :
    (x : Dealt.Call (signer ρ W T form quorum)) → Above ρ W T → U ρ W T (x.Reply × Above ρ W T)
  | .s (.base x), s => (·, s) <$> below (.s x)
  | .s (.approval gid mu), s => (·, s) <$> side (.ap gid mu)
  | .s (.gate x), s => (·, s) <$> gate s x
  | .f y, s => (·, s) <$> below (.f y)
  | .tries, s => (·, s) <$> below .tries
  | .deal img, s => (fun r => (r, r.elim s fun t => { s with img := some (update img C' t) })) <$> below (.deal img)
  | .load i E k, s => (fun r => (r, if r then { s with keys := update s.keys i (some k) } else s)) <$> below (.load i E k)
  | .name gid vs, s => (fun _ => ((), match s.img with
    | some img => if s.group = none ∧ ∀ i ∉ W.C, (s.keys i).isSome then { s with group := some ⟨gid, s.rho, s.A, img, vs⟩ } else s
    | none => s)) <$> below (.name gid vs)
  | .request i l free x, s => match s.group, s.keys i, s.early with
    | some g, some k, none => (fun r => (r.1, { r.2 with log := r.1.2.map (i, ·) ++ s.log })) <$> step g i l free k s x
    | _, _, _ => pure ((none, []), s)
def Above.start (x : Dealt.Input (setting ρ W)) : Above ρ W T :=
  ⟨x.1, x.2.1, none, fun _ => none, none, [], fun _ => ⟨false, none, none⟩, fun _ => none, [], fun _ => none, none⟩
abbrev Down (quorum : Bool) := Layer (Dealt.Input (setting ρ W)) (Dealt.Call.Reply (T := signer ρ W T form quorum)) Dealt.Output
  (Dealt.Input (setting ρ W)) (Dealt.Call.Reply (T := Masked.signer ρ W)) Dealt.Output
/-- The layer for the released and the strong win. -/
def plain : Down (ρ := ρ) (W := W) (T := T) form false :=
  ⟨Above ρ W T, Side ρ W T, Side.Ans, Side.law, fun x => pure (x, .start x),
    relay form C' (fun _ x => side (.gate x)) (plainStep form), fun o _ => pure o⟩
/-- The layer for the quorum win. If a Sign request holds the opening of a state that still waits, the layer answers no
further request and names the link and the opening in the last field of its output, which no solver reads. -/
def late : Down (ρ := ρ) (W := W) (T := T) form true :=
  ⟨Above ρ W T, Side ρ W T, Side.Ans, Side.law, fun x => pure (x, .start x), relay form C' lateGate (lateStep form),
    fun o s => pure (o.1, o.2.1, o.2.2.1, s.early.elim [] earlyCode)⟩
end Rime.Turns
