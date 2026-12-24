import MoulinUnaided.Statement.Adaptive
/-! # From adaptive corruption to the core

The reduction runs the game on true values that are all 0, and adds the core's message to each sum that shows. It never
guesses who will be corrupted. The least honest party of a session, its *stand-in*, takes the place of the core: its wide masks,
its lifted nonces and its responses are left out. When it is corrupted, it gets these values of the next stand-in. When the
lists of a key session open, the reduction adds the core's value at 0 to the masks of the lists. -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)

abbrev Cored := Prog Core.Call Core.Call.Reply
def viaCore (z : Oracle) : Cored z.Answer := call (Core.Call.oracle z)
/-- The least party of a set, and 0 for the empty set, which no protected run meets. -/
def lead (H : Finset ℕ) : ℕ := sInf (H : Set ℕ)
/-- The party whose values the corrupted party `i` gets. -/
def donor (H : Finset ℕ) (i : ℕ) : ℕ := if i = lead H then lead (H.erase i) else i
/-- The core's first messages, what a seed check opened, the known part of the core's share of `s₁` in each batch, and the
core's later messages by round. -/
structure Memo where
  (first : Name → Val) (second : ℕ → Val × (Fin 21 → Fq)) (ks : ℕ → Vec 5 Fq) (got : Ctx → Option Val)
/-- The part of a message that reads wide masks, or padded shares `u` and dithers `e`. -/
def Keyed.own (x : Keyed) (w : Wide ℤ) : Place → Val
  | .first _ => KeyingShare.first 0 x.old.isNone w 0
  | _ => 0
def Session.own (x : Session) (u : Pads) (e : Fin 8 → Fin 4 → Pair) : Place → Val
  | .load _ => Field.dw.of fun a => packed x.A (lift x.k (u.1 a) (e a.1 a.2))
  | .four r _ p .. => Field.z.of (embed ((lift x.k (u.1 r.a) (e r.a.1 r.a.2)).1 + scale p.c u.2))
  | _ => 0
def Board.own (b : Board) (j : ℕ) (p : Place) : Val := match p.name with
  | (true, s) => (b.keyed s).elim 0 fun x => x.own (x.wide j) p
  | (false, s) => (b.batch s).elim 0 fun x => x.own (x.padded (b.parties x.old) (b.point x.old j) j) (x.part j).dithers p
/-- Party `i` takes the values of party `j`. -/
def Keyed.give (x : Keyed) (i j : ℕ) : Keyed := { x with wide := update x.wide i (x.wide j) }
def Session.give (x : Session) (ps : Finset ℕ) (pt : ℕ → Point) (i j : ℕ) : Session :=
  let new : Part := ⟨(x.part i).share, (x.part i).pads + x.padded ps (pt j) j - x.padded ps (pt i) i, (x.part j).dithers⟩
  { x with part := update x.part i new }
/-- The board before the corruption of `i` shows its values. -/
def Board.hand (b : Board) (bad : ℕ → Prop) (i : ℕ) : Board :=
  { b with
    keyed := fun s => (b.keyed s).map fun x =>
      if i ∈ b.honest bad (true, s) then x.give i (donor (b.honest bad (true, s)) i) else x
    batch := fun s => (b.batch s).map fun x =>
      if i ∈ b.honest bad (false, s) then x.give (b.parties x.old) (b.point x.old) i (donor (b.honest bad (false, s)) i) else x }

namespace Memo
/-- The core's message for the round of `p`, asked once. While a party of `S` stays honest, a round closes at one place alone,
so the round names the message. -/
def once (n : Memo) (p : Place) (ask : Cored (Option Val)) : Cored (Val × Memo) :=
  (n.got p.ctx).elim ((fun r => (r.getD 0, { n with got := update n.got p.ctx (r.getD 0) })) <$> ask) fun y => pure (y, n)
def one (n : Memo) (r : Req) := n.once (.one r) (call (Core.Call.commit r.sid r.a r.msg))
def two (n : Memo) (r : Req) (W : Fin 768 → Fp) (p : Pick) : Cored (Val × Memo) := do
  (← n.one r).2.once (.two r W p) (call (Core.Call.test r.sid r.a W))
def three (n : Memo) (r : Req) (W : Fin 768 → Fp) (p : Pick) (v : Fp) : Cored (Val × Memo) := do
  (← n.two r W p).2.once (.three r W p v) (call (Core.Call.mask r.sid r.a v))
/-- The core's message at a closed place. A check names what each honest party counts. -/
def core (n : Memo) (b : Board) (bad : ℕ → Prop) (p : Place) : Cored (Val × Memo) :=
  let τ := (b.honest bad p.name).image (b.tally · p)
  match p with
  | .first s => pure (update (n.first (true, s)) .seed 0, n)
  | .seed s .. => pure (Field.seed.of (n.first (true, s) .seed), n)
  | .seedCheck r => (n.got p.ctx).elim ((fun y => let δ := Field.masked.of (y.getD (0, none)).1
      (δ, { n with got := update n.got p.ctx δ, second := update n.second r.sid ((y.getD (0, none)).2.getD 0) })) <$>
        call (Core.Call.seed r.sid r.D r.sd τ)) fun y => pure (y, n)
  | .opened r .. => pure ((n.second r.sid).1, n)
  | .lastCheck r _ _ X bits t => n.once p (Option.map Field.masked.of <$> call (Core.Call.opened r.sid X bits t τ))
  | .load s => pure (n.first (false, s), n)
  | .check s D dw => n.once p (Option.map Field.masked.of <$> call (Core.Call.loaded s D dw τ))
  | .one r => n.one r
  | .two r W c => n.two r W c
  | .three r W c v => n.three r W c v
  | .four r W c v σ => do
    (← n.three r W c v).2.once p (call (Core.Call.respond r.sid r.a σ (scale c.c (n.ks r.sid))))
end Memo

/-- True values that are 0, with the core's messages added. -/
def shadow : Truth Core.Call Core.Call.Reply Memo where
  keying t bad shares N n := do
    let H := t.S.filter (¬ bad ·)
    let x ← sample (keyed t bad (H.erase (lead H)) shares.1 (-shares.2) 0 N)
    let y ← call (Core.Call.keying t.sid (t.old.map (·.1)))
    pure (x, { n with first := update n.first (true, t.sid) (y.getD 0) })
  batch b sid old key S H k shares pads pub n := do
    let A ← viaCore (.expandA key.1)
    let x : Session := ⟨old, S, k, A, fun a => pubDigits k A (pub a), ← sample (parts H k shares.1 (-shares.2) pads), -shares.2⟩
    let u := x.padded (b.parties old) (b.point old (lead H)) (lead H)
    let y ← call (Core.Call.batch sid old k (-u.1) x.pub)
    pure (x, { n with first := update n.first (false, sid) (y.getD 0), ks := update n.ks sid u.2 })
  patch b bad p n := (fun r => (r.1 - b.own (lead (b.honest bad p.name)) p, r.2)) <$> n.core b bad p
  lists n sid := (n.second sid).2
/-- How the reduction answers the adversary's moves. -/
def host (Q : Caps) : (x : Move (scheme Q)) → Log (scheme Q) × Board × Memo → Cored (x.Reply × Log (scheme Q) × Board × Memo)
  | .oracle z, g => (·, g) <$> viaCore z
  | .step i run x, (w, z) => if ¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then
      (fun r => (some ((), r.1), w.add (.step i run x () r.1), r.2)) <$> (step viaCore run x).serve (fun
        | .inl y, z => (·, z) <$> call y
        | .inr y, z => answer Q shadow w.Corrupt (some i) y z) z
    else pure (none, w, z)
  | .corrupt i, (w, b, n) =>
    pure (if ¬ w.Corrupt i then (some (), w.add (.corrupt i), b.hand w.Corrupt i, n) else (none, w, b, n))
  | .ideal c x, (w, z) => if ∀ i ∈ c, w.Corrupt i then (fun r => (some r.1, w, r.2)) <$> answer Q shadow w.Corrupt c x z
    else pure (none, w, z)
/-- The caller of the core that the reduction makes of `A`. -/
def toCore (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ')) : Core.Adversary := fun _ =>
  (fun r => (r.1.msg, r.1.sig)) <$> (A ((), fun i => if i ∈ C then some () else none)).serve (host Q)
    (⟨(), C.toList.map .corrupt⟩, .empty, ⟨0, 0, 0, fun _ => none⟩)

/-- **Adaptive corruption shows no more than the core.** -/
def ToCore : Prop := ∀ Q C A, forgery Q C A ≤ (Core.game Q).chance (toCore Q C A)
/-- **An adaptive forger wins against the ideal signer** on classical oracles, but for the chance that a check passes on
false values. -/
def Signing : Prop := ∀ Q C A,
  forgery Q C A ≤ (IdealSigner.game Q.signer .message).chance (Core.simulator Q (toCore Q C A)) + Q.checks
end MoulinUnaided.Adaptive
