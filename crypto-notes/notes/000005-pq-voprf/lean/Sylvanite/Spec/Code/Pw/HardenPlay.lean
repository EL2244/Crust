import Sylvanite.Spec.Code.Pw.Play
import Sylvanite.Spec.Code.Pw.Harden
import Sylvanite.Spec.Lemmas.Math.Passwords.Thief
import Sylvanite.Gen.Pw.Harden
/-! The games of Spec/Passwords/HardenGame, line by line, with the functions of code/pw as the parties. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.HardenPlay
open Sylvanite.Pw Sylvanite.Pw.Harden

variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)

abbrev Try (η : Type) := ExceptT Err (Run η)
def short (l : List Bytes) : Prop := ∀ b ∈ l, b.length < 2 ^ 20
/-- The bound on messages and replies. -/
def long (b : Bytes) : Prop := b.length < 2 ^ 23
def okCfg (c : Cfg) : Prop := short [c.tenant, c.decoy] ∧ c.older.length < 2 ^ 20 ∧
  c.stretch.kib < 2 ^ 32 ∧ c.stretch.passes < 2 ^ 32 ∧ c.stretch.lanes < 2 ^ 32
def okNet (n : Net) : Prop := n.live.length < 2 ^ 20 ∧ n.now < 2 ^ 64

def web (c : Cfg) (keys : List (Key K)) : Try η (harden.Web K) := do
  let costs ← .mk (Run.eval (stretch.Stretch.new (u32 c.stretch.kib) (u32 c.stretch.passes) (u32 c.stretch.lanes)))
  if c.decoy.length ≠ 32 then throw .malformed
  let k ← keys[c.key]?.elim (throw .unknownKey) pure
  pure ⟨buf c.tenant, vecOf ((k :: c.older.filterMap (keys[·]?)).map named), costs, buf c.decoy⟩

def enrol (w : harden.Web K) (account pw secret : Bytes) : Try η (Buf × harden.Waiting St × Buf) :=
  .mk (Run.call fun h => harden.enrol I h w (str account) (str pw) (some (buf secret)))
def verify (w : harden.Web K) (account pw : Bytes) (record : Option Bytes) : Try η (Buf × harden.Waiting St × Bool) :=
  .mk (Run.call fun h => harden.verify I h w (str account) (str pw) (record.map str))
def rekey (w : harden.Web K) (o : harden.Opened) : Try η (Buf × harden.Waiting St × Buf) :=
  .mk (Run.call fun h => harden.rekey I h w o)
def enrolled (p : harden.Waiting St) (secret : Buf) (resp : Bytes) : Try η Bytes :=
  bV <$> .mk (Run.call fun h => harden.enrolled I h p secret.deref (str resp))
def verified (p : harden.Waiting St) (stale : Bool) (resp : Bytes) : Try η harden.Opened :=
  .mk (Run.call fun h => harden.verified I h p stale (str resp))

/-! ### The service is malicious -/

structure Job (St : Type) where
  p : harden.Waiting St
  pw : Bytes
  kind : Buf ⊕ (Option Bytes × Bool)

structure Shop (K St : Type) where
  book : Harden.Shop K St := {}
  jobs : List (Option (Job St)) := []
  opened : List (harden.Opened × Bytes) := []

namespace Shop
variable (s : Shop K St)

def view : Harden.Shop K St :=
  { s.book with
    jobs := s.jobs.map (·.map fun j => ⟨waitingV j.p, j.pw, j.kind.map bV id⟩)
    opened := s.opened.map (Prod.map openedV id) }

def begin (c : Cfg) (first : harden.Web K → Try η (Buf × Job St)) : Run η (Except Err Bytes × Shop K St) :=
  (fun r => (r.map (bV ·.1), { s with jobs := s.jobs ++ [r.toOption.map Prod.snd] })) <$>
    (web c s.book.keys >>= first).run

def step : ∀ q : Rogue, Shop K St → Run η (q.Ans × Shop K St)
  | .load pk kref, s => (fun k => (k.isSome, { s with book.keys := s.book.keys ++ k.toList.map (kref, ·) })) <$>
      Run.ask ans (.validate pk kref)
  | .enrol c account pw secret, s => s.begin c fun w => do
    if secret.length ≠ 32 then throw .malformed
    let (m, p, secret) ← enrol I w account pw secret
    pure (m, { p, pw, kind := .inl secret })
  | .verify c account pw record, s => s.begin c fun w => do
    let (m, p, stale) ← verify I w account pw record
    pure (m, { p, pw, kind := .inr (record, stale) })
  | .rekey c i, s => s.begin c fun w => do
    let (o, pw) ← s.opened[i]?.elim (throw .malformed) pure
    let (m, p, secret) ← rekey I w o
    pure (m, { p, pw, kind := .inl secret })
  | .finish j resp, s =>
    let t := { s with jobs := s.jobs.set j none }
    match s.jobs[j]?.join with
    | none => pure (.error .malformed, s)
    | some ⟨p, pw, .inl secret⟩ => (fun r => (r, { t with
        book.log := r.toOption.toList.map (⟨·, bV p.tag, bV p.account, pw, bV secret⟩) ++ s.book.log })) <$>
        (enrolled I p secret resp).run
    | some ⟨p, pw, .inr (record, stale)⟩ => (fun r => match r with
        | .ok o => (.ok (bV o.secret), { t with
            opened := s.opened ++ [(o, pw)]
            book.log := ⟨record.getD [], bV p.tag, bV p.account, pw, bV o.secret⟩ :: s.book.log })
        | .error e => (.error e, { t with
            book.denied := if e = .denied then (record, bV p.tag, bV p.account, pw) :: s.book.denied
              else s.book.denied })) <$>
        (verified I p stale resp).run
end Shop

def okRogue : Rogue → Prop
  | .load _ kref => short [kref]
  | .enrol c account pw _ => okCfg c ∧ short [account, pw]
  | .verify c account pw record => okCfg c ∧ short (account :: pw :: record.toList)
  | .rekey c _ => okCfg c
  | .finish _ resp => long resp

noncomputable def rogue (win : Harden.Shop K St → Bool) : CodeGame η Rogue Rogue.Ans Unit where
  σ := Shop K St
  init := pure {}
  step q s := .pure (Shop.step I ans q s)
  tick _ s := s
  judge _ s := win s.view
  small := okRogue
  refuse
    | .load .. => false
    | .enrol .. | .verify .. | .rekey .. | .finish .. => .error .malformed

/-! ### The malicious service learns neither passwords, names nor data keys -/

structure Back (K St : Type) where
  shop : Shop K St := {}
  book : Harden.Back K St

namespace Back
variable (b : Bool) (s : Back K St)

def begin (q : Cfg → Rogue) (c : Cfg) (v : Sides) (enrols : Bool)
    (h : ∀ c, (q c).Ans = Except Err Bytes := by intro; rfl) : Run η (Except Err Bytes × Back K St) :=
  (fun o => (h _ ▸ o.1, { s with shop := o.2, book.jobs := s.book.jobs ++ [(v, enrols)] })) <$>
    s.shop.step I ans (q { c with decoy := s.book.decoy })

open Harden.Back in
def step : ∀ q : Blind, Back K St → Run η (q.Ans × Back K St)
  | .load pk kref, s => Prod.map id ({ s with shop := · }) <$> s.shop.step I ans (.load pk kref)
  | .enrol c a pw secret, s => if secret.1.length ≠ secret.2.length then pure (.error .malformed, s) else
    s.begin I ans (.enrol · (pick b a) (pick b pw) (pick b secret)) c (a, pw) true
  | .verify c (.inl i) pw, s =>
    match s.book.stored[i]? with
    | some (r, a, e) => if (pw.1 = e.1) ≠ (pw.2 = e.2) then pure (.error .malformed, s) else
      s.begin I ans (.verify · (pick b a) (pick b pw) (some r)) c (a, pw) false
    | none => pure (.error .malformed, s)
  | .verify c (.inr a) pw, s =>
    if ∃ u ∈ s.book.unknown, (u.1 = a.1) ≠ (u.2 = a.2) then pure (.error .malformed, s) else
    begin I ans { s with book.unknown := a :: s.book.unknown } (.verify · (pick b a) (pick b pw) none) c (a, pw) false
  | .rekey c i, s => s.book.opened[i]?.elim (pure (.error .malformed, s)) fun v =>
    s.begin I ans (.rekey · i) c v true
  | .finish j resp, s => (fun o => (o.1.map fun _ => (), match o.1, s.book.jobs[j]? with
      | .ok r, some (v, true) => { s with shop := o.2, book.stored := s.book.stored ++ [(r, v)] }
      | .ok _, some (v, false) => { s with shop := o.2, book.opened := s.book.opened ++ [v] }
      | _, _ => { s with shop := o.2 })) <$> s.shop.step I ans (.finish j resp)
end Back

noncomputable def oblivious (b : Bool) : CodeGame η Blind Blind.Ans Bool where
  σ := Back K St
  init := (fun d => { book := { decoy := (d.toOption.map bV).getD [] } }) <$> Run.call (I.rand · 32#usize)
  step q s := .pure (Back.step I ans b q s)
  tick _ s := s
  judge b' _ := b'
  small
    | .load _ kref => short [kref]
    | .enrol c a pw _ => okCfg c ∧ short [a.1, a.2, pw.1, pw.2]
    | .verify c target pw => okCfg c ∧ short [pw.1, pw.2] ∧ ∀ a ∈ target.getRight?, short [a.1, a.2]
    | .rekey c _ => okCfg c
    | .finish _ resp => long resp
  refuse
    | .load .. => false
    | .enrol .. | .verify .. | .rekey .. | .finish .. => .error .malformed

end Sylvanite.Impl.Pw.HardenPlay
