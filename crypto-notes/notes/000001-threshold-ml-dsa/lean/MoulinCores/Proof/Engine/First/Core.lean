import MoulinCores.Proof.Engine.Plan
import MoulinCores.Statement.Engine.First.Translator

/-! # The batches as a service: further calls for the code of the first kind, and the steps for all callers -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over
variable [D : Draws]
namespace Core
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')

variable (F) in
/-- Further calls: the public memory, the storing of tag keys, a step of the book with no message, what a signer holds, and what a helper gets. -/
inductive Extra
  | front | tags (K : p.Party → F.Weights) (d : First.Dealt F) | book (x : MoulinCores.Call p)
  | signer (j : p.Party) (a ν κ : Name) | helper (j : p.Party) (m : ℕ) | fine
variable (F) in
/-- Points, noise, the public part of the top, the points of the masks of tags, and the values shown. -/
structure Held where (points : F.rings.Values) (noise : Vec 5 Fq) (lead : High) (masks : p.Party → Wire.First.Tag F.rings) (shown : F.Values)
variable (F) in
/-- The points of a helper on `û`, `r̂` and the cell bits. -/
abbrev Helped := F.Index → (Fin 256 → Fp) × Fp × (Fin 64 → F.E)
abbrev Extra.Reply : Extra F → Type
  | .front => F.Front | .tags .. => Unit | .book x => x.Reply × Book p | .signer .. => Held F | .helper .. => Option (Helped F) | .fine => Prop
variable (F C C') in
abbrev Q := Over.Q F C C' ⊕ Extra F
variable (F C C') in
abbrev QV : Q F C C' → Type := Two (Over.QV F C C') Extra.Reply

/-- Tag keys are stored once, after the key and before the first salt. -/
def MayTag (s : F.Front) (f : (F.setting C C').Func) : Prop :=
  s.desk.book.key ≠ none ∧ s.salts = 0 ∧ (∀ i, f.store .low i = none) ∧ ∀ i, f.store .high i = none
def tagged (low : F.Las .low → F.F.Λ) (high : F.Las .high → F.K.Λ) (d : First.Dealt F) (f : (F.setting C C').Func) : (F.setting C C').Func :=
  let t := univ.toList.foldl (fun t (i : F.Las .low) => t.put .low i (low i) (F.F.pts.fill (F.F.slot default) C'.1 (low i) (d.low i))) f.store
  { f with store := univ.toList.foldl (fun t (i : F.Las .high) => t.put .high i (high i) (F.K.pts.fill (F.K.slot i.1) C'.1 (high i) (d.high i))) t }
/-- A step of the book after the message, with no message. -/
def booked (x : MoulinCores.Call p) (W : Desk F.rings) : O F C C' ((x.Reply × Book p) × Desk F.rings) :=
  if Late x then (fun r => (r, { W with book := r.2, tested := (W.note (fun _ => default) (unmarked _) r.2 x r.1).1.tested })) <$>
    (Book.step C N x W.book).via fun | .inl z => hashed z | .inr z => pure z.refuse
  else pure ((Call.refuse x, W.book), W)
/-- The signer has passed a batch that makes this item. -/
def Owns (s : F.Front) (j : p.Party) (a : Name) (g : Program) : Prop :=
  s.desk.book.status j a.1 = .passed ∧ ∃ r, s.desk.book.requests[a.1]? = some r ∧ r.program = g ∧ a.2 < r.size
/-- The parts that the signer does not own are zero. -/
def guard (s : F.Front) (j : p.Party) (a ν κ : Name) (h : Held F) : Held F :=
  let A := Owns s j a .attempts; let x := h.points
  ⟨{ x with
      top := if A then x.top else 0, point := if A then x.point else 0, product := if Owns s j ν .nonces then x.product else 0
      mask := if Owns s j κ .kits then x.mask else 0, cells := if Owns s j κ .kits then x.cells else 0 },
    if A then h.noise else 0, if A then h.lead else 0, if A then h.masks else 0, if A then h.shown else 0⟩
/-- The projection of a result. -/
def helped (o : (F.setting C C').Result) : Helped F := fun a =>
  let at' (k : Sort') (m : F.Made k) : (F.kind k).P := ((o.held k m).map (·.point)).getD 0
  (fun c => at' .wide (a, some c), at' .wide (a, none), fun c => at' .bit (.inr (.inr (a, c))))

/-- The left side. -/
def extraL (key : Key) : (x : Extra F) → Left F C C' → O F C C' (x.Reply × Left F C C')
  | .front, u => pure (u.1.toFront, u)
  | .tags k d, (s, f) => pure ((), s, if MayTag s.toFront f then tagged (fun i => F.keyLow (k i.1) i.2) (fun i => F.keyTop (k i.2.1) i.2.2) d f else f)
  | .book x, (s, f) => (fun r => (r.1, { s with desk := r.2 }, f)) <$> booked N x s.desk
  | .signer j a ν κ, (s, f) => pure (guard s.toFront j a ν κ ⟨s.points key j a ν κ, s.noise a j, s.lead j a,
      fun v => (s.point j a .low (·, v), s.point j a .high (·, v)), (s.results j a.1).elim 0 (·.shown)⟩, s, f)
  | .helper j m, (s, f) => pure (match f.stand j m with | .passed o => some (helped o) | _ => none, s, f)
  | .fine, u => pure (True, u)

variable (F C C') in
/-- The right side also keeps the tag keys. -/
abbrev Right := Over.Right F C C' × (p.Party → F.Weights)
/-- The named points of the first pass of batch `n`. -/
def outs (c : F.Copy C C') (n : ℕ) : (F.setting C C').Outs := (((c.name n).bind c.func.records).bind fun B => B.first.map (·.2)).getD 0
/-- What a signer holds, from the vault and the named points. The mask of a tag is the tag of `ξ'` or `W` less the shown value. -/
def heldR (key : Key) (c : F.Copy C C') (w : Wire.State (R := F.rings)) (K : p.Party → F.Weights) (j : p.Party) (a ν κ : Name) : Held F :=
  let named (n : Name) : F.rings.Holds := c.orders[n.1]?.elim c.named fun o => holds o c.named (outs c n.1) n.2
  let h : F.rings.Holds := { c.named with
    top := (named a).top, point := (named a).point, product := (named ν).product, mask := (named κ).mask, cells := (named κ).cells }
  let o : F.rings.Values := { Wire.values key w.1 w.2.1 a κ with product i := F.embP ((w.2.1.nonces ν).product i) }
  let shown : F.Values := if e : ∃ m out, c.runs j m = some a.1 ∧ c.func.stand j m = .passed out then e.choose_spec.choose.shown else 0
  let τ := (c.name a.1).elim 0 (D.tau F)
  ⟨h.zip o (F.rings.pointOf C'.1 j), w.2.2 a j, w.1.lead a, fun v => if e : a.2 < F.most ∧ ∃ o, c.orders[a.1]? = some o ∧ ∀ h, o.Tags ⟨a.2, h⟩ v then
      let ζ := Wire.First.tagOf (K v) o.top (fun i => o.point i - F.embQ (First.moved shown a.2 i)) - First.replies τ a.2 v
      (F.F.pts.fill (F.F.slot default) C'.1 ζ.1 (outs c a.1 .low (⟨a.2, e.1⟩, v)) j,
        F.K.pts.fill (F.K.slot default) C'.1 ζ.2 (outs c a.1 .high (⟨a.2, e.1⟩, v)) j) else 0, shown⟩
/-- What a helper gets: points of the vault's values, for the batch of its run. -/
def helpedR (c : F.Copy C C') (V : Vault p) (j : p.Party) (out : (F.setting C C').Result) : Helped F := fun a =>
  if e : ∃ (n : ℕ) (o : F.Order), c.orders[n]? = some o ∧ ∃ rid B y, c.name n = some rid ∧ c.func.records rid = some B ∧ B.first = some (out.digest, y) then
    let n := e.choose; let o := e.choose_spec.choose; let y := outs c n
    (fun i => if o.Has .nonces a then F.ptsP.fill (F.slotP default) C'.1 ((V.nonces (n, a)).product i) (y .wide (a, some i)) j else 0,
      if o.Has .kits a then F.ptsP.fill (F.slotP default) C'.1 (V.kits (n, a)).mask (y .wide (a, none)) j else 0,
      fun i => if o.Has .kits a then F.ptsE.fill (F.slotE (F.kitSlot a)) C'.1 (if i.val = (V.kits (n, a)).cell then 1 else 0)
        (y .bit (.inr (.inr (a, i)))) j else 0)
  else 0
/-- Facts on one state of the right side. They read no hidden stream. -/
structure Fine (c : F.Copy C C') (W : Desk F.rings) : Prop where
  book : W.book = { c.desk.book with
    splits := W.book.splits, made := W.book.made, started := W.book.started, entered := W.book.entered, tries := W.book.tries }
  tested : W.tested = c.desk.tested
  orders : c.orders.Nodup ∧ c.desk.book.requests.length = c.orders.length ∧ c.salts = c.func.count
  named : ∀ (n : ℕ) o, c.orders[n]? = some o → (∃ rid b, c.name n = some rid ∧ c.func.records rid = some b ∧ b.x = .inl o) ∧
    ∃ r, c.desk.book.requests[n]? = some r ∧ r.program = o.program ∧ r.crew = o.crew ∧ r.size = o.size ∧ o.size ≤ F.most ∧
      ∀ (a : F.Index) b, o.Has .attempts a → (r.blockAt n a b).1.2 = (o.carried a b).elim (a : ℕ) (·.2.2)
  one : ∀ rid rid' b b', c.func.records rid = some b → c.func.records rid' = some b' →
    (b.x = b'.x → rid = rid') ∧ ∀ g y y', b.first = some (g, y) → b'.first = some (g, y') → rid = rid'
  first : ∀ rid b o, c.func.records rid = some b → b.x = .inl o → b.first.isSome → b.req.prog.span ≤ b.stage ∧ c.func.known.isSome ∧ b.Joined ∧ o ∈ c.orders ∧
    ∀ r y, c.desk.book.requests[c.number o]? = some r → r.New (c.number o) y → y ∈ W.book.made
  req : ∀ rid b o, c.func.records rid = some b → b.x = .inl o → b.req.prog.targets = F.preparers o.crew
  salt : ∀ j, (c.func.salt j).isSome → c.func.stand j (c.func.count j) = .idle ∧ c.runs j (c.func.count j) = none ∧ j ∉ C
  /-- A signer that has passed did so in one run, on the first pass of the name, and saw the named `J`. -/
  passed : ∀ j n, c.desk.book.status j n = .passed → ∃ m out rid b y, c.runs j m = some n ∧ c.func.stand j m = .passed out ∧
    c.name n = some rid ∧ c.func.records rid = some b ∧ b.first = some (out.digest, y) ∧ (∀ m' out', c.runs j m' = some n → c.func.stand j m' = .passed out' → m' = m) ∧
    ∀ o (a : F.Index), b.x = .inl o → o.Has .attempts a → First.moved out.shown a = First.moved b.named a
  /-- A run of a signer that has passed in the copy did so on the name of its batch. -/
  run : ∀ j m n out, c.runs j m = some n → c.func.stand j m = .passed out →
    ∃ rid b y, c.name n = some rid ∧ c.func.records rid = some b ∧ b.first = some (out.digest, y)
  batch : ∀ g n, c.batch g = some n → ∃ j, c.desk.book.status j n = .passed
  key : c.desk.book.key = none → c.orders = []
def extraR (key : Key) : (x : Extra F) → Right F C C' → O F C C' (x.Reply × Right F C C')
  | .front, u => pure (u.1.1.toFront, u)
  | .tags k d, ((c, u), k') => pure ((), if MayTag c.toFront c.func then (({ c with func := tagged 0 0 d c.func }, u), k) else ((c, u), k'))
  | .book x, ((c, W, V), k) => do
    let r ← booked N x c.desk; let r' ← booked N x W
    pure (r.1, ({ c with desk := r.2 }, r'.2, V), k)
  | .signer j a ν κ, ((c, u), k) => pure (guard c.toFront j a ν κ (heldR key c u k j a ν κ), (c, u), k)
  | .helper j m, ((c, u), k) => pure (match c.func.stand j m with | .passed o => some (helpedR c u.2.1 j o) | _ => none, (c, u), k)
  | .fine, ((c, u), k) => pure (Fine c u.1, (c, u), k)

/-- A host with the further calls. -/
def wider {σ : Type} (h : (x : Over.Q F C C') → σ × Tab (ZV F C C') → PMF (Over.QV F C C' x × σ × Tab (ZV F C C')))
    (e : (x : Extra F) → σ → O F C C' (x.Reply × σ)) : (x : Q F C C') → σ × Tab (ZV F C C') → PMF (QV F C C' x × σ × Tab (ZV F C C'))
  | .inl x, u => h x u
  | .inr x, u => under (ro ν) e x u
/-- A host of the right side, beside the tag keys. -/
def beside (h : (x : Over.Q F C C') → Over.Right F C C' × Tab (ZV F C C') → PMF (Over.QV F C C' x × Over.Right F C C' × Tab (ZV F C C')))
    (x : Over.Q F C C') (u : Right F C C' × Tab (ZV F C C')) : PMF (Over.QV F C C' x × Right F C C' × Tab (ZV F C C')) :=
  (h x (u.1.1, u.2)).map fun r => (r.1, (r.2.1, u.1.2), r.2.2)
abbrev coreL (key : Key) := wider (hostL N X key) (extraL N key)
abbrev coreLL (key : Key) := wider (hostLL N X key) (extraL N key)
abbrev coreRL (key : Key) := wider (beside (hostRL N X key)) (extraR N key)
abbrev coreR (key : Key) := wider (beside (hostR N X key)) (extraR N key)
/-- The chance of a true result. -/
def odds {σ : Type} (A : Prog (Q F C C') (QV F C C') Prop) (h : (x : Q F C C') → σ → PMF (QV F C C' x × σ)) (s : σ) : ENNReal :=
  mean (lawWith h A s) fun r => ind r.1
def startR : Right F C C' × Tab (ZV F C C') := ((firstRight, fun _ => Classical.arbitrary _), fun _ => none)
end Core
open Core

/-- Late draws on the left, for all callers. -/
def CoreLeft : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key)
  (A : Prog (Core.Q F C C') (Core.QV F C C') Prop), Given X →
  (mean (unif _) fun t => odds A (coreL N X key) (({}, first t), fun _ => none)) ≤ odds A (coreLL N X key) (({}, first fun _ => (default, 0)), fun _ => none)
/-- The two sides with late draws agree. -/
def CoreSim : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key),
  Given X → Under (coreLL N X key) (({}, first fun _ => (default, 0)), fun _ => none) (coreRL N X key) startR
/-- Late draws on the right. -/
def CoreRight : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key),
  Given X → Under (coreRL N X key) startR (coreR N X key) startR

end MoulinCores.Run
