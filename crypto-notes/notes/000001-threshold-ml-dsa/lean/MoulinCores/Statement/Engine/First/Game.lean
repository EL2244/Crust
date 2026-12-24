import MoulinCores.Statement.Engine.Joined

/-! # Serac on the engine, first kind: the honest parties around the engine

The frame has tags. A batch of attempts gives each signer `v` the private replies `⟨K_v, ξ'⟩ - ζ_v` and `⟨K'_v, W⟩ - ζ'_v`, and all hold points of the
masks `ζ_v` and `ζ'_v` (step 8 by tags in section 2 of proofs/cores.md). Salts, starts, passes of signers, failures and the noise are those of
`Engine/Game` and `Engine/Joined`. Check, deposits, Open and Answer are those of `Wire/First`, now on the points that a party got at its own passes.

* A dealer gives each holder a tag key. The adversary names the keys of `C⁺`, and the points of `C⁺` on all keys and on each `σ_v`. The elements in
  `K` are held in all slots. In proofs/serac.md an element lies in the slot of its bits, which is the case where `sumTop m` is zero outside one slot.
  Elements whose bits change with the slots of an attempt are not covered.
* Blinds, screens and factors are sources that no place reads, so no message of a batch holds them. They are ideal here, as in `Wire/First`, and
  `Engine/KeyedFirst` takes them from the streams of the pool. The adversary names the points of `C⁺` at the first pass that a signer takes
  or at the first deposit. In proofs/serac.md the known seeds fix these points before the batch, so this gives it more.
* A signer refuses a batch of nonces unless it has passed the named pool, under the same crew. A helper does not test this when it joins,
  which gives the adversary more. It deposits after its own pass, and for a nonce only if it has passed the pool too.
* The remarks at the head of `Wire/First` hold, but for two: signers hold points of the masks of tags, as in proofs/serac.md, and a helper deposits only
  after its own pass. A restart drops no pass of a pool, at a signer or a helper, which gives the adversary more. -/
noncomputable section
namespace MoulinCores.Run.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire.First Frame
open Wire (Rings Tested)

/-! ## Messages on own points -/
section Own
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party)
/-- `Wire.First.products`, on the points `x` that `j` holds. -/
def ownProducts (O : Finset p.Party) (m : Named R) (s : Hidden R) (x : R.Values) (j : p.Party) : Products R :=
  let blind (a : R.Slot) := twinWeight O j a * twinPoint C' j a (m.blind a) s.blind
  { products C' O m s 0 j with outputs := m.holds.zip x fun t h x => match t, h, x with
      | .mask, h, x => (blind h.1).1 * x | .pass, h, x => (blind h.1).2 * x | _, _, _ => 0 }
/-- `Wire.First.term`, on the points `x` of outputs and of the key, and the points `ζ` of the masks of tags. -/
def ownTerm (c : p.Crew) (m : Named R) (s : Hidden R) (s₂ : Vec 6 (R.Λ .low)) (x : R.Values) (ζ : p.Party → Tag R) (y : Vec 5 Fq) (hand : Products R)
    (ξ : Twin R) (j : p.Party) : (l : Label R) → Finset p.Party → l.Msg := fun l O =>
  let L (t : Tested) (a : R.Slot) := (R.pts t).weight (R.slot t a) O j
  let mine := m.holds.zip x fun t h x => L t h.1 * x; let own := ownProducts C' (panel c) m s x j
  match l with
  | .top .. => fun e => R.prTop (mine.top e)
  | .stage _ _ v => (fun i => R.prLow (mine.low v.chal i), R.prMask (mine.masked v.chal), fun i =>
      let σ (k : Fin 256) := -16 * (tagOf (tagKey C' m.tagKey s.tagKeys i) 0 (scale (n := 6) (Pi.single k 1) s₂)).1
      (L .low default * (ζ i).1 + ∑ k, v.chal k * (L .low (m.sigma i k).1 * R.pointOf C' j .low (m.sigma i k) (σ k)), L .top default * (ζ i).2))
  | .open _ v => own.weigh v - twinWeight O j default * twinPoint C' j default m.screen s.screen - hand.weigh v
  | .answer _ v e =>
    let toward (i : p.Party) : Twin R := e * twinWeight O j default * twinPoint C' j default (m.factor i) (s.factor i) + own.screened i -
      hand.screened i + if i = j then ξ else 0
    (fun i => (toward i).1, fun i => (toward i).2, y + mine.shift v.chal)
/-- `Wire.First.send`, on own points. -/
def ownSend (c : p.Crew) (m : Named R) (s₂ : Vec 6 (R.Λ .low)) (x : R.Values) (ζ : p.Party → Tag R) (y : Vec 5 Fq) (ν : Name) (j : p.Party) (l : Label R) :
    Wire.First.Code R l.Msg := do
  let κ := l.kit
  let from' (y : Lot) : Wire.First.Code R (y.Msg R) := (fun h => ∑ i ∈ (panel c \ p.signers c) \ C, h i j) <$> look (.hands y)
  let hand := joined (← from' (.pool κ.1)) (← from' (.kit κ)) (← from' (.nonce ν))
  let ξ : Twin R ← match l with | .answer a v e => (· j) <$> look (.keys a v e) | _ => pure 0
  let t := ownTerm panel C' c m (← hidden κ) s₂ x ζ y hand ξ j l
  let pads ← look (.pads l)
  cover c ξ j l (l.gather c j fun O => t O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i)))
/-- `Wire.First.give`, on own points. -/
def ownGive (c : p.Crew) (m : Named R) (x : R.Values) (κ : Name) (j : p.Party) (y : Lot) : Wire.First.Code R (y.Msg R) := do
  let pads ← look (.hands y)
  pure ((ownProducts C' (panel c) m (← hidden κ) x j).part y + ∑ l ∈ p.signers c \ C, pads j l)
end Own

variable {p : Profile} (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f)
/-- What the adversary names with the key: `named` as in `Wire/First`, and the points of `C⁺` on `s₁` modulo `2^17` and on the tag keys. Of `named`
the game reads the points of `s₁`, `s₂` and `Γ`, `tagKey` and `sigma`. All are named before `ρ` and `t` show, where `Wire/First` takes them later. A dealer
draws them apart from the key. -/
structure Dealt where
  named : Named F.rings
  short : F.Position × Entry → p.Party → F.short.R
  (low : F.Las .low → p.Party → F.F.Λ) (high : F.Las .high → p.Party → F.K.Λ)
/-- The moves beside `H`. The first pass of a signer, or the first deposit, names the points of blinds, screens and factors. The pass of a helper
names none. A step after the message comes with the reply of Check. -/
inductive Turn (Z : Type)
  | hash (z : Wire.First.Hash F.rings) | key (d : Dealt F) | draw (j : p.Party) | start (j : p.Party) (x : F.Order ⊕ Bytes)
  | collect (j : p.Party) (n : ℕ) (named : ℕ → Named F.rings) | fail (j : p.Party) (n : ℕ)
  | late (x : MoulinCores.Call p) (reply : Tag F.rings) | deposit (j : p.Party) (y : Lot) (named : ℕ → Named F.rings)
  | answer (a : Name) (j : p.Party) (e : Twin F.rings) | engine (z : Z)
variable {F} in
abbrev Turn.Reply {Z : Type} (β : Type) (A : Z → Type) : Turn F Z → Type
  | hash z => z.Val | key _ => Option Public | draw _ => Option F.Dg | start .. => Option β | collect .. => Prop | fail .. => Unit
  | late x r => (Move.call x (fun _ => {}) 0 r).Reply | deposit _ y _ => Option (y.Msg F.rings)
  | answer a j e => (Move.answer a j e).Reply | engine z => A z
abbrev Player (Z β : Type) (A : Z → Type) (α : Type) := Prog (Bytes ⊕ Turn F Z) (Two (fun _ => Out) (Turn.Reply β A)) α

/-- The public memory of the first kind: what was named for the key and for batches, the requests of helpers, their passes, and the records
of Check, Answer and deposits. -/
structure More where
  key : Named F.rings := {}
  named : ℕ → Option (ℕ → Named F.rings) := fun _ => none
  helps : p.Party → ℕ → Option F.Order := fun _ _ => none
  taken : Set (p.Party × ℕ) := ∅
  (checked answered : Set (Name × p.Party) := ∅)
  deposited : Set (p.Party × Lot) := ∅
variable {F panel C C'} (N : Counts)
/-- The batch of the pool that a request names. -/
def poolOf (s : F.Front) (o : F.Order) : Option ℕ := o.pool.bind s.batch
/-- The memory, as a desk of `Wire/First`. The public part of the top is left at zero, since each signer reads its own. -/
def desk (s : F.Front) (m : More F) : Desk F.rings where
  book := s.desk.book
  named | none => some fun _ => m.key | some n => m.named n
  pool n := (s.orders[n]?.bind (poolOf s)).getD n
  tested := s.desk.tested
  checked := m.checked
  answered := m.answered
  deposited := m.deposited
/-- Only the first naming of a batch counts. -/
def More.name (m : More F) (n : ℕ) (named : ℕ → Named F.rings) : More F := { m with named := update m.named n (some ((m.named n).getD named)) }
/-- The test of a signer on the pool. -/
def Pooled (s : F.Front) (j : p.Party) (o : F.Order) : Prop := o.program = .nonces → j ∈ p.signers o.crew →
  ∃ n r, poolOf s o = some n ∧ s.desk.book.requests[n]? = some r ∧ r.program = .kits ∧ r.crew = o.crew ∧ s.desk.book.status j n = .passed
/-- The memory after a start. A helper notes its request. -/
def More.start (m : More F) (s : F.Front) (j : p.Party) : F.Order ⊕ Bytes → More F
  | .inl o => if j ∈ p.signers o.crew then m else { m with helps := update m.helps j (update (m.helps j) (s.salts j) (some o)) }
  | .inr _ => m
/-- The batch in which `j` helps in its run `n`, if a signer has joined it and `j` has taken no pass of it. -/
def More.helping (m : More F) (s : F.Front) (j : p.Party) (n : ℕ) : Option ℕ :=
  (m.helps j n).bind fun o => if o ∈ s.orders ∧ (j, s.number o) ∉ m.taken then some (s.number o) else none
variable (panel C) in
/-- A helper deposits once, after its own pass. -/
def Deposits (s : F.Front) (m : More F) (j : p.Party) (y : Lot) (c : p.Crew) : Prop :=
  j ∈ (panel c \ p.signers c) \ C ∧ (j, y) ∉ m.deposited ∧ (j, y.batch) ∈ m.taken ∧ ∃ r, s.desk.book.requests[y.batch]? = some r ∧ r.crew = c ∧
  match y with
  | .pool _ => r.program = .kits | .kit κ => r.New κ.1 (.kit κ) | .nonce ν => r.New ν.1 (.nonce ν) ∧ (j, (desk s m).pool ν.1) ∈ m.taken
/-- The nonce and the kit whose values a deposit reads. -/
def lot (W : Desk F.rings) : Lot → Name × Name | .pool n => (0, (n, 0)) | .kit κ => (0, κ) | .nonce ν => (ν, (W.pool ν.1, 0))

variable (F C C') in
/-- All memory: that of `Engine/Game`, the public part, the entry of the tags that a signer keeps, and the results of helpers. -/
structure Home where
  (base : F.Home C C' := {}) (more : More F := {}) (kept : Name → p.Party → Tag F.rings := 0)
  helped : p.Party → ℕ → Option (F.setting C C').Result := fun _ _ => none
namespace Home
variable (s : Home F C C')
/-- The named points for an attempt `a` of the request `r`, a nonce and a kit, with the true slots. -/
def named (r : MoulinCores.Request p) (a ν κ : Name) : Named F.rings := { (desk s.base.toFront s.more).points a ν κ with holds := s.base.slots r a κ }
/-- The points of `j` on the masks of the tags. -/
def masks (j : p.Party) (a : Name) (v : p.Party) : Tag F.rings := (s.base.point j a .low (·, v), s.base.point j a .high (·, v))
/-- What `j` got at its pass: the public values and its private replies. -/
def shown (j : p.Party) (n : ℕ) : F.Values := (s.base.results j n).elim 0 (·.shown)
end Home
/-- The private replies of `j` in the values `e`. -/
def replies (e : F.Values) (a : ℕ) (j : p.Party) : Tag F.rings := if h : a < F.most then (e (.tagLow ⟨a, h⟩ j), e (.tagTop ⟨a, h⟩ j)) else 0
/-- The public term `16 Γ J = x - ξ'`. -/
def moved (e : F.Values) (a : ℕ) : Vec 6 Fq := if h : a < F.most then 16 * p.moved (Order.sumOfCells ⟨a, h⟩ e) else 0

/-- The ports of `Engine/Game`, and two more for tag keys. -/
structure Ports (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (Q : Type) (A : Q → Type) (Z β : Type) (B : Z → Type)
    extends Frame.Ports F C C' Q A Z β B where
  low : F.Las .low → F.F.Λ → (p.Party → F.F.Λ) → Prog Q A Unit
  high : F.Las .high → F.K.Λ → (p.Party → F.K.Λ) → Prog Q A Unit
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (ν : Vec 5 Short → PMF Pair) (E : Ports F C C' Q A Z β B)
/-- Code that calls the engine, `H` and the oracles of `Wire/First`. -/
abbrev Code (F : Frame p) (Q : Type) (A : Q → Type) := With (R := F.rings) (Q ⊕ Bytes) (Two A fun _ => Out)
def outer (z : Q ⊕ Bytes) : Code F Q A (Two A (fun _ => Out) z) := call (R := Two (Two A fun _ => Out) Table.Val) (.inl z)
def port {α : Type} (x : Prog Q A α) : Code F Q A α := x.via fun z => outer (.inl z)
def after {α : Type} (x : Wire.First.Code F.rings α) : Code F Q A α := x.via fun | .inl z => outer (.inr z) | .inr z => look z
/-- A move of `Engine/Game` on its part of the memory. The moves that are used here call no oracle of `Wire/Game`. -/
def common (key : Key) (x : F.Turn Z) (s : Home F C C') : Code F Q A (x.Reply β B × Home F C C') :=
  (fun r => (r.1, { s with base := r.2 })) <$> (turnWith ν N E.toPorts key x s.base).via fun | .inl z => outer z | .inr z => sample z.law
variable (panel) in
/-- The message of `j` under a label. -/
def Home.send (s : Home F C C') (key : Key) (r : MoulinCores.Request p) (j : p.Party) (l : Label F.rings) : Code F Q A l.Msg :=
  let a := l.attempt; let n := r.nonce a.2
  after (ownSend panel C C'.1 ((desk s.base.toFront s.more).crew r l) (s.named r a n l.kit) (fun i => F.embQ (key.2.2 i))
    (s.base.points key j a n l.kit) (s.masks j a) (s.base.noise a j) n j l)

variable (panel) in
/-- One move under a key. -/
def turn (key : Key) : (x : Turn F Z) → Home F C C' → Code F Q A (x.Reply β B × Home F C C')
  | .hash z, s => (·, s) <$> look (.hash z)
  | .key d, s => if s.base.desk.book.keyed then pure (s.base.desk.book.key, s) else do
      let K := tagKey C'.1 d.named.tagKey (← look .tagKeys)
      let (k, s) ← common N ν E key (.key d.named.holds d.short) s
      if Option.isSome k then
        univ.toList.forM fun i : F.Las .low => let v := F.keyLow (K i.1) i.2
          port (E.low i v (F.F.pts.fill (F.F.slot default) C'.1 v (d.low i)))
        univ.toList.forM fun i : F.Las .high => let v := F.keyTop (K i.2.1) i.2.2
          port (E.high i v (F.K.pts.fill (F.K.slot i.1) C'.1 v (d.high i)))
      pure (k, { s with more := { s.more with key := d.named } })
  | .draw j, s => common N ν E key (.draw j) s
  | .fail j n, s => common N ν E key (.fail j n) s
  | .engine z, s => common N ν E key (.engine z) s
  | .start j x, s => if ∀ o, x = .inl o → Pooled s.base.toFront j o then
      (fun r => (r.1, if Option.isSome r.1 then { r.2 with more := s.more.start s.base.toFront j x } else r.2)) <$> common N ν E key (.start j x) s
    else pure (none, s)
  | .collect j m named, s => match s.more.helping s.base.toFront j m with
    | some n => do
      match ← port (E.result j m) with
      | some o => pure (True, { s with
          helped := update s.helped j (update (s.helped j) n (some o)), more := { s.more with taken := insert (j, n) s.more.taken } })
      | none => pure (False, s)
    | none => (fun r => (r.1, if r.1 then { r.2 with more := (s.base.runs j m).elim s.more (s.more.name · named) } else r.2)) <$>
        common N ν E key (.collect j m) s
  | .deposit j y named, s => if h : ∃ c, Deposits panel C s.base.toFront s.more j y c then do
      let s := { s with more := { s.more.name y.batch named with deposited := insert (j, y) s.more.deposited } }
      let (n, κ) := lot (desk s.base.toFront s.more) y
      (fun d => (some d, s)) <$> after (ownGive panel C C'.1 h.choose (s.named ⟨.kits, h.choose, 0, 0, fun _ _ => none⟩ 0 n κ)
        (Frame.Home.points { s.base with results := s.helped } key j 0 n κ) κ j y)
    else pure (none, s)
  | .answer a j e, s => match s.base.desk.book.releases a j, s.base.desk.book.requests[a.1]? with
    | some v, some r => if (a, j) ∈ s.more.answered then pure (none, s) else
      (fun m => (some m, { s with more := { s.more with answered := insert (a, j) s.more.answered } })) <$> s.send panel key r j (.answer a v e)
    | _, _ => pure (none, s)
  | .late x reply, s => let W := desk s.base.toFront s.more
    if Late x ∧ W.Admits N x then do
      let (r, B) ← (Book.step C N x W.book).via fun | .inl z => outer (.inr z) | .inr z => pure z.refuse
      let (W', sends) := W.note (fun _ => {}) 0 B x r
      let s := { s with base := { s.base with desk := { s.base.desk with book := B, tested := W'.tested } } }
      match sends.bind (fun m => (B.requests[m.2.attempt.1]?).map (m, ·)), testing B x r with
      | some ((j, l), req), _ => do
        let m ← s.send panel key req j l
        let kept := match l, m with | .stage a .., m => update s.kept a (update (s.kept a) j (m.2.2 j)) | _, _ => s.kept
        pure ((r, some ⟨l, l.shown j m⟩, False), { s with kept })
      -- Check: the reply, the kept entry and the private replies sum to the tags of the reported values, less the term 16 Γ J.
      | none, some (a, j, v) => do
        let K := tagKey C'.1 s.more.key.tagKey (← look .tagKeys) j; let e := s.shown j a.1
        let ok := reply + s.kept a j + replies e a.2 j = tagOf K (fun y => F.rings.upTop (F.rings.digitsOf (s.base.lead j a) v.top y))
          fun i => F.embQ (v.low i - moved e a.2 i)
        pure ((r, none, ok), { s with more := { s.more with checked := if ok then insert (a, j) s.more.checked else s.more.checked } })
      | none, none => pure ((r, none, False), s)
    else pure ((Wire.Call.refuse x, none, False), s)
variable (panel) in
/-- The game, with the sampler `ν`. The adversary first gets a value that `show'` draws from the first part of the key. -/
def play {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Player F Z β B (Bytes × Sig)) : Prog Q A Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (show' key.2.1)
    let ((msg, σ), s) ← (P w).serve (σ := Home F C C') (fun | .inl z, s => (·, s) <$> outer (.inr z) | .inr x, s => turn panel N ν E key x s) {}
    pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk msg σ) ∧ s.base.desk.book.key ≠ none ∧ msg ∉ s.base.desk.book.signed)

/-! ## The two games -/
variable (F C C')
/-- The adversary's calls of the real engine, with private replies. -/
inductive Mail | plain (z : F.Mail C C') | aside (j : p.Party) (n : ℕ) (x : F.Spot) (y : (F.kind x.sort).V)
variable {F C C'} in
def Mail.call : Mail F C C' → (F.setting C C').Call | plain z => z.call | aside j n x y => .aside j n x y
def mailPorts : Ports F C C' (F.setting C C').Call (Call.Ans _) (Mail F C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call :=
  { F.mailPorts C C' with
    pass z := call z.call
    low i v y := call (Setting.Call.store (G := F.setting C C') .low i v y), high i v y := call (Setting.Call.store (G := F.setting C C') .high i v y) }
def runPorts : Ports F C C' (F.setting C C').Both (Both.Ans _) (F.setting C C').Adv (F.Dg × ℕ) (Adv.Ans _) :=
  { F.runPorts C C' with
    low i v y := call (R := Both.Ans _) (.inl (User.store (G := F.setting C C') .low i v y))
    high i v y := call (R := Both.Ans _) (.inl (User.store (G := F.setting C C') .high i v y)) }
abbrev MailPlayer := Player F (Mail F C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call
abbrev RunPlayer := Player F (F.setting C C').Adv (F.Dg × ℕ) (Adv.Ans _)
variable {F C C'} (panel) (X : F.Rules C C') {Y : Type} (show' : Vec 5 ℤ → PMF Y)
/-- The chance of a forgery with all batches and all steps after the message on messages. -/
def onMessages (P : Y → MailPlayer F C C' (Bytes × Sig)) : ℝ := (real X.profile).Pr (play panel N ν (mailPorts F C C') show' P)
/-- The chance of a forgery with the batches on the functionality of the engine. -/
def onRuns (P : Y → RunPlayer F C C' (Bytes × Sig)) : ℝ := (func X.profile X.matching).Pr (play panel N ν (runPorts F C C') show' P)

end MoulinCores.Run.First
