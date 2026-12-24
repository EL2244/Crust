import MoulinCores.Proof.Engine.First.Tau

/-! # The first kind as a client of the batches: code, hosts and steps -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Core
open Wire.First (Lot Label Tag Twin Named tagKey tagOf testing)
open First (More desk Pooled Deposits lot ownGive replies moved poolOf)
open scoped ENNReal
/-- The host of `Wire/First` that draws the noise by `Draws.law` at an entry with no move. -/
class FirstDraws [D : Draws] where
  move : ∀ {p : Profile} {R : Wire.Rings p} (_ : p.Crew → Finset p.Party) (_ _ : Finset p.Party) (_ : Counts) (_ : Key) (x : Wire.First.Move R),
    Wire.First.State R → Wire.First.Code R (x.Reply × Wire.First.State R)
  enter : ∀ {p : Profile} {R : Wire.Rings p} panel C C' N key n i j E (a : ℕ → Named R) b c s,
    move panel C C' N key (.call (.act n (.enter i j E 0)) a b c) s = Wire.First.moveWith panel (D.law p) C C' N key (.call (.act n (.enter i j E 0)) a b c) s
  other : ∀ {p : Profile} {R : Wire.Rings p} panel C C' N key (x : Wire.First.Move R) s, (∀ y a b c, x = .call y a b c → NoEntry y) →
    move panel C C' N key x s = Wire.First.move panel C C' N key x s
variable [D : Draws]
namespace Client
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')
  {α : Type}

/-! ## One family of oracles -/
variable (F C C') in
abbrev Y := Z F C C' ⊕ Wire.First.Table F.rings
variable (F C C') in
abbrev YV : Y F C C' → Type := Two (ZV F C C') Wire.First.Table.Val
def law : (z : Y F C C') → PMF (YV F C C' z) | .inl z => ν z | .inr z => z.law
variable (F C C') in
/-- Code on all oracles. -/
abbrev W := Prog (Y F C C') (YV F C C')
def up (x : O F C C' α) : W F C C' α := x.via fun z => call (R := YV F C C') (.inl z)
def hashY (z : Bytes) : W F C C' Out := call (R := YV F C C') (.inl (.inl (.inr z)))
def onFirst (x : Wire.First.Code F.rings α) : W F C C' α := x.via fun | .inl z => hashY z | .inr z => call (R := YV F C C') (.inr z)
/-- The first tables, with the tag keys drawn. -/
def tables (k : p.Party → F.Weights) : Tab (YV F C C') := update (fun _ => none) (.inr .tagKeys) (some k)
variable (F C C') in
/-- The moves of the adversary. -/
abbrev I := Bytes ⊕ First.Turn F (F.setting C C').Adv
variable (F C C') in
abbrev IV : I F C C' → Type := Two (fun _ => Out) (First.Turn.Reply (F.Dg × ℕ) (Adv.Ans (F.setting C C')))
/-- The chance that the adversary wins beside code `k`, where `won` reads the last state. -/
def wins {σ : Type} (P : First.RunPlayer F C C' (Bytes × Sig)) (key : Key) (k : (x : I F C C') → σ → W F C C' (IV F C C' x × σ))
    (won : σ → Bytes → Prop) (s : σ) (T : Tab (YV F C C')) : ℝ≥0∞ :=
  mean (lawWith (ro law) (P.serve k s) T) fun r =>
    mean (lawWith (ro law) ((accepts call 55 key.pub.pk r.1.1.1 r.1.1.2).via hashY) r.2) fun y => ind (y.1 ∧ won r.1.2 r.1.1.1)
def Won (B : Book p) (msg : Bytes) : Prop := B.key ≠ none ∧ msg ∉ B.signed

/-! ## The honest parties beside the functionality -/
/-- The functionality answers, with fixed values at loose places. -/
def serveA (c : First.Code F (F.setting C C').Both (Both.Ans _) α) (f : (F.setting C C').Func) : W F C C' (α × (F.setting C C').Func) :=
  c.serve (fun
    | .inl (.inl (.inl u)), f => up (port (user X.profile u f))
    | .inl (.inl (.inr z)), f => up (port (adv X z f))
    | .inl (.inr z), f => (·, f) <$> hashY z
    | .inr z, f => (·, f) <$> call (R := YV F C C') (.inr z)) f
variable (F C C') in
abbrev A := First.Home F C C' × (F.setting C C').Func
def codeA (key : Key) : (x : I F C C') → A F C C' → W F C C' (IV F C C' x × A F C C')
  | .inl z, s => (·, s) <$> hashY z
  | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> serveA X (First.turn panel N (D.law p) (First.runPorts F C C') key x s.1) s.2

/-! ## The client -/
variable (F) in
/-- The memory of the client. It is lost once the right side is not fine. -/
structure Mem where
  (more : More F := {}) (kept : Name → p.Party → Tag F.rings := 0)
  helped : p.Party → ℕ → Option (Helped F) := fun _ _ => none
  lost : Prop := False
variable (F C C') in
abbrev Code := Prog (Core.Q F C C' ⊕ Wire.First.Table F.rings) (Two (Core.QV F C C') Wire.First.Table.Val)
def core (x : Core.Q F C C') : Code F C C' (Core.QV F C C' x) := call (R := Two (Core.QV F C C') Wire.First.Table.Val) (.inl x)
def extra (x : Extra F) : Code F C C' x.Reply := core (.inr x)
def batch (x : F.Turn (F.setting C C').Adv) : Code F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _)) := core (.inl (.inl (.inr x)))
def hashC (z : Bytes) : Code F C C' Out := core (.inl (.inl (.inl z)))
def after (x : Wire.First.Code F.rings α) : Code F C C' α :=
  x.via fun | .inl z => hashC z | .inr z => call (R := Two (Core.QV F C C') Wire.First.Table.Val) (.inr z)
variable (C C') in
/-- The named points with the true slots, from public memory. -/
def named (s : F.Front) (m : More F) (r : MoulinCores.Request p) (a n κ : Name) : Named F.rings :=
  First.Home.named (C := C) (C' := C') { base := { toFront := s }, more := m } r a n κ
variable (C') in
/-- The points of a helper that a deposit reads. -/
def helperPoints (key : Key) (s : F.Front) (h : ℕ → Option (Helped F)) (j : p.Party) (n κ : Name) : F.rings.Values :=
  let at' (a : Name) : (Fin 256 → Fp) × Fp × (Fin 64 → F.E) := if e : a.2 < F.most then (h a.1).elim 0 (· ⟨a.2, e⟩) else 0
  { top := 0, point := 0, s₁ := 0, s₂ := 0
    product c := F.embP ((at' n).1 c), mask := F.embP (at' κ).2.1, cells c := F.embE ((at' κ).2.2 c)
    gamma c := F.rings.pointOf C'.1 j .mask (s.named.gamma c) (F.embP (cross key.2.1 key.2.1 c)) }
/-- The message of a signer. -/
def send (key : Key) (s : F.Front) (m : More F) (r : MoulinCores.Request p) (j : p.Party) (l : Label F.rings) : Code F C C' l.Msg := do
  let a := l.attempt; let n := r.nonce a.2
  let h : Held F ← extra (.signer j a n l.kit)
  after (First.ownSend panel C C'.1 ((desk s m).crew r l) (named C C' s m r a n l.kit) (fun i => F.embQ (key.2.2 i)) h.points h.masks h.noise n j l)
/-- One move, on the public memory `s`. -/
def act (key : Key) (s : F.Front) : (x : First.Turn F (F.setting C C').Adv) → Mem F → Code F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Mem F)
  | .hash z, m => (·, m) <$> after (Wire.First.look (.hash z))
  | .key d, m => if s.desk.book.keyed then pure (s.desk.book.key, m) else do
      let k := tagKey C'.1 d.named.tagKey (← after (Wire.First.look .tagKeys))
      let r ← batch (.key d.named.holds d.short)
      extra (.tags k d)
      pure (r, { m with more := { m.more with key := d.named } })
  | .draw j, m => (·, m) <$> batch (.draw j)
  | .fail j n, m => (·, m) <$> batch (.fail j n)
  | .engine z, m => (·, m) <$> batch (.engine z)
  | .start j x, m => if ∀ o, x = .inl o → Pooled s j o then
      (fun r => (r, if Option.isSome r then { m with more := m.more.start s j x } else m)) <$> batch (.start j x)
    else pure (none, m)
  | .collect j n named, m => match m.more.helping s j n with
    | some b => do
      match (← extra (.helper j n) : Option (Helped F)) with
      | some h => pure (True, { m with
          helped := update m.helped j (update (m.helped j) b (some h)), more := { m.more with taken := insert (j, b) m.more.taken } })
      | none => pure (False, m)
    | none => (fun r => (r, if r then { m with more := (s.runs j n).elim m.more (m.more.name · named) } else m)) <$> batch (.collect j n)
  | .deposit j y given, m => if h : ∃ c, Deposits panel C s m.more j y c then
      let m := { m with more := { m.more.name y.batch given with deposited := insert (j, y) m.more.deposited } }
      let u := lot (desk s m.more) y
      (fun d => (some d, m)) <$> after (ownGive panel C C'.1 h.choose (named C C' s m.more ⟨.kits, h.choose, 0, 0, fun _ _ => none⟩ 0 u.1 u.2)
        (helperPoints C' key s (m.helped j) j u.1 u.2) u.2 j y)
    else pure (none, m)
  | .answer a j e, m => match s.desk.book.releases a j, s.desk.book.requests[a.1]? with
    | some v, some r => if (a, j) ∈ m.more.answered then pure (none, m) else
      (fun x => (some x, { m with more := { m.more with answered := insert (a, j) m.more.answered } })) <$> send panel key s m.more r j (.answer a v e)
    | _, _ => pure (none, m)
  | .late x reply, m => let V := desk s m.more
    if Late x ∧ V.Admits N x then do
      let (r, Bk) : x.Reply × Book p ← extra (.book x)
      let (V', sends) := V.note (fun _ => {}) 0 Bk x r
      let s : F.Front := { s with desk := { s.desk with book := Bk, tested := V'.tested } }
      match sends.bind (fun u => (Bk.requests[u.2.attempt.1]?).map (u, ·)), testing Bk x r with
      | some ((j, l), req), _ => do
        let u ← send panel key s m.more req j l
        let kept := match l, u with | .stage a .., u => update m.kept a (update (m.kept a) j (u.2.2 j)) | _, _ => m.kept
        pure ((r, some ⟨l, l.shown j u⟩, False), { m with kept })
      | none, some (a, j, v) => do
        let k := tagKey C'.1 m.more.key.tagKey (← after (Wire.First.look .tagKeys)) j
        let h : Held F ← extra (.signer j a 0 0)
        let ok := reply + m.kept a j + replies h.shown a.2 j = tagOf k (fun y => F.rings.upTop (F.rings.digitsOf h.lead v.top y))
          fun i => F.embQ (v.low i - moved h.shown a.2 i)
        pure ((r, none, ok), { m with more := { m.more with checked := if ok then insert (a, j) m.more.checked else m.more.checked } })
      | none, none => pure ((r, none, False), m)
    else pure ((Wire.Call.refuse x, none, False), m)
/-- One move: the client asks whether the right side is fine, reads the public memory and acts. -/
def client (key : Key) : (x : I F C C') → Mem F → Code F C C' (IV F C C' x × Mem F)
  | .inl z, m => (·, m) <$> hashC z
  | .inr x, m => do
    let ok : Prop ← extra .fine
    act panel N key (← extra .front) x { m with lost := m.lost ∨ ¬ ok }
/-- The client with the last test, as a caller of the batches. The tag keys `k` are drawn. -/
def caller (P : First.RunPlayer F C C' (Bytes × Sig)) (key : Key) (k : p.Party → F.Weights) : Prog (Core.Q F C C') (Core.QV F C C') Prop :=
  Prod.fst <$> (do
    let r ← P.serve (client panel N key) {}
    let u : Option Public × List Bytes ← core (.inl (.inr ()))
    let ok : Prop ← extra .fine
    pure ((← accepts hashC 55 key.pub.pk r.1.1 r.1.2) ∧ ((u.1 ≠ none ∧ r.1.1 ∉ u.2) ∧ ¬ r.2.lost) ∧ ok) : Code F C C' Prop).serve
      (keeps Wire.First.Table.law) (update (fun _ => none) .tagKeys (some k))
/-- The code of a service. -/
def service {σ : Type} (k : (x : F.Turn (F.setting C C').Adv) → σ → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × σ)) (book : σ → Book p)
    (e : (x : Extra F) → σ → O F C C' (x.Reply × σ)) : (x : Core.Q F C C' ⊕ Wire.First.Table F.rings) → σ →
      W F C C' (Two (Core.QV F C C') Wire.First.Table.Val x × σ)
  | .inl (.inl (.inl (.inl z))), s => (·, s) <$> hashY z
  | .inl (.inl (.inl (.inr x))), s => up (k x s)
  | .inl (.inl (.inr _)), s => pure (((book s).key, (book s).signed), s)
  | .inl (.inr x), s => up (e x s)
  | .inr z, s => (·, s) <$> call (R := YV F C C') (.inr z)
/-- The client over a service. -/
def upon {σ : Type} (key : Key) (v : (x : Core.Q F C C' ⊕ Wire.First.Table F.rings) → σ → W F C C' (Two (Core.QV F C C') Wire.First.Table.Val x × σ))
    (x : I F C C') (s : Mem F × σ) : W F C C' (IV F C C' x × Mem F × σ) := (fun r => (r.1.1, r.1.2, r.2)) <$> (client panel N key x s.1).serve v s.2
def serviceL (key : Key) := service (left N X key) (·.1.desk.book) (extraL N key)
/-- The translator's own code, beside the tag keys. -/
def movesT (key : Key) (x : F.Turn (F.setting C C').Adv) (u : Core.Right F C C') : O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Core.Right F C C') :=
  (fun r => (r.1, r.2, u.2)) <$> served N key (Copy.move N X) x u.1
def serviceT (key : Key) := service (movesT N X key) (·.1.2.1.book) (extraT N key)
abbrev codeB (key : Key) := upon panel N key (serviceL N X key)
abbrev codeC (key : Key) := upon panel N key (serviceT N X key)

/-! ## The translator over the game of the first kind -/
variable [E : FirstDraws]
/-- The game answers the translator. -/
def serveE (key : Key) (c : First.Relay F C C' α) (g : Wire.First.State F.rings) : W F C C' (α × Wire.First.State F.rings) :=
  c.serve (fun
    | .inl (.inl z), g => (·, g) <$> hashY z
    | .inl (.inr x), g => onFirst (E.move panel C C'.1 N key x g)
    | .inr z, g => (·, g) <$> call (R := YV F C C') (.inl (.inl (.inl z)))) g
variable (F C C') in
abbrev G := First.Copy F C C' × Wire.First.State F.rings
def codeE (key : Key) : (x : I F C C') → G F C C' → W F C C' (IV F C C' x × G F C C')
  | .inl z, s => (·, s) <$> hashY z
  | .inr x, s => (fun r => (r.1.1, r.1.2, r.2)) <$> serveE panel N key (First.Copy.move panel N X x s.1) s.2
def startG : G F C C' := ({ base := firstRight.1 }, {})
end Client
open Client

/-- The honest parties are the client over the left service. -/
def ClientLeft : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f)
  (X : F.Rules C C') (N : Counts) (key : Key) (P : First.RunPlayer F C C' (Bytes × Sig)) t k, Given X →
  wins P key (codeA panel N X key) (fun s => Won s.1.base.desk.book) ({}, first t) (tables k) ≤
    wins P key (codeB panel N X key) (fun s msg => Won s.2.1.desk.book msg ∧ ¬ s.1.lost) ({}, {}, first t) (tables k)
/-- The client over the translator's service is the translator over the game. -/
def ClientRight [FirstDraws] : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f)
  (X : F.Rules C C') (N : Counts) (key : Key) (P : First.RunPlayer F C C' (Bytes × Sig)) k ε, Given X → F.tagged → (∀ c, panel c ⊆ F.preparers c) →
  Wire.First.Ok F.rings panel ε →
  wins P key (codeC panel N X key) (fun s msg => (Won s.2.1.2.1.book msg ∧ ¬ s.1.lost) ∧ Fine s.2.1.1 s.2.1.2.1) ({}, startR.1) (tables k) ≤
    wins P key (codeE panel N X key) (fun s => Won s.2.desk.book) startG (tables k)

end MoulinCores.Run
