import SeedEngine.Proof.Game.Spread
import SeedEngine.Proof.Game.ClashTools
/-! The invariant of the middle game off clashes, and the real state behind a middle state. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable (G) in
/-- The history of a run: its name, its newest state in the protocol, the number of rounds that it has sent (Verdict is round
`last + 1`), and its entries. -/
structure Past where
  x : G.Name
  L : G.Live
  sent : ℕ
  entry : ℕ → Option G.Entry

variable (G) in
structure Ghost where
  hist : G.H → ℕ → Option (Past G)
  mem : G.H → G.Dg → (s : G.S) → G.Out s → Option (G.Held s)

abbrev Past.P (h : Past G) : G.Program := h.L.req.prog
abbrev Past.v (h : Past G) : G.View := h.L.view
abbrev Past.rid (h : Past G) : G.Dg := h.L.view.rid
/-- The run as it stood when it sent round `r`. -/
def Past.on (h : Past G) (r : ℕ) : G.Live := { h.L with view := h.v.upto (r - 1) }
/-- The digest under which it sent round `r`. -/
def Past.label (h : Past G) (r : ℕ) : G.Dg := (h.v.upto (r - 1)).now

def copy (L : G.Live) : G.Copy := ⟨L.req, L.view, L.sent, L.got⟩

/-- The logged message, or zero. -/
def msg (s : G.Sim) (r : ℕ) (g : G.Dg) (j : G.H) : G.Msg := (s.sent r g j).getD 0

/-- The logged value before its cut. -/
def uncut (P : G.Program) (B : G.Record) (m : G.Msg) (j : G.H) : G.Msg
  | .prog p => if P.IsSum (.prog p) then ((B.terms p j).map Prod.snd).getD 0 else m (.prog p)
  | y => m y

/-- The shown terms of `j` at the sum places of round `r`. -/
def termsAt (P : G.Program) (B : G.Record) (j : G.H) (r : ℕ) : G.Replies := fun p =>
  if P.IsSum (.prog p) ∧ P.round p = r ∧ j ∈ P.senders (.prog p) then ((B.terms p j).map Prod.snd).getD 0 else 0

/-- The coins of the tree of `j` for its message `m` in round `r`. -/
def Coined (T : Tb G) (P : G.Program) (j : G.H) (r : ℕ) (g : G.Dg) (m : G.Msg) (z : ℕ → G.K.Λ) : Prop :=
  if r = P.tied + 4 ∧ j ∈ P.dealers then ∃ h, Grown T g j (m.part j) (parts (P.layers j)) h z else z = 0

/-- The preparer sends at the place, or the place is packed. -/
def Serves (P : G.Program) (j : G.H) (y : G.Spot) : Prop := j ∈ P.senders y ∨ P.Bundled y

/-- All honest senders of the place have sent under the label of round `when y` of this run, and more than `n_h - κ` preparers
if the place is packed. -/
def Done (s : G.Sim) (h : Past G) (y : G.Spot) : Prop :=
  h.P.owner y = none ∧ (∀ l ∈ h.P.senders y \ G.corrupt, (s.sent (h.P.when y) (h.label (h.P.when y)) l).isSome) ∧
    (h.P.Bundled y → #(h.P.preparers \ G.corrupt) <
      #(h.P.earlier (s.sent (h.P.when y) (h.label (h.P.when y)))) + Fintype.card G.σ)

/-- What a holder has of the outputs of a batch, from values and the points `ys` of `C⁺`. -/
def heldOf (P : G.Program) (rid : G.Dg) (W : G.Hand) (e : G.Replies) (ys : G.Outs) (i : G.H) :
    (s : G.S) → G.Out s → Option (G.Held s) := fun s o => (P.out s o).map fun u =>
  let v := P.wire u.wire none W e
  ⟨u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩, (G.kind s).pts.fill ((G.kind s).slot u.wire.slot) G.plus.1 v (ys s o) i,
    if i ∈ u.knows then some v else none⟩

/-- Facts on the tape, the known streams and the salts. -/
structure Base (X : G.Profile) (m : Mid G) (Γ : Ghost G) : Prop where
  good : ¬ m.2.2.bad
  fit : m.2.2.Fit X
  fair : ¬ m.2.1.foul
  known : m.2.1.F.known = m.1.known.map (fun k P => (k P).src) ∧ m.2.1.kside = m.1.known.map fun k P => (k P).side
  marked : m.2.2.marked = m.1.known.map fun _ => m.2.1.streams
  salt : ∀ i a, m.2.1.F.salt i = some a → i ∉ G.corrupt ∧ m.1.known.isSome ∧ a ∈ m.2.2.salts ∧
    (∀ x, m.2.2.early x → a ∉ holds X (.name x)) ∧ Γ.hist i (m.2.1.F.count i) = none ∧
    ∀ n h, Γ.hist i n = some h → h.L.req.salt i ≠ a
  once : ∀ i n n' h h', Γ.hist i n = some h → Γ.hist i n' = some h' → h.L.req.salt i = h'.L.req.salt i → n = n'
  store : ∀ s l v y, m.2.1.F.store s l = some (v, y) →
    v ∈ (G.kind s).W ∧ (G.kind s).pts.Shares ((G.kind s).slot (G.lasSlot s l)) Set.univ G.f y v
  stood : ∀ i s l w, m.2.1.F.stood i s l = some w → m.2.1.F.store s l = some w ∧ ∀ a x, m.2.1.F.salt i = some a →
    m.2.2.tab (.name x) = none ∨ a ∈ holds X (.name x) → m.2.2.las x s l = w.1

/-- Facts on one run, with the record `B` and the track `T` of its name. -/
structure RunOk (X : G.Profile) (m : Mid G) (pend : Option (G.H × ℕ)) (i : G.H) (n : ℕ) (h : Past G) (B : G.Record)
    (T : G.Track) : Prop where
  honest : i ∉ G.corrupt ∧ m.1.known.isSome ∧ i ∈ h.P.targets ∧ h.P.allowed i h.L.priv
  name : X.parse h.x = some h.L.req ∧ m.2.2.tab (.name h.x) = some h.rid ∧ ¬ m.2.2.early h.x
  salt : h.L.req.salt i ∈ m.2.2.salts ∧ n ≤ m.2.1.F.count i
  leads : Leads X m.2.2.tab h.P h.rid h.v
  clear : i ∈ h.P.preparers → Clear h.P h.v.seen
  tests : ∀ r, 1 ≤ r → r ≤ h.v.len → r ≤ h.P.depth → h.P.test r (h.P.pub (h.P.replies (h.v.upto r).seen))
  record : B.x = h.x ∧ B.req = h.L.req ∧ B.priv i = some h.L.priv ∧ (T.macs i).isSome
  count : if pend = some (i, n) then h.sent = h.v.len ∧ (∃ f, m.2.1.F.entry i n = some f ∧
      h.entry (h.sent + 1) = some (f (h.P.early i (Program.held i (m.2.1.F.streams h.P h.rid))))) ∧ ∃ c, m.1.runs i n = .live c
    else (h.sent = 0 ∧ h.v.len = 0) ∨ h.sent = h.v.len + 1
  joined : h.sent ≠ 0 ∨ pend = some (i, n) → B.Joined
  entries : ∀ r, 1 ≤ r → r ≤ h.sent → (h.entry r).isSome
  state : match m.1.runs i n with
    | .unused => False
    | .joining c => c = copy h.L ∧ h.sent = 0 ∧ m.2.1.F.stand i n = .joined h.rid
    | .live c => c = copy h.L ∧ (h.sent ≠ 0 ∨ pend = some (i, n)) ∧
        m.2.1.F.stand i n = .going h.rid (if i ∈ h.P.preparers then min h.sent (h.P.depth + 1) + 1 else 1)
    | .over => m.2.1.F.stand i n = .over ∨ ∃ out, m.2.1.F.stand i n = .passed out ∧ B.first.isSome
  went : ∀ y, m.2.1.F.went i n = some y → y = (h.P, h.rid)
  car : ∀ s c, h.L.car s c = ((h.P.reads s c).map fun a =>
      (G.kind s).pts.fill ((G.kind s).slot a.slot) G.plus.1 (B.car s c) (T.car · s c) i).getD 0 ∧
    h.L.vals s c = if i ∈ h.P.knows s c then some (B.car s c) else none
  las : ∀ s l, h.P.needs s l → ∃ y, m.2.1.F.store s l = some (B.las s l, y) ∧ h.L.las s l = y i ∧ m.2.2.las h.x s l = B.las s l
  last : h.L.sent = if i ∈ h.P.preparers ∧ 1 ≤ h.sent then msg m.1 (min h.sent h.P.last) (h.label (min h.sent h.P.last)) i else 0
  stands : ∀ y, h.P.owner y = some i → h.P.when y ≠ 0 → h.P.when y ≤ h.v.len →
    h.P.reply h.v.seen y = msg m.1 (h.P.when y) (h.label (h.P.when y)) i y
  given : i ∈ h.P.preparers → ∀ r, 1 ≤ r → r ≤ h.sent → r ≤ h.P.depth + 1 →
    B.given i r = some (h.P.replies (h.on r).view.seen)
  terms : i ∈ h.P.preparers → ∀ p, h.P.IsSum (.prog p) → i ∈ h.P.senders (.prog p) →
    if h.P.round p ≤ h.sent then ∃ y d, h.entry (h.P.round p) = some y ∧ B.terms p i = some (h.P.privately i
        (h.P.own i (m.2.1.world h.rid B).toHand h.L.priv) (h.P.replies (h.on (h.P.round p)).view.seen) y p, d) ∧
      msg m.1 (h.P.round p) (h.label (h.P.round p)) i (.prog p) = h.P.cut (.prog p) d
    else B.terms p i = none
  zero : i ∈ h.P.preparers → ∀ r y, 1 ≤ r → r ≤ h.sent → r ≤ h.P.last →
    ¬ (h.P.when y = r ∧ (h.P.owner y = some i ∨ i ∈ h.P.senders y)) → msg m.1 r (h.label r) i y = 0
  lists : i ∈ h.P.preparers → ∀ r, 1 ≤ r → r ≤ h.sent → r ≤ h.P.last → ∃ z,
    Coined m.2.2.tab h.P i r (h.label r) (msg m.1 r (h.label r) i) z ∧ ∀ y, h.P.when y = r → h.P.owner y = some i →
      msg m.1 r (h.label r) i y = h.P.listed (m.2.1.world h.rid B) h.L.priv (h.on r).view.seen (termsAt h.P B i r) z y ∧
      (h.P.Recorded y → T.record y = some (msg m.1 r (h.label r) i y))
  own : ∀ p b, h.P.owner (.prog p) = some i → B.own p = some b →
    h.P.round p ≤ h.sent ∧ b = msg m.1 (h.P.round p) (h.label (h.P.round p)) i (.prog p)
  done : i ∈ h.P.preparers → ∀ y, h.P.when y ≠ 0 → h.P.when y ≤ h.sent → Serves h.P i y → Done m.1 h y →
    let u := (h.on (h.P.when y)).view
    let τ := h.P.term none (m.2.1.world h.rid B) u.seen y
    (h.P.Recorded y → T.record y = some τ) ∧
    (Hidden h.P y → (∀ p, y = .prog p → T.spoil = none ∨ h.P.Loose p) → (∃ v z, m.2.1.log h.rid y = some (v, z, τ) ∧
      (v = u.seen ∨ ∃ p, y = .prog p ∧ h.P.Formed p))) ∧
    (h.P.IsSum y → ∑ l ∈ h.P.senders y \ G.corrupt, uncut h.P B (msg m.1 (h.P.when y) u.now l) l y =
      τ + h.P.offset T (m.1.table h.P) (fun j => if j ∈ G.corrupt then m.2.1.F.store.at (some j) else 0) u y +
        match y with
        | .prog p => ∑ l ∈ h.P.senders (.prog p) \ G.corrupt, ((B.terms p l).map Prod.fst).getD 0
        | _ => 0)
  main : i ∈ h.P.preparers → min h.v.len h.P.span ≤ T.stage ∧ (¬ T.doomed → h.v = T.main.upto h.v.len ∧ h.v.len ≤ T.main.len)
  first : B.first.isSome → i ∈ h.P.preparers → h.sent = h.P.last + 1

/-- The place has been sent by its owner or has completed. -/
def Closed (m : Mid G) (Γ : Ghost G) (rid : G.Dg) (y : G.Spot) : Prop :=
  ∃ j n h, Γ.hist j n = some h ∧ h.rid = rid ∧ j ∈ h.P.preparers ∧ h.P.when y ≠ 0 ∧ h.P.when y ≤ h.sent ∧
    (h.P.owner y = some j ∨ (Serves h.P j y ∧ Done m.1 h y))

/-- Facts on one name. -/
structure NameOk (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (Γ : Ghost G) (rid : G.Dg) (B : G.Record)
    (T : G.Track) : Prop where
  carries : Carries X m.2.2.tab m.2.1.streams B.x B.req rid B.car
  values : B.req.prog.Values (m.2.1.world rid B).toHand
  started : ∀ j, ((B.priv j).isSome ↔ ∃ n h, Γ.hist j n = some h ∧ h.rid = rid) ∧ ((T.macs j).isSome ↔ (B.priv j).isSome)
  one : ∃ j x, B.priv j = some x
  quiet : ∀ p j, (B.terms p j).isSome → (B.priv j).isSome ∧ j ∈ B.req.prog.preparers ∧ j ∈ B.req.prog.senders (.prog p) ∧
    B.req.prog.IsSum (.prog p)
  owned : ∀ p, (B.own p).isSome → B.req.prog.Given (.prog p) ∧ ∃ j, B.req.prog.owner (.prog p) = some j ∧ (B.priv j).isSome
  track : (∀ l s c, B.req.prog.reads s c = none → T.car l s c = 0) ∧
    T.vals = B.req.prog.open' (m.2.1.world rid B).vals
  source : ∀ s c, (B.req.prog.reads s c).isSome → (∃ o a, m.2.1.F.made (B.req.source s c).1 = some o ∧
      o s (B.req.source s c).2 = some (a, B.car s c)) ∧
    ∀ l ∈ G.plus.1, T.car l s c = (m.1.made (B.req.source s c).1 s (B.req.source s c).2).1 l
  pin : m.2.1.pin rid = some ((M B.req.prog).rest (m.2.1.F.streams B.req.prog rid))
  stage : T.stage = B.stage ∧ T.named = B.named ∧ B.stage ≤ B.req.prog.span ∧
    (∀ p, B.stage < B.req.prog.round p ∨ B.req.prog.round p = 0 ∨ (B.req.prog.target p).isSome → B.named p = 0) ∧
    (B.stage = 0 ∨ ∃ j n h, Γ.hist j n = some h ∧ h.rid = rid ∧ j ∈ h.P.preparers ∧ B.stage ≤ h.v.len)
  main : T.main = ⟨rid, []⟩ ∨ ∃ j n h, Γ.hist j n = some h ∧ h.rid = rid ∧ j ∈ h.P.preparers ∧ T.main = h.v.upto T.main.len ∧
    T.main.len ≤ h.v.len
  calm : ¬ T.doomed → B.stage = min T.main.len B.req.prog.span ∧
    (∀ p, B.req.prog.round p ≤ B.stage → B.named p = B.req.prog.replies T.main.seen p) ∧
    (∀ p, (m.2.1.log rid (.prog p)).isSome → B.req.prog.Loose p ∨ B.req.prog.Opens p .covered → m.2.1.asked rid p) ∧
    (¬ B.req.prog.Sealed → ∀ p, B.req.prog.Formed p → B.req.prog.round p ≤ T.main.len →
      T.record (.prog p) = some (B.req.prog.replies T.main.seen p))
  doom : T.doomed → (∃ j n h r, Γ.hist j n = some h ∧ h.rid = rid ∧ j ∈ h.P.preparers ∧ r ≤ h.v.len ∧ r ≤ T.main.len ∧
      h.v.upto r ≠ T.main.upto r) ∨
    ∃ p, B.req.prog.Formed p ∧ B.req.prog.round p ≤ T.main.len ∧ ∀ x, B.req.prog.replies T.main.seen p ≠
      B.req.prog.truth (m.2.1.world rid B).toHand (B.privs x) (B.req.prog.replies T.main.seen) p
  spoil : match T.spoil with
    | none => ¬ B.spoiled ∧ m.2.1.opened rid = none ∧ (T.doomed → B.req.prog.Sealed)
    | some W => B.spoiled ∧ T.doomed ∧ ¬ B.req.prog.Sealed ∧ B.Joined ∧ (∃ x, W.2 = B.privs x) ∧
        ∃ a, m.2.1.opened rid = some a ∧ W.1 = { handAt m.2.1 rid B a with las := 0 } ∧ worlds M true m.2.1 rid (fun _ => True) a
  recorded : ∀ y b, T.record y = some b → B.req.prog.Recorded y ∧ (Closed m Γ rid y ∨
    ∃ p, y = .prog p ∧ ¬ B.req.prog.Sealed ∧ B.req.prog.Formed p ∧ B.req.prog.round p ≤ T.main.len)
  truths : T.spoil = none → ¬ B.req.prog.Sealed → ∀ p b x, T.record (.prog p) = some b → ¬ B.req.prog.Loose p →
    B.req.prog.round p ≤ T.main.len + 1 ∧
      b = B.req.prog.truth (m.2.1.world rid B).toHand (B.privs x) (B.req.prog.replies T.main.seen) p
  logged : ∀ y l, m.2.1.log rid y = some l → Hidden B.req.prog y ∧ (T.record y).isSome
  matched : T.spoil = none → ∀ p b, B.req.prog.Matched p → T.record (.prog p) = some b →
    ∃ v z, m.2.1.log rid (.prog p) = some (v, z, b) ∧ (¬ T.doomed ∨ ¬ B.req.prog.Sealed →
      B.req.prog.before (B.req.prog.round p) (B.req.prog.replies v) =
        B.req.prog.before (B.req.prog.round p) (B.req.prog.replies T.main.seen))
  first : ∀ g ys, B.first = some (g, ys) → ∃ v : G.View, v.rid = rid ∧ Leads X m.2.2.tab B.req.prog rid v ∧
    v.len = B.req.prog.last ∧ v.now = g ∧ B.Joined ∧ ¬ T.doomed ∧ (∃ i n h out, Γ.hist i n = some h ∧ h.rid = rid ∧
      m.1.runs i n = .over ∧ m.2.1.F.stand i n = .passed out) ∧
    (∀ s o u l, B.req.prog.out s o = some u → l ∈ G.plus.1 → ys s o l =
      B.req.prog.wire u.wire (some l) (T.world (m.1.table B.req.prog) rid 0 l).toHand (B.req.prog.replies v.seen)) ∧
    m.2.1.F.made g = some (fun s o => (B.req.prog.out s o).map fun u => (u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩,
      B.req.prog.wire u.wire none (m.2.1.world rid B).toHand (B.req.prog.replies v.seen))) ∧
    (∀ s o u, B.req.prog.out s o = some u → (∀ l ∈ G.plus.1, (m.1.made g s o).1 l = ys s o l) ∧
      (m.1.made g s o).2 = if ∃ l ∈ G.plus.1, l ∈ u.knows then
        some (B.req.prog.wire u.wire none (m.2.1.world rid B).toHand (B.req.prog.replies v.seen)) else none) ∧
    ∀ i, m.2.1.F.holds i g → Γ.mem i g = heldOf B.req.prog rid (m.2.1.world rid B).toHand (B.req.prog.replies v.seen) ys i
  peak : ∀ g ys, B.first = some (g, ys) → T.main.now = g
  unborn : ∀ j, B.given j 0 = none

/-- The invariant. The run `pend`, if there is one, has taken a reply and has not yet sent. -/
structure Inv (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (Γ : Ghost G) (pend : Option (G.H × ℕ)) : Prop where
  base : Base X m Γ
  run : ∀ i n h, Γ.hist i n = some h → ∃ B T, m.2.1.F.records h.rid = some B ∧ m.1.tracks h.rid = some T ∧
    RunOk X m pend i n h B T
  idle : ∀ i n, Γ.hist i n = none → m.1.runs i n = .unused ∧ m.2.1.F.stand i n = .idle ∧ m.2.1.F.went i n = none ∧
    pend ≠ some (i, n)
  name : ∀ rid B, m.2.1.F.records rid = some B → ∃ T, m.1.tracks rid = some T ∧ NameOk X M m Γ rid B T
  blank : ∀ rid, m.2.1.F.records rid = none → m.1.tracks rid = none ∧ (∀ y, m.2.1.log rid y = none) ∧
    m.2.1.pin rid = none ∧ m.2.1.opened rid = none
  sent : ∀ r g j, (m.1.sent r g j).isSome ↔ ∃ n h, Γ.hist j n = some h ∧ j ∈ h.P.preparers ∧ 1 ≤ r ∧ r ≤ h.sent ∧
    r ≤ h.P.last ∧ g = h.label r
  told : ∀ g j, (m.1.told g j).isSome ↔ ∃ n h, Γ.hist j n = some h ∧ j ∈ h.P.preparers ∧ h.sent = h.P.last + 1 ∧ g = h.v.now
  made : ∀ g, (m.2.1.F.made g).isSome → ∃ rid B ys, m.2.1.F.records rid = some B ∧ B.first = some (g, ys)
  holds : ∀ i g, if m.2.1.F.holds i g then (m.2.1.F.made g).isSome else Γ.mem i g = fun _ _ => none

/-! ## The real state -/

/-- The table with the hidden streams of `V` and all else from `u`. -/
def glue (V : Vault G) (u : G.Table) : G.Table :=
  { u with src := fun n => pick (V.F.hid n) (u.src n), side := fun n => pick (V.side n) (u.side n) }

/-- The streams that honest parties read in a run of the program. -/
def tbl (m : Mid G) (u : G.Table) (P : G.Program) : G.Table :=
  (glue m.2.1 u).mix (m.1.known.getD (fun _ => glue m.2.1 u) P)

def realRun (m : Mid G) (Γ : Ghost G) (i : G.H) (n : ℕ) : G.Run :=
  match m.1.runs i n, Γ.hist i n with
  | .joining _, some h => .joining h.L
  | .live _, some h => .live h.L
  | .over, some h => match m.2.1.F.stand i n with | .passed out => .passed h.rid out | _ => .stopped
  | _, _ => .unused

/-- The real state behind a middle state, for the links of `u`. -/
def realOf (m : Mid G) (Γ : Ghost G) (u : G.Table) : G.Real × Tape G :=
  (⟨glue m.2.1 u, m.1.known, m.2.1.F.store, m.2.1.F.count, m.2.1.F.salt, realRun m Γ, m.2.1.F.went, Γ.mem, m.2.1.F.stood⟩,
    m.2.2)

/-- The logged MACs, padded terms and messages of Verdict are those of the protocol on the links of `u`. -/
def Matches (X : G.Profile) (m : Mid G) (Γ : Ghost G) (u : G.Table) : Prop := ∀ i n h, Γ.hist i n = some h →
  (∀ T a, m.1.tracks h.rid = some T → T.macs i = some a →
    a = fun w => if w ∈ h.P.targets ∧ w ≠ i then (tbl m u h.P).join h.rid i w else 0) ∧
  (i ∈ h.P.preparers → ∀ B, m.2.1.F.records h.rid = some B → ∀ y e, h.P.when y ≠ 0 → h.P.when y ≤ h.sent → i ∈ h.P.senders y →
    h.entry (h.P.when y) = some e →
      uncut h.P B (msg m.1 (h.P.when y) (h.label (h.P.when y)) i) i y = (h.on (h.P.when y)).padded (tbl m u h.P) i e y) ∧
  (i ∈ h.P.preparers → h.sent = h.P.last + 1 →
    m.1.told h.v.now i = some fun w => if w ∈ h.P.targets ∧ w ≠ i then h.L.toward X (tbl m u h.P) w i else 0)

/-- The links given the logs. -/
def post (X : G.Profile) (m : Mid G) (Γ : Ghost G) : PMF G.Table := given (unif G.Table) (Matches X m Γ)

/-- The invariant with links that match. -/
def Backed (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (Γ : Ghost G) (pend : Option (G.H × ℕ)) : Prop :=
  Inv X M m Γ pend ∧ ∃ u, Matches X m Γ u

/-- The host of the protocol on the tape. -/
def realHost (X : G.Profile) : (c : G.Call) → G.Real × Tape G → PMF (Call.Ans G c × G.Real × Tape G) :=
  under (tape X) (engine₀ X)

end SeedEngine.Proof.Game
