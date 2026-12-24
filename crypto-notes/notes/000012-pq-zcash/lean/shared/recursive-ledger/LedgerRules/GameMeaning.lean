import LedgerRules.GameJoint
import LedgerRules.LeakEquivalence
/-! What it means that a design meets a game. -/
namespace LedgerRules

def StrictTotal (lt : W → W → Bool) : Prop :=
  (∀ a, lt a a = false) ∧ (∀ a b c, lt a b = true → lt b c = true → lt a c = true) ∧ ∀ a b, a = b ∨ lt a b = true ∨ lt b a = true
/-- Wire forms hide nothing. -/
def Wire (c : Core W) : Prop :=
  let inj {α : Type} (f : α → Doc W) := ∀ a b, f a = f b → a = b
  inj c.docNote ∧ inj c.docTx ∧ inj c.docPack ∧ inj c.docBlk ∧ inj c.docSt ∧ inj c.docFact ∧ inj c.docPK ∧ inj c.docPlan ∧
  inj c.docSReq ∧ inj c.docPart ∧ inj c.docDisk ∧ inj c.docWit ∧ inj c.docOp ∧ ∀ ch a b co, c.docAsk a = c.docAsk b → c.serve ch a co = c.serve ch b co

/-- On free terms, against every coalition that writes only what it can derive. -/
def Meets (D : Design) (mde : Mode) (g : Game) : Prop :=
  ∀ lt accts roles (ms : List (Move (D Term (symOps lt)))) w, StrictTotal lt →
    run (symEnv accts roles lt) (World.start _) ms = some w → winJ mde (D Term (symOps lt)).pays (symEnv accts roles lt) w g = false

inductive Call (W : Type) | h (tag : Nat) (xs : List W)
def Call.eval (o : Ops W) : Call W → W | .h t xs => o.H t xs
def Call.same : Call W → Call W → Prop
  | .h t xs, .h u ys => t = u ∧ xs = ys
/-- two listed calls collide, or one hits an integer of size below z (z = 1: a preimage of 0) -/
def Break (o : Ops W) (z : Nat) (cs : List (Call W)) : Prop :=
  (∃ a ∈ cs, ∃ b ∈ cs, ¬ a.same b ∧ a.eval o = b.eval o) ∨ ∃ a ∈ cs, ∃ k : Int, k.natAbs < z ∧ a.eval o = o.num k
abbrev Finder (D : Design) := (W : Type) → [DecidableEq W] → (o : Ops W) → Env W → List (Move (D W o)) → List (Call W)
/-- For every word type and hash, against a coalition that may write any word: no win, or a break among the listed calls. calls must be a compiled program that does no search: it lists calls the run evaluates (a premise outside Lean); integers in [lo, hi) have distinct words; z ≤ 2^64 is asked in Passes. -/
def MeetsAll (D : Design) (mde : Mode) (g : Game) (lo hi : Int) (z : Nat)
    (calls : Finder D) : Prop :=
  ∀ (W : Type) [DecidableEq W] (o : Ops W) (E : Env W), (∀ k x, E.knows k x = true) → E.lt = o.lt → (E.pub = fun x => o.H 0 [x]) → StrictTotal o.lt →
    (∀ a ∈ E.accts, ∀ b ∈ E.accts, E.seed a.1 = E.seed b.1 → a.1 = b.1) → (∀ a ∈ E.accts, (a.2 : Int) < hi) →
    (∀ t i j, i < 2 ^ 32 → j < 2 ^ 32 → E.coin t i = E.coin t j → i = j) →
    (∀ a b : Int, lo ≤ a → a < hi → lo ≤ b → b < hi → o.num a = o.num b → a = b) →
    ∀ ms w, run E (World.start (D W o)) ms = some w → winJ mde (D W o).pays E w g = true → Break o z (calls W o E ms)

variable {W : Type} [DecidableEq W] {c : Core W}
def docSteps (st : Steps c) : Doc W := .list (st.map fun
  | .own f x => .tup 0 [c.docFact f, c.docWit x] | .via op ps => .tup 1 (c.docOp op :: ps.map c.docFact))
/-- what the coalition writes in a move; nil for the moves of honest parties -/
def Move.input : Move c → Doc W
  | .plan _ _ _ q _ => .list ((q.outs.map (·.1) ++ [q.chg]).filterMap fun | .word x => some (.w x) | _ => none)
  | .join _ _ hos _ => .list (hos.map c.docPart)
  | .pressX p s => .tup 1 [.n p, c.docSReq s]
  | .answer t _ _ st fs => .tup 2 [.n t, docSteps st, .list (fs.map c.docFact)]
  | .forge tip b st => .tup 3 [.n tip, c.docBlk b, docSteps st]
  | .offer k st => .tup 4 [c.docPack k, docSteps st]
  | .deliver _ m tip => .tup 5 [.n tip, c.docNote m]
  | _ => .nil
/-- the environment's indices are in range, so that only what the coalition wrote can make the move fail -/
def Move.formed (E : Env W) (w : World c) : Move c → Bool
  | .plan p _ tip q tape => tip < w.nodes.length && tape ≤ w.t && q.coinOk c.joint p && E.accts.any (·.1 == p) && q.ins.all (·.1.1 == p) &&
      (q.chg :: q.outs.map (·.1)).all fun | .acct a => E.accts.contains a | _ => true
  | .join r hon hos order => r < w.plans.length && joinOk E w r hon hos.length order && w.ev.all fun | .join r' .. => r' != r | _ => true
  | .pressX p _ => E.accts.any (·.1 == p)
  | .answer t _ tip .. => (w.heard.lookup t).isSome && tip < w.nodes.length
  | .deliver a _ tip => E.accts.contains a && tip + 1 == w.nodes.length
  | .forge .. | .offer .. => true
  | m => (step E w m).isSome

/-- A recipe is a term in which seed i stands for the i-th word of the frame. -/
def Term.run (φ : List Term) : Term → Term
  | .seed i => φ.getD i (.num 0) | .coin .. => .num 0 | .cons a b => .cons (a.run φ) (b.run φ)
  | .h g a => .h g (a.run φ) | t => t
/-- Same shape, and no test of equality or order between computed words tells the two apart. -/
def OEq (lt0 lt1 : Term → Term → Bool) (d0 d1 : Doc Term) : Prop := d0.skel = d1.skel ∧ ∀ r s : Term, r.wf = true → s.wf = true →
  (r.run d0.words = s.run d0.words ↔ r.run d1.words = s.run d1.words) ∧
  lt0 (r.run d0.words) (s.run d0.words) = lt1 (r.run d1.words) (s.run d1.words)
def LeakEq (a b : Doc Nat) : Prop := Obs.Iso (a.toObs .word) (b.toObs .word)
/-- the move behind an event, without what core or coalition contributed -/
def Ev.req : Ev → Ev
  | .plan a b c d e f g h i j k l m _ => .plan a b c d e f g h i j k l m false
  | .join a b c d _ => .join a b c d false | .press a b _ => .press a b false
  | .prove a b c d e f g _ => .prove a b c d e f g false | .agg a b c d e _ => .agg a b c d e false
  | .ask a b c d e f _ => .ask a b c d e f false | .credit a b c _ => .credit a b c false
  | .block _ p _ vs _ hon _ => .block 0 (if hon then p else 0) 0 vs [] hon false
  | .deliver a _ t => .deliver a ⟨0, none, 0, 0, none, none, none⟩ t | .offer v _ => .offer v [] | e => e
def Move.disk : Move c → Nat
  | .plan _ d .. | .prove _ d .. | .ask _ _ d .. | .serve _ d _ | .answer _ d .. | .credit _ _ d _ => d | _ => 0
structure Play (D : Design) (accts : List Acct) (roles : List Role) where
  lt : Term → Term → Bool
  ord : StrictTotal lt
  ms : List (Move (D Term (symOps lt)))
  w : World (D Term (symOps lt))
  ok : run (symEnv accts roles lt) (World.start _) ms = some w
namespace Play
variable {D accts roles} (p : Play D accts roles)
/-- what the coalition wrote, as written, and what it saw, in wire order, but for the newest k entries -/
def seen (k : Nat) (more : List (Doc Term) := []) : Doc Term :=
  .cons (.list (p.ms.map Move.input ++ more)) (.list ((p.w.view.drop k).map (·.wire p.lt)))
def x : List Ev := p.w.ev.reverse
def act : List Ev × List Nat := (p.x.map Ev.req, p.ms.map Move.disk)
/-- every party has the same key indices; an account is paid by its name, not by a word of the coalition -/
def named : Bool := (accts.all fun a => accts.all fun b => accts.contains (a.1, b.2)) && p.ms.all fun
  | m@(.plan ..) => m.input.words.all fun x => (acctOf (D Term (symOps p.lt)) (symEnv accts roles p.lt) x).isNone | _ => true
def good (mde : Mode) (P : List Ev → Bool) : Bool := fair mde p.w && !taped p.w && p.named && P p.x
end Play
/-- If two plays look alike up to the last answer and leak the same, the second's requests have a play that looks
    like the first; and equal recipes are admissible in both or neither. -/
def PrivOn (D : Design) (mde : Mode) (P : List Ev → Bool) (L : Leak) : Prop := ∀ accts roles (p q : Play D accts roles),
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) →
  (OEq p.lt q.lt (p.seen 1) (q.seen 1) → ∃ q' : Play D accts roles, q'.act = q.act ∧ q'.good mde P = true ∧
    LeakEq (L roles p.x) (L roles q'.x) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0)) ∧
  ∀ m0 m1, (m0.input.words ++ m1.input.words).all Term.wf = true → m0.formed (symEnv accts roles p.lt) p.w = true →
    m1.formed (symEnv accts roles q.lt) q.w = true → OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input]) →
    (step (symEnv accts roles p.lt) p.w m0).isSome = (step (symEnv accts roles q.lt) q.w m1).isSome
/-- what the coalition can confirm by writing: seen versions once more (seeds shown since), head of a job's or empty plan, cap of a shown change -/
def again (x : List Ev) : List Ev := x ++ x.map fun
  | e@(.send ..) => e | .job r _ _ _ to => .part r to
  | .reveal (.note (.chg r _)) => if x.any (fun | .plan r' _ _ [] [] .. => r' == r | _ => false) then .part r [.chain] else .reveal (.note (.chg r 0))
  | _ => .nop
/-- the event without what was extracted; none: nothing is extracted -/
def Ev.blank : Ev → Option Ev
  | .block b p e vs _ hon ok => some (.block b p e vs [] hon (hon && ok)) | .offer v _ => some (.offer v []) | .deliver .. => some .nop
  | .join r h (k + 1) o _ => some (.join r h (k + 1) o true) | _ => none
/-- What is extracted from a block, pack, note or part adds nothing: the first clause of PrivOn with the last event blank in its premise
    (void if the matching move mines a named seed twice; a job goes to the coalition or to nobody). -/
def Extract (D : Design) (mde : Mode) (P : List Ev → Bool) (L : Leak) : Prop := ∀ accts roles (p q : Play D accts roles) a b,
  p.good mde P = true → q.good mde P = true →
  (p.x ++ q.x).all (fun | .job _ _ _ _ to => to.isEmpty || to.any roles.contains | _ => true) = true → p.w.ev.head?.bind Ev.blank = some a → q.w.ev.head?.bind Ev.blank = some b →
  LeakEq (L roles (again p.x.dropLast ++ [a])) (L roles (again q.x.dropLast ++ [b])) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ q' : Play D accts roles, q'.act = q.act ∧ q'.good .any P = true ∧ OEq p.lt q'.lt (p.seen 1) (q'.seen 1) ∧
    (fair mde q'.w = true → LeakEq (L roles p.x) (L roles q'.x) ∧ OEq p.lt q'.lt (p.seen 0) (q'.seen 0))
/-- A stolen disk is played as reveals of what it caches (game stateless). -/
def noDisk (x : List Ev) : Bool := x.all fun | .reveal (.disk ..) => false | _ => true
/-- The order of words that the coalition cannot yet compute decides nothing but the order in sets. -/
def Oblivious (D : Design) : Prop := ∀ accts roles (p q : Play D accts roles), p.good .fresh noDisk = true → p.act = q.act → p.seen 1 = q.seen 1 →
  OEq p.lt q.lt (p.seen 1) (q.seen 1) → p.x = q.x ∧ p.w.view.map (·.wire Term.lt) = q.w.view.map (·.wire Term.lt)
/-- The play runs again under any order that agrees on the words seen or written before the last answer and on a short list computed from them by hash recipes that depend on the shape alone -/
def Rerun (D : Design) (mde : Mode) (P : List Ev → Bool) : Prop := ∃ rd : Doc Unit → List Term,
  (∀ s, (rd s).length ≤ (s.size + 1) ^ 3 ∧ (rd s).all (fun r => r.wf && r.rank ≥ 6) = true) ∧ ∀ accts roles (p : Play D accts roles) lt, p.good mde P = true → StrictTotal lt →
  (let ws := (p.seen 1).words ++ (rd (p.seen 1).skel).map (·.run (p.seen 1).words); ∀ a ∈ ws, ∀ b ∈ ws, lt a b = p.lt a b) →
  ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.good mde P = true ∧ q.seen 1 = p.seen 1 ∧
    ∀ o, StrictTotal o → q.w.view.map (·.wire o) = p.w.view.map (·.wire o)
/-- the term frames that q's requests show under a view alike to p's, with q's own leak name for name (the coalition picked the same objects) -/
def Fr {D accts roles} (mde : Mode) (P : List Ev → Bool) (L : Leak) (p q : Play D accts roles) (d : Doc Term) : Prop :=
  ∃ r : Play D accts roles, r.act = q.act ∧ r.good mde P = true ∧ L roles r.x = L roles q.x ∧
    OEq p.lt r.lt (p.seen 0) (r.seen 0) ∧ r.seen 0 = d
/-- As many frames on either side. PrivOn and Oblivious give equal supports only. -/
def Count (D : Design) (mde : Mode) (P : List Ev → Bool) (L : Leak) : Prop := ∀ accts roles (p q : Play D accts roles),
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ f : Doc Term → Doc Term, (∀ d, Fr mde P L p p d → Fr mde P L p q (f d)) ∧
    ∀ d e, Fr mde P L p p d → Fr mde P L p p e → f d = f e → d = e
/-- Post needs no witness: where postF names a result and the premises hold, the result holds on their signatures. -/
def PostLaw (c : Core W) : Prop := ∀ op (a : Tab c) f, (∀ x ∈ a, (c.R x.1 x.2).isSome) → c.postF op (a.map (·.1)) = some f →
  ∃ x s, c.post op a = some (f, x) ∧ c.R f x = some s ∧ ∀ y ∈ s, ∃ z ∈ a, y ∈ (c.R z.1 z.2).getD []
def Priv (D : Design) (mde : Mode) (L : Leak) : Prop := PrivOn D mde noDisk L

/-- Declared constants in the admitted range. -/
def Params (c : Core W) : Bool := 1024 ≤ c.E && c.E ≤ 16384 && c.bound.1 ≤ 1024 && c.bound.2 ≤ 16 && 1 ≤ c.lag && c.lag + c.early ≤ c.E &&
  c.wait < c.E && c.kept ≤ 3 && c.keep.all (· ≥ 2) && c.maxActs ≥ 64 && c.maxMemo ≥ 64 &&
  c.maxValue ≥ 2100000000000000 && life c ≥ 2 ^ 24
/-- some run writes a disk (that Disk is the host's real cache is a premise outside Lean) -/
def HasDisk (D : Design) : Prop := ∃ accts roles, ∃ (ms : List (Move (D Term symOps))) (w : World (D Term symOps)) (p : Nat),
  run (symEnv accts roles) (World.start _) ms = some w ∧ (diskIds w p).length > 1
/-- What counts as met: Params and Meets; stateless also asks for a written disk, sync also for syncList. -/
def Met (D : Design) (mde : Mode) (g : Game) : Prop := Params (D Term symOps) = true ∧ Meets D mde g ∧
  match g with | .stateless => HasDisk D | .sync => Meets D mde .syncList | _ => True
/-- All conditions together. Wire is asked for every word type and hash, so a document cannot stand for its preimage.
    L on the runs adm (the allowed policies), L' on the wider class adm'. D and calls must compile. -/
def Passes (D : Design) (mde : Mode) (adm adm' : List Ev → Bool) (L L' : Leak) (lo hi : Int) (z : Nat) (calls : Game → Finder D) : Prop :=
  (∀ (W : Type) [DecidableEq W] (o : Ops W), Wire (D W o) ∧ Params (D W o) = true) ∧ (∀ lt, StrictTotal lt → PostLaw (D Term (symOps lt))) ∧
  (∀ g, g.soft = false → Meets D mde g) ∧ z ≤ 2 ^ 64 ∧ hi - lo ≤ 2 ^ 256 ∧ (∀ g, g.classI = true → MeetsAll D mde g lo hi z (calls g)) ∧
  Oblivious D ∧ PrivOn D mde adm L ∧ PrivOn D mde adm' L' ∧ Extract D mde adm L ∧ Extract D mde adm' L'

/-- The plain setting: one branch (that every honest step succeeds is asked in adm), fresh seeds and memos, each note is put in one plan,
    each plan is proved once at the tip; no delegate, co-payer or aggregator. allow: the other events permitted. -/
def plain (allow : Ev → Bool) (x : List Ev) : Bool :=
  let ins := x.flatMap fun | .plan _ _ _ i .. => i.map (·.2) | _ => []
  let ps := x.filterMap fun | .prove _ r .. => some r | _ => none
  let gs := x.filterMap fun | .deliver _ n _ => some n.cls | _ => none
  let cs := x.filterMap fun | .credit _ n .. => some n | _ => none
  let asked := x.filterMap fun | .ask _ _ _ n .. => some n | _ => none
  ((ins ++ cs ++ asked).all fun | .chg r f => x.any (fun | .prove _ r' f' .. => r' == r && f' == f | _ => false) | _ => true) &&
  (x.zipIdx.all fun | (.reveal (.note (.out r _)), k) => (x.take k).any (fun | .join r' .. => r' == r | _ => false) | _ => true) &&
  ins.eraseDups == ins && ps.eraseDups == ps && gs.eraseDups == gs && cs.eraseDups == cs && x.all fun
    | .plan r p _ _ o _ _ _ m _ e .. => (e.coin % 2 == 0 || coinOwner e.coin == p) && m == r && o.all (·.2.2 == 0)
    | .join _ h k .. => h.isEmpty && k == 0 | .press _ to _ => to.isEmpty
    | .prove _ _ _ tip an _ h _ => tip == an && h.isEmpty | .send .. => true | .credit .. => true | .nop => true
    | e@(.deliver _ n _) => allow e && n.src.isNone && n.clsRef == n.ref
    | e@(.block b par _ _ _ hon ok) => (!ok || b == par + 1) && (hon || allow e) | e => allow e
/-- Public shape: for each transaction shown, action count, public value, fee, memo length, outside effects, anchor,
    and key, value and shuffled position of outputs to keys of the coalition; for each note shown, where it sits, its value and its owner's name. -/
def shape : Leak := fun C x =>
  let C := Role.chain :: C
  let ord (r : Nat) : List Nat := (x.findSome? fun | .join r' _ _ o _ => if r == r' then some o else none | _ => none).getD []
  let hk (r i : Nat) : Doc Nat := .n ((x.findSome? fun | .plan r' _ _ _ _ _ _ _ _ _ _ h .. => if r == r' then h[i]? else none | _ => none).getD 0 : Nat)
  let plan (r : Nat) := x.findSome? fun | .plan r' _ _ i o pub cap chg _ len e .. => if r == r' then some (i, o, pub, cap, chg, len, e, ord r) else none | _ => none
  let key : Option Acct → Doc Nat | some a => .w (3 * ((a.1 + a.2) * (a.1 + a.2 + 1) + 2 * a.2) + 1) | none => .nil
  let pack (v : Nat) : Doc Nat := (x.findSome? fun
    | .prove v' r fee _ an .. => if v == v' then (plan r).map fun (i, o, pub, cap, chg, len, e, pm) => .list [.w (3 * r), .n (i.length + o.length), .n pub,
        .n fee, .n len, .n e.coin, .n e.till, .n an, .list ((o.zipIdx.filter (·.1.1.isNone)).map fun y => .list [hk r y.2, .n y.1.2.1, .n (pm.idxOf (i.length + y.2))]), if chg.isNone then .list [hk r o.length, .n cap] else .nil] else none
    | _ => none).getD (.w (3 * v + 2))
  let kind : Ev → Nat
    | .send .. => 1 | .block .. => 2 | .credit .. => 3 | .offer .. => 4 | .deliver .. => 5 | .reveal (.pk _) => 6 | .reveal _ => 7 | _ => 8
  .list (x.map fun e => (fun d => if d == .nil then d else .cons (.n (kind e)) d) <| match e with
    | .send v to => if to.any C.contains then .cons (.list ((to.filter C.contains).map Role.doc)) (pack v) else .nil
    | .block _ par _ vs fs hon _ => .cons (.bag (fs.filterMap fun f => f.plan.map fun r => .w (3 * r)))
        (if hon then .cons (.n par) (.list (vs.map pack)) else .nil)
    | .credit _ (.got k) _ _ => .n k
    | .offer v _ => .w (3 * v + 2)
    | .deliver a _ _ => key (some a)
    | .reveal (.pk a) => key (some a)
    | .reveal (.note (.got k)) => .n k
    | .reveal (.note (.out r i)) => .cons (.w (3 * r)) (((plan r).bind fun p => p.2.1[i]?.map fun y =>
        .list [key y.1, hk r i, .n y.2.1, .n (p.2.2.2.2.2.2.2.idxOf (p.1.length + i))]).getD .nil)
    | .ask _ _ _ _ pol to _ => if to.any C.contains then .list [.list ((to.filter C.contains).map Role.doc), .n pol.lo, .n pol.hi, .n pol.sess] else .nil
    | _ => .nil)
def hostileEv : Ev → Bool | .block .. | .offer .. | .deliver .. | .reveal (.pk _) => true | _ => false
/-- lists name one note each, once, and end at or before the tag epoch of any version that spends the note -/
def pastLists (x : List Ev) : Bool :=
  let asks := x.filterMap fun | .ask _ _ _ n pol _ _ => some (n, pol) | _ => none
  (asks.map (·.1)).eraseDups == asks.map (·.1) && asks.all fun (n, pol) => pol == { lo := pol.lo, hi := pol.hi, sess := pol.sess } && x.all fun
    | .prove _ r _ _ _ e .. => pol.hi ≤ e || x.all fun | .plan r' _ _ i .. => r != r' || i.all (·.2 != n) | _ => true
    | _ => true
/-- Four privacy notions. -/
def inLInd := plain hostileEv
def inNotePriv := plain fun _ => false
def inNoteOOB := plain fun | .reveal (.note (.chg ..)) => false | .reveal (.note _) => true | e => hostileEv e
def inUnlink (x : List Ev) := pastLists x && plain (fun | .ask .. => true | .absorb .. => true | e => hostileEv e) x
def LInd (D : Design) (adm : List Ev → Bool) := PrivOn D .fresh (fun x => adm x && inLInd x) shape
def NotePriv (D : Design) (adm : List Ev → Bool) := PrivOn D .fresh (fun x => adm x && inNotePriv x) shape
def NotePrivOOB (D : Design) (adm : List Ev → Bool) := PrivOn D .fresh (fun x => adm x && inNoteOOB x) shape
def SpendUnlink (D : Design) (adm : List Ev → Bool) := PrivOn D .fresh (fun x => adm x && inUnlink x) shape
/-- P and L' read only the requests and what the coalition saw. -/
def Stable (D : Design) (mde : Mode) (A P : List Ev → Bool) (L L' : Leak) : Prop := ∀ accts C (p q q' : Play D accts C), q'.act = q.act →
  p.good mde A = true → q.good mde A = true → q'.good mde A = true → LeakEq (L C p.x) (L C q'.x) →
  OEq p.lt q'.lt (p.seen 0) (q'.seen 0) → P p.x = true → P q.x = true → LeakEq (L' C p.x) (L' C q.x) → P q'.x = true ∧ LeakEq (L' C p.x) (L' C q'.x)
/-- On the executions of D in the class P, L says no more than L'. -/
def Factors (D : Design) (mde : Mode) (P : List Ev → Bool) (L L' : Leak) : Prop := ∀ accts C (p q : Play D accts C),
  p.good mde P = true → q.good mde P = true → OEq p.lt q.lt (p.seen 1) (q.seen 1) ∨ (∃ a b, OEq p.lt q.lt (p.seen 0 [a]) (q.seen 0 [b])) →
  LeakEq (L' C p.x) (L' C q.x) → LeakEq (L C p.x) (L C q.x)

theorem privOn_of_priv {D mde L L'} {A P : List Ev → Bool} (h : PrivOn D mde A L) (f : Factors D mde (fun x => A x && P x) L L')
    (s : Stable D mde A P L L') :
    PrivOn D mde (fun x => A x && P x) L' := by
  intro accts roles p q gp gq l
  have g : ∀ r : Play D accts roles, r.good mde (fun x => A x && P x) = true → r.good mde A = true := by
    intro r; simp only [Play.good, Bool.and_eq_true]; exact fun h => ⟨h.1, h.2.1⟩
  have g2 : ∀ r : Play D accts roles, r.good mde (fun x => A x && P x) = true → P r.x = true := by
    intro r; simp only [Play.good, Bool.and_eq_true]; exact fun h => h.2.2
  refine ⟨fun e => ?_, fun m0 m1 a b c e => (h accts roles p q (g p gp) (g q gq) (f accts roles p q gp gq (.inr ⟨_, _, e⟩) l)).2 m0 m1 a b c e⟩
  obtain ⟨q', h1, h2, h3, h4⟩ := (h accts roles p q (g p gp) (g q gq) (f accts roles p q gp gq (.inl e) l)).1 e
  have := s accts roles p q q' h1 (g p gp) (g q gq) h2 h3 h4 (g2 p gp) (g2 q gq) l
  refine ⟨q', h1, ?_, this.2, h4⟩
  simp only [Play.good, Bool.and_eq_true] at h2 ⊢
  exact ⟨h2.1, h2.2, this.1⟩
end LedgerRules
