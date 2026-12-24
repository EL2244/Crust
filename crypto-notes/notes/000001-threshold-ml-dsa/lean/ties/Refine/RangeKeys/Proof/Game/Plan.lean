import Refine.RangeKeys.Statement
import Refine.RangeKeys.Proof.Game.Follows
import Refine.RangeKeys.Proof.Game.Dealing
import Common.Tools.Coupled
/-! # What ties a state of the code's game to the reduction's state and the model's -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting}
abbrev frame (Y : Setting) (g : Group) : Frame := ⟨Y.G, g, shapeOf Y.sh, based Y g.a, Y.sam⟩
abbrev Model (Y : Setting) := Bridge.State Y.G
def ProcGood (g : Group) : Proc → Prop
  | .greeted x => GreetedGood g x | .joined x => JoinedGood g x | .dealt x => DealtGood g x | .checked x => CheckedGood g x
  | .echoed x | .spared x => EchoedGood g x | .planned x => PlannedGood g x | .opened x => OpenedGood g x
  | .signer x => SignerGood g x ∧ bytes x.session.group.val = g.mark | _ => True
/-- O answers as the fixed functions do, but for H, commitments, draws, a dealer's coins and streams. -/
structure Plain (Y : Setting) (a : Rho × Mat) (O : Oracles) : Prop where
  g : ∀ l, l ≠ label "range-keys/commit" → l ≠ label "range-keys/draw" → l ≠ label "range-keys/dealer" →
    l ≠ label "range-keys/stream" → O.g l = (based Y a).g l
  values : ∀ l, l ≠ label "range-keys/draw" → l ≠ label "range-keys/dealer" → l ≠ label "range-keys/stream" →
    O.values l = (based Y a).values l
  (keygen : O.keygen = Y.O.keygen) (sign : O.sign = (based Y a).sign) (verify : O.verify = Y.O.verify)
  (kemKey : O.kemKey = Y.O.kemKey) (encaps : O.encaps = Y.O.encaps) (decaps : O.decaps = Y.O.decaps)

/-! ## The reduction's states -/

variable {g : Group} (W : World (frame Y g)) (κ : Fin Y.U) (l : Fin Y.n) (m : Model Y)
/-- Zeros in place of the points of honest dealers. -/
def hide (Y : Setting) (h : Holdings) : Holdings :=
  { h with points := h.points.mapIdx fun i v => if Honest (Y := Y) (i + 1) then v.map fun _ => 0 else v }
def theirSum (π : GamePlan (frame Y g)) (w : Option ℕ) : Vec 5 Fq := ∑ j, (theirs W κ l π w j).2
def hideNonce (π : GamePlan (frame Y g)) (v : ℕ) (e : Nonce) : Nonce := { e with
  share := if e.share = [] then [] else List.ofFn (theirSum W κ l π (some v) +
    ((m.1.proc κ l).known v).elim 0 (scale · (theirSum W κ l π none)))
  openings := if e.openings = [] then [] else opVals fun j => (theirs W κ l π (some v) j).1 }
/-- The reduction's state x' for the state x of a process. -/
def Blind : Local → Local → Prop
  | .dealt x, x' => x' = .dealt { x with held := hide Y x.held }
  | .checked x, x' => x' = .checked { x with held := hide Y x.held }
  | .echoed x, x' => x' = .echoed { x with held := hide Y x.held }
  | .spared x, x' => x' = .spared { x with held := hide Y x.held }
  | .planned x, x' => x' = .planned { x with earlier := { x.earlier with held := hide Y x.earlier.held } }
  | .opened x, x' => ∃ π ∈ (m.1.proc κ l).plan, x' = .opened { x with
      share := List.ofFn (theirSum W κ l π none), nonces := x.nonces.mapIdx (hideNonce W κ l m π) }
  | .signer x, x' => ∃ π ∈ (m.1.proc κ l).plan, x' = .signer { x with
      share := theirSum W κ l π none, nonces := x.nonces.mapIdx (hideNonce W κ l m π) }
  | x, x' => x' = x
/-- A program of the reduction, served by the model's game from m, gives v and leaves m'. -/
def Yields {α : Type} (p : Below Y α) (m : Model Y) (v : α) (m' : Model Y) : Prop :=
  eval W.T (p.serve (Full.host g.a W.sk) m) = some (v, m')

/-! ## What the notes say -/

abbrev Hashed := List (String × Bytes)
/-- The party hashed a header of dealer i that names the digests cms. -/
def Headed (H : Hashed) (sid : Bytes) (i : ℕ) (h cms : Bytes) : Prop := ∃ header, ("range-keys/header", sid ++ le 1 i ++ header) ∈ H ∧
  h = headerDig Y.O sid i header ∧ header.take 64 = dig Y.O "range-keys/digests" cms ∧ ("range-keys/digests", cms) ∈ H
/-- The digest dl is that of a hashed string that stands for the deal d. -/
def DealAt (H : Hashed) (dl : Bytes) (d : _root_.RangeKeys.Deal Y.G) : Prop := ∃ (x : Checked) (req : Bytes),
  let S := numbers (req.drop 32); let y := x.session.sid ++ req ++ S.flatMap (x.held.headers[· - 1]!)
  x.session.sid.length = 64 ∧ 32 ≤ req.length ∧ ("range-keys/deal", y) ∈ H ∧ dl = dig Y.O "range-keys/deal" y ∧
    DealIs (F := frame Y g) ⟨x.session, x.held, S, dl⟩ d ∧ g.Rising S ∧
    ∀ i ∈ S, Headed (Y := Y) H x.session.sid i x.held.headers[i - 1]! x.held.digests[i - 1]!
def PlanAt (H : Hashed) (pd : Bytes) (π : GamePlan (frame Y g)) : Prop := ∃ dl req S y, DealAt (g := g) H dl π.deal ∧
  ("range-keys/plan", dl ++ req) ∈ H ∧ pd = dig Y.O "range-keys/plan" (dl ++ req) ∧
  readPlan g (shapeOf Y.sh) S req = .ok y ∧ PlanIs y π
def RequestAt (H : Hashed) (d : Bytes) (π : GamePlan (frame Y g)) (v : ℕ) (r : _root_.RangeKeys.Request Y.G) : Prop :=
  ∃ pd req, PlanAt H pd π ∧ ("range-keys/request", pd ++ r.mu ++ req) ∈ H ∧
    d = dig Y.O "range-keys/request" (pd ++ r.mu ++ req) ∧ r.mu.length = 64 ∧ v = number (req.take 4) ∧
    r.sum = padFrom Y.G.b (req.drop 4)
/-- The digests that a state stores are those of hashed strings that stand for the values of the model's process. -/
def Stored (H : Hashed) : Local → Prop :=
  let p := m.1.proc κ l
  let heads (s : Session) (h : Holdings) := ∀ i < Y.n, h.points[i]! ≠ [] → Headed (Y := Y) H s.sid (i + 1) h.headers[i]! h.digests[i]!
  let groups (π : GamePlan (frame Y g)) := ∀ v < π.size, ("range-keys/group", digsAt π (some v)) ∈ H
  fun
  | .dealt x => heads x.session x.held
  | .checked x => heads x.session x.held
  | .echoed x | .spared x => ∀ d ∈ p.deal, DealAt (g := g) H x.deal d
  | .planned x => ∀ π ∈ p.plan, PlanAt (g := g) H x.digest π
  | .opened x => ∀ π ∈ p.plan, PlanAt (g := g) H x.digest π ∧ groups π
  | .signer x => ∀ π ∈ p.plan, PlanAt (g := g) H x.plan π ∧ groups π ∧
      ∀ v, ∀ r ∈ p.req v, RequestAt (g := g) H x.nonces[v]!.request π v r
  | _ => True
/-- An echoed digest stands for a value that the model's process echoed. -/
def Means (H : Hashed) (d : Bytes) : Prop :=
  let p := m.1.proc κ l
  (∃ x ∈ p.deal, DealAt (g := g) H d x) ∨ ∃ π ∈ p.plan, PlanAt (g := g) H d π ∨ ∃ v, ∃ r ∈ p.req v, RequestAt (g := g) H d π v r
/-- What dealer l sent to j passes there with the points and the digests of the model. -/
def Sent (j : Fin Y.n) (k : Link) : Prop :=
  let sh := shapeOf Y.sh
  m.1.dealt κ l ∧ (k.shown.length = shownLen g sh (l.val + 1) (j.val + 1) →
    cut k.shown (cmsAt g) (64 * Y.G.Λ) = (joinDigs fun a => (W.T (.g (κ, l, a) (coins W.T (κ, l, a)).op) : Dig × Cover Y.G).1) ∧
    ∀ O, Plain Y g.a O → stream O k.sid (l.val + 1) (j.val + 1) k.secret (sh.values g) = k.stream →
      receive O g sh k.sid (l.val + 1) (j.val + 1) (k.shown.take g.headerLen) (k.shown.drop (bodyAt g sh 0)) k.secret =
        .ok (holding W.T κ l j)) ∧ k.stream.length = sh.values g
structure Noted (t : Notes) (x : Local) : Prop where
  stored : Stored (g := g) κ l m t.hashed x
  echoed : ∀ d ∈ t.echoed, Means (g := g) κ l m t.hashed d
  links : ∀ j : Fin Y.n, ∀ k ∈ t.links (j.val + 1), Sent W κ l m j k
  asked : ∀ v, t.asked v = ((m.1.proc κ l).req v).map fun r => (r.msg, r.mu)
  /-- Only a signer has echoed a request. -/
  signer : (∃ v, t.asked v ≠ none) → ∃ y, x = .signer y

/-! ## The relation -/

variable (T : Table Y.sam) (a : Rho × Mat) (k : Fin Y.n → Bytes × Y.SK) (grp : shape.Group)
structure Rel (s : State Y) (L : Hall Y Local) (m : Model Y) : Prop where
  (whole : ¬ s.broke) (names : L.names = s.hall.names) (pool : L.pool = s.hall.pool.map fun e => (e.1, e.2.read))
  waiting : ∀ e ∈ s.hall.pool, ProcGood (groupOf a k) e.2 ∧ (e.2 = .gone ∨ ∃ x, e.2 = .greeted x ∧ x.me.val = e.1.val + 1)
  apart : ∀ κ, Apart (s.notes κ)
  corrupt : ∀ κ, ∀ l ∈ Y.C, (s.notes κ l).links = (fun _ => none) ∧ (m.1.proc κ l).plan = none
  vouched : ∀ e ∈ m.1.vouched, ∃ κ, e.2 ∈ (s.notes κ e.1).vouched
  honest : ∃ bad, ∀ κ, ∀ l ∉ Y.C,
    let W : World (frame Y (groupOf a k)) := ⟨T, fun i => (k i).2, bad⟩; let p := s.hall.proc κ l
    ProcGood (groupOf a k) p ∧ Plays W κ l m p.read ∧ Blind W κ l m p.read (L.proc κ l) ∧ Noted W κ l m (s.notes κ l) p.read
/-- The premises under which the moves are compared. -/
structure Ready (T : Table Y.sam) (a : Rho × Mat) (k : Fin Y.n → Bytes × Y.SK) (grp : shape.Group) : Prop where (ok : Y.Ok) (group : GroupIs grp (groupOf a k))
def onCode (x : Move Y) (s : State Y) : PMF (x.Reply × State Y) := Common.fixed (fun _ => ()) (host T a k grp x s)
def onModel (x : Move Y) (u : Hall Y Local × Model Y) : PMF (x.Reply × Hall Y Local × Model Y) :=
  (Common.fixed T ((relay a (fun i => (k i).1) x u.1).serve (Full.host a fun i => (k i).2) u.2)).map fun v => (v.1.1, v.1.2, v.2)
/-- The move has the same reply on both sides and keeps the relation, unless a link fails. -/
def Matches (x : Move Y) : Prop := ∀ s L m, Rel T a k s L m → s.sound → Coupled
  (fun u v => ¬ u.2.sound ∨ (u.1 = v.1 ∧ Rel T a k u.2 v.2.1 v.2.2)) 1 0 (onCode T a k grp x s) (onModel T a k x (L, m))

end Refine.RangeKeys.Code
