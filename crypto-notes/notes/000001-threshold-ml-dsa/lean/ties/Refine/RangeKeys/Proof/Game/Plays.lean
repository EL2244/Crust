import Refine.RangeKeys.Statement.Bridge
/-! # A party's process beside the state of the model's game, at fixed tables -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Full.poly Full.Point Full.Move Full.host)

def Frame.Ok (F : Frame) : Prop := F.g.Ok ∧ F.sh.Fits F.g ∧ F.G.C.card ≤ F.g.f ∧ F.G.N = F.g.n ∧ F.G.L = F.sh.nonces ∧
  F.G.B = F.g.row.budget.val ∧ F.G.Λ = F.sh.lots F.g ∧ F.G.ks = F.sh.keyLots ∧ F.G.ny = F.sh.kept F.g ∧ F.G.b = F.g.b ∧
  F.G.R = F.g.row.radius.val ∧ F.G.str = vouchString
variable {F : Frame}
abbrev State (G : Setting) := _root_.RangeKeys.Full.State G
/-- The answers to the game's points, the secret identity keys, and the points that party l took from a corrupt dealer i. -/
structure World (F : Frame) where (T : Table F.sam) (sk : Party F.G → F.G.Γ.SK) (bad : Fin F.G.U → Party F.G → Party F.G → Vals)
variable (W : World F) (κ : Fin F.G.U) (l : Party F.G)

/-- A call under the name sid reads H, the commitments and the draws from the tables of session κ, and chooses spares and
hashes lists of digests as all other calls do. -/
structure Reads (O : Oracles) (sid : Bytes) : Prop where
  h : ∀ x, O.h x = W.T (.h x)
  key : ∀ i a op, a.val < F.G.ks → let y : Dig × Cover F.G := W.T (.g (κ, i, a) op)
    commitKey O sid (i.val + 1) a.val (opBytes op) = (List.ofFn y.1, y.2.1)
  nonce : ∀ i a op, F.G.ks ≤ a.val → let y : Dig × Cover F.G := W.T (.g (κ, i, a) op)
    commitNonce O F.G.b sid (i.val + 1) a.val (opBytes op) = (List.ofFn y.1, y.2.2)
  draw : ∀ i a σ, let y : Bits × Op := W.T (.draw (κ, i, a) σ); let t := form O F.g F.sh sid (i.val + 1) a.val (List.ofFn σ)
    t.x = F.sam a y.1 ∧ t.op = List.ofFn y.2
  spares : O.values (label "range-keys/spares") = F.O.values (label "range-keys/spares")
  group : O.g (label "range-keys/group") = F.O.g (label "range-keys/group")
/-- The move x takes the game from s to s' with this reply. -/
def Does (x : Full.Move F.G (eight F.sam)) (out : x.Reply) (s s' : State F.G) : Prop :=
  eval W.T (Full.host F.g.a W.sk x s) = some (out, s')
/-- Party l serves the request x in session κ. -/
abbrev Serves (x : Ask F.G) (out : Option x.Value) := Does W (.base (.ask κ l x)) out
def held (i : Party F.G) : Vals := if i ∈ F.G.C then W.bad κ l i else holding W.T κ i l
def shareAt (v : Vals) (a : ℕ) : Share := (opAt v (1314 * a + 17), fun k => v[1314 * a + 34 + k.val]!)

/-! ## In step with the game -/

variable (s : State F.G)
def In (x : Session) : Prop := x.shape = F.sh ∧ x.links.me = l.val + 1
/-- The points and digests that the party holds are those of the game. -/
def Got (h : Holdings) : Prop := ∀ i : Party F.G, h.points[i.val]! ≠ [] →
  h.points[i.val]! = held W κ l i ∧ h.points[i.val]!.length = F.sh.values F.g ∧ ∃ cm ∈ (s.1.proc κ l).got i, h.digests[i.val]! = joinDigs cm
def Unsigned (p : _root_.RangeKeys.Process F.G) : Prop := p.t = none ∧ ∀ v, p.req v = none ∧ p.known v = none
def Blank (p : _root_.RangeKeys.Process F.G) : Prop := p.plan = none ∧ Unsigned p
/-- The party has made no move in the session. -/
def Unmoved : Prop := let p := s.1.proc κ l; ¬ s.1.dealt κ l ∧ (κ, l) ∉ s.2 ∧ (∀ i, p.got i = none) ∧ p.deal = none ∧ Blank p
def EchoedIn (x : DealEchoed) (d : _root_.RangeKeys.Deal F.G) : Prop :=
  In l x.session ∧ Got W κ l s x.held ∧ F.g.Rising x.counted ∧ DealIs x d ∧ (s.1.proc κ l).deal = some d
variable (π : GamePlan F)
/-- The party's shares at the places of the key or of a nonce, their sum, their openings, and the digests there. -/
def sharesAt (w : Option ℕ) (j : Fin F.G.D) : Share := shareAt (held W κ l (π.place w j).1) (π.place w j).2.val
def sumAt (w : Option ℕ) : Vec 5 Fq := ∑ j, (sharesAt W κ l π w j).2
def digsAt (w : Option ℕ) : Bytes := joinDigs fun j => π.deal.cm (π.place w j).1 (π.place w j).2
/-- The part of these shares that corrupt dealers gave. -/
def theirs (w : Option ℕ) (j : Fin F.G.D) : Share := if (π.place w j).1 ∈ F.G.C then sharesAt W κ l π w j else 0
def NonceIn (v : ℕ) (e : Nonce) : Prop :=
  let p := s.1.proc κ l; let y := sumAt W κ l π (some v); let ops := opVals fun j => (sharesAt W κ l π (some v) j).1
  e.digests = dig F.O "range-keys/group" (digsAt π (some v)) ∧
  if e.stage = .Charged then ∃ r c, s.1.HoldsRequest κ l π v r ∧ r.mu = e.mu ∧ p.known v = some c ∧
    ((e.share, e.openings) = (List.ofFn (y + scale c (sumAt W κ l π none)), ops) ∨ (e.share, e.openings) = ([], ops))
  else p.known v = none ∧ e.share = List.ofFn y ∧ e.openings = ops ∧ if e.stage = .Fresh then p.req v = none else
    ∃ r ∈ p.req v, r.mu = e.mu ∧ r.sum = padFrom F.G.b e.sum ∧ (e.stage = .Held → s.1.HoldsRequest κ l π v r)
def NoncesIn (y : Layout) (ns : List Nonce) : Prop :=
  y.nonces = π.size ∧ y.width = F.G.D ∧ ns.length = π.size ∧ (∀ v, π.size ≤ v → (s.1.proc κ l).known v = none) ∧
  ∀ v < π.size, NonceIn W κ l s π v ns[v]! ∧
    ∀ j : Fin F.G.D, y.place v j.val = ((π.place (some v) j).1.val + 1, (π.place (some v) j).2.val)
/-- The process of party l in session κ is in step with the game. -/
def Plays : Local → Prop
  | .idle => Unmoved κ l s
  | .greeted x => x.me = l.val + 1 ∧ Unmoved κ l s
  | .joined x => x.shape = F.sh ∧ x.me = l.val + 1 ∧ Unmoved κ l s
  | .dealt x => let p := s.1.proc κ l
    In l x.session ∧ Got W κ l s x.held ∧ (∀ i, i ≠ l → x.held.points[i.val]! = [] ∧ p.got i = none) ∧ p.deal = none ∧ Blank p
  | .checked x => In l x.session ∧ Got W κ l s x.held ∧ (s.1.proc κ l).deal = none ∧ Blank (s.1.proc κ l)
  | .echoed x => ∃ d, EchoedIn W κ l s x d ∧ Blank (s.1.proc κ l)
  | .spared x => ∃ d, EchoedIn W κ l s x d ∧ s.1.HoldsDeal κ l d ∧ Blank (s.1.proc κ l)
  | .planned x => ∃ π ∈ (s.1.proc κ l).plan, EchoedIn W κ l s x.earlier π.deal ∧ PlanIs x.plan π ∧ Unsigned (s.1.proc κ l)
  | .opened x => ∃ π, s.1.HoldsPlan κ l π ∧ In l x.session ∧ PlanIs x.plan π ∧ (s.1.proc κ l).t = none ∧
      x.lots = List.ofFn (fun j => (π.place none j).2.val) ∧ x.digests = digsAt π none ∧ vec5 x.share = sumAt W κ l π none ∧
      NoncesIn W κ l s π x.layout x.nonces ∧ ∀ v, (s.1.proc κ l).known v = none
  | .signer x => ∃ π, s.1.HoldsPlan κ l π ∧ π.Ok ∧ π.deal.Ok ∧ In l x.session ∧ (∃ t ∈ (s.1.proc κ l).t,
      x.pk = (PK.of F.g.a t).encode) ∧ x.tr = take 64 (W.T (.h x.pk)) ∧ x.share = sumAt W κ l π none ∧
      NoncesIn W κ l s π x.layout x.nonces ∧ x.ledger = (s.1.proc κ l).load 0 ∧ ∀ j, x.ledger j ≤ F.G.B * 2 ^ 32
  | .gone => True

/-! ## The events that must not occur -/

variable (O : Oracles)
/-- Each tag that counts from an honest party comes from a party that meets P. -/
def Heard (k : Links) (d tags : Bytes) (P : Party F.G → Prop) : Prop := ∀ j, j ∉ F.G.C → k.Counts O d tags j.val → P j
def HeardRequest (x : Signer) (req tags : Bytes) : Prop :=
  let v := number (req.take 4)
  ∀ π ∈ (s.1.proc κ l).plan, ∀ r ∈ (s.1.proc κ l).req v, Heard O x.session.links x.nonces[v]!.request tags (s.1.Echoed κ π v r)
/-- The game's coins for dealer l are those of the dealing d. -/
def DealtBy (d : Dealing) : Prop := (∀ a, ∃ t ∈ d.lots[a.val]?, (seedOf W.T (κ, l, a)).1 = opAt t.σ 0) ∧
  ∀ m : Party F.G, pointsAt F.g (l.val + 1) d.rows (m.val + 1) = holding W.T κ l m
/-- The caller gives the party's number and the game's shape, the game's coins are the dealer's, and no event occurs. -/
def Fair : Local → Call → Prop
  | .idle, .hello me .. => me = l.val + 1
  | .greeted _, .join _ sh .. => sh = F.sh
  | .joined x, .deal req seed lasting _ => ∀ P ∈ (x.admit O F.g req).toOption,
      ∀ d ∈ (dealing O F.g x.shape x.sid x.me P (req.drop F.g.n) seed (x.rest lasting req)).toOption, DealtBy W κ l d
  | .dealt x, .check req => x.place F.g req (F.g.n + 1) = req.length → ∀ i ∉ F.G.C, ∀ v k c h, x.verdicts O F.g req (i.val + 1) = .good v k c h → s.1.dealt κ i ∧
      v = holding W.T κ i l ∧ c = joinDigs fun a => (W.T (.g (κ, i, a) (coins W.T (κ, i, a)).op) : Dig × Cover F.G).1
  | .echoed x, .spares tags => Heard O x.session.links x.deal tags fun j => (s.1.proc κ j).deal = (s.1.proc κ l).deal
  | .planned x, .openKey tags =>
      Heard O x.earlier.session.links x.digest tags fun j => (s.1.proc κ j).plan = (s.1.proc κ l).plan
  | .signer x, .open req => HeardRequest κ l s O x req (req.drop 4)
  | .signer x, .answer req => let v := number (req.take 4); let e := 51 * F.G.D
      let ds := (x.layout.opened O x.session.sid v (cut req 5 e) (0 : Pad F.g.b)).1
      HeardRequest κ l s O x req (req.drop (5 + e)) ∧ ∀ π ∈ (s.1.proc κ l).plan, v < π.size →
        dig F.O "range-keys/group" ds = dig F.O "range-keys/group" (digsAt π (some v)) → ds = digsAt π (some v)
  | _, _ => True

/-! ## What a step is in the game -/

/-- A dealing: the game gives the digests, the bodies, the corrupt parties' points and the scores. -/
def DealsAs (x : Joined) (d : Dealing) (s' : State F.G) : Prop :=
  let w := testWeights O F.g F.sh x.sid x.me (d.front O F.g x.sid x.me)
  ∃ o s₁ u sc s₂, Serves W κ l .deal (some o) s s₁ ∧ Does W (.points κ l) (some u) s₁ s₁ ∧
    Does W (.scores κ l (weighing F.sam w)) (some sc) s₁ s₂ ∧ Serves W κ l (.take l) (some ()) s₂ s' ∧
    d.cms = joinDigs (fun a => (o.1 a).1) ∧ d.bodies = (List.ofFn fun a => bodyOfLot a.val (o.1 a).2).flatten ∧
    (∀ j ∈ F.G.C, pointsAt F.g x.me d.rows (j.val + 1) = flat (u j).1 (o.2 · j) ++ List.ofFn (u j).2) ∧
    d.rows.map (scores · (F.sh.lots F.g) w) = atBase F.g x.me sc
/-- The party takes these dealings in turn. -/
def Takes : List (Party F.G × (Fin F.G.Λ → Dig)) → State F.G → State F.G → Prop
  | [], s, s' => s' = s
  | e :: r, s, s' => ∃ s₁, (if e.1 ∈ F.G.C then Serves W κ l (.give e.1 e.2) (some ()) s s₁
      else Serves W κ l (.take e.1) (some ()) s s₁) ∧ Takes r s₁ s'
/-- The moves of the game that a step from x to y with a reply makes, and what the reply is. -/
def Said (s' : State F.G) (reply : Bytes) : Local → Call → Local → Prop
  | .idle, _, _ | .greeted _, _, _ => s' = s
  | .joined x, .deal req seed lasting _, _ => ∃ P ∈ (x.admit O F.g req).toOption,
      ∃ d ∈ (dealing O F.g x.shape x.sid x.me P (req.drop F.g.n) seed (x.rest lasting req)).toOption, DealsAs W κ l s O x d s'
  | .dealt x, .check req, _ => Takes W κ l (goods (x.verdicts O F.g req)) s s'
  | .checked _, _, .echoed y => ∃ d, DealIs y d ∧ Serves W κ l (.echoDeal d) (some ()) s s'
  | .echoed x, _, _ => s' = s ∧ ∃ v σ, Serves W κ l .spares (some v) s s ∧ Does W (.seeds κ l) (some σ) s s ∧
      ∃ S : List (Party F.G), x.counted = S.map (·.val + 1) ∧ reply = pack (S.flatMap fun i => spotValues O F.g F.sh x.deal
        (i.val + 1) (if i ∈ F.G.C then W.bad κ l i else flat (σ i) fun a => (v i a).1))
  | .spared _, _, .planned y => ∃ π, DealIs y.earlier π.deal ∧ PlanIs y.plan π ∧ Serves W κ l (.echoPlan π) (some ()) s s'
  | .planned _, _, _ => s' = s ∧ ∃ π ∈ (s.1.proc κ l).plan, ∃ o, Serves W κ l .openKey (some o) s s ∧
      reply = pack (opVals fun j => o j + (theirs W κ l π none j).1)
  | .opened x, .vouch id ops rnd, .signer y => let t := F.g.h ++ x.session.terms.bytes
      Serves W κ l (.vouch (opsOf ops) t) (some ()) s s' ∧ ∃ k : PK, k.encode = y.pk ∧ s'.1.vouched = (l, F.G.str k t) :: s.1.vouched ∧
        O.sign id.set id.sec (F.G.str k t) (fix 32 rnd) = some reply
  | .signer x, .request req _ ctx M, _ => let v := number (req.take 4)
      if x.nonces[v]!.stage = .Fresh then
        Serves W κ l (.request v (Nilas.formatted ctx M) (padFrom F.G.b (req.drop 4))) (some ()) s s' else s' = s
  | .signer x, .open req, _ => let v := number (req.take 4)
      s' = s ∧ ∃ π ∈ (s.1.proc κ l).plan, ∃ o, Serves W κ l (.open v) (some o) s s ∧ reply =
        if x.nonces[v]!.openings = [] then [] else pack (opVals fun j => o j + (theirs W κ l π (some v) j).1)
  | .signer _, .answer req, _ => let v := number (req.take 4)
      ∃ out, Serves W κ l (.answer v (opsOf (req.drop 5))) out s s' ∧ (reply = [] ∨ ∃ π ∈ (s.1.proc κ l).plan, ∃ z ∈ out,
        ∃ c ∈ (s'.1.proc κ l).known v, reply = pack (List.ofFn (z + (∑ j, (theirs W κ l π (some v) j).2) +
          scale c (∑ j, (theirs W κ l π none j).2))))
  | _, _, _ => False
/-- A step without a reply leaves the game as it is, but for a charge that stays. -/
def Silent (s' : State F.G) (x : Local) (c : Call) (y : Local) : Prop :=
  match c with
  | .answer req => let v := number (req.take 4)
    if Charges v x y then Serves W κ l (.answer v (opsOf (req.drop 5))) none s s' else s' = s
  | _ => s' = s

/-! ## The claims -/

/-- Round 4 fixes the points that a party takes from corrupt dealers. -/
def World.after : Local → Local → World F
  | .dealt _, .checked y => { W with bad := update W.bad κ (update (W.bad κ) l fun i => y.held.points[i.val]!) }
  | _, _ => W
/-- What a dealer sends to m gives m its points, if m finds the secret that the dealer holds. At a stream party these
points are the stream. -/
def Receives : Prop := ∀ (O : Oracles) (g : Group) (sh : Shape), g.Ok → sh.Fits g → ∀ sid i P parts seed lasting,
  ∀ d ∈ (dealing O g sh sid i P parts seed lasting).toOption, i ∈ g.parties → ∀ m ∈ g.parties, d.keys[m - 1]!.1.length = 1568 →
    receive O g sh sid i m (d.header O g sh sid i) (d.sent O g sid i m) d.keys[m - 1]!.2 = .ok (pointsAt g i d.rows m) ∧
    (g.Streams i m → pointsAt g i d.rows m = stream O sid i m d.keys[m - 1]!.2 (sh.values g))
/-- **Strings.** A vouch names its key, a join is never a vouch, and a card that passes holds vouches of f + 1 distinct
parties on the game's string. -/
def Vouches : Prop := ∀ F : Frame, F.Ok →
  (∀ pk τ pk' τ', F.G.str pk τ = F.G.str pk' τ' → pk.encode = pk'.encode) ∧
  (∀ m pk τ, Nilas.formatted (label "range-keys/join") m ≠ F.G.str pk τ) ∧
  ∀ x pk τ, checkCard F.O F.g x = .ok (pk, τ) → pk.length = 1952 ∧ ∃ (who : Fin F.G.D ↪ Party F.G) (σ : Fin F.G.D → Bytes),
    ∀ k : PK, k.encode = pk → ∀ j, F.O.verify F.g.set (F.g.key ((who j).val + 1)) (F.G.str k (F.g.h ++ τ.bytes)) (σ j) = true

end Refine.RangeKeys.Bridge
