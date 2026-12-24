import Moulin.Wire
import Honest.Eng
/-! The coordinator of an honest session, on bytes, and the session of the specification that it drives. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

/-- A text: opened seeds, entries and tags. A form gives its lengths and the receivers of tags. -/
structure Text where
  keys : List Bytes := []
  m : Msg := {}
  tags : List (Place × Bytes) := []
structure Form where
  keys : Nat := 0
  (sum ent tell give : Nat × Nat := (0, 0))
  (plain kept : Place → Nat × Nat := fun _ => (0, 0))
  to : List Place := []
def Form.Fits (F : Form) (t : Text) : Prop :=
  t.keys.length = F.keys ∧ (∀ k ∈ t.keys, Octs 64 k) ∧ t.m.sum.Len F.sum ∧ t.m.ent.Len F.ent ∧ t.m.tell.Len F.tell ∧ t.m.give.Len F.give ∧
  (∀ j, (t.m.plain j).Len (F.plain j) ∧ (t.m.kept j).Len (F.kept j)) ∧ t.m.seeds = [] ∧ t.m.encResps = [] ∧
  t.tags.map (·.1) = F.to ∧ ∀ x ∈ t.tags, Octs 32 x.2
def Text.enc (t : Text) : Bytes := t.keys.flatten ++ encM (t.m, t.tags)
/-- The text of this form with which b starts. -/
def Form.read (F : Form) (b : Bytes) : Text := if h : ∃ t, F.Fits t ∧ t.enc <+: b then choose h else {}
def Text.tag (t : Text) (j : Place) : Bytes := (t.tags.lookup j).getD []

/-- The form of the message of the engine that place i forms on r replies. -/
def runForm (R : Par) (r : Nat) (i : Place) : Form :=
  let T := R.task
  { keys := if R.pk ∧ r = 2 ∧ i ∈ R.D then T.Ka else 0
    sum := if i ∈ (if R.pk ∧ r ≠ 5 then R.places else R.D) then R.sumLen r else (0, 0)
    ent := match R.lst r with | some L => on L.snd (L.len i) i | none => (0, 0)
    tell := if R.pk ∧ r = 1 ∧ i ∈ R.D then (0, 2816 * T.Kc) else if R.pk ∧ r = 2 ∧ i ∈ R.S then (40, 40) else (0, 0)
    give := if ¬ R.pk ∨ 9 < r then (0, 0) else if r ≠ 0 then (T.cnt (r + 2), 0) else
      (len0 R i + len1 R i + Packed.Lay.nD T * (R.kap - 1), (corrIx R.S R.f T.wd T.n2 i).length)
    plain := fun j => piecePlan R j r false i
    kept := fun j => piecePlan R j r true i
    to := match R.lst r with | some ⟨some _, snd, rcv, _⟩ => if i ∈ snd then rcv.filter (· ≠ i) else [] | _ => [] }
/-- The replies of the engine, the rounds in all, and group and degree after the engine. -/
def inner (R : Par) : Nat := if R.kind = .reshare then 5 else R.k + 7
def rounds (R : Par) : Nat := match R.kind with | .keygen => 28 | .batch => 20 | .reshare => 7
def grp (R : Par) : List Place := if R.kind = .reshare then R.N else R.S
def dg (R : Par) : Nat := if R.kind = .reshare then R.f' else R.f
inductive Post | sum | echo | spread
  deriving DecidableEq
/-- Round e after the engine, with the lengths of its entries. -/
def post (R : Par) (e : Nat) : Post × Nat × Nat := match R.kind, e with
  | .keygen, 0 => (.sum, 2865, 2865) | .keygen, 1 => (.echo, 12, 0) | .keygen, 2 => (.spread, 0, 1536)
  | .keygen, 3 => (.echo, 51, groups R.f 1536 + 49) | .batch, 0 => (.spread, 2816, 1536 * R.K)
  | .batch, _ => (.echo, groups R.f 2816, groups R.f (1536 * R.K)) | _, _ => (.echo, 0, 0)
def postForm (G : List Place) (x : Post × Nat × Nat) (i : Place) : Form :=
  if x.1 = .sum then { sum := x.2 } else { ent := x.2, to := G.filter (· ≠ i) }
def noPriv : Priv := ⟨fun _ => .nil, fun _ => .nil, fun _ => .nil, fun _ => false, [], .nil⟩
def postCom (G : List Place) (x : Post × Nat × Nat) (m : Msgs) : Common :=
  ⟨if x.1 = .sum then sumV G x.2 fun i => (m i).sum else .nil, fun i => if x.1 = .echo ∧ i ∈ G then (m i).ent else .nil, .none, []⟩
def postPrv (G : List Place) (f : Nat) (x : Post × Nat × Nat) (m : Msgs) (j : Place) : Priv :=
  { noPriv with sym := fun i => if x.1 = .spread ∧ i ∈ G ∧ i ≠ j then syms f (m i).ent j else .nil }
/-- Place i sends in round n, leaves with this message, or gets the reply. -/
def Speaks (R : Par) (n : Nat) (i : Place) : Prop := if n < inner R + 2 then Sends R (n - 2) i else i ∈ grp R
def Goes (R : Par) (n : Nat) (i : Place) : Prop := (R.kind = .reshare ∧ n = 6 ∧ i ∈ R.S) ∨ (R.kind = .batch ∧ n = 18 ∧ i ∉ R.S)
def Hears (R : Par) (n : Nat) (i : Place) : Prop := Speaks R n i ∧ ¬ Goes R n i

variable (o : Ops) (U : Setup)
/-- The sum of the view tags for j, and what stands under the seal of i, among the places with the peers G. -/
def sumFor (G : Place → List Place) (b : Place → Bytes) (j : Place) : Bytes := sumOf ((G j).map fun i => cut (b i) (48 * (G i).idxOf j) 48)
def inside (G : Place → List Place) (b : Place → Bytes) (th : Y) (w : Wt) (skip : Nat) (i : Place) : Bytes :=
  let c := (b i).drop (48 * (G i).length + skip)
  (xorB c ((o.ro (.key (sumFor G b i) (.stream th i w))).take c.length)).drop 48

/-- What the coordinator keeps: rid, th, the list of round 1, the common parts as the parties keep them, and the messages of the engine. -/
structure RS where
  (rid th : Y := fun _ => 0)
  rc : List Y := []
  cs : List Common := []
  h : List Msgs := []
variable (hd : E2E.Head) (name : Option Y) (salt : Nat → Bytes)
def coordinatorFirst (b : Place → Bytes) : RS × (Place → Bytes) :=
  let R := U.par hd; let ns := R.places.map fun i => yAt (b i) 0
  let cts := fun j => (keyPlaces R j).map fun i => cut (b i) (64 + 1088 * (keyPlaces R i).idxOf j) 1088
  let rc := R.places.map fun j => (o.ro (.key [] (.rcpt (.cts (cts j)) []))).y
  let rid := pubH o (.rid hd name ns)
  ({ rid := rid, th := pubH o (.first rid ns rc), rc := rc }, fun j => flatY ns ++ (cts j).flatten ++ flatY rc)
/-- The Words of the first two replies of a batch, as the parties keep them. -/
def side (rid : Y) : Side :=
  ⟨fun r => if r = 0 then .salt (salt 0) else
    auditOf (nAud (U.par hd)) (nPairs (U.par hd)) (salt 1) (o.ro (.pub (.audit rid (salt 1)))).byte, fun _ => [], fun _ _ _ => false⟩
/-- **The coordinator** in round n ≥ 2. -/
def coordinatorLater (n : Nat) (s : RS) (b : Place → Bytes) : RS × (Place → Bytes) :=
  let R := U.par hd; let r := n - 2; let G := fun i => peers U hd i n; let run := r < inner R; let x := post R (r - inner R)
  let sum := fun j => if n = 2 then [] else if Speaks R n j then sumFor G b j else List.replicate 48 0
  let t := fun i => if ¬ Speaks R n i then ({} : Text) else (if run then runForm R r i else postForm (grp R) x i).read
    (if n = 2 then b i else inside o G b s.th false (if Goes R n i then 64 * (G i).length else 0) i)
  let m : Msgs := fun i => (t i).m; let h := if run then s.h ++ [m] else s.h
  let c := if run then com R (o.E.xa (rhoAt hd.kh)) s.cs h (side o U hd salt s.rid) else postCom (grp R) x m
  let c' := if run ∧ R.pk ∧ r = 1 then { c with word := .salt (salt 1) } else c
  let v := fun j => if ¬ Hears R n j then noPriv else if run then prv R s.cs h (side o U hd salt s.rid) j else postPrv (grp R) (dg R) x m j
  let tg := fun j i => if Hears R n j then (t i).tag j else []
  let rc := (listed U hd n).map fun j => (o.ro (.key [] (.rcpt (.later (v j) (tg j)) (sum j)))).y
  ({ s with th := pubH o (.view s.th { c' with aux := [rc] }), h := h
            cs := if run then s.cs ++ [{ c with aux := if r = 0 then [s.rc, rc] else if R.kind = .reshare ∧ r = 4 then [] else [rc] }] else s.cs },
   fun j => ({ roots := decide (r = 1 ∧ R.kind = .keygen), rc := 0 } : Plan).wire (⟨⟨c', v j⟩, tg j⟩, sum j, rc))
def coordinator (n : Nat) (s : RS) (b : Place → Bytes) : RS × (Place → Bytes) :=
  if n = 1 then coordinatorFirst o U hd name b else coordinatorLater o U hd salt n s b

/-- The parties of a session: coins, seeds of their keys for ML-KEM, hedges and stored shares; the task, and the salts of the coordinator. -/
structure Crew where
  hd : E2E.Head
  name : Option Y
  per : Place → Nat
  seed : Place → Y
  (kem hedge : Place → Bytes)
  file : Place → Option File
  salt : Nat → Bytes
def Crew.start (C : Crew) (i : Place) : RAns K × SP :=
  hello o U (partyAt C.hd i) C.hd C.name (C.per i) (C.seed i) (Kem.keyGen (C.kem i)).1 (Kem.keyGen (C.kem i)).2 (C.hedge i)
    (fun j => (Kem.keyGen (C.kem j)).1) (C.file i)
structure St where
  P : Place → SP
  out : Place → RAns K
  file : Place → Option File
  rs : RS
/-- The session after the replies to n rounds. -/
def session (C : Crew) : Nat → St
  | 0 => ⟨fun i => (C.start o U i).2, fun i => (C.start o U i).1, fun _ => none, {}⟩
  | n + 1 => let s := session C n; let R := U.par C.hd
    let x := coordinator o U C.hd C.name C.salt (n + 1) s.rs fun i => outOf (s.out i)
    let r := fun j => if (if n = 0 then j ∈ R.places else Hears R (n + 1) j) then
      call o U (s.P j) (if n = 0 then .first else .step) (x.2 j) [] else still (s.P j)
    ⟨fun j => (r j).2.1, fun j => (r j).1, fun j => (r j).2.2.or (s.file j), x.1⟩

/-! A phase among the signers W of the batch R with the key k: the replies to messages 1 and 2, and the end. -/
section Phase
variable (R : Par) (k : Key) (rs : RS) (wh : List Fq) (t : Nat) (I : List Nat) (M : Bytes)
def others (i : Place) : List Place := R.S.filter (· ≠ i)
def echoReply (len : Nat) (b sum : Place → Bytes) (j : Place) : Bytes :=
  let x := fun i => if i ∈ R.S then (postForm R.S (.echo, len, 0) i).read (b i) else {}
  t :: ({ rc := 0 } : Plan).wire (⟨⟨postCom R.S (.echo, len, 0) fun i => (x i).m, noPriv⟩, fun i => (x i).tag j⟩, sum j, [])
def opened1 (b : Place → Bytes) : Place → Bytes := inside o (others R) b (pubH o (.sign rs.th I M)) none 0
def reply1 (b : Place → Bytes) : Place → Bytes := echoReply R t 10 (opened1 o R rs I M b) (sumFor (others R) b)
def reply2 (b : Place → Bytes) : Place → Bytes := echoReply R t (2 * (nonces I).length) b fun _ => []
/-- The late coin, from the messages 1. -/
def psiOf (b : Place → Bytes) : List FP :=
  (valV R.S (fun i => ((postForm R.S (.echo, 10, 0) i).read (opened1 o R rs I M b i)).m.ent) (10, 0)).p
/-- The places that encrypt a response to challenge g, the key of place i at challenge g from the sum of the messages 3, and its encrypted response, opened. -/
def EncResps (g : Nat) (i : Place) : Prop :=
  i ∈ R.S ∧ (R.S.idxOf i + (R.S.length - 1) * ((6 * phNo I + g) * (R.f + 1))) % R.S.length ≤ R.f
def keyFrom (b : Place → Bytes) (i : Place) (g : Nat) : List FP :=
  ((sumV R.S (60 * R.S.length, 0) fun l => (({ sum := (60 * R.S.length, 0) } : Form).read (b l)).m.sum).p.drop (60 * R.S.idxOf i + 10 * g)).take 10
def unlock (b : Place → Bytes) (i : Place) (g : Nat) : Bytes :=
  xorB (cut (b i) (lenP (60 * R.S.length) + 3872 * ((List.range g).filter (EncResps R I · i)).length) 3872)
    ((tab 61 fun c => o.H (encRespPt (keyFrom R b i g) c)).flatMap bytesOf)
/-- The first challenge whose encrypted responses all open. -/
def chalIxOf (b : Place → Bytes) : Option Nat := (List.range (2 * (nonces I).length)).find? fun g =>
  decide (∀ i, EncResps R I g i → (unlock o R I b i g).take 32 = List.replicate 32 0)
def freeIn (b : Place → Bytes) (i : Place) : Bytes := match chalIxOf o R I b with
  | some g => t :: g :: encP (keyFrom R b i g)
  | none => t :: 6 :: encP (List.replicate 10 0)
/-- The response at challenge g before the offset of the challenge: the value at 0 of the opened shares, the public part, and the shift. -/
def shiftAt (ψ : List FP) (g : Nat) : Y := o.H (gPt ψ (g / 2))
def response (ψ : List FP) (b : Place → Bytes) (g n : Nat) : Fq :=
  interp ptQ (R.S.filter (EncResps R I g ·)) (fun i => nat (num (cut (unlock o R I b i g) (32 + 3 * n) 3))) 0 +
    ypub R rs.cs rs.h ((nonces I).getD (g / 2) 0) n + ((offs (shiftAt o ψ g) n : Int) : Fq)
/-- The rounded commitment of the place of challenge g, the offset that gives the challenge c, and the input of Assemble. -/
def wtAt (ψ : List FP) (g : Nat) : Nat → Nat → Int :=
  wShift (o.E.xa k.ρ) (wFull (o.E.xa k.ρ) R rs.cs wh ((nonces I).getD (g / 2) 0)) (shiftAt o ψ g)
def chalAt (wt : Nat → Nat → Int) (κ : Nat) : Sig.NP Int :=
  o.E.chal (o.H (bytesOf (evalH o.H (muProg k M)) ++ Sig.Encode.w1Encode (Sig.Assemble.w1Of (o.E.xa k.ρ) wt κ)))
def offsetOf (wt : Nat → Nat → Int) (c : Sig.NP Int) : Nat := ((best32 (o.E.xa k.ρ) wt).find? fun κ => decide (chalAt o k M wt κ = c)).getD 0
def asmIn (ψ : List FP) (b : Place → Bytes) (g : Nat) (c : Sig.NP Int) : Bytes :=
  let wt := wtAt o R k rs wh I ψ g
  k.pk ++ le 2 (offsetOf o k M wt c) ++ (tab 1536 fun n => le 2 (wt (n / 256) (n % 256)).toNat).flatten ++ encQ (tab 1280 (response o R rs I ψ b g))
end Phase
end
end Threshold.Moulin.Hon
