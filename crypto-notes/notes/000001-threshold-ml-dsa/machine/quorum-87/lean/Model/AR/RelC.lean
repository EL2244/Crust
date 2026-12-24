import Model.AR.RelH
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1}

def Again {α : Type} (T : Prog Bytes Y α) (a : α) (τ : Table Bytes Y) : Prop :=
  ∀ τ', (∀ b v, look τ b = some v → look τ' b = some v) → Dist.Eqv (T.run (lazy (univ Y)) τ') (.pure (a, τ'))
def pre : Tn → Bool | .dealt => true | .gate => true | .locked => true | .held => true | .coin => true | .rows => true | _ => false
def csOf (P : RProc K) : List Common := P.cs.getD ((P.t.tr P.i).map (·.com))
def lastRound (R : Par) : Nat := match R.kind with | .keygen => 27 | .batch => R.k + 10 | .reshare => 6

section
variable (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K)
def Two (Q : RProc K) (rid : Y) : Prop := Q ∈ σ.two ∧ Q.rid = some rid
def Anc (P : RProc K) : Prop :=
  ∃ Q ∈ σ.two, Q.p = P.p ∧ Q.hd = P.hd ∧ Q.name = P.name ∧ Q.i = P.i ∧ Q.rid = P.rid ∧ Q.sv = P.sv ∧ Q.pk = P.pk ∧ Q.rk = P.rk ∧
    Q.seeds = P.seeds
structure Reg (n : KN K) (P : RProc K) (m : Inner) (hs : List Nat) (ρ : Rec K) : Prop where
  sent : Sent c s x P m hs ρ
  sealed : Sealed c.U x P
  anc : Anc σ P
  name : x.1.name P.sk = n
  entry : look σ.recs n = some ρ
def Open (P : RProc K) (m : Inner) (ρ : Rec K) : Prop :=
  (∃ hs, Reg c s x σ (x.1.name P.sk) P m hs ρ) ∧ look σ.msgs (x.1.name P.sk) = some m
def Top (P : RProc K) (m : Inner) (ρ : Rec K) : Prop :=
  Open c s x σ P m ρ ∧ ρ.x ≠ none ∧ ∀ Q m' ρ', Open c s x σ Q m' ρ' → ρ'.x ≠ none → ρ'.rid = ρ.rid → Q.i = P.i → Q.round ≤ P.round
def RunAt (rid : Y) (hd : Head) (name : Option Y) : Prop :=
  rid ∈ s.rids ∧ z.w.1.runs[σ.num rid]? = some (σ.rid c.cap hd name rid) ∧ ∀ y, name = some y → (look σ.names y).isSome
def Logged (n : Nat) (nm : Tn) (i j : Id) (cs : List Common) (v : Vec) : Prop :=
  if pre nm then ∃ R ω p t, z.w.2.2.2[n]? = some (some (R, ω, p, t)) ∧ (⟨nm, i, j, cs, v⟩ : Tag) ∈ t.tags
  else (⟨n, nm, i, j, (cs, none), v⟩ : PTag) ∈ z.w.1.tags
def Ent (rid : Y) (r : Nat) (j : Id) (v : Vec) : Prop :=
  ∃ Q m ρ, Open c s x σ Q m ρ ∧ ρ.rid = rid ∧ Q.i = j ∧ Q.round = r ∧ v = m.1.ent
def Lists (rid : Y) (hd : Head) (r : Nat) (G : List Id) (f : Nat) (len : Nat × Nat) (e : Id → Vec) : Prop :=
  (∀ j ∈ (c.U.par hd).hon G, Ent c s x σ rid r j (e j)) ∧ (∀ j ∈ G, (e j).Len len) ∧ FitV f G e len
def Last (rid : Y) (hd : Head) (cm : Common) : Prop :=
  let R := c.U.par hd
  cm.sum = .nil ∧ cm.word = .none ∧ cm.aux = [] ∧ Clean (if hd.kind = .batch then R.S else R.places) cm ∧
  match hd.kind with
  | .keygen => Lists c s x σ rid hd 27 R.S R.f (88, groups R.f 2048 + 86) cm.ents
  | .batch => Lists c s x σ rid hd (R.k + 10) R.S R.f (groups R.f 3840, groups R.f (2048 * hd.K)) cm.ents
  | .reshare => Lists c s x σ rid hd 6 R.S R.f (16, 32) cm.ents ∧ Lists c s x σ rid hd 6 R.N R.f' (16, 32) cm.ents
noncomputable def stOf (hd : Head) (cm : Common) : List FP := readLong ptP (c.U.par hd).f (c.U.par hd).S (fun j => (cm.ents j).p) 3840
noncomputable def whOf (hd : Head) (cm : Common) : List Fq :=
  readLong ptQ (c.U.par hd).f (c.U.par hd).S (fun j => (cm.ents j).q) (2048 * hd.K)
/-- The item a has been reclaimed at some place. Had: it is an item of the batch, or has been reclaimed. -/
def Back (rid : Y) (a : Nat) : Prop := ∃ j I g y, (rid, j, .key I g y, ⟨[1], []⟩) ∈ σ.said ∧ a ∈ back I g
def Had (hd : Head) (cs : List Common) (rid : Y) (a : Nat) : Prop := a ∈ (c.U.par hd).codes cs ∨ Back σ rid a
def Aud (rid : Y) (i : Id) (a : Nat) : Prop :=
  ∃ P m ρ, Open c s x σ P m ρ ∧ ρ.rid = rid ∧ P.i = i ∧ P.round = 4 ∧ P.hd.kind = .batch ∧ a ∈ audOf (c.U.par P.hd) (csOf P)

def pG (U : Setup) (P : RProc K) : List Id := mates U P.hd P.i
def PskOk (P : RProc K) : Prop := P.psk.length = P.phases.length ∧ ∀ (t : Nat) φ, P.phases[t]? = some φ →
  SealedAt x P φ.th1 none (bound c.U P.hd P.i φ.ms) (P.psk.getD t 0)

noncomputable def partyI (rid : Y) (P : RProc K) : Party := partyAt (σ.rid c.cap P.hd P.name rid).hd P.i
def Alike (rid : Y) (P : RProc K) (P' : Proc) : Prop :=
  P'.p = partyI c σ rid P ∧ P'.hd = (σ.rid c.cap P.hd P.name rid).hd ∧ P'.i = P.i ∧ P'.key = P.hd.kh ∧ P'.name = termOf σ.names P.name ∧
    P'.run = some (σ.num rid, fun _ => σ.num rid) ∧ P'.link = fun _ => true
noncomputable def keyLast (P : RProc K) (cm : Common) : Key :=
  if P.hd.kind = .keygen then keyOf c P (csOf P) cm.ents else P.hd.kh.getD (keyOf c P (csOf P) cm.ents)
noncomputable def shareLast (P : RProc K) : Vec :=
  stored P.hd.kind (if P.hd.kind = .keygen then P.out else match P.t.join P.i with
      | some J => (c.U.par P.hd).out (view (alone (c.U.par P.hd) P.i).C P.ω P.i J) P.i (P.t.tr P.i)
      | none => P.out) ((csOf P).getD (if P.hd.kind = .keygen then 22 else 2) .nil).sum
structure Cur (P : RProc K) (rid : Y) (P' : Proc) : Prop where
  alike : Alike c σ rid P P'
  key : z.w.2.1.key (σ.num rid) P.i = P.share
  eng : ∃ ω p t J J', z.w.2.2.2[σ.num rid]? = some (some (c.U.par P.hd, ω, p, t)) ∧ P.t.join P.i = some J ∧ t.join P.i = some J' ∧
    J'.link = (fun _ => true) ∧ J'.key = P.share ∧ (∀ y, Reads P.i (fun _ => .inl ()) y → p.s y = true) ∧
    SEq (c.U.par P.hd) P.i J.known (view (c.U.par P.hd).C ω P.i J').s ∧
    (P.cs = none → (rid, P.i) ∉ σ.fin → t.dead P.i = false ∧ t.tr P.i = P.t.tr P.i ∧
      if P.hd.kind = .batch then p.b P.i = true ∧
        BEq (c.U.par P.hd) P.i (view (alone (c.U.par P.hd) P.i).C P.ω P.i J) (view (c.U.par P.hd).C ω P.i J') else p.b P.i = false)
  out : P.cs ≠ none → z.w.2.1.out (σ.num rid) P.i = P.out
  live : (rid, P.i) ∉ σ.fin → P'.dead = false ∧ P'.cs = P.cs ∧ (P.cs ≠ none → P'.sent = P.sent) ∧ P'.st = []
  last : (rid, P.i) ∈ σ.fin → ∃ cm, Last c s x σ rid P.hd cm ∧ P'.cs = some (csOf P ++ [cm]) ∧ ((rid, P.i) ∉ σ.marked ∨ P.hd.kind = .batch → P'.dead = false) ∧
    if P.hd.kind = .batch then P'.st = stOf c P.hd cm ∧ P'.wh = whOf c P.hd cm
    else P'.sent = .nil ∧ (∃ d', z.w.1.disk P'.p = some d' ∧ d'.name = .at P'.hd P'.name (fun _ => σ.num rid) (csOf P ++ [cm]) ∧
        d'.key = keyLast c P cm ∧ z.w.2.1.disk P'.p = shareLast c P ∧ .wrote (σ.num rid) P'.p d'.key ∈ z.w.1.log) ∧
      ∀ j ∈ (P.at c.U).G, j ≠ P.i → (⟨σ.num rid, .stored, P.i, j, (csOf P ++ [cm], none), .nil⟩ : PTag) ∈ z.w.1.tags

def Ready (P₀ P : RProc K) (rid : Y) : Prop :=
  P₀.hd.kind = .batch ∧ P₀.round = (c.U.par P₀.hd).k + 10 ∧ (rid, P₀.i) ∈ σ.fin ∧ (look σ.msgs (x.1.name P₀.sk)).isSome ∧
  ∃ cm, Last c s x σ rid P₀.hd cm ∧ ChainB x c.U rid P₀.hd (csOf P₀ ++ [cm]) P.th ∧
    P = { P₀ with cs := some (csOf P₀ ++ [cm]), th := P.th, st := stOf c P₀.hd cm
                  wh := whOf c P₀.hd cm, unused := P.unused, phases := P.phases, psk := P.psk }
/-- P (as it was before the last reply of its batch) has taken the request κ on th; m is its first message, with tags on th'. -/
structure PSent (P : RProc K) (κ : Kap) (th th' : Y) (m : Inner) : Prop where
  rdy : ∃ m₀ hs ρ R, Sent c s x P m₀ hs ρ ∧ Sealed c.U x P ∧ ρ.rid = κ.1 ∧ Ready c s x σ P R κ.1 ∧ R.th = κ.2.1
  ok : Shape κ.2.2.1 ∧ Masks c.U P.hd P.i (κ.2.2.2.take 32) ∧ ∀ a ∈ κ.2.2.1, Had c σ P.hd (csOf P) κ.1 a
  log : .begun P.hd κ.1 P.i κ.2.1 κ.2.2.1 κ.2.2.2 ∈ s.log ∧ ∀ a ∈ κ.2.2.1, .started κ.1 P.i a th ∈ s.log
  sign : Hs x (.sign κ.2.1 κ.2.2.1 κ.2.2.2) th
  view : Hs x (.view th .nil) th'
  ent : m.1 = { ent := form c.E P.out P.share.sec (.psi κ.2.2.1 (κ.2.2.2.drop 32)) }
  tags : TagsOf c.U x.1 P th' (toG c.U P .wListed) m.1.ent m.2
def Sends (κ : Kap) (i : Id) : Prop := ∃ P th th' m, PSent c s x σ P κ th th' m ∧ P.i = i
/-- A real phase. From its second message on, its entry v is said. -/
structure PhReal (P : RProc K) (rid : Y) (k : Key) (cs : List Common) (φ : RPhase) : Prop where
  beg : Sends c s x σ (rid, P.th, φ.I, φ.ms ++ φ.M) P.i
  len : φ.ms.length = 32
  sign : Hs x (.sign P.th φ.I (φ.ms ++ φ.M)) φ.th1
  mu : Again (muProg k φ.M) φ.μ x.1.τ
  one : φ.r = 1 → Hs x (.view φ.th1 .nil) φ.th
  two : φ.r ≠ 1 → (∃ cm, PChain x P.th φ.I (φ.ms ++ φ.M) [.nil, cm] φ.th) ∧ φ.picks.length = 2 * (nonces φ.I).length ∧
    (rid, P.i, .v P.st φ.I (withKits φ.I ((c.U.par P.hd).kits cs φ.I) φ.picks), φ.sent) ∈ σ.said
/-- κ is launched: a quorum for A has taken it, as far as its parties are honest. -/
def Bound (κ : Kap) : Prop := ∃ P th th' m L, PSent c s x σ P κ th th' m ∧ Wide c.U P.hd P.i (κ.2.2.2.take 32) L ∧
  ∀ j ∈ (c.U.par P.hd).hon (c.U.par P.hd).S, j ∈ L → Sends c s x σ κ j
def PReg (n : KN K) (ρ : PRec K) (m : Inner) : Prop :=
  ∃ P th sk, PSent c s x σ P ρ.κ th ρ.th m ∧ (ρ.P.pk = P.pk ∧ ρ.P.i = P.i ∧ ρ.P.hd = P.hd) ∧
    SealedAt x P th none (bound c.U P.hd P.i (ρ.κ.2.2.2.take 32)) sk ∧ x.1.name sk = n ∧ look σ.precs n = some ρ ∧
    ρ.P.p = P.p ∧ ρ.P.rk = P.rk ∧ ρ.P.t.tr = P.t.tr
/-- A view tag from i on th was sent by i, or th is launched. -/
def PTagged (i : Id) (th : Y) : Prop := ∃ P κ th' m, PSent c s x σ P κ th th' m ∧ (P.i = i ∨ Bound c s x σ κ)
/-- The sums of phases. -/
def PTied (k : KN K) (i j : Id) (th : Y) : Prop :=
  ∃ P κ th' m, PSent c s x σ P κ th th' m ∧ ((P.i = i ∧ j ∈ pG c.U P ∧ x.1.name (P.pk j) = k) ∨ Bound c s x σ κ)
structure PS : Prop where
  recs : ∀ n ρ, look σ.precs n = some ρ → (∃ m, PReg c s x σ n ρ m) ∨ (Gone x n ∧ Corrupted c.U ρ.P.p)
  vk : ∀ th i ids l, .vk th i none ids l ∈ x.1.names → (look σ.precs (.vk th i none ids l)).isSome
  pend : ∀ e ∈ x.1.pend, isPh e.sk = true → e.hs = [] ∧ ((∃ ρ, PReg c s x σ e.sk ρ e.m) ∨ Gone x e.sk)
  tag : ∀ k i j th v, look x.1.priv (k, .vtag i j th none) = some v → Hot x k ∨
    PTied c s x σ k i j th
/-- Echo tags outside runs: on a share of a late coin, on v, and notes and tickets. -/
def Aside (k : KN K) (nm : Tn) (i j : Id) (th : Y) (v : Vec) : Prop :=
  match nm with
  | .wListed => ∃ P κ th₁ m, PSent c s x σ P κ th₁ th m ∧ P.i = i ∧ v = m.1.ent ∧ j ∈ pG c.U P ∧ x.1.name (P.pk j) = k
  | .gv _ => ∃ (κ : Kap) (cm : Common) (w : What), (∃ P t t' m, PSent c s x σ P κ t t' m ∧ P.i = i ∧ j ∈ pG c.U P ∧ x.1.name (P.pk j) = k) ∧
      PChain x κ.2.1 κ.2.2.1 κ.2.2.2 [.nil, cm] th ∧ w.isV κ.2.2.1 ∧ (κ.1, i, w, v) ∈ σ.said
  | .acc => Noted c s x k i j th v
  | _ => False
/-- said mirrors the log of the ideal world, and late coins leave for launched requests only. -/
structure Heard : Prop where
  same : z.w.1.said = σ.said.map fun e => (σ.num e.1, e.2)
  rids : ∀ e ∈ σ.said, e.1 ∈ s.rids
  psi : ∀ rid j I M v, (rid, j, .psi I M, v) ∈ σ.said → ∃ κ, Bound c s x σ κ ∧ κ.1 = rid ∧ κ.2.2.1 = I ∧ κ.2.2.2.drop 32 = M
def DiskOk (p : Party) (d : RDisk) : Prop :=
  ∃ P ρ d', Core c s x P {} ρ ∧ ρ.x = none ∧ 3 ≤ P.round ∧ Anc σ P ∧ P.p = p ∧ P.th = d.name ∧ P.name = d.old ∧ P.key = some d.key ∧
    (ρ.rid, P.i) ∈ σ.fin ∧ d.pk = (fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j) ∧
    d.share = stored P.hd.kind P.out ((csOf P).getD (if P.hd.kind = .keygen then 22 else 2) .nil).sum ∧
    (look σ.names d.name).map (·.2) = some (σ.num ρ.rid) ∧
    z.w.1.disk (partyI c σ ρ.rid P) = some d' ∧ d'.name = termOf σ.names (some d.name) ∧ d'.key = d.key ∧
    z.w.2.1.disk (partyI c σ ρ.rid P) = d.share
/-- The stored share of a corrupted party stays on its ideal disk. -/
def DiskWas (p : Party) (d : RDisk) : Prop :=
  (look σ.names d.name).isSome ∧ ∃ d', z.w.1.disk (holderOf c.cap σ p (some d.name)) = some d' ∧ d'.name = termOf σ.names (some d.name) ∧
    d'.key = d.key ∧ z.w.2.1.disk (holderOf c.cap σ p (some d.name)) = d.share
def NameAt (y : Y) (t : Name) (n : Nat) : Prop :=
  ∃ rid hd name nl l, Hs x (.rid hd name nl) rid ∧ ChainB x c.U rid hd l y ∧ hd.kind ≠ .batch ∧ RunAt c s σ z rid hd name ∧ n = σ.num rid ∧
    t = .at (σ.rid c.cap hd name rid).hd (termOf σ.names name) (fun _ => n) l ∧
    (∃ cs cm, l = cs ++ [cm] ∧ Last c s x σ rid hd cm) ∧ ∃ r, t.root = some r ∧ r ∈ z.w.1.runs
def secretsOf (b : ISt K) (Q : RProc K) : List (KN K) := (Q.seeds ++ Q.rk.map (·.2)).map b.name
def OfRun (k : GK K) (rid : Y) : Prop :=
  (∃ n l h, k.1 = .der n (.run rid l h)) ∨ ∃ salt i a, k.2 = .dither rid salt i a
end

end E2E.AR
