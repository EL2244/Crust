import Model.TR.RelB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
open MM.Share (groups)
variable {K : Kem1} [Tb K]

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
  | .keygen => Lists c s x σ rid hd 27 R.S R.f (51, groups R.f 1536 + 49) cm.ents
  | .batch => Lists c s x σ rid hd (R.k + 10) R.S R.f (groups R.f 2816, groups R.f (1536 * hd.K)) cm.ents
  | .reshare => Lists c s x σ rid hd 6 R.S R.f (16, 32) cm.ents ∧ Lists c s x σ rid hd 6 R.N R.f' (16, 32) cm.ents
noncomputable def stOf (hd : Head) (cm : Common) : List FP := readLong ptP (c.U.par hd).f (c.U.par hd).S (fun j => (cm.ents j).p) 2816
noncomputable def whOf (hd : Head) (cm : Common) : List Fq :=
  readLong ptQ (c.U.par hd).f (c.U.par hd).S (fun j => (cm.ents j).q) (1536 * hd.K)
/-- The item a has been at the ideal process of place i. -/
def Had (hd : Head) (cs : List Common) (rid : Y) (i : Id) (a : Nat) : Prop := a ∈ (c.U.par hd).codes cs ∨ (rid, i, a) ∈ σ.ret
def Aud (rid : Y) (i : Id) (a : Nat) : Prop :=
  ∃ P m ρ, Open c s x σ P m ρ ∧ ρ.rid = rid ∧ P.i = i ∧ P.round = 4 ∧ P.hd.kind = .batch ∧ a ∈ audOf (c.U.par P.hd) (csOf P)

def PEnt (κ : Kap) (j : Id) (t : Nat) (v : Vec) : Prop :=
  if t = 0 then v = .nil else ∃ u, look σ.pm (κ, j, t - 1) = some u ∧ v = u.ent
def Acc (hd : Head) (κ : Kap) (t : Nat) (cm : Common) : Prop :=
  let R := c.U.par hd
  cm.sum = .nil ∧ cm.word = .none ∧ cm.aux = [] ∧
    Clean R.S cm ∧ (∀ j ∈ R.hon R.S, PEnt σ κ j t (cm.ents j)) ∧ ∃ len, (∀ j ∈ R.S, (cm.ents j).Len len) ∧ FitV R.f R.S cm.ents len
structure PhPub (hd : Head) (k : Key) (cs : List Common) (κ : Kap) (μ : Y) (pcs : List Common) (picks : List (Sig.NP Int)) :
    Prop where
  mu : Again (muProg k κ.2.2.2) μ x.1.τ
  acc : ∀ (t : Nat) cm, pcs[t]? = some cm → Acc c σ hd κ t cm
  hpick : if 2 ≤ pcs.length then Again (picksOf c.E (c.E.xa k.ρ) (c.U.par hd) cs (whOf c hd (cs.getLastD .nil)) μ
      (valV (c.U.par hd).S (pcs.getD 1 .nil).ents (10, 0)).p κ.2.2.1) (some picks) x.1.τ else picks = []
/-- A real phase starts at r = 1, with its share of the late coin under the seal. After the call chalIx th stands still. -/
def PhReal (P : RProc K) (rid : Y) (k : Key) (cs : List Common) (φ : RPhase) : Prop :=
  ((rid, P.th, φ.I, φ.M), P.i) ∈ σ.beg ∧ (φ.over = false → ∃ pcs, pcs.length = φ.r ∧ (1 ≤ φ.r ∧ φ.r ≤ 3) ∧
    PChain x P.th φ.I φ.M (pcs.take 2) φ.th ∧ PhPub c x σ P.hd k cs (rid, P.th, φ.I, φ.M) φ.μ pcs φ.picks ∧
    (φ.r ≠ 1 → PEnt σ (rid, P.th, φ.I, φ.M) P.i φ.r φ.sent ∧ (rid, P.th, φ.I, φ.M) ∈ σ.lau))
def pG (U : Setup) (P : RProc K) : List Id := (P.at U).G.filter (· ≠ P.i)
def PskOk (P : RProc K) : Prop := P.psk.length = P.phases.length ∧ ∀ (t : Nat) φ, P.phases[t]? = some φ →
  ∃ th, Hs x (.sign P.th φ.I φ.M) th ∧ SealedAt x P th none (pG c.U P) (P.psk.getD t 0)
noncomputable def encRespsProg (o key : Sec) (I : List Nat) : List (Sig.NP Int × Nat) → Prog Bytes Y (List Bytes)
  | [] => .ret []
  | a :: l => (encRespProg (E2E.keyOf o (phNo I) a.2) (zShare o key ((nonces I).getD (a.2 / 2) 0) a.1)).bind fun b => (encRespsProg o key I l).map (b :: ·)
structure PhIdeal (P : RProc K) (P' : Proc) (k : Key) (cs : List Common) (κ : Kap) (φ : Phase) : Prop where
  head : φ.I = κ.2.2.1 ∧ φ.M = κ.2.2.2 ∧ (κ, P.i) ∈ σ.beg ∧ Admits z.w.1 P' φ.M
  len : φ.cs.length ≤ 3 ∧ φ.over = false
  pub : PhPub c x σ P.hd k cs κ φ.μ φ.cs φ.picks
  sent : PEnt σ κ P.i φ.cs.length φ.sent
  kept : ∀ t, (look σ.pm (κ, P.i, t)).isSome ↔ t < φ.cs.length
  vals : ∀ t u, look σ.pm (κ, P.i, t) = some u → let R := c.U.par P.hd; let ts := R.kits cs φ.I
    (t = 0 → u.ent = form c.E P.out P.share.sec (.psi φ.I φ.M)) ∧
    (t = 1 → u.ent = form c.E P.out P.share.sec (.v P'.st φ.I (withKits φ.I ts φ.picks))) ∧
    (t = 2 → u.ent = .nil ∧ u.sum = form c.E P.out P.share.sec (.gate φ.I (lag ptP R.S P.i 0) (R.S.idxOf P.i) R.S.length
        ((sides ts).zip (valV R.S (φ.cs.getD 2 .nil).ents (φ.picks.length, 0)).p)) ∧
      Again (encRespsProg P.out P.share.sec φ.I (locked R.f (R.S.idxOf P.i) R.S.length φ.I φ.picks)) u.encResps x.1.τ)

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
  live : (rid, P.i) ∉ σ.fin → P'.dead = false ∧ P'.cs = P.cs ∧ (P.cs ≠ none → P'.sent = P.sent) ∧ P'.st = [] ∧ P'.unused = [] ∧
    P'.phases = []
  last : (rid, P.i) ∈ σ.fin → ∃ cm, Last c s x σ rid P.hd cm ∧ P'.cs = some (csOf P ++ [cm]) ∧ ((rid, P.i) ∉ σ.marked ∨ P.hd.kind = .batch → P'.dead = false) ∧
    if P.hd.kind = .batch then ∃ k, P.hd.kh = some k ∧ (P'.st = stOf c P.hd cm ∧ P'.wh = whOf c P.hd cm) ∧
      (∀ a, a ∈ P'.unused ↔ Had c σ P.hd (csOf P) rid P.i a ∧ ∀ κ ∈ σ.lau, κ.1 = rid → a ∉ κ.2.2.1) ∧
      P'.phases.length = (σ.lau.filter (·.1 = rid)).length ∧
      ∀ (t : Nat) κ φ, (σ.lau.filter (·.1 = rid))[t]? = some κ → P'.phases[t]? = some φ → PhIdeal c x σ z P P' k (csOf P ++ [cm]) κ φ
    else P'.sent = .nil ∧ (∃ d', z.w.1.disk P'.p = some d' ∧ d'.name = .at P'.hd P'.name (fun _ => σ.num rid) (csOf P ++ [cm]) ∧
        d'.key = keyLast c P cm ∧ z.w.2.1.disk P'.p = shareLast c P ∧ .wrote (σ.num rid) P'.p d'.key ∈ z.w.1.log) ∧
      ∀ j ∈ (P.at c.U).G, j ≠ P.i → (⟨σ.num rid, .stored, P.i, j, (csOf P ++ [cm], none), .nil⟩ : PTag) ∈ z.w.1.tags

def Ready (P₀ P : RProc K) (rid : Y) : Prop :=
  P₀.hd.kind = .batch ∧ P₀.round = (c.U.par P₀.hd).k + 10 ∧ (rid, P₀.i) ∈ σ.fin ∧ (look σ.msgs (x.1.name P₀.sk)).isSome ∧
  ∃ cm, Last c s x σ rid P₀.hd cm ∧ ChainB x c.U rid P₀.hd (csOf P₀ ++ [cm]) P.th ∧
    P = { P₀ with cs := some (csOf P₀ ++ [cm]), th := P.th, st := stOf c P₀.hd cm
                  wh := whOf c P₀.hd cm, unused := P.unused, phases := P.phases, psk := P.psk }
def Fits (p : Party) (nm : Y) (m : Bytes) : Prop := m.head? ≠ some 255 ∨ (p, nm) ∈ s.marks
def Began (κ : Kap) (i : Id) : Prop :=
  ∃ P₀ P m₀ hs ρ nm th, Sent c s x P₀ m₀ hs ρ ∧ Sealed c.U x P₀ ∧ ρ.rid = κ.1 ∧ Ready c s x σ P₀ P κ.1 ∧ P₀.i = i ∧ P.th = κ.2.1 ∧
    P₀.name = some nm ∧ Fits s P₀.p nm κ.2.2.2 ∧ Hs x (.sign κ.2.1 κ.2.2.1 κ.2.2.2) th ∧
    Shape κ.2.2.1 ∧ (∀ a ∈ κ.2.2.1, Had c σ P₀.hd (csOf P₀) κ.1 i a) ∧
    .begun P₀.hd κ.1 i κ.2.1 κ.2.2.1 κ.2.2.2 ∈ s.log ∧ ∀ a ∈ κ.2.2.1, .started κ.1 i a th ∈ s.log
def PhTag (key : KN K) (nm : Tn) (i j : Id) (th : Y) (v : Vec) : Prop :=
  ∃ P m₀ ρ cm, ∃ κ : Kap, ∃ pcs u, Open c s x σ P m₀ ρ ∧ ρ.rid = κ.1 ∧ P.i = i ∧ P.round = (c.U.par P.hd).k + 10 ∧ P.hd.kind = .batch ∧
    Last c s x σ κ.1 P.hd cm ∧ j ∈ (c.U.par P.hd).S ∧ j ≠ i ∧ x.1.name (P.pk j) = key ∧ PChain x κ.2.1 κ.2.2.1 κ.2.2.2 pcs th ∧
    (κ, i) ∈ σ.beg ∧ PEnt σ κ i pcs.length u ∧ v = tval (c.U.par P.hd).f nm u j ∧ (pcs = [] → nm = .sign) ∧ (pcs ≠ [] → κ ∈ σ.lau) ∧
    (κ ∈ σ.lau → (⟨σ.num κ.1, nm, i, j, (csOf P ++ [cm], some (κ.2.2.1, κ.2.2.2, pcs)), v⟩ : PTag) ∈ z.w.1.tags)
/-- P (as it was before the last reply of its batch) has begun κ on th; m is its first message, with tags on th'. -/
structure PSent (P : RProc K) (κ : Kap) (k : Key) (nm th th' : Y) (m : Inner) : Prop where
  rdy : ∃ m₀ hs ρ R, Sent c s x P m₀ hs ρ ∧ Sealed c.U x P ∧ ρ.rid = κ.1 ∧ Ready c s x σ P R κ.1 ∧ R.th = κ.2.1
  key : P.hd.kh = some k ∧ P.name = some nm
  beg : (κ, P.i) ∈ σ.beg
  mu : ∃ μ, Again (muProg k κ.2.2.2) μ x.1.τ
  sign : Hs x (.sign κ.2.1 κ.2.2.1 κ.2.2.2) th
  view : Hs x (.view th .nil) th'
  ent : m.1 = { ent := form c.E P.out P.share.sec (.psi κ.2.2.1 κ.2.2.2) }
  tags : TagsOf c.U x.1 P th' (toG c.U P .wListed) m.1.ent m.2
def PReg (n : KN K) (ρ : PRec K) (m : Inner) : Prop :=
  ∃ P th sk, PSent c s x σ P ρ.κ ρ.k ρ.nm th ρ.th m ∧ (ρ.P.pk = P.pk ∧ ρ.P.i = P.i ∧ ρ.P.hd = P.hd) ∧
    SealedAt x P th none (pG c.U P) sk ∧ x.1.name sk = n ∧ look σ.precs n = some ρ
/-- A tag on a share of a late coin, formed when the phase began. -/
def PEcho (key : KN K) (nm : Tn) (i j : Id) (th : Y) (v : Vec) : Prop :=
  nm = .wListed ∧ ∃ P κ k nm' th₁ m, PSent c s x σ P κ k nm' th₁ th m ∧ P.i = i ∧ j ∈ pG c.U P ∧ x.1.name (P.pk j) = key ∧ v = m.1.ent
/-- The sums of phases. -/
structure PS : Prop where
  recs : ∀ n ρ, look σ.precs n = some ρ → ∃ m, PReg c s x σ n ρ m
  vk : ∀ th i ids l, .vk th i none ids l ∈ x.1.names → (look σ.precs (.vk th i none ids l)).isSome
  pend : ∀ e ∈ x.1.pend, isPh e.sk = true → e.hs = [] ∧ ∃ ρ, PReg c s x σ e.sk ρ e.m
  tag : ∀ k i j th v, look x.1.priv (k, .vtag i j th none) = some v →
    ∃ P κ k' nm th' m, PSent c s x σ P κ k' nm th th' m ∧ P.i = i ∧ j ∈ pG c.U P ∧ x.1.name (P.pk j) = k
def DiskOk (p : Party) (d : RDisk) : Prop :=
  ∃ P ρ d', Core c s x P {} ρ ∧ ρ.x = none ∧ 3 ≤ P.round ∧ Anc σ P ∧ P.p = p ∧ P.th = d.name ∧ P.name = d.old ∧ P.key = some d.key ∧
    (ρ.rid, P.i) ∈ σ.fin ∧ d.pk = (fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j) ∧
    d.share = stored P.hd.kind P.out ((csOf P).getD (if P.hd.kind = .keygen then 22 else 2) .nil).sum ∧
    (look σ.names d.name).map (·.2) = some (σ.num ρ.rid) ∧
    z.w.1.disk (partyI c σ ρ.rid P) = some d' ∧ d'.name = termOf σ.names (some d.name) ∧ d'.key = d.key ∧
    z.w.2.1.disk (partyI c σ ρ.rid P) = d.share
def NameAt (y : Y) (t : Name) (n : Nat) : Prop :=
  ∃ P ρ, Core c s x P {} ρ ∧ ρ.x = none ∧ 3 ≤ P.round ∧ P.th = y ∧ RunAt c s σ z ρ.rid P.hd P.name ∧ n = σ.num ρ.rid ∧
    (ρ.rid, P.i) ∈ σ.fin ∧ t = .at (σ.rid c.cap P.hd P.name ρ.rid).hd (termOf σ.names P.name) (fun _ => n) (csOf P) ∧
    (∃ cs cm, csOf P = cs ++ [cm] ∧ Last c s x σ ρ.rid P.hd cm) ∧ ∃ r, t.root = some r ∧ r ∈ z.w.1.runs
def secretsOf (b : ISt K) (Q : RProc K) : List (KN K) := (Q.seeds ++ Q.rk.map (·.2)).map b.name
def OfRun (k : GK K) (rid : Y) : Prop :=
  (∃ n l h, k.1 = .der n (.run rid l h)) ∨ ∃ salt i a, k.2 = .dither rid salt i a
end

def phName (φ : Phase) : Nat → Tn | 0 => .sign | 1 => .wListed | _ => .gv φ.picks
def PTagsOk (c : Cx) (σ : Sh K) (W : World) : Prop :=
  ∀ rid i P', W.procs[σ.proc rid i]? = some P' → (look σ.hs (rid, i)).isSome → ∀ (t : Nat) κ φ cs, (σ.lau.filter (·.1 = rid))[t]? = some κ →
    P'.phases[t]? = some φ → P'.cs = some cs → ∀ j ∈ ((wide c.U c.cap).par P'.hd).S, j ≠ i → ∀ r v, r ≤ φ.cs.length ∧ r ≤ 2 → PEnt σ κ i r v →
      (⟨σ.num rid, phName φ r, i, j, (cs, some (φ.I, φ.M, φ.cs.take r)), tval ((wide c.U c.cap).par P'.hd).f (phName φ r) v j⟩ : PTag) ∈
        W.tags

end E2E.TR
