import Mathlib
/-! # The simulator's state, and the answers that need no hint

The proof treats a general scheme, given by a linear map on integer vectors, an action of challenges, distributions of
keys and nonces, a truncation, a steering rule and a test of the ledger. This file defines the scheme, the state of the
simulator and its answers. The hybrid games that lead to it lie in `Proof/General/Games`. -/

open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General

/-- The uniform distribution. -/
noncomputable def unif (X : Type) [Fintype X] [Nonempty X] : PMF X := PMF.uniformOfFintype X

/-- The types of a scheme. `κ` indexes the coefficients of a nonce, `F` holds the scalars of the sharing, `V` the responses and `G`
the commitments. `Pa` holds the parties, `Wh` the opened high bits, `Cm` the digests of commitments, `CT` the values of the
challenge hash, `W1` the candidates, `Ch` the challenges and `Kc` the classes. Steering lists `K2` candidates. -/
structure Ty where
  κ : Type
  F : Type
  V : Type
  G : Type
  Pa : Type
  Wh : Type
  Cm : Type
  CT : Type
  W1 : Type
  Msg : Type
  Ch : Type
  Sig : Type
  Kc : Type
  Salt : Type
  K2 : ℕ
  [fκ : Fintype κ] [dκ : DecidableEq κ]
  [fld : Field F] [gV : AddCommGroup V] [mV : Module F V] [fV : Fintype V]
  [gG : AddCommGroup G] [fG : Fintype G]
  [oPa : LinearOrder Pa] [fPa : Fintype Pa]
  [fWh : Fintype Wh] [nWh : Nonempty Wh] [fCm : Fintype Cm] [nCm : Nonempty Cm]
  [fCT : Fintype CT] [nCT : Nonempty CT] [fW1 : Fintype W1] [fMsg : Fintype Msg]
  [fCh : Fintype Ch] [fKc : Fintype Kc] [fSalt : Fintype Salt]

attribute [instance] Ty.fκ Ty.dκ Ty.fld Ty.gV Ty.mV Ty.fV Ty.gG Ty.fG Ty.oPa Ty.fPa Ty.fWh Ty.nWh
  Ty.fCm Ty.nCm Ty.fCT Ty.nCT Ty.fW1 Ty.fMsg Ty.fCh Ty.fKc Ty.fSalt

variable (τ : Ty)

/-- Integer vectors: nonces and secrets. -/
abbrev Ty.Z := τ.κ → ℤ

/-- A session: the message, class and salt, the signers, and the digests of their commitments. -/
abbrev Ty.Ct := (τ.Msg × τ.Kc × τ.Salt) × Finset τ.Pa × (τ.Pa → τ.Cm)

/-- An input of the challenge hash. -/
abbrev Ty.Pt := τ.Msg × τ.W1

/-- What a ledger holds for a session: nothing, a reserve, the challenge that was answered, or a flat charge. Whiteout uses no
flat charge. -/
inductive Entry (Ch : Type) | none | reserved | settled (c : Ch) | flat

/-- A rotation by a signed monomial, on nonces, responses and commitments. -/
structure Rot where
  z : τ.Z ≃+ τ.Z
  v : τ.V →+ τ.V
  g : τ.G ≃+ τ.G

/-- The scheme for one matrix. -/
structure Par where
  /-- The map `[A | I]`. -/
  Abar : τ.Z →+ τ.G
  /-- The part of a vector that a response shows, modulo `q`. -/
  pr : τ.Z →+ τ.V
  /-- A challenge acts on integer vectors, responses and commitments. -/
  Cz : τ.Ch → Matrix τ.κ τ.κ ℤ
  cV : τ.Ch → τ.V →ₗ[τ.F] τ.V
  cG : τ.Ch → τ.G →+ τ.G
  pr_C : ∀ c x, pr (Cz c *ᵥ x) = cV c (pr x)
  Abar_C : ∀ c x, Abar (Cz c *ᵥ x) = cG c (Abar x)
  /-- From a value of the hash to a challenge. -/
  SIB : τ.CT → τ.Ch
  /-- The sum of `g` nonces of a class, and the key. -/
  Dm : τ.Kc → ℕ → PMF τ.Z
  Dk : PMF τ.Z
  /-- The rotation of a party's commitment. -/
  γ : τ.Ct → τ.Pa → Rot τ
  γ_pr : ∀ ct i x, pr ((γ ct i).z x) = (γ ct i).v (pr x)
  γ_Abar : ∀ ct i x, Abar ((γ ct i).z x) = (γ ct i).g (Abar x)
  γ_law : ∀ ct i kc g, (Dm kc g).map (γ ct i).z = Dm kc g
  /-- The high bits that a party opens, their class, and the commitment that they stand for. -/
  Trunc : τ.Kc → τ.G → τ.Wh
  cls : τ.Wh → τ.Kc
  cls_Trunc : ∀ kc x, cls (Trunc kc x) = kc
  Lift : τ.Wh → τ.G
  /-- Steering: the candidates and the pick. -/
  List : τ.Ct → τ.G → τ.G → Fin τ.K2 → τ.W1
  Pick : τ.Ct → τ.G → τ.G → (Fin τ.K2 → τ.Ch) → Option (Fin τ.K2)
  /-- Which sessions steer. -/
  sel : τ.Kc → ℕ → Prop
  pick_flat : ∀ ct, ¬ sel ct.1.2.1 ct.2.1.card → ∃ j0, ∀ t W cs, Pick ct t W cs = some j0
  /-- A public shift of the secret, which is 0 in Whiteout. -/
  δ : τ.G → τ.Z
  /-- The degree of the sharing, the bound on corruption and the allowed numbers of signers. -/
  d : ℕ
  f : ℕ
  f_le : f ≤ d
  allowed : τ.Kc → ℕ → Prop
  allowed_ge : ∀ kc m, allowed kc m → d + 1 ≤ m
  /-- The points of the parties, and the corrupt set. -/
  pt : τ.Pa → τ.F
  pt_inj : Function.Injective pt
  pt_ne : ∀ i, pt i ≠ 0
  C : Finset τ.Pa
  card_C : C.card ≤ f
  /-- The masks on seeds that a corrupt party holds. -/
  k : τ.Ct → τ.Pa × τ.Pa → τ.V
  /-- The test of the ledger at a reserve. -/
  ok : (τ.Ct → Entry τ.Ch) → τ.Ct → Prop
  /-- The verifier: its checks, the high bits that it recomputes, and the hash value in the signature. -/
  normOK : τ.G → τ.Sig → Prop
  w1Of : τ.G → τ.Sig → τ.W1
  ctOf : τ.Sig → τ.CT

/-- The queries: the commitment hash, the challenge hash, commit, reveal, respond and expire. -/
inductive Qry
  | hcm (i : τ.Pa) (wh : τ.Wh) | h (p : τ.Pt) | s1 (i : τ.Pa) (kc : τ.Kc) | s2 (i : τ.Pa) (ct : τ.Ct)
  | s3 (i : τ.Pa) (ct : τ.Ct) (whs : τ.Pa → τ.Wh) | ex (i : τ.Pa) (ct : τ.Ct)

/-- The replies: a refusal, a digest, a value of the challenge hash, an opening or a response. -/
inductive Rsp | bot | cm (x : τ.Cm) | ct (x : τ.CT) | wh (x : τ.Wh) | z (x : τ.V)

/-- All queries with their replies, newest first. -/
abbrev Hist := List (Qry τ × Rsp τ)

/-- The key vector and the shares of the corrupt parties, with 0 at honest ones. -/
abbrev Pub := τ.G × (τ.Pa → τ.V)

/-- What the adversary has seen. -/
abbrev View := Pub τ × Hist τ

/-- A deterministic adversary: its next query and its forgery, from its view. -/
structure Adv where
  next : View τ → Qry τ
  out : View τ → τ.Msg × τ.Sig

variable {τ} (P : Par τ) (𝒜 : Adv τ)

/-- The forgery verifies at a point that the adversary has hashed, and no honest party opened a commitment for its message. -/
def Win (v : View τ) : Prop :=
  let f := 𝒜.out v
  P.normOK v.1.1 f.2 ∧ (Qry.h (f.1, P.w1Of v.1.1 f.2), Rsp.ct (P.ctOf f.2)) ∈ v.2 ∧
    ∀ i ct wh, (Qry.s2 i ct, Rsp.wh wh) ∈ v.2 → ct.1.1 ≠ f.1

/-- The Lagrange coefficient at 0. -/
noncomputable def Par.lam (S : Finset τ.Pa) (i : τ.Pa) : τ.F :=
  ∏ j ∈ S.erase i, P.pt j / (P.pt j - P.pt i)

/-- The mask of party `i`: what it shares with later signers, less what it shares with earlier ones. -/
def mask (S : Finset τ.Pa) (m : τ.Pa × τ.Pa → τ.V) (i : τ.Pa) : τ.V :=
  ∑ j ∈ S.filter (i < ·), m (i, j) - ∑ j ∈ S.filter (· < i), m (j, i)

/-- The class of a session. -/
def Ty.Ct.kc (ct : τ.Ct) : τ.Kc := ct.1.2.1

/-- The number of signers above the bound on corruption. -/
def Par.he (ct : τ.Ct) : ℕ := ct.2.1.card - P.f

/-- The session picks its challenge by steering. All sessions of Whiteout do. -/
def Par.isSel (ct : τ.Ct) : Prop := P.sel ct.kc ct.2.1.card

/-- The honest signers of a session. -/
def Par.HS (ct : τ.Ct) : Finset τ.Pa := ct.2.1 \ P.C

/-- The part of a mask that comes from seeds shared with corrupt signers. -/
def Par.kmask (ct : τ.Ct) (i : τ.Pa) : τ.V := mask (ct.2.1 ∩ P.C) (P.k ct) i

/-- The summed commitment. -/
noncomputable def Par.W (ct : τ.Ct) (whs : τ.Pa → τ.Wh) : τ.G :=
  ∑ j ∈ ct.2.1, (P.γ ct j).g (P.Lift (whs j))

/-- The inputs of the challenge hash at the candidates. -/
def Par.pts (t : τ.G) (ct : τ.Ct) (W : τ.G) (j : Fin τ.K2) : τ.Pt := (ct.1.1, P.List ct t W j)

/-- The challenge that steering picks, if any. -/
def Par.chosen (ct : τ.Ct) (t W : τ.G) (cts : Fin τ.K2 → τ.CT) : Option τ.Ch :=
  (P.Pick ct t W fun j => P.SIB (cts j)).map fun j => P.SIB (cts j)

/-- The entry after a reserve. -/
noncomputable def Par.resv (ct : τ.Ct) : Entry τ.Ch := if P.isSel ct then .reserved else .flat

/-- The entry after a session closes, with a challenge or without. -/
noncomputable def Par.entryOf (ct : τ.Ct) (c : Option τ.Ch) : Entry τ.Ch :=
  if P.isSel ct then (match c with | none => .none | some c => .settled c) else .flat

/-- An update of a function of two arguments. -/
noncomputable def upd2 {A B X : Type} (f : A → B → X) (a : A) (b : B) (x : X) : A → B → X :=
  Function.update f a (Function.update (f a) b x)

/-- The checks at reveal, but for the freshness of the commitment. -/
def Par.chk2 (led : τ.Pa → τ.Ct → Entry τ.Ch) (i : τ.Pa) (ct : τ.Ct) : Prop :=
  i ∉ P.C ∧ i ∈ ct.2.1 ∧ P.allowed ct.kc ct.2.1.card ∧ P.ok (led i) ct

/-- The view after one more query and reply. -/
def say (v : View τ) (q : Qry τ) (r : Rsp τ) : View τ := (v.1, (q, r) :: v.2)

/-- The state with lazy commitments: the view, the table of the commitment hash, the digests that were given out and not yet
opened, all digests seen, the open nonces, the ledgers, and who has revealed in which session. -/
structure Base (τ : Ty) where
  view : View τ
  tc : τ.Pa × τ.Wh → Option τ.Cm
  fr : τ.Pa → τ.Cm → Option τ.Kc
  seen : Finset τ.Cm
  opn : τ.Pa → τ.Ct → Option τ.Z
  led : τ.Pa → τ.Ct → Entry τ.Ch
  bnd : τ.Pa → τ.Ct → Prop

/-- The state at the start. -/
def Base.start (p : Pub τ) : Base τ :=
  ⟨(p, []), fun _ => none, fun _ _ => none, ∅, fun _ _ => none, fun _ _ => .none, fun _ _ => False⟩

/-- The state after one more query and reply. -/
def Base.say (b : Base τ) (q : Qry τ) (r : Rsp τ) : Base τ := { b with view := General.say b.view q r }

/-- A query to the commitment hash. A fresh value that was seen before is refused. -/
noncomputable def Base.hcm (b : Base τ) (i : τ.Pa) (wh : τ.Wh) : PMF (Base τ) :=
  match b.tc (i, wh) with
  | some cm => PMF.pure (b.say (.hcm i wh) (.cm cm))
  | none => (unif τ.Cm).map fun cm => if cm ∈ b.seen then b.say (.hcm i wh) .bot else
      { b.say (.hcm i wh) (.cm cm) with
        tc := Function.update b.tc (i, wh) (some cm), seen := insert cm b.seen }

/-- A commit gives a uniform digest, and no nonce is drawn yet. -/
noncomputable def Base.s1 (b : Base τ) (i : τ.Pa) (kc : τ.Kc) : PMF (Base τ) :=
  if i ∈ P.C then PMF.pure (b.say (.s1 i kc) .bot) else
    (unif τ.Cm).map fun cm => if cm ∈ b.seen then b.say (.s1 i kc) .bot else
      { b.say (.s1 i kc) (.cm cm) with fr := upd2 b.fr i cm (some kc), seen := insert cm b.seen }

/-- A reveal is accepted. -/
def Base.can2 (b : Base τ) (i : τ.Pa) (ct : τ.Ct) : Prop :=
  b.fr i (ct.2.2 i) = some ct.kc ∧ P.chk2 b.led i ct

/-- An accepted reveal: it answers `wh`, programs the commitment hash, keeps the nonce `r` and reserves. -/
noncomputable def Base.bind2 (b : Base τ) (i : τ.Pa) (ct : τ.Ct) (wh : τ.Wh) (r : τ.Z) : Base τ :=
  { b.say (.s2 i ct) (.wh wh) with
    tc := Function.update b.tc (i, wh) (some (ct.2.2 i)), fr := upd2 b.fr i (ct.2.2 i) none,
    seen := b.seen ∪ ct.2.1.image ct.2.2, opn := upd2 b.opn i ct (some r),
    led := upd2 b.led i ct (P.resv ct), bnd := upd2 b.bnd i ct True }

/-- The openings match the digests of the session. -/
def Base.chk3 (b : Base τ) (ct : τ.Ct) (whs : τ.Pa → τ.Wh) : Prop :=
  ∀ j ∈ ct.2.1, P.cls (whs j) = ct.kc ∧ b.tc (j, whs j) = some (ct.2.2 j)

/-- A response after its checks: it closes the session for the party and settles or releases the reserve. -/
noncomputable def Base.close (b : Base τ) (i : τ.Pa) (ct : τ.Ct) (whs : τ.Pa → τ.Wh)
    (c : Option τ.Ch) (r : Rsp τ) : Base τ :=
  { b.say (.s3 i ct whs) r with opn := upd2 b.opn i ct none, led := upd2 b.led i ct (P.entryOf ct c) }

/-- An expiry releases the reserve. -/
noncomputable def Base.ex (b : Base τ) (i : τ.Pa) (ct : τ.Ct) : Base τ :=
  match b.opn i ct with
  | none => b.say (.ex i ct) .bot
  | some _ => { b.say (.ex i ct) .bot with
      opn := upd2 b.opn i ct none, led := upd2 b.led i ct (P.entryOf ct none) }

/-- The reveal of `i` is the last honest one, the other honest signers hold the session open, and the table holds an opening for
each other digest. So the summed commitment is known once `i` opens. -/
def Base.liveLast (b : Base τ) (i : τ.Pa) (ct : τ.Ct) : Prop :=
  (∀ j ∈ P.HS ct, j ≠ i → (b.opn j ct).isSome) ∧
    ∀ j ∈ ct.2.1, j ≠ i → ∃ wh, P.cls wh = ct.kc ∧ b.tc (j, wh) = some (ct.2.2 j)

/-- The opening of a digest in the table. -/
noncomputable def Base.opening (b : Base τ) (ct : τ.Ct) (j : τ.Pa) : τ.Wh :=
  Classical.epsilon fun wh => b.tc (j, wh) = some (ct.2.2 j)

/-- The summed commitment if `i` opens last, to `wh`. -/
noncomputable def Base.Wat (b : Base τ) (i : τ.Pa) (ct : τ.Ct) (wh : τ.Wh) : τ.G :=
  P.W ct (Function.update (b.opening ct) i wh)

/-- The responses given so far, and the values without honest masks behind them. -/
structure Ans (τ : Ty) where
  ans : τ.Ct → τ.Pa → Option τ.V
  con : τ.Ct → τ.Pa → τ.V

/-- No response yet. -/
def Ans.start : Ans τ := ⟨fun _ _ => none, fun _ _ => 0⟩

/-- All other honest signers have responded. -/
def Ans.last (a : Ans τ) (ct : τ.Ct) (i : τ.Pa) : Prop := ∀ j ∈ P.HS ct, j ≠ i → (a.ans ct j).isSome

/-- Records a response. -/
noncomputable def Ans.put (a : Ans τ) (ct : τ.Ct) (i : τ.Pa) (x v : τ.V) : Ans τ :=
  ⟨upd2 a.ans ct i (some v), upd2 a.con ct i x⟩

/-- The last response, which makes the honest masks cancel. -/
noncomputable def Ans.total (a : Ans τ) (ct : τ.Ct) (i : τ.Pa) (x : τ.V) : τ.V :=
  x + ∑ j ∈ (P.HS ct).erase i, (a.con ct j - (a.ans ct j).getD 0)

/-- The uniform commitments that honest signers opened before the last one. -/
abbrev Dfr (τ : Ty) := τ.Ct → τ.Pa → Option τ.G

/-- All other honest signers have revealed. -/
def Base.lastB (b : Base τ) (i : τ.Pa) (ct : τ.Ct) : Prop := ∀ j ∈ P.HS ct, j ≠ i → b.bnd j ct

/-- The number of uniform commitments in a session. -/
noncomputable def Dfr.cnt (df : Dfr τ) (ct : τ.Ct) : ℕ := (Finset.univ.filter fun j => (df ct j).isSome).card

/-- Their rotated sum. -/
noncomputable def Par.dsum (df : Dfr τ) (ct : τ.Ct) : τ.G := ∑ j, (P.γ ct j).g ((df ct j).getD 0)

/-- The last opening, such that the honest commitments sum to `om`. -/
noncomputable def Par.whOf (df : Dfr τ) (ct : τ.Ct) (i : τ.Pa) (om : τ.G) : τ.Wh :=
  P.Trunc ct.kc ((P.γ ct i).g.symm (om - P.dsum df ct))

/-- What an accepted reveal draws: the opening, the nonce that is kept, and the new record. The last honest signer draws one
nonce for `he` signers, the first `he - 1` others open uniform values, and further ones draw their own nonces. -/
noncomputable def draw2 (b : Base τ) (df : Dfr τ) (i : τ.Pa) (ct : τ.Ct) : PMF (τ.Wh × τ.Z × Dfr τ) :=
  if b.lastB P i ct then
    (P.Dm ct.kc (P.he ct)).map fun R => (P.whOf df ct i (P.Abar R), (P.γ ct i).z.symm R, df)
  else if df.cnt ct + 1 < P.he ct then
    (unif τ.G).map fun w => (P.Trunc ct.kc w, 0, upd2 df ct i (some w))
  else (P.Dm ct.kc 1).map fun r => (P.Trunc ct.kc (P.Abar r), r, df)

/-- A table of the challenge hash that is filled on demand. -/
abbrev Tab (τ : Ty) := τ.Pt → Option τ.CT

/-- Fills the points of `E` that are still empty with uniform values. -/
noncomputable def fill (t : Tab τ) (E : Set τ.Pt) : PMF (Tab τ) :=
  (unif (τ.Pt → τ.CT)).map fun g p => if p ∈ E then some ((t p).getD (g p)) else t p

/-- The value at a point. -/
noncomputable def Tab.get (t : Tab τ) (p : τ.Pt) : τ.CT := (t p).getD (Classical.arbitrary _)

/-- The state of the last game without the free part of the challenge hash and the stored responses. -/
structure Y4 (τ : Ty) where
  b : Base τ
  a : Ans τ
  df : Dfr τ
  tp : Tab τ
  opened : τ.Ct → Prop
  live : τ.Ct → Prop
  cnt : τ.Ct → Prop
  rcd : τ.Ct → Option τ.Ch × τ.G

/-- The state at the start. -/
def Y4.start (p : Pub τ) : Y4 τ :=
  ⟨Base.start p, Ans.start, fun _ _ => none, fun _ => none, fun _ => False, fun _ => False,
    fun _ => False,
    fun _ => (none, 0)⟩

/-- The kind of the next query: 0 needs no hint, 1 opens the last honest commitment of a session, 2 gives the last
response, 3 withdraws a session. -/
noncomputable def Y4.op (y : Y4 τ) : Fin 4 :=
  match 𝒜.next y.b.view with
  | .s2 i ct => if y.b.can2 P i ct ∧ y.b.liveLast P i ct then 1 else 0
  | .s3 i ct whs => if (y.b.opn i ct).isSome ∧ y.b.chk3 P ct whs ∧ y.live ct ∧ (y.rcd ct).1.isSome ∧
      y.a.last P ct i then 2 else 0
  | .ex i ct => if (y.b.opn i ct).isSome ∧ y.live ct ∧ P.isSel ct then 3 else 0
  | _ => 0

/-- The points at which a query of kind 0 reads the free part of the challenge hash. -/
noncomputable def Y4.ask (y : Y4 τ) : Set τ.Pt :=
  match 𝒜.next y.b.view with
  | .h p => {x | x = p ∧ y.tp x = none}
  | .s3 i ct whs => if (y.b.opn i ct).isSome ∧ y.b.chk3 P ct whs ∧ ¬ y.opened ct then
      {x | x ∈ Set.range (P.pts y.b.view.1.1 ct (P.W ct whs)) ∧ y.tp x = none} else ∅
  | _ => ∅

/-- A response without its share term and its honest masks. -/
noncomputable def Par.con' (ct : τ.Ct) (i : τ.Pa) (r : τ.Z) : τ.V := (P.γ ct i).v (P.pr r) + P.kmask ct i

/-- A query of kind 0, given the values of the hash at the points that it reads. -/
noncomputable def Y4.plain (y : Y4 τ) (g : τ.Pt → τ.CT) : PMF (Y4 τ) :=
  let q := 𝒜.next y.b.view
  let t := y.b.view.1.1
  let look : τ.Pt → τ.CT := fun p => (y.tp p).getD (g p)
  let bot : PMF (Y4 τ) := PMF.pure { y with b := y.b.say q .bot }
  match q with
  | .hcm i wh => (y.b.hcm i wh).map fun b => { y with b := b }
  | .h p => PMF.pure { y with b := y.b.say q (.ct (look p)) }
  | .s1 i kc => (y.b.s1 P i kc).map fun b => { y with b := b }
  | .s2 i ct => if y.b.can2 P i ct then
      (draw2 P y.b y.df i ct).map fun x => { y with b := y.b.bind2 P i ct x.1 x.2.1, df := x.2.2 } else bot
  | .s3 i ct whs => match y.b.opn i ct with
      | none => bot
      | some r => if y.b.chk3 P ct whs then
          match (if y.opened ct then (y.rcd ct).1
              else P.chosen ct t (P.W ct whs) fun j => look (P.pts t ct (P.W ct whs) j)) with
          | none => PMF.pure { y with b := y.b.close P i ct whs none .bot }
          | some c => (unif τ.V).map fun v =>
              { y with b := y.b.close P i ct whs (some c) (.z v), a := y.a.put ct i (P.con' ct i r) v }
        else bot
  | .ex i ct => PMF.pure { y with b := y.b.ex P i ct }

/-- The party and the session that the next query names. -/
noncomputable def Y4.addr (y : Y4 τ) : Option (τ.Pa × τ.Ct) :=
  match 𝒜.next y.b.view with
  | .s2 i ct => some (i, ct) | .s3 i ct _ => some (i, ct) | .ex i ct => some (i, ct) | _ => none

/-- The candidate that steering picks if the honest commitments sum to `om`. -/
noncomputable def Y4.pick (y : Y4 τ) (i : τ.Pa) (ct : τ.Ct) (cts : Fin τ.K2 → τ.CT) (om : τ.G) :
    Option (Fin τ.K2) :=
  P.Pick ct y.b.view.1.1 (y.b.Wat P i ct (P.whOf y.df ct i om)) fun j => P.SIB (cts j)

/-- The challenge at the guessed candidate `J`. -/
noncomputable def Y4.chal (fit : Y4 τ → τ.Ct → τ.Ch → Prop) (y : Y4 τ) (ct : τ.Ct)
    (J : Option (Fin τ.K2)) (cts : Fin τ.K2 → τ.CT) : Option τ.Ch :=
  J.bind fun j => if P.isSel ct ∨ fit y ct (P.SIB (cts j)) then some (P.SIB (cts j)) else none

/-- After an opening: the answer, the programmed hashes and the record of the challenge. -/
noncomputable def Y4.afterOpen (y : Y4 τ) (i : τ.Pa) (ct : τ.Ct) (c : Option τ.Ch)
    (cts : Fin τ.K2 → τ.CT) (om : τ.G) : Y4 τ :=
  let wh := P.whOf y.df ct i om
  let pts := P.pts y.b.view.1.1 ct (y.b.Wat P i ct wh)
  { y with
    b := y.b.bind2 P i ct wh 0
    tp := fun p => if h : ∃ j, pts j = p then some (cts h.choose) else y.tp p
    opened := Function.update y.opened ct True
    live := Function.update y.live ct True
    cnt := Function.update y.cnt ct True
    rcd := Function.update y.rcd ct (c, om) }

/-- The last response of a session, from the stored hint. -/
noncomputable def Y4.afterReveal (y : Y4 τ) (z : τ.Z) : Y4 τ :=
  match 𝒜.next y.b.view with
  | .s3 i ct whs => match y.b.opn i ct, (y.rcd ct).1 with
      | some r, some c =>
          let x := P.con' ct i r
          let v := y.a.total P ct i (x + P.pr z + P.cV c (P.pr (P.δ y.b.view.1.1)
            - ∑ j ∈ ct.2.1 ∩ P.C, P.lam ct.2.1 j • y.b.view.1.2 j))
          { y with b := y.b.close P i ct whs (some c) (.z v), a := y.a.put ct i x v,
                   live := Function.update y.live ct False }
      | _, _ => y
  | _ => y

/-- After an expiry the session no longer counts on the clock. -/
noncomputable def Y4.afterWithdraw (y : Y4 τ) : Y4 τ :=
  match 𝒜.next y.b.view with
  | .ex i ct => { y with b := y.b.ex P i ct, live := Function.update y.live ct False,
                         cnt := Function.update y.cnt ct False }
  | _ => y

/-- The values of the table at the points asked. -/
noncomputable def restrict (E : Set τ.Pt) (t : Tab τ) : τ.Pt → τ.CT :=
  fun p => if p ∈ E then t.get p else Classical.arbitrary _

/-- The state with the free part of the challenge hash. -/
abbrev X4 (τ : Ty) := Y4 τ × Tab τ

/-- A query of kind 0, with the table filled at the points that it reads. -/
noncomputable def plainX (x : X4 τ) : PMF (X4 τ) :=
  (fill x.2 (x.1.ask P 𝒜)).bind fun t =>
    (x.1.plain P 𝒜 (restrict (x.1.ask P 𝒜) t)).map fun y => (y, t)

/-- The matrix of a challenge, or 0 for none. -/
def Par.CzO (c : Option τ.Ch) : Matrix τ.κ τ.κ ℤ := match c with | none => 0 | some c => P.Cz c

/-- The first state for a key vector, with uniform shares for the corrupt parties. -/
noncomputable def startX (t : τ.G) : PMF (X4 τ) :=
  (unif (τ.Pa → τ.V)).map fun sc =>
    (Y4.start (t, fun i => if i ∈ P.C then sc i else 0), fun _ => none)

/-- The ledger in real numbers: the roots, the spectrum of a challenge at each root, the total widths `s0`, the dilution of a
class, the bound `Bc` on the spectrum that steering keeps, a party's allowance `Bsig`, and the bound `wS` on weights. `FL`,
`wF` and `x` serve flat sessions. -/
structure Led (P : Par τ) where
  Slot : Type
  [fS : Fintype Slot]
  spec : τ.Ch → Slot → ℝ
  s0 : τ.κ → ℝ
  dil : τ.Kc → ℝ
  Bc : ℝ
  FL : ℝ
  Bsig : ℝ
  wS : ℝ
  wF : ℝ
  x : ℝ
  slack : ℝ

attribute [instance] Led.fS

variable {P}

/-- The weight of a session on the clock of the simulator. -/
noncomputable def Led.wgt (L : Led P) (ct : τ.Ct) : ℝ := L.dil ct.kc / P.he ct

/-- The weight of a session in a party's ledger. -/
noncomputable def Led.wt (L : Led P) (ct : τ.Ct) : ℝ := L.dil ct.kc / (P.he ct : ℝ) ^ 2

/-- The spectrum of a challenge, or 0 for none. -/
def Led.specO (L : Led P) (c : Option τ.Ch) (j : L.Slot) : ℝ := match c with | none => 0 | some c => L.spec c j

/-- The charge of an entry at a root. -/
noncomputable def Led.val (L : Led P) (ct : τ.Ct) (j : L.Slot) : Entry τ.Ch → ℝ
  | .none => 0 | .reserved => L.wt ct * L.Bc | .settled c => L.wt ct * L.spec c j | .flat => L.wt ct * L.FL

/-- The inverse covariance of one response at full noise. -/
noncomputable def Led.W0 (L : Led P) : Matrix τ.κ τ.κ ℝ := Matrix.diagonal fun i => 1 / L.s0 i ^ 2

/-- The information on the secret in one response at full noise, as a matrix. -/
noncomputable def Led.gram (L : Led P) (c : Option τ.Ch) : Matrix τ.κ τ.κ ℝ :=
  ((P.CzO c).map (Int.cast : ℤ → ℝ))ᵀ * L.W0 * (P.CzO c).map (Int.cast : ℤ → ℝ)

/-- What the proof asks of a ledger. The test at a reserve keeps each root within the allowance, steering keeps the spectrum
within `Bc`, and a bound at all roots bounds the matrices. -/
structure Led.Sound (L : Led P) : Prop where
  s0_pos : ∀ i, 0 < L.s0 i
  dil_pos : ∀ kc, 0 < L.dil kc
  spec_nonneg : ∀ c j, 0 ≤ L.spec c j
  Bc_pos : 0 < L.Bc
  FL_nonneg : 0 ≤ L.FL
  Bsig_nonneg : 0 ≤ L.Bsig
  wS_pos : 0 < L.wS
  wF_pos : 0 < L.wF
  x_pos : 0 < L.x
  slack_nonneg : 0 ≤ L.slack
  f_le_N : P.f ≤ Fintype.card τ.Pa
  wS_ge : ∀ ct, P.allowed ct.kc ct.2.1.card → P.isSel ct → L.wgt ct ≤ L.wS
  wF_ge : ∀ ct, P.allowed ct.kc ct.2.1.card → ¬ P.isSel ct → L.wgt ct ≤ L.wF
  ok : ∀ e ct, P.ok e ct → ∀ j, ∑ ct', L.val ct' j (e ct') + L.val ct j (P.resv ct) ≤ L.Bsig
  filter : ∀ ct t W cs k, P.isSel ct → P.Pick ct t W cs = some k → ∀ j, L.spec (cs k) j ≤ L.Bc
  diag : ∀ (w : τ.Ct → ℝ) (c : τ.Ct → Option τ.Ch) (b : ℝ), (∀ ct, 0 ≤ w ct) →
    (∀ j, ∑ ct, w ct * L.specO (c ct) j ≤ b) → (b • L.W0 - ∑ ct, w ct • L.gram (c ct)).PosSemidef

/-- The true charge of the flat sessions. -/
noncomputable def Led.flatA (L : Led P) (y : Y4 τ) (j : L.Slot) : ℝ :=
  ∑ ct, if y.opened ct ∧ ¬ P.isSel ct then L.wgt ct * L.specO (y.rcd ct).1 j else 0

/-- Their nominal charge. -/
noncomputable def Led.flatN (L : Led P) (y : Y4 τ) : ℝ :=
  ∑ ct, if y.opened ct ∧ ¬ P.isSel ct then L.wgt ct * L.FL else 0

/-- A flat session keeps the true charge within the slack of the nominal one. -/
def Led.fit (L : Led P) (y : Y4 τ) (ct : τ.Ct) (c : τ.Ch) : Prop :=
  ∀ j, L.flatA y j + L.wgt ct * L.spec c j ≤ L.flatN y + L.wgt ct * L.FL + L.slack

/-- The allowances of `N - f` parties, and the slack. -/
noncomputable def Led.B0 (L : Led P) : ℝ := ((Fintype.card τ.Pa : ℝ) - P.f) * L.Bsig + L.slack

end Whiteout.General
