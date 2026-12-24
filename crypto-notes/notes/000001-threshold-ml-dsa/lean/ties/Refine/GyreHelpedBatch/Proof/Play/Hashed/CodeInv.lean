import Refine.GyreHelpedBatch.Proof.Play.Hashed.RunsBack
/-! # The invariant that joins the code to the game between -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene}

/-- The forger's keys, the values of the spots, and the crate's keys. -/
structure Lot (c : Scene) where (named : Keys c) (u : (s : Spot c) → s.V) (key : Keys c)
namespace Lot
variable (D : Lot c)
/-- The function, its oracles, and the reduction's keys. -/
def g : (z : Point) → z.V
  | .dig z => D.u (.dig z)
  | .mac z => D.u (.mac z)
  | .val z => lead (D.u (.front z)) (D.u (.back z))
def O : Oracles := oraclesOf D.g
def zero : Keys c := keysOf D.named 0
/-- Hidden spots hold the values of the function under the crate's keys, which are the forger's where a party is corrupt. -/
structure Sound : Prop where
  bad : ∀ r x y, x.Bad ∨ y.Bad → D.key r x y = D.zero r x y
  symm : ∀ r x y, ¬ x.Bad → ¬ y.Bad → D.key r x y = D.key r y x
  hid : ∀ r (z : Point) x y, pairOf c z.inp = some (x, y) → ¬ x.Bad → ¬ y.Bad → HEq (D.u (.hid r z)) (D.g (z.rekey (ofFn (D.key r x y))))
/-- What `fetch` gives. -/
def fetched (r : Run c.p) : List (Point × Bool) → (z : Point) → z.V
  | [] => 0
  | (z, own) :: l => update (fetched r l) z (if own then D.u (.hid r z) else D.g z)
/-- The oracles that name an entry's streams with corrupt helpers. -/
def cor (e : Entry c) : Oracles := oraclesOf (D.fetched e.r (bought D.zero e))
end Lot

variable (D : Lot c) (ω : Table c.p lock) (k : Notes c) (s : Rec c) (T : Tab c) (C : Cells c) (x : Code c) (t : Trace c)
/-! ## Names -/
/-- The spots of a helper's nonce and of a signer's. -/
def nonceSpot (e : Entry c) : Spot c := .hid e.r (.dig (label "nonce", [zeroKey, le 4 e.j, ofFn (c.seed (.inl e.given.1)), ofFn e.given.2]))
def signerSpot (i : Fin c.N) (r : Run c.p) (m n : ℕ) : Spot c := .hid r (.dig (label "signer-nonce", [zeroKey, le 4 i, ofFn (c.seed (.inr m)), le 8 n]))
/-- Nonces that were given out have one number each, and are the digests of read spots. -/
structure Numbered : Prop where
  apart : Apart D.u t
  strange : k.strange ⊆ t.named ∧ k.strange.length < 2 ^ 511
  procs : ∀ n, ∀ e ∈ k.procs n, n < k.helpers ∧ e.given.1 = n ∧ n ∈ k.made.map (·.2)
  made : ∀ s n, (s, n) ∈ k.made → n < 2 ^ 255 ∧ ∃ e ∈ k.procs n, nonceSpot e ∈ t.read ∧ digOf D.u (nonceSpot e) = some s
  given : ∀ s i r m, (s, i, r, m) ∈ k.given → m < k.nonces ∧ m < 2 ^ 255 ∧ ∃ n, signerSpot i r m n ∈ t.read ∧ digOf D.u (signerSpot i r m n) = some s
  once : (k.made.map (·.2)).Nodup ∧ (k.given.map (·.2.2.2)).Nodup
  own : ∀ r z, Spot.hid r (.dig z) ∈ t.read → ∃ x : ℕ ⊕ ℕ, x.elim (· < k.helpers) (· < k.nonces) ∧ x.elim id id < 2 ^ 255 ∧
    z.2.getD 2 [] = ofFn (c.seed x)
/-- The batch `ρ` of the model has the name `rid` in bytes. -/
def RidIs (ρ : Rid c.p) (rid : Bytes) : Prop := ∃ (τ : TaskName) (b : Bytes), b.length = 64 * c.M ∧ ρ.task = c.size τ ∧
  listing c.M (ofFn τ) b ⊆ k.strange ∧ (∀ a, ρ.nonces a = k.helperNo τ a (chunks c.M b a)) ∧
  rid = ofFn (D.O.digest (label "batch") [ofFn (dig ρ.run), ofFn τ, b]) ∧
  (label "batch", [ofFn (dig ρ.run), ofFn τ, b]) ∈ k.seen.map (·.1)
/-- The broadcast that an input of a view stands for, and the digest of common data after a view. -/
def broadcast : Input c.k → Option Bytes
  | .shown o => some (wire (o.flatMap ofFn))
  | .listed ps => some (le 4 c.M ++ (ofFn fun a : Fin c.M => wire (ps.map (·.eval (helperPt a)))).flatten)
  | _ => none
def dgOf (rid : Bytes) (V : List (Input c.k)) : Bytes :=
  (V.filterMap broadcast).foldl (fun d b => ofFn (D.O.digest (label "common") [d, b])) rid
def listsIn {κ : ℕ} (V : List (Input κ)) : ℕ := V.countP (· matches .listed _)
/-- The coin before the degree test's, and the input that a helper hashes for the coin `tag` at the hashed view `V`. -/
def priorCoin (ρ : Rid c.p) (V : List (Input c.k)) : Option (Ext Fq) := T (.coin (.inl (ρ, V.dropLast), .coin (listsIn V - 1)))
def coinPoint (ρ : Rid c.p) (rid : Bytes) (V : List (Input c.k)) : Tag → Inp
  | .coin i => coinInput (g := c.g) ⟨.running, rid, dgOf D rid V, V, [], [], 0⟩ (.coin i)
  | _ => (label "degree", [dgOf D rid V, three (ofFn ((priorCoin T ρ V).getD 0))])
/-- Each coin of a batch in the table is the value of the function at that input. -/
def CoinsOk : Prop := ∀ ρ V tag v, T (.coin (.inl (ρ, V), tag)) = some v → ∃ rid, RidIs D k ρ rid ∧
  ((∀ i, tag ≠ .coin i) → (priorCoin T ρ V).isSome) ∧
  v = fun i : Fin 16 => D.O.values (coinPoint D T ρ rid V tag).1 (coinPoint D T ρ rid V tag).2 i
def CellsOk : Prop := ∀ ρ tk u a b v, C ρ tk u a b = some v → ∃ rid, RidIs D k ρ rid ∧
  flat v = D.O.values (label "deal") [ofFn (D.key ρ.run (.inl a) (.inl b)), rid, [.ofNat 256 (tk + 1), .ofNat 256 u], le 4 a, le 4 b]

/-! ## Helpers -/
structure NodeOk (e : Entry c) (m : Proc c.p c.k) (o : KeyOut c.p lock slots) (y : Node) : Prop where
  pub : IsPublic y.pub (c.setting e.r (o.rho, o.t))
  sk : IsHelperKey y.sk (helperOf D.key e.j e.r o)
  geo : IsGeometry y.geo c.g
  inv : Inv D.O (e.part D.key (GyreHelped.expand o.rho)) (@program (calls D.O)) (Left e.r e.t) y.helper e.y
  fresh : y.sender = none → e.spent = []
  sender : ∀ z ∈ y.sender, e.y.stage = .passed ∧ ∃ outs : Fin e.t → Circuit.Out c.k Fq, HEq (m.signAt GyreHelped.expand ω m.view)
    (Plan.pass outs : Plan c.k Fq _) ∧ IsSender z (senderOf D.key e o outs)
/-- A helper that has joined: its name, digest, coins and streams. -/
structure Joined (e : Entry c) : Prop where
  rid : RidIs D k e.rid e.y.rid
  dg : e.y.dg = dgOf D e.y.rid e.y.view
  links : ∀ U i, U ++ [i] <+: e.y.view → ∀ b ∈ broadcast i, (label "common", [dgOf D e.y.rid U, b]) ∈ k.seen.map (·.1)
  coins : ∀ U r, U ++ [.coin r] <+: e.y.view → ∃ tag f, (skel c e.t).run U = .coin tag f ∧ T (.coin (.inl (e.rid, Input.hashed U), tag)) = some r
  cells : ∀ tk u b, b ∉ c.Ch → (C e.rid tk u e.j b).isSome ∧ (C e.rid tk u b e.j).isSome
/-- The nonce of a helper. -/
def nonceOf' (e : Entry c) : Bytes :=
  ofFn (D.u (.hid e.r (.dig (label "nonce", [zeroKey, le 4 e.j, ofFn (c.seed (.inl e.given.1)), ofFn e.given.2]))) : Dig)
def ProcOk (n : ℕ) (e : Entry c) : Prop := ∃ m o, s.batches[n]? = some m ∧ helperKey GyreHelped.expand slots ω s e.j e.r = some o ∧
  (m.party = .inl e.j ∧ m.run = e.r ∧ m.task = e.t ∧ m.pk = (o.rho, o.t)) ∧
  (e.given.1 = n ∧ e.t = c.size e.given.2 ∧ n < 2 ^ 255 ∧ (k.made.find? (·.2 = n)).map (·.1) = some (nonceOf' D e)) ∧
  (e.y.stage = .start ∨ e.y.stage = .nonces → m = .start (.inl e.j) e.r e.t (o.rho, o.t) ∧ e.y = { Helper.new c.g with stage := e.y.stage }) ∧
  (e.y.stage = .running ∨ e.y.stage = .passed → Live (D.cor e) D.zero ω e m ∧ Joined D k T C e) ∧
  ((e.y.stage = .passed → (m.signAt GyreHelped.expand ω m.view).Passed) ∧ (e.y.stage = .running →
    (∃ f, m.signAt GyreHelped.expand ω m.view = .echo f) → (e.j, Said.echo e.rid e.y.view) ∈ s.said)) ∧
  ∀ g, g ∈ e.spent ↔ (n, g) ∈ s.spent
structure Procs : Prop where
  ok : ∀ n, ∀ e ∈ k.procs n, ProcOk D ω k s T C n e
  echoes : ∀ a rid V, (a, Said.echo rid V) ∈ s.said ↔ (a, rid, V) ∈ k.echoes

/-! ## Hand-offs -/
/-- The label of a hand-off in bytes. -/
def labelAt (y : Spoken c) : Dig := D.O.digest (label "label") y.1
/-- A hand-off's bytes name its label, with the signers in the order `S`. -/
def Formed (y : Spoken c) (S : List (Fin c.N)) : Prop := ∃ (q : GyreHelped.Request) (rid : Bytes) (lane : Fin q.groups.length → Fin c.k → Lane),
  q.Fits ∧ q.Rules (c.setting y.2.rid.run 0) ∧ y.1 = [ofFn (dig y.2.rid.run), rid, q.bytes, shownBytes lane] ∧ S = q.S (c.setting y.2.rid.run 0) ∧
  RidIs D k y.2.rid rid ∧ q.nonces ⊆ k.strange ∧ y.2.req = k.request y.2.rid.run q ∧ y.2.pub = ofFn fun p l => ((lane p l).1, (lane p l).d)
/-- All honest senders have sent this hand-off. -/
def Full (y : Spoken c) : Prop := y ∈ k.labels ∧ ∀ a ∈ y.2.req.senders, a ∉ c.Ch → (a, y) ∈ k.spoken
structure Labels : Prop where
  nodup : (k.labels.map (·.1)).Nodup
  formed : ∀ y ∈ k.labels, (∃ S, Formed D k y S) ∧ Spot.dig (label "label", y.1) ∈ t.read
  spoken : ∀ a y, (a, y) ∈ k.spoken → y ∈ k.labels ∧ (a, Said.label y.2) ∈ s.said ∧
    ∀ g ∈ y.2.req.groups, ∀ j ∈ y.2.req.signers, j ∉ c.Cs → (T (.stream y.2 g a j)).isSome
  once : ∀ a y y', (a, y) ∈ k.spoken → (a, y') ∈ k.spoken → y.2 = y'.2 → y = y'
  said : ∀ a lab, (a, Said.label lab) ∈ s.said → lab.pub ≠ [] ∧ ∃ y, (a, y) ∈ k.spoken ∧ y.2 = lab
  streams : ∀ lab g a j, (T (.stream lab g a j)).isSome → ∃ y, (a, y) ∈ k.spoken ∧ y.2 = lab ∧ g ∈ lab.req.groups
/-- Masks in the table are those of the function under the label in bytes. -/
def MasksOk : Prop := ∀ lab g a j v, T (.stream lab g a j) = some v → ∃ y S, (a, y) ∈ k.spoken ∧ y.2 = lab ∧ g ∈ lab.req.groups ∧ Formed D k y S ∧
    ∀ i < (c.setting lab.rid.run 0).width, (Share.flat S v).getD i 0 =
      GyreHelped.masks D.O (ofFn (D.key lab.rid.run (.inl a) (.inr j))) a j (labelAt D y) g i

/-! ## Signers -/
/-- The model's attempt `a` has the name `n` in bytes and the order `S` of signers. -/
def NameOf (a : Engine.Name c.p) (n : GyreHelped.Name) (S : List (Fin c.N)) : Prop := ∃ y, Full k y ∧ Formed D k y S ∧ y.2 = a.1 ∧
  n = (labelAt D y, .ofNat _ a.2.1, .ofNat _ a.2.2.val) ∧ a.2.1 ∈ a.1.req.groups
/-- The stream of a pair of signers under a digest. -/
def padOf (r : Run c.p) (i j : Fin c.N) (d : Bytes) : ℕ → Fq :=
  let z := padInp (ofFn (D.key r (.inr i) (.inr j))) i j d; D.O.values z.1 z.2
def thirdLink (n : GyreHelped.Name) (y : Engine.Name c.p × Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) : Bytes :=
  nextLink D.O (nextLink D.O (firstLink D.O n y.2.1) (ofFn y.2.2.1)) (ofFn y.2.2.2.1 ++ ofFn y.2.2.2.2)
/-- Pads and values of `G` in the table are those of the function under the digests of the rounds. -/
structure PadsOk : Prop where
  one : ∀ a msg w, T (.pad1 (a, msg)) = some w → ∃ n S, NameOf D k a n S ∧ ∀ i j, i < j → i ∈ a.1.req.signers \ c.Cs → j ∈ a.1.req.signers \ c.Cs →
    w i j = fun p : Fin 308 => padOf D a.1.rid.run i j (firstLink D.O n msg) p
  two : ∀ a msg e w, T (.pad2 (a, msg, e)) = some w → ∃ n S, NameOf D k a n S ∧ ∀ i j, i < j → i ∈ a.1.req.signers \ c.Cs →
    j ∈ a.1.req.signers \ c.Cs → let v := padOf D a.1.rid.run i j (nextLink D.O (firstLink D.O n msg) (ofFn e))
    w i j = (fun p : Fin (5 * 256) => v p, fun p : Fin (6 * 256) => v (1280 + p))
  three : ∀ y w, T (.pad3 y) = some w → ∃ n S, NameOf D k y.1 n S ∧ ∀ i j, i < j → i ∈ y.1.1.req.signers \ c.Cs →
    j ∈ y.1.1.req.signers \ c.Cs → Third.flat S (w i j) = Third.flat S (Third.of S (padOf D y.1.1.rid.run i j (thirdLink D n y)))
  lock : ∀ y v, T (.g y) = some v → ∃ n S, NameOf D k y.1.1 n S ∧
    let z := lockInp (thirdLink D n y.1) y.2.1 y.2.2; v = fun p : Fin 640 => D.O.values z.1 z.2 p
structure HeldOk (i : Fin c.N) (r : Run c.p) (h : GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage) (a : Engine.Name c.p)
    (d : Vec 6 Fq) : Prop where
  named : k.attempt i r h.1 = some a ∧ a.1.rid.run = r ∧ NameOf D k a h.1 h.2.1
  mine : i ∈ h.2.1
  took : ∃ nm, s.took a i = some nm ∧ ∀ b ∈ a.1.req.senders, b ∈ c.Ch → nm a.2.1 b = namedAt D.O D.zero i r h.2.1 h.1.1 a.2.1 b
  pub : a.pub = some (false, d)
  stage : s.msg1 a i = h.2.2.msg ∧ s.e2 a i = h.2.2.reply ∧ s.v3 a i = none
def SignerOk (i : Fin c.N) (r : Run c.p) (z : Holder c) (share : Layer.KeyShare lock c.N) (pk : Rho × Vec 6 Fq)
    (y : gyre_helped.key.Public × sign.Signer) : Prop := IsPublic y.1 (c.setting r pk) ∧ ∃ sp : Signer (c.setting r pk), IsSigner D.O y.2 sp ∧
  (sp.key.me = i ∧ sp.key.share = share ∧ sp.key.K = ω.key r i ∧ sp.key.holder = (fun a => ofFn (D.key r (.inr i) (.inr a))) ∧
    sp.key.helper = fun a => ofFn (D.key r (.inr i) (.inl a))) ∧ sp.nonces = z.live ∧ sp.issued = z.issued ∧
  List.Forall₂ (fun u h => u.1.id = h.1 ∧ u.1.S = h.2.1 ∧ u.2 = h.2.2 ∧ ∀ a d, HeldOk D k s i r h a d →
    u.1.d = d ∧ u.1.share.flat h.2.1 = Share.flat h.2.1 (shareAt T a i (namedAt D.O D.zero i r h.2.1 h.1.1))) sp.held z.held
def HolderOk (i : Fin c.N) (r : Run c.p) (z : Holder c) : Prop := i ∉ c.Cs ∧ (holderKey GyreHelped.expand slots ω s i r).isSome ∧
  (z.live.Nodup ∧ ∀ b ∈ z.live, ∃ m, (b, i, r, m) ∈ k.given ∧ s.nonces[m]? = some (i, true)) ∧
  (∀ h ∈ z.held, ∃ a d, HeldOk D k s i r h a d) ∧ (z.held.map (·.1)).Nodup
structure Signers : Prop where
  ok : ∀ i r, ∀ z ∈ k.signers i r, HolderOk D ω k s i r z
  stored : ∀ i r, (i, r) ∈ k.stored ↔ ∃ rc, (i, r, rc) ∈ s.accepted
  taken : ∀ i r l lab, (i, r, l, lab) ∈ k.taken → ∃ y, Full k y ∧ y.2 = lab ∧ l = labelAt D y ∧ r = lab.rid.run ∧ ∃ nm, (i, lab, nm) ∈ s.takes
  takes : ∀ i lab nm, (i, lab, nm) ∈ s.takes → ∃ l, (i, lab.rid.run, l, lab) ∈ k.taken

/-! ## The whole -/
structure Good : Prop where
  reach : Reach ω s
  procs : Procs D ω k s T C
  labels : Labels D k s T t
  signers : Signers D ω k s
/-- **The book against the record**, with no code and no fresh values. -/
structure Mirror (B : Back c) : Prop where
  numbered : Numbered D k t
  solid : Solid ω B
  noted : ∀ z, Spot.dig z ∈ t.read → (z, D.u (.dig z)) ∈ k.seen
  counts : k.helpers = B.s.batches.length ∧ k.nonces = B.s.nonces.length
  seen : ∀ y ∈ k.seen, y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t.read
  cells : ∀ ρ tk u a b, (B.C ρ tk u a b).isSome → ∃ rid, RidIs D k ρ rid
  good : ∀ C', B.C.Le C' → Good D (tableOf ω C') k B.s B.T B.C t
/-- The logs of the code's game hold what the record holds. -/
structure Logs (st : State c) : Prop where
  taken : ∀ i a nm d, s.took a i = some nm → a.pub = some (false, d) → a.2.1 ∈ a.1.req.groups →
    ∃ n S, NameOf D k a n S ∧ (a.1.rid.run, n, S.map (·.val)) ∈ st.taken
  answered : ∀ a j m, s.msg1 a j = some m → ∃ n S, NameOf D k a n S ∧ (j, a.1.rid.run, n, m) ∈ st.answered
/-- The record of the code's game is the part of key generation. -/
structure KeyPart (s₀ s : Rec c) : Prop where
  same : s₀.keys = s.keys ∧ s₀.born = s.born ∧ s₀.accepted = s.accepted
  said : ∀ a z, keyed z → ((a, z) ∈ s₀.said ↔ (a, z) ∈ s.said)
/-- The crate's parties are those of the book. -/
structure Parties : Prop where
  procs : ∀ n, ∀ e ∈ k.procs n, ∀ m o, s.batches[n]? = some m → helperKey GyreHelped.expand slots ω s e.j e.r = some o →
    ∃ y, x.procs n = some y ∧ NodeOk D ω e m o y
  noProc : ∀ n, k.procs n = none → x.procs n = none
  signers : ∀ i r, ∀ z ∈ k.signers i r, ∀ share pk, holderKey GyreHelped.expand slots ω s i r = some (share, pk) →
    ∃ y, x.signers i r = some y ∧ SignerOk D ω k s T i r z share pk y
  noSigner : ∀ i r, k.signers i r = none → x.signers i r = none
/-- **The code against the book**, where fresh values are those of their spots. -/
structure Coded (st : State c) (B : Back c) : Prop where
  live : ¬ st.failed ∧ ¬ st.void
  keys : KeyPart st.record B.s
  counts : st.helpers = k.helpers ∧ st.nonces = k.nonces
  coins : CoinsOk D k B.T
  cells : CellsOk D k B.C
  masks : MasksOk D k B.T
  pads : PadsOk D k B.T
  logs : Logs D k B.s st
  parties : ∀ C', B.C.Le C' → Parties D (tableOf ω C') k B.s B.T st.code
/-- One request keeps `Mirror` with no bad event. If the code's game answers it at once by `y`, then with no flag and no void the
reply is the reduction's. -/
def Step (D : Lot c) (q : Query c) : Prop := ∀ τ ω k B t v k' B' t', Mirror D ω k t B →
  Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t' → ¬ t'.bad → Mirror D ω k' t' B' ∧
    (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B → host D.key D.g ω q st = pure y →
      y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B'))
end Refine.GyreHelpedBatch.Play.Hashed
