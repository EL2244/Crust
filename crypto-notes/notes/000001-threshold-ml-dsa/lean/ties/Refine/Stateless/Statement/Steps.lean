import Rust.NunatakStateless.Funs
import Refine.Stateless.Statement.Requests
import Refine.Stateless.Statement.Values
/-!
# An evaluator's start and its steps 6 to 9

Each call, on all incoming bytes, gives the message, the facts, the signature and the kind of abort of Statement.Messages and
Statement.Requests. The values that a party expands from its seeds are given by functions O, and the claims hold for all such
functions. g, w₁, the dealt tags and the stored key tags are those that the call is given, whether true or not.
-/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function
open _root_.Nunatak (NoncePiece ctOf dither)
open Refine.Nunatak (H Fins IsPair IsTag RustTag IsKey IsChallenge)
open nunatak_stateless

/-- Words have 64 bits. -/
def Words64 : Prop := System.Platform.numBits = 64

/-! ## Values -/

/-- The code of the item whose mask covers polynomial p: the nonce for ψ, and the attempt for ψ'. -/
def itemCode (i : Item) (p : Poly) : Bytes := if p.isLeft then le 4 1 ++ le 4 i.1 else le 4 0 ++ le 4 i.1 ++ le 4 i.2
def listing (s : link.Session) : Listing :=
  ⟨s.kind matches .Attempts, s.plan.val, (s.roles.val[0]!).val, (s.roles.val[1]!).val, (s.roles.val[2]!).val,
    bytes s.message.val, s.items.val.map fun x => (x.1.val, x.2.val)⟩
def IsTold : link.Fact → Told → Prop
  | .Rounding ν g, .rounding n x => ν.val = n ∧ Below 8 g.val x
  | .Low ν a, .low n b => ν.val = n ∧ a.val = b
  | .High ν, .high n => ν.val = n
  | _, _ => False
def IsOffered (g : link.Given) (x : Offered) : Prop := IsTold g.fact x.fact ∧ x.proof = match g.proof with
  | .Cookie c => .inl (bytes c.val)
  | .Pair a b => .inr (bytes a.val, bytes b.val)
def IsCarried (d : link.Delivery) (x : Carried) : Prop :=
  d.inbox.val.map (·.map (bytes ·.val)) = x.1 ∧ d.slots.val.map (·.map (bytes ·.val)) = x.2
def IsAsked : link.Request → Asked → Prop
  | .Start s g, .start z l => listing s = z ∧ List.Forall₂ IsOffered g.val l
  | .Next v d, .next w x => bytes v.val = w ∧ IsCarried d x
  | .Replay s g d, .replay z l x => listing s = z ∧ List.Forall₂ IsOffered g.val l ∧ List.Forall₂ IsCarried d.val x
  | _, _ => False
/-- The bytes of a report in a reply, from the bytes f of its fact. -/
def reportBytes (r : link.Reported) (f : Bytes) : Bytes := f ++ bytes r.cookie.val ++ r.directed.val.flatMap (bytes ·.val)

/-! ## The outside calls -/

/-- The MAC, and the values that a seed gives under the key's digest and labels. -/
structure Oracles where
  (mac : Mac) (nonce : Bytes → Bytes → Bytes → ℕ → NoncePiece) (attempt : Bytes → Bytes → Bytes → ℕ → ℕ → AttemptPiece)
  (lasting : Bytes → Bytes → ℕ → ℕ → (Poly → Fin 9 → Fin 256 → Fq) × (Poly → Fin 256 → Tag))
  (mask : Bytes → Bytes → Bytes → Bytes → ℕ → ℕ → Tag)
/-- Under 2^60 bytes. The crate's hashes write lengths in bits, and panic on strings of 2^61 bytes or more. -/
def Brief (x : Slice U8) : Prop := x.val.length < 2 ^ 60
/-- The calls of src/oracle.rs return these values, and view, derive and prf return. -/
structure Runs [nunatak_stateless.Ext] (O : Oracles) : Prop where
  mac : ∀ k p x, Brief p → Brief x → oracle.mac k p x ⦃ r =>
    bytes r.val = .ofFn (O.mac (bytes k.val) (bytes p.val) (bytes x.val)) ⦄
  nonce : ∀ k d m ν, oracle.nonce_piece k d m ν ⦃ r =>
    Nunatak.IsNonce ⟨r.1, r.2⟩ (O.nonce (bytes k.val) (bytes d.val) (bytes m.val) ν.val) ⦄
  attempt : ∀ k d m ν a, oracle.attempt_piece k d m ν a ⦃ r =>
    IsMasks r.1.val r.2.1.val r.2.2.val (O.attempt (bytes k.val) (bytes d.val) (bytes m.val) ν.val a.val) ⦄
  lasting : ∀ k d v w, oracle.lasting k d v w ⦃ r => let y := O.lasting (bytes k.val) (bytes d.val) v.val w.val
    IsRows r.1.val y.1 ∧ IsLasting r.2.val y.2 ⦄
  mask : ∀ k d m i p w, Brief i → oracle.item_mask k d m i p w ⦃ r =>
    IsTag r (O.mask (bytes k.val) (bytes d.val) (bytes m.val) (bytes i.val) p.val w.val) ⦄
  view : ∀ p x, Brief p → Brief x → oracle.view p x ⦃ _ => True ⦄
  derive : ∀ k p x, Brief p → Brief x → oracle.derive k p x ⦃ _ => True ⦄
  prf : ∀ k p x, Brief p → Brief x → oracle.prf k p x ⦃ s => ∃ f, Mldsa.Gives s f 0 ⦄

/-! ## What a party holds -/

/-- What stored keys say of their own parts: whether party e lacks its pair key with l, the public name of that key, and
whether e holds the key tags for the verifier w from the giver g. -/
structure Marks where (lacks : ℕ → ℕ → Bool) (named : ℕ → ℕ → Bytes) (holds : ℕ → ℕ → ℕ → Bool)
/-- The marks of dealt keys: nothing is missing, and no pair key has a name. -/
def Marks.whole : Marks := ⟨fun _ _ => false, fun _ _ => List.replicate 64 0, fun _ _ _ => true⟩
/-- Marks under which nothing is missing, with any names. -/
def Marks.full (named : ℕ → ℕ → Fin 64 → Fin 256) : Marks := ⟨fun _ _ => false, fun e l => .ofFn (named e l), fun _ _ _ => true⟩
/-- The key: ρ and A, t, the pieces, the seeds (each listed by the party that lacks it), the version of the key tags, the key
tags of each prover for each verifier from each giver, whether true or not, the keys of cookies and MACs, and the marks. -/
structure Keys where
  (a : Rho × Mat) (t : Vec 6 Fq) (piece : Party → KeyPiece) (seed : Party → Bytes) (rules : ℕ)
  (U : Party → Party → Party → Poly → Fin 256 → Tag) (Z : Seals) (M : Marks)
/-- Party e holds the pair key of each member of the session and, as an evaluator of attempts, the key tags for the other
evaluator from the dealer. -/
def Keys.Fits (K : Keys) (s : Listing) (e : ℕ) : Prop := (∀ l ∈ [s.D, s.E₁, s.E₂], K.M.lacks e l = false) ∧
  (s.attempts → e ≠ s.D → K.M.holds e (if e = s.E₁ then s.E₂ else s.E₁) s.D)
/-- The report of e on a fact: that of Seals.report, with zeros in place of the MAC for a party whose pair key e lacks. -/
def Keys.report (K : Keys) (mu : Bytes) (e : ℕ) (f : Told) : Bytes := f.bytes ++ K.Z.cookieOf mu e f ++
  (List.range 4).flatMap fun x => if x = e ∨ K.M.lacks e x then List.replicate 32 0 else K.Z.directed mu e e x f
/-- The stored keys of party e. -/
structure HoldsKeys (K : Keys) (e : Party) (k : keys.Keys) : Prop where
  me : k.me.val = e ∧ bytes k.kd.val = K.Z.kd ∧ k.rules.val = K.rules ∧ bytes k.cookie.val = K.Z.cookie e
  key : IsKey k.public K.a K.t ∧ IntsAre k.t0.val (low K.t)
  others : ∀ j : Party, j ≠ e → bytes (k.seeds.val[j.val]!).val = K.seed j ∧ bytes (k.pair.val[j.val]!).val = K.Z.pair e j ∧
    IsPiece (k.pieces.val[j.val]!).val (K.piece j) ∧ ∀ g : Party, g ≠ e → g ≠ j →
      let u := ((k.key_tags.val[j.val]!).val[g.val]!).val
      if K.M.holds e j g then IsLasting u (K.U e j g) else u = []
  marks : ∀ l : Party, k.lacks.val[l.val]! = K.M.lacks e l ∧ bytes (k.names.val[l.val]!).val = K.M.named e l
variable (O : Oracles) (K : Keys)
/-- The setting of the evaluator e in the session s, for the given g, w₁ and dealt tags. -/
def setting (s : Listing) (e : Party) (g : Index → Vec 5 (ZMod 8)) (w1 : Item → Vec 6 (ZMod 16))
    (dealt : Item → Poly → Tag) : Setting :=
  let mu := muOf H (.of K.a K.t) s.msg
  let o := s.model.other e
  let y := O.lasting (K.seed o) K.Z.kd K.rules e
  ⟨K.a, K.t, K.piece, s.msg, s.listed, e, o, fun ν j => O.nonce (K.seed j) K.Z.kd mu ν,
    fun i j => O.attempt (K.seed j) K.Z.kd mu i.1 i.2, g, w1,
    (y.1, y.2, fun _ i p => O.mask (K.seed o) K.Z.kd mu (itemCode i p) (place p) e), K.U e o s.model.D, dealt⟩
/-- The run of the evaluator L.me holds the valid session s, with the pieces of its nonces and attempts. -/
structure Begun (s : Listing) (L : Setting) (r : party.Run) : Prop where
  session : listing r.session = s ∧ s.Valid ∧ r.parties = r.session.roles ∧ r.me.val = L.me ∧ bytes r.mu.val = L.mu
  role : r.role = .First ∧ s.E₁ = L.me ∨ r.role = .Second ∧ s.E₂ = L.me
  nonces : List.Forall₂ (fun (h : party.NonceHeld) ν => h.nu.val = ν.val ∧ (s.attempts → Below 8 h.g.val (L.g ν)) ∧
    ∀ j : Party, j ≠ L.me → Nunatak.IsNonce ⟨h.y.val[j.val]!, h.dither.val[j.val]!⟩ (L.X ν j) ∧
      Below q (h.xi.val[j.val]!).val fun i => ((L.X ν j i).val : Fq)) r.nonces.val L.nonces
  xi2 : s.attempts → List.Forall₂ (fun (v : Std.Array (alloc.vec.Vec U32) 4#usize) i => ∀ j : Party, j ≠ L.me →
    Below q (v.val[j.val]!).val (itemPart L.a.2 (L.X i.1 j) (L.P i j)).low) r.xi2.val L.items
/-- The dealt tags: six for each attempt, then five for each nonce. -/
def IsDealt (L : Setting) (l : List RustTag) : Prop := List.Forall₂ IsTag l
  ((L.items.flatMap fun i => lows.map (L.dealt i)) ++ L.nonces.flatMap fun ν => highs.map (L.dealt (ν, 0))) ∧
  ∀ i p, L.dealt i p = L.dealt (maskAt i p) p
/-- After the rounding, the run holds w₁, the challenge and the sums of each attempt, the attempts that opened, and the facts. -/
structure Ready (s : Listing) (L : Setting) (opened : List Item) (told : List Told) (r : party.Run) : Prop where
  begun : s.attempts = true ∧ Begun s L r ∧ IsDealt L r.dealer_tags.val
  attempts : List.Forall₂ (fun (x : party.Attempt) i => x.nu.val = i.1.val ∧ x.a.val = i.2.val ∧
    x.nonce.val = L.nonces.idxOf i.1 ∧ Below 16 x.w1.val (L.w1 i) ∧ bytes x.c_tilde.val = ctOf H L.mu (L.w1 i) ∧
    IsChallenge x.c (L.c i) ∧ IntsAre x.ct0.val (scale (L.c i) (low L.t)) ∧ Below q x.show2.val (L.part L.other i).low ∧
    Below q x.own2.val (L.own i).low) r.attempts.val L.items
  passes : r.passes.val.map (·.map (·.val)) = L.nonces.map fun ν => (opened.find? (·.1 = ν)).map L.items.idxOf
  report : List.Forall₂ IsTold r.report.val told
/-- The call changed the attempts that opened, the facts and the signature alone. -/
def Rest (r r' : party.Run) : Prop := r' = { r with passes := r'.passes, report := r'.report, signature := r'.signature }

/-! ## The claims -/

/-- The call gave the value, or the kind of abort, of the step. -/
def Gives {α β : Type} (r : core.result.Result α Abort) (e : Except Abort β) (rel : α → β → Prop) : Prop :=
  match r, e with
  | .Ok a, .ok b => rel a b
  | .Err x, .error y => x = y
  | _, _ => False
/-- What an evaluator needs to start: a valid session, keys that fit it, and for attempts the facts, which give g. -/
def starts (s : Listing) (e : Party) (l : List Offered) : Except Abort (Index → Vec 5 (ZMod 8)) :=
  if ¬ s.Valid then .error .Order else if ¬ K.Fits s e then .error .Key else if s.attempts then
    (K.Z.needed (muOf H (.of K.a K.t) s.msg) s e l).map fun _ ν => (Seals.rounding l ν).getD 0
  else .ok 0
/-- **The steps** of party e, with the stored keys k. -/
structure Steps [nunatak_stateless.Ext] (e : Party) (k : keys.Keys) : Prop where
  outside : ∀ s l, (e.val ≠ (listing s).D ∧ e.val ≠ (listing s).E₁ ∧ e.val ≠ (listing s).E₂) →
    (listing s).msg.length ≤ 2 ^ 16 → party.Run.start k s l = ok (.Err .Order)
  invalid : ∀ s l, ¬ (listing s).Valid → party.Run.start k s l = ok (.Err .Order)
  /-- A member whose keys do not fit a valid session refuses it, in each role. -/
  lacking : ∀ s l, (listing s).Valid → (e.val = (listing s).D ∨ e.val = (listing s).E₁ ∨ e.val = (listing s).E₂) →
    ¬ K.Fits (listing s) e → party.Run.start k s l = ok (.Err .Key)
  start : ∀ s (l : Slice link.Given) l' w1 dealt, (e.val = (listing s).E₁ ∨ e.val = (listing s).E₂) →
    (listing s).msg.length ≤ 2 ^ 16 → List.Forall₂ IsOffered l.val l' → l'.length ≤ 5120 →
    party.Run.start k s l ⦃ r => Gives r (starts K (listing s) e l') fun y g =>
      Begun (listing s) (setting O K (listing s) e g w1 dealt) y.1 ∧ y.1.session = s ∧ y.1.report.val = [] ∧
      y.1.reported_until.val = 0 ∧ y.1.signature = none ∧ y.1.round.val = 0 ∧ y.1.done = false ∧
      y.2.out.val = [none, none, none] ∧ y.2.report.val = [] ∧ y.2.signature = none ∧ y.2.done = false ⦄
  roundings : ∀ s L r (h : Slice U32) (g : Item → Vec 5 (ZMod 8)), Begun s L r → s.attempts = false → r.report.val = [] →
    nats h.val = (s.listed.flatMap fun i => .ofFn fun j => (g i j).val) → party.Run.record_roundings r h ⦃ r' =>
      r' = { r with report := r'.report } ∧ List.Forall₂ IsTold r'.report.val (s.listed.map fun i => .rounding i.1 (g i)) ⦄
  prepare : ∀ s g w1 dealt r (h : Slice U32) told, let L := setting O K s e g w1 dealt
    s.attempts = true → Begun s L r → IsDealt L r.dealer_tags.val → List.Forall₂ IsTold r.report.val told →
    nats h.val = (L.items.flatMap fun i => .ofFn fun j => (w1 i j).val) → party.Run.prepare_attempts r k h ⦃ r' =>
      r' = { r with attempts := r'.attempts, passes := r'.passes } ∧ Ready s L [] told r' ⦄
  six : ∀ s g w1 dealt r opened told, let L := setting O K s e g w1 dealt
    K.Fits s e → Ready s L opened told r → party.Run.step_six r k ⦃ m => bytes m.val = L.step6 ⦄
  seven : ∀ s g w1 dealt r (x : Slice U8), let L := setting O K s e g w1 dealt
    K.Fits s e → Ready s L [] [] r → party.Run.step_seven r k x ⦃ y r' => Rest r r' ∧ r'.signature = r.signature ∧
      Gives y (L.step7 (bytes x.val)) fun m z => bytes m.val = z.1 ∧ Ready s L z.2.2 z.2.1 r' ⦄
  eight : ∀ s g w1 dealt r (x : Slice U8), let L := setting O K s e g w1 dealt
    K.Fits s e → Ready s L [] [] r → party.Run.step_eight r k x ⦃ y r' => Rest r r' ∧ r'.signature = r.signature ∧
      Gives y (L.step8 (bytes x.val)) fun m z => bytes m.val = z.1 ∧ Ready s L [] z.2 r' ⦄
  nine : ∀ s g w1 dealt r (x6 : Bytes) z (x : Slice U8), let L := setting O K s e g w1 dealt
    K.Fits s e → L.step7 x6 = .ok z → Ready s L z.2.2 z.2.1 r → r.signature = none → party.Run.step_nine r k x ⦃ y r' => Rest r r' ∧
      Gives y (L.step9 z.2.2 (bytes x.val)) fun _ u => Ready s L z.2.2 (z.2.1 ++ u.1) r' ∧
        r'.signature.map (bytes ·.val) = u.2 ⦄
  reported : ∀ (r : party.Run) told, r.me.val = e → List.Forall₂ IsTold r.report.val told → told.length < 2 ^ 20 →
    party.Run.reported r k ⦃ l => List.Forall₂ (fun (x : link.Reported) f => IsTold x.fact f ∧
      reportBytes x f.bytes = K.report (bytes r.mu.val) e f) l.val (told.drop r.reported_until.val) ⦄
/-- The dealer's tags for the prover P and the verifier W, at a dealer whose run holds the pieces of L. -/
def Deals [nunatak_stateless.Ext] (e : Party) (k : keys.Keys) : Prop := ∀ (r : party.Run) s (P W : Usize) g w1, s.Valid → s.attempts = true →
  listing r.session = s → s.D = e → (P.val = s.E₁ ∧ W.val = s.E₂ ∨ P.val = s.E₂ ∧ W.val = s.E₁) →
  let L := setting O K s (.ofNat _ W.val) g w1 0
  let tags (i : Item) := itemTags L.κ (label L.mu) i (itemPart K.a.2 (L.X i.1 L.me) (L.P i L.me))
  bytes r.mu.val = L.mu →
  List.Forall₂ (fun (h : party.NonceHeld) ν => h.nu.val = ν.val ∧
    Below q (h.xi.val[W.val]!).val fun i => ((L.X ν L.me i).val : Fq)) r.nonces.val L.nonces →
  List.Forall₂ (fun (v : Std.Array (alloc.vec.Vec U32) 4#usize) i =>
    Below q (v.val[W.val]!).val (itemPart K.a.2 (L.X i.1 L.me) (L.P i L.me)).low) r.xi2.val L.items →
  party.Run.dealer_tags_for r k P W ⦃ y => bytes y.val = ((L.items.flatMap fun i => lows.map (tags i)) ++
    L.nonces.flatMap fun ν => highs.map (tags (ν, 0))).flatMap Nunatak.tagBytes ⦄
/-- Requests are read as Statement.Requests reads them, and the rules of a session are tested as it states them. -/
structure Reads : Prop where
  request : ∀ x : Slice U8, link.Request.decode x ⦃ r =>
    Gives r ((readAsked (bytes x.val)).elim (.error .Malformed) .ok) IsAsked ⦄
  valid : ∀ s, link.Session.valid s ⦃ b => b = true ↔ (listing s).Valid ⦄
  fact : ∀ f y, IsTold f y → link.Fact.encode f ⦃ b => bytes b.val = y.bytes ⦄
/-- **The evaluators' calls are the steps on bytes.** -/
def Evaluates : Prop := Words64 → Reads ∧ ∀ [nunatak_stateless.Ext] (O : Oracles) (K : Keys) e k, Runs O → K.Z.mac = O.mac →
  HoldsKeys K e k → Steps O K e k ∧ Deals O K e k

end Refine.Stateless
