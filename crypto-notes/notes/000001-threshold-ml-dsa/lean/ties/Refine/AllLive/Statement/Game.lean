import Refine.AllLive.Statement.Calls
import Fips204.Statement.Derived
/-! # The forgery game, played with the translated calls

The dealer and the honest parties of this game are the crate's inner calls (Link). The adversary sends them bytes, and the host
keeps the Rust values that they return. It gives each Commit fresh bytes, passes each state to the signer that made it,
and passes it once. It hands the honest keys to the dealer and the dealer's record to the parties, and it keeps the caps on
Commits and sessions, which the crate does not count. It turns a load away once the party has a signer, so a party that
restarts and loads again is outside the game. A panic, an overflow or an endless loop in translated code counts as a win.
A panic inside ext.rs does not: it makes Computes false, so no Calls holds that instance and the claims are silent. The
verifier is that of the model's game, on the public key in the bytes of the record, and Ends relates it to FIPS 204. The
claim says that such an adversary wins as often as the adversary toModel A wins the model's game, which makes few more
calls, so that the model's bound holds for these calls.

The idealizations are the model's, with one more below. The oracles are independent random tables on the model's points, which the adversary
calls as they are and the code reads on the byte forms of Bytes. The standards' functions are not independent: ExpandS and
H read one SHAKE256, and ML-KEM calls SHAKE256 and SHAKE128 too, while φ is fixed apart from the tables. No theorem covers
this step, and hash.rs enters no bound. The code deals from a hash of the dealer's bytes, the row and the keys, which the
model does not have. It is one more uniform table here. The adversary of this file does not call it, so the claims do not
rest on the secrecy of the dealer's bytes, and Asked prices calls of it. The adversary sees each reply and the reason of each refusal. The model has no
reasons, so the reduction finds them by up to N calls of oracles a move. One key is dealt, and the corrupt parties are
fixed at the start. -/
noncomputable section
namespace AllLive.Tie
open Classical Function MeasureTheory Aeneas Aeneas.Std Rust all_live
open Common hiding fixed
open AllLive (Row Setting Ora Point Binding Room Unbound Req Figures format rows)

/-! ## Tables, and the calls that read them -/
/-- The KEM, a row, the corrupt parties, and the caps on Commits in all and on the sessions that one party binds. -/
structure Setup where (φ : Fns) (r : Row) (C : Finset r.Party) (qc qs : ℕ)
variable (Y : Setup)
abbrev Setup.G : Setting := ⟨Y.r, Y.φ.kem, Y.C, Y.qc, Y.qs⟩
abbrev Setup.Tables := (z : Ora Y.r Y.φ.kem) → z.Ans
instance (z : Ora Y.r Y.φ.kem) : MeasurableSpace z.Ans := ⊤
/-- The points whose fields fit their byte form. A row draws one kind of pieces, so one of the two uses of purpose 1 is left. -/
def Encodable {r : Row} {φ : Fns} : Ora r φ.kem → Prop
  | .inr (.deal _ (.bytes ..)) => r.kind = .narrow
  | .inr (.deal _ (.seed ..)) => r.kind = .stock
  | .inr (.parcelTag _ _ h _) => Fits h
  | .inr (.group rec) => Fits rec.toHead
  | .inr (.session _ mu _ _) => mu.length = 64
  | .inr (.label _ cts) => ∀ k, ∀ c ∈ cts k, c.length = 48
  | _ => True
/-- The hash of a dealing at the row, as a table on the dealer's bytes and the keys. -/
abbrev Setup.Dealings := Dig → (Y.r.Party → Rime.B 1568) → Dig
/-- Outside calls that read the tables. -/
structure Calls where
  (O : Y.Tables → Y.Dealings → Oracles) (X : Y.Tables → Y.Dealings → all_live.Ext)
  runs : ∀ g d, Computes (X := X g d) Y.φ (O g d)
  tables : ∀ g d z, Encodable z → oracle (O g d) z = g z
  dealings : ∀ g d, seedFor (O g d) Y.r = d

/-! ## The game -/
/-- At Deal the keys at honest places are not read. With a Reveal request the adversary names the context and the message
that the application approves. State n is the one that the n-th Commit made. -/
inductive Move
  | deal (keys : Y.r.Party → alloc.vec.Vec U8) | load (i : Y.r.Party) (parcel : Slice U8) | commit (i : Y.r.Party)
  | reveal (n : ℕ) (request ctx msg : Slice U8) | flag (n : ℕ) (seeds : Slice U8) | respond (n : ℕ) (request : Slice U8)
/-- The host turns a move away if it fits no state, passes a cap or asks for a second deal. Else the adversary gets the reason
of the call's refusal, or the strings that the call gives. -/
inductive Said | away | refused (w : Why) | gave (l : List Bytes)
abbrev Replies : Ora Y.r Y.φ.kem ⊕ Move Y → Type := Two Ora.Ans fun _ => Said
/-- The adversary sees the keys of the honest parties. A forgery is a context, a message and a signature. -/
abbrev Player := (Y.r.Party → Option Bytes) → Prog (Ora Y.r Y.φ.kem ⊕ Move Y) (Replies Y) (Bytes × Bytes × Bytes)
inductive Held | committed (c : party.Committed) | revealed (v : party.Revealed) | flagged (f : party.Flagged) | spent
/-- As in the model, with the Rust values in place of the model's, and a mark that a call did not return. -/
structure Play where
  (asked : Bool) (record : Option (alloc.vec.Vec U8)) (signers : Y.r.Party → Option party.Signer)
  (states : List (Y.r.Party × party.Signer × Held)) (bound : List (Binding Y.G)) (broke : Bool)
variable {Y}
def u16 (n : ℕ) : U16 := ⟨BitVec.ofNat 16 n⟩
def listed {α : Type} (l : List α) : Result (Slice α) := if h : l.length ≤ Usize.max then .ok (.from l h) else .fail .panic
/-- The value of a call that returns. -/
def returned {α : Type} (x : Result α) : Option α := if h : ∃ a, x = .ok a then some h.choose else none
section
variable [X : all_live.Ext] (seeds : Y.r.Party → Dig) (coins : Dig)
/-- The keys that the parties' seeds give. -/
def enrolled : Result (Y.r.Party → alloc.vec.Vec U8) := Common.each Y.r.N fun i => dealer.enrol (arr _ (seeds i))
/-- One move, with the parties' seeds, the dealer's bytes and the fresh bytes of a Commit. -/
def serve (fresh : Seed) : Move Y → Play Y → Result (Said × Play Y)
  | .deal keys, s => if s.asked then .ok (.away, s) else do
      let own ← enrolled seeds
      let all ← listed (List.ofFn fun i => if i ∈ Y.C then keys i else own i)
      let row ← params.Row.find (pieces Y.r) (u16 Y.r.T) (u16 Y.r.N)
      let y ← row.elim (.fail .panic) fun row => dealer.deal row all (arr _ coins)
      match y with
      | .Ok (record, parcels) => .ok (.gave (bytes record.val :: owned parcels.val), { s with asked := true, record := record })
      | .Err e => .ok (.refused (why e), { s with asked := true })
  | .load i parcel, s => match s.record with
    | some record => if i ∉ Y.C ∧ s.signers i = none then do
        let y ← party.Signer.load (arr _ (seeds i)) (u16 (i.val + 1)) record.deref parcel
        match y with
        | .Ok x => .ok (.gave [], { s with signers := update s.signers i x })
        | .Err e => .ok (.refused (why e), s)
      else .ok (.away, s)
    | none => .ok (.away, s)
  | .commit i, s => match s.signers i with
    | some x => if s.states.length < Y.qc then do
        let y ← party.Signer.commit x (arr _ fresh)
        match y with
        | .Ok (c, out) => .ok (.gave [bytes out.val], { s with states := s.states ++ [(i, x, .committed c)] })
        | .Err e => .ok (.refused (why e), { s with states := s.states ++ [(i, x, .spent)] })
      else .ok (.away, s)
    | none => .ok (.away, s)
  | .reveal n request ctx msg, s => match s.states[n]? with
    | some (i, x, .committed c) => if Room (G := Y.G) s.bound i then do
        let y ← party.Signer.reveal x c request ctx msg
        match y with
        | .Ok (v, out) => .ok (.gave [bytes out.val], { s with
            states := s.states.set n (i, x, .revealed v), bound := (i, dig v.session, bytes ctx.val, bytes msg.val) :: s.bound })
        | .Err e => .ok (.refused (why e), { s with states := s.states.set n (i, x, .spent) })
      else .ok (.away, s)
    | _ => .ok (.away, s)
  | .flag n sds, s => match s.states[n]? with
    | some (i, x, .revealed v) => do
      let y ← party.Signer.flag x v sds
      match y with
      | .Ok (f, out) => .ok (.gave [bytes out.val], { s with states := s.states.set n (i, x, .flagged f) })
      | .Err e => .ok (.refused (why e), { s with states := s.states.set n (i, x, .spent) })
    | _ => .ok (.away, s)
  | .respond n request, s => match s.states[n]? with
    | some (i, x, .flagged f) => do
      let y ← party.Signer.respond x f request
      match y with
      | .Ok out => .ok (.gave [bytes out.val], { s with states := s.states.set n (i, x, .spent) })
      | .Err e => .ok (.refused (why e), { s with states := s.states.set n (i, x, .spent) })
    | _ => .ok (.away, s)
end
/-- The public key in the bytes of a record, with the matrix of its seed. -/
def keyIn (g : Y.Tables) (record : Bytes) : PK :=
  ⟨part record 3 32, g (.inr (.expandA (part record 3 32))), fun i => .ofNat 1024 (unpackAt record 35 10 i.val)⟩
/-- A call did not return, or the verifier accepts on a context and a message for which no session was bound by all honest
parties. -/
def Wins (g : Y.Tables) (o : Bytes × Bytes × Bytes) (s : Play Y) : Prop := s.broke ∨ ∃ record ∈ s.record,
  value g (accepts AllLive.fips 55 (keyIn g (bytes record.val)) (format o.1 o.2.1) (Fips204.decodeSig o.2.2)) ∧
    o.1.length < 256 ∧ Unbound (G := Y.G) s.bound o.1 o.2.1
variable (K : Calls Y) (A : Player Y)
def host (g : Y.Tables) (d : Y.Dealings) (seeds : Y.r.Party → Dig) (coins : Dig) :
    (y : Ora Y.r Y.φ.kem ⊕ Move Y) → Play Y → PMF (Replies Y y × Play Y)
  | .inl z, s => .pure (g z, s)
  | .inr y, s => (fun fresh : Seed => (returned (serve (X := K.X g d) seeds coins fresh y s)).getD
      (.away, { s with broke := true })) <$> unif Seed
/-- The chance of a win on the tables g, over a uniform table d for the hash of a dealing, of the adversary B d. -/
def played (B : Y.Dealings → Player Y) (g : Y.Tables) : ENNReal := ((unif (Y.r.Party → Dig)).bind fun seeds =>
  (unif Dig).bind fun coins => (unif Y.Dealings).bind fun d => (returned (enrolled (X := K.X g d) seeds)).elim (.pure true) fun own =>
    (lawWith (host K g d seeds coins) (B d fun i => if i ∈ Y.C then none else some (bytes (own i).val))
      ⟨false, none, fun _ => none, [], [], false⟩).map fun z => decide (Wins g z.1 z.2)) true
/-- The same for an adversary that does not read d. -/
def wins : Y.Tables → ENNReal := played K fun _ => A
/-- A mean from above, over tables that are drawn whole from the distributions of the model's oracles. -/
def above (w : Y.Tables → ENNReal) : ℝ := (⨅ (u : Y.Tables → ENNReal) (_ : Measurable u) (_ : w ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => (Ora.law z).toMeasure).toReal
def chance : ℝ := above (wins K A)

/-! ## The adversary of the model's game -/
abbrev Below (Y : Setup) := Prog (Ora Y.r Y.φ.kem ⊕ Req Y.G) (AllLive.Reply Y.G)
def ask (x : Req Y.G) : Below Y x.Rep := call (R := AllLive.Reply Y.G) (.inr x)
def look (x : Point Y.r Y.φ.kem) : Below Y x.Ans := call (R := AllLive.Reply Y.G) (.inl (.inr x))
/-- What the front notes of a state: its digest after Commit, and the digests of its request after Reveal. -/
inductive Mark (r : Row) | committed (cm : Dig) | revealed (cms : r.Party → Dig) | flagged | spent
/-- What the front notes of the game: whether a deal was asked for, the name of the group with the digests of the parcels, the
parties that loaded, the states, and the party of each binding. -/
structure Notes (r : Row) where
  (asked : Bool) (dealt : Option (Dig × (r.Party → Rime.Key))) (loaded : r.Party → Bool) (states : List (r.Party × Mark r))
  (bound : List r.Party)
def Notes.mark {r : Row} (t : Notes r) (n : ℕ) (i : r.Party) (k : Mark r) : Notes r := { t with states := t.states.set n (i, k) }
/-- The front passes each call of an oracle on, and each move as one request at most. It turns away what the host turns
away, and it passes on no bytes that do not decode. It finds the reason of a refusal from the move, its notes and calls of
oracles: one at a deal, one at a load and N at a Flag. -/
def front (ek : AllLive.Input Y.G) :
    (y : Ora Y.r Y.φ.kem ⊕ Move Y) → Notes Y.r → Below Y (Replies Y y × Notes Y.r)
  | .inl z, t => (·, t) <$> call (R := AllLive.Reply Y.G) (.inl z)
  | .inr (.deal keys), t => if t.asked then pure (.away, t) else
    let all := List.ofFn fun i => if i ∈ Y.C then bytes (keys i).val else (ek i).elim [] bs
    match firstBad Y.φ all with
    | some j => pure (.refused (keyWhy Y.φ all j), { t with asked := true })
    | none => ask (.deal fun i => fixed 1568 (keys i).val) >>= fun
      | some d => (fun gid => (.gave (recordBytes Y.r d.1 :: (List.finRange Y.r.N).map fun i => parcelBytes (d.2 i)),
          { t with asked := true, dealt := some (gid, d.1.digests) })) <$> look (.group d.1)
      | none => pure (.refused .nobody, { t with asked := true })
  | .inr (.load i parcel), t => match t.dealt with
    | some (_, digests) => if i ∉ Y.C ∧ t.loaded i = false then
        if parcel.length ≠ parcelLen Y.r then pure (.refused .malformed, t) else
        ask (.load i (parcelOf Y.r (bytes parcel.val))) >>= fun
        | true => pure (.gave [], { t with loaded := update t.loaded i true })
        | false => (fun d => (.refused (if d ≠ digests i then .coordinator else .nobody), t)) <$>
            look (.parcel (parcelOf Y.r (bytes parcel.val)))
      else pure (.away, t)
    | none => pure (.away, t)
  | .inr (.commit i), t => if t.loaded i ∧ t.states.length < Y.qc then
      (fun | some c => (.gave [commitBytes c], { t with states := t.states ++ [(i, .committed c.1)] })
           | none => (.refused .nobody, { t with states := t.states ++ [(i, .spent)] })) <$> ask (.commit i)
    else pure (.away, t)
  | .inr (.reveal n request ctx msg), t => match t.states[n]? with
    | some (i, .committed cm) => if t.bound.count i < Y.qs then
        if request.length ≠ revealLen Y.r then pure (.refused .malformed, t.mark n i .spent) else
        let q := revealOf Y.r (bytes request.val)
        (fun | some sd => (.gave [bs sd], { t.mark n i (.revealed q.1) with bound := i :: t.bound })
             | none => (.refused (if q.1 i ≠ cm then .coordinator else .refused), t.mark n i .spent)) <$>
          ask (.reveal n (bytes ctx.val) (bytes msg.val) q.1 q.2)
      else pure (.away, t)
    | _ => pure (.away, t)
  | .inr (.flag n sds), t => match t.states[n]?, t.dealt with
    | some (i, .revealed cms), some (gid, _) =>
      if sds.length ≠ 48 * Y.r.N then pure (.refused .malformed, t.mark n i .spent) else
      let sd := seedsOf Y.r (bytes sds.val)
      ask (.flag n sd) >>= fun
      | some bits => pure (.gave [bitsBytes bits], t.mark n i .flagged)
      | none => (fun ds => (.refused (((List.finRange Y.r.N).find? fun j => ds j ≠ cms j).elim .nobody fun _ => .coordinator),
          t.mark n i .spent)) <$>
            Common.each Y.r.N fun j => look (.commit gid j (sd j))
    | _, _ => pure (.away, t)
  | .inr (.respond n request), t => match t.states[n]? with
    | some (i, .flagged) => if IsWant (bytes request.val) (wantOf Y.r (bytes request.val)) then
        (fun z => (z.elim (.refused .refused) fun z => .gave [responsesBytes z], t.mark n i .spent)) <$>
          ask (.respond n (wantOf Y.r (bytes request.val)))
      else pure (.refused .malformed, t.mark n i .spent)
    | _ => pure (.away, t)
/-- The reduction runs the adversary once, behind the front, and decodes its signature. -/
def toModel : AllLive.Adversary Y.G := fun ek =>
  (fun z => (z.1.1, z.1.2.1, Fips204.decodeSig z.1.2.2)) <$>
    (A fun i => (ek i).map bs).serve (front ek) ⟨false, none, fun _ => false, [], []⟩

/-! ## The claims -/
/-- The adversary makes at most q calls of oracles and M moves. -/
def Counted (q M : ℕ) : Prop := (∀ i, Law.Calls Sum.isLeft (A i) q) ∧ Sends Sum.isLeft A M
/-- **The game on the code is the model's game behind the front.** The chances agree on each table of the model's oracles,
such as that of the standards' functions, and in the mean. The front adds at most N calls of oracles a move, and no request. -/
def Carried : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Player Y), Y.r ∈ rows →
  (∀ g, wins K A g = Common.fixed g ((AllLive.game Y.G).play (toModel A)) true) ∧
  chance K A = (AllLive.game Y.G).chance (toModel A) ∧
    ∀ q M, Counted A q M → AllLive.Counted (toModel A) (q + Y.r.N * M) M
/-- **The model's bound holds for the inner calls.** At each row the chance of a win against the code is at most the bound of the
model's Theorem 1 at the reduction, under that theorem's premises on the table (F), the pass rate of pieces and the counts.
The adversary does not call the hash of a dealing.
The bound is shown to be small at the stock row for 3 of 5 alone (WithNumbers in Ends). At the other eight rows Lean has
coarse figures F, which make the bound void, and a pass rate that is shown only to be positive. -/
def Secure : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Player Y) (S : Finset Y.r.Party) (α : ℝ)
  (F : Figures Y.r Y.Cᶜ.card α) (q M Qh : ℕ), Y.r ∈ rows → Y.C.card < Y.r.T → Disjoint S Y.C → S.card = Y.r.h → 2 ≤ α →
  0 < Y.r.π → 1 ≤ Y.qs → Counted A q M → Y.qc ≤ M → q + Y.r.N * M + Y.r.work * (M + 2) ≤ Qh →
  chance K A ≤ AllLive.bound Y.G S (toModel A) Qh F
end AllLive.Tie
