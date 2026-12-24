import MoulinCores.Witness.Engine.Signs.World
import MoulinCores.Witness.Engine.When.Truth
import MoulinCores.Witness.Engine.When.Mail

/-! # Signing runs on the engine as specified: three batches

The coordinator draws salts, sends the request, adds the MACs of Join, the messages of each round and those of Verdict, and keeps the chain of digests by
calls of the engine's hash. The signers draw their noise by a sampler. The claims of this file cut one batch into four parts, and they say at which
values all tests of an attempt pass. Both kinds of key share them. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Run.Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
open SeedEngine.Specified.Witness (typed values)
open SeedEngine.Proof.Honest (Hits)
open Frame.Supply (Port Post)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} (K : F.Supply ∅ C') (X : F.Rules ∅ C') (c : p.Crew) {B : Type} {RB : B → Type}
  (write : ℕ → (F.setting ∅ C').Msg → F.Str) (wrap : (F.setting ∅ C').Program → p.Party → ℕ → (F.setting ∅ C').Msg → F.Str) (lead : p.Party)
  (back : Program → (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V)

/-! ## The coordinator -/
/-- A move of the game. -/
def act (x : Bytes ⊕ F.Turn (K.Post B)) : K.Player B RB (Two (fun _ => Out) (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z : K.Post B => z.port.Ans RB) x) :=
  askOn (F.Dg × (p.Party → F.Mac)) (fun z : K.Post B => z.port.Ans RB) x
/-- The set-up and the admissions, as moves. -/
def setUp (pre : Prog B RB Unit) (run : K.setup.H → K.setup.Id) : K.Player B RB Unit := (opening K pre run).via fun z => act K (.inr (.engine z))
/-- The calls of a batch, as moves. A call of the model's hash goes through the pages. -/
def toPost : (z : (F.setting ∅ C').Call) → K.Player B RB (Call.Ans _ z)
  | .hash z => (K.hash.expand z).via fun w => act K (.inr (.engine (.hash w))) | .join j n y _ => act K (.inr (.engine (.join j n y)))
  | .reply j n e _ => act K (.inr (.engine (.reply j n e))) | .verdict j n y => act K (.inr (.engine (.verdict j n y)))
  | .fix _ | .store .. | .aside .. => pure () | .draw _ | .start .. | .result .. | .peek .. => pure none
/-- All preparers draw a salt. -/
def draws (g : F.Dg) : K.Player B RB (p.Party → F.Dg) :=
  (F.preparers c).toList.foldlM (fun t j => (fun a : Option F.Dg => update t j (a.getD g)) <$> act K (.inr (.draw j))) fun _ => g
/-- All preparers take the request. -/
def starts (k : Program) (g : F.Dg) (salt : p.Party → F.Dg) : K.Player B RB (F.Dg × (p.Party → p.Party → F.Mac)) :=
  (F.preparers c).toList.foldlM (fun t j => (fun a : Option (F.Dg × (p.Party → F.Mac)) => a.elim t fun y => (y.1, update t.2 j y.2)) <$>
    act K (.inr (.start j (.inl (order c k g salt))))) (g, 0)
/-- The program of the batch. -/
def prog (k : Program) (g : F.Dg) : (F.setting ∅ C').Program := (order c k g fun _ => g).program' (X.layout (order c k g fun _ => g))
/-- Join, the rounds and Verdict of batch number `n`. The result holds the last digest and the replies. -/
def sends (k : Program) (n : ℕ) (g : F.Dg) (b : F.Dg × (p.Party → p.Party → F.Mac)) : K.Player B RB (F.Dg × F.Values) :=
  let u := plan X c k g 0 (blankTable F C') 0 write lead (back k)
  (post u.prog u.gather write (wrap u.prog) (n + 1) () b.1 b.2).via (toPost K)
/-- The signers take their results. -/
def takes (n : ℕ) : K.Player B RB Unit := (p.signers c).toList.forM fun j => do let _ ← act K (.inr (.collect j (n + 1)))
/-- Batch number `n`. -/
def batch (k : Program) (n : ℕ) (g : F.Dg) : K.Player B RB (F.Dg × F.Values) := do
  let salt ← draws K c g; let b ← starts K c k g salt; let r ← sends K X c write wrap lead back k n g b
  takes K c n; pure r
/-- A pool, a batch of nonces that names it, and a batch of attempts that names the nonce. -/
def prepare (g : F.Dg) : K.Player B RB F.Values := do
  let r₀ ← batch K X c write wrap lead back .kits 0 g; let r₁ ← batch K X c write wrap lead back .nonces 1 r₀.1
  Prod.snd <$> batch K X c write wrap lead back .attempts 2 r₁.1
/-- The public part of the top. -/
def leadOf (a₀ : F.Index) (e : F.Values) : High := fun i => (Order.sumOfCells a₀ e i / 2 ^ (p.r - 4) : ℕ)

/-! ## Premises -/
/-- The window holds each point near its middle, as far as the error of the cells reaches. -/
def Wide (p : Profile) : Prop := 5 ≤ p.r ∧
  ∀ i, p.above i + 16 * (2 * 196 + p.T) + 8 * p.cellError ≤ 16 * 261888 ∧ 16 * 261888 + 16 * (2 * 196 + p.T) + 8 * p.cellError + p.below i < Common.q
/-- The premises that all four runs share. -/
structure Fits (z : Specified.Sizes) (N : Counts) (d : Chains) (a₀ : F.Index) (τ : K.setup.Terms) (run : K.setup.H → K.setup.Id) : Prop where
  (serve : d.Serve p N) (joined : Joined X z.k) (ok : K.Ok X z) (nodes : 60 * F.top / z.k + z.η < 1)
  (room : a₀.val = 0 ∧ 1 ≤ N.tries ∧ 1 ≤ N.tests) (wide : Wide p)
  salts : ∀ k g ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)
  (strings : Strings K X write wrap) (back : ReadsBack X c write lead back)
  (apart : Apart K) (onto : Onto K) (terms : K.serves.fits τ) (ids : Injective run)

/-! ## Under fixed functions -/
section Steps
variable {Q Z β σ : Type} {A : Q → Type} {Y : Z → Type} (ν : Vec 5 Short → PMF Pair) (N : Counts) (H : Bytes → Out) (T : (z : Wire.Table F.rings) → z.Val)
/-- `stepOn` with the sampler `ν`. -/
def stepWith (E : Ports F ∅ C' Q A Z β Y) (h : (z : Q) → σ → PMF (A z × σ)) (key : Key) :
    (x : Bytes ⊕ F.Turn Z) → F.Home ∅ C' × σ → PMF (Two (fun _ => Out) (Turn.Reply β Y) x × F.Home ∅ C' × σ) :=
  under h fun x s => plainOn H T (match x with | .inl z => (·, s) <$> hashed z | .inr x => turnWith ν N E key x s)
end Steps
/-- The ports, with `ps` for the calls of the adversary. -/
def portsWith (ps : (z : K.Post B) → Prog (K.Port B) (Port.Ans RB) (z.port.Ans RB)) :
    Ports F ∅ C' (K.Port B) (Port.Ans RB) (K.Post B) (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB := { K.ports B RB with pass := ps }
/-- All calls but reads of keys go through. -/
def Passing (ps : (z : K.Post B) → Prog (K.Port B) (Port.Ans RB) (z.port.Ans RB)) : Prop := ∀ z, z.reads = false → ps z = call (R := Port.Ans RB) z.port
variable {K} in
/-- The store holds the key, and zero tag keys if the frame has tags, as sharings of degree `f`. -/
def Stock (key : Key) (st : (F.setting ∅ C').Store) : Prop := Filled key st ∧ ∀ k l v y, st k l = some (v, y) →
  v ∈ (F.kind k).W ∧ (F.kind k).pts.Shares ((F.kind k).slot ((F.setting ∅ C').lasSlot k l)) Set.univ p.f y v
variable (key : Key) (st : (F.setting ∅ C').Store) (k : Program) (n : ℕ) (g rid : F.Dg) (a : F.Sources × F.Values) (a₀ : F.Index) (y₀ : p.Party → Pair)
/-- The honest parties are in order and hold the store. -/
def Sound (x : (F.setting ∅ C').Real) : Prop := (SeedEngine.Keyed.Proof.Inv X.profile x ∧ x.known.isSome) ∧ x.store = st
/-- The state before batch `n`. -/
structure Waiting (s : F.Home ∅ C') (x : (F.setting ∅ C').Real) : Prop where
  keyed : s.desk.book.key = some key.pub ∧ s.named = default
  sizes : s.orders.length = n ∧ s.desk.book.requests.length = n
  counts : ∀ j ∈ F.preparers c, s.salts j = n ∧ x.count j = n
  idle : ∀ j m, n ≤ m → s.desk.book.status j m = .idle
  still : Still s
  sound : Sound X st x
/-- All preparers have drawn the salts `salt`, and `b` counts them. -/
def Drawn (salt : p.Party → F.Dg) (b : p.Party → ℕ) (x : (F.setting ∅ C').Real) : Prop :=
  Sound X st x ∧ ∀ j ∈ F.preparers c, b j = n + 1 ∧ x.count j = n + 1 ∧ x.salt j = some (salt j) ∧ x.stood j = st
/-- All preparers wait for the reply to Join, with the private values `w`, and `t` holds the name and their MACs from the table `tb`. -/
def Started (tb : (F.setting ∅ C').Table) (salt : p.Party → F.Dg) (w : p.Party → F.Index → Vec 6 Fq) (t : F.Dg × (p.Party → p.Party → F.Mac))
    (x : (F.setting ∅ C').Real) : Prop := Sound X st x ∧ t.1 = rid ∧ ∀ j ∈ F.preparers c, x.count j = n + 1 ∧
  x.runs j (n + 1) = .joining (Plan.live { plan X c k g 0 tb w write lead (back k) with lasting := st } salt j ⟨rid, []⟩) ∧
  ∀ v ∈ F.preparers c, v ≠ j → t.2 j v = tb.join rid j v
/-- All preparers have passed on a true run on the values `a`, with the replies `out` and the results `res`. No term is void. -/
structure Ran (w : p.Party → F.Index → Vec 6 Fq) (out : F.Values) (z : (F.setting ∅ C').Outs) (res : p.Party → (F.setting ∅ C').Result) : Prop where
  run : (prog X c k g).TrueRun (handOf key a) w ((prog X c k g).inView out)
  terms : k = .attempts → Termed c (order c k g fun _ => g) (prog X c k g) (handOf key a) a₀ w ((prog X c k g).inView out) ∧
    ∀ j ∈ p.signers c, (prog X c k g).inView out (.void a₀ j) = 0
  loose : ∀ x S φ v, (prog X c k g).role x = .loose S φ v → out x = (prog X c k g).truth (handOf key a) w ((prog X c k g).inView out) x
  results : ∀ j ∈ F.preparers c, (res j).digest = rid ∧ (res j).shown = (prog X c k g).showing j ((prog X c k g).inView out) (fun x => some (out x)) ∧
    (∀ κ o sl, (∀ v, (prog X c k g).out κ o = some v → v.wire.slot = sl) → (((res j).held κ o).map (·.point)).getD 0 = (F.kind κ).pts.fill ((F.kind κ).slot sl) C'.1
      ((((prog X c k g).out κ o).map fun v => (prog X c k g).wire v.wire none (handOf key a) ((prog X c k g).inView out)).getD 0) (z κ o) j) ∧
    (a.2 = 0 → ∀ y, (((res j).held .low y).map (·.point)).getD 0 = 0 ∧ (((res j).held .high y).map (·.point)).getD 0 = 0)
/-- The engine after Verdict. -/
def Passed (res : p.Party → (F.setting ∅ C').Result) (x : (F.setting ∅ C').Real) : Prop := Sound X st x ∧ ∀ j ∈ F.preparers c, x.count j = n + 1 ∧
  x.runs j (n + 1) = .passed rid (res j) ∧ x.joined j (n + 1) = some (prog X c k g, rid)
/-- The state after batch `n`, on the noises `y₀`. -/
structure Shut (s : F.Home ∅ C') (out : F.Dg × F.Values) (s' : F.Home ∅ C') (x' : (F.setting ∅ C').Real) : Prop where
  before : Waiting X c key st (n + 1) s' x'
  took : Took c k n ((s.batch g).getD n) s s'
  kept : (∀ j m, m ≠ n → s'.results j m = s.results j m) ∧ out.1 = rid ∧ s'.batch = update s.batch rid (some n) ∧ ∃ salt, s'.orders = s.orders ++ [order c k g salt]
  run : ∃ w z res, Ran X c key k g rid a a₀ w out.2 z res ∧ Passed X c st k n g rid res x' ∧ ∀ j ∈ p.signers c, s'.results j n = some (res j) ∧
    (k = .attempts → w j a₀ = image key.1.2 (y₀ j) ∧ s'.noise (n, 0) j = modq (y₀ j).1)
/-- The functions serve the batch: its requests get the name `rid`, the chain keeps its digest, no coin meets a node, and the seeds give `a` and zeros. -/
structure Serves (h : (z : K.hash.Raw) → K.hash.Ans z) (val : K.streams.short.Streams) : Prop where
  name : ∀ salt, typed h (.name (.inl (order c k g salt))) = rid
  chain : ∀ r d e, (typed h (.chain r d e)).1 = d
  off : ∀ r e, ¬ Hits (prog X c k g) r ((prog X c k g).coins r (typed h (.chain r rid e)).2)
  src : ∀ U, (values h val (prog X c k g) (.seed rid U)).1 = if U = C' then a else (default, 0)
/-- The book has room for the request. -/
structure Room (N : Counts) (s : F.Home ∅ C') : Prop where
  new : ∀ o ∈ s.orders, o.program ≠ k
  room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries
  free : ∀ j ∈ p.signers c, ∀ y, (reqOf F c k ((s.batch g).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n
  fresh : s.batch rid = none

/-- **The four parts of a batch,** and the whole. The values `bare` are the padded terms of the signers without their noise. -/
def Parts : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C') (c : p.Crew) (B : Type) (RB : B → Type)
  write wrap lead back chance (pre : Prog B RB Unit) run h val (Z : Hosted K X chance pre run h val) ps ν N H T (key : Key) st k n g rid a (a₀ : F.Index) m,
  Passing K ps → Joined X m → a₀.val = 0 → (∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) → Strings K X write wrap →
  ReadsBack X c write lead back → Stock key st → Serves K X c k g rid a h val →
  let step := stepWith ν N H T (portsWith K ps) Z.host key; let tb := (values h val (prog X c k g)).table
  ∃ bare : p.Party → Vec 6 Fq, ∀ s x, Waiting X c key st n s x → Room c k n g rid N s →
    (∀ all, Meet all (lawWith step (draws K c g) (s, Z.at' x)) fun r => ∃ b x', r.2 = ({ s with salts := b }, Z.at' x') ∧ Drawn X c st n r.1 b x') ∧
    ∀ y₀ : p.Party → Pair, (k = .attempts → ∀ j ∈ p.signers c, y₀ j ∈ (ν (s.share j (p.signers c) ((s.batch g).getD n, 0))).support ∧
        ¬ Order.Void (bare j + image key.1.2 (y₀ j))) →
      (∀ salt b x₁, Drawn X c st n salt b x₁ → Meet false (lawWith step (starts K c k g salt) ({ s with salts := b }, Z.at' x₁)) fun r => ∃ w x', r.2.2 = Z.at' x' ∧
        Started X c write lead back st k n g rid tb salt w r.1 x' ∧
        JoinedOn key (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) y₀ { s with salts := b } (F.preparers c).toList r.2.1 w) ∧
      (∀ all salt w t s₂ x₂, Started X c write lead back st k n g rid tb salt w t x₂ → (k = .attempts → ∀ j ∈ p.signers c, w j a₀ = image key.1.2 (y₀ j)) →
        Meet all (lawWith step (sends K X c write wrap lead back k n g t) (s₂, Z.at' x₂)) fun r => ∃ x' z res, r.2 = (s₂, Z.at' x') ∧ r.1.1 = rid ∧
          Ran X c key k g rid a a₀ w r.1.2 z res ∧ Passed X c st k n g rid res x') ∧
      (∀ all salt b w s₂ x₃ out z res, (∀ j ∈ F.preparers c, b j = n + 1) →
        JoinedOn key (order c k g salt) n (reqOf F c k ((s.batch g).getD n)) y₀ { s with salts := b } (F.preparers c).toList s₂ w →
        Ran X c key k g rid a a₀ w out z res → Passed X c st k n g rid res x₃ → Meet all (lawWith step (takes K c n) (s₂, Z.at' x₃)) fun r =>
          r.2.2 = Z.at' x₃ ∧ Shut X c key st k n g rid a a₀ y₀ s (rid, out) r.2.1 x₃) ∧
      Meet false (lawWith step (batch K X c write wrap lead back k n g) (s, Z.at' x)) fun r => ∃ x', r.2.2 = Z.at' x' ∧
        Shut X c key st k n g rid a a₀ y₀ s r.1 r.2.1 x'

/-- **One point.** Take a short key that passes its test, and a hash whose challenge at a zero top is admitted. Some values of the hidden seed have zero masks and
a zero nonce. After the pool and the nonces on these values, the chains can give noises under which no term is void. After the attempt on these noises the memory is
ready, and all tests pass. -/
def Point : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (X : F.Rules ∅ C') (c : p.Crew) (N : Counts) (d : Chains) (m : ℕ) (H : Bytes → Out)
  (key : Key) (msg : Bytes) (a₀ : F.Index), d.Serve p N → Joined X m → a₀.val = 0 → Wide p → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 →
  Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) →
  ∃ a : Program → F.Sources × F.Values, (∀ k, (a k).2 = 0 ∧ (a k).1.pool = (default : F.Sources).pool) ∧
    ∀ st (g : F.Dg) (rid : Fin 3 ↪ F.Dg) y s₀ s₁ s₂ o₀ o₁ x₁ x₂, s₀.desk.book.requests = [] → s₀.batch = (fun _ => none) →
      Shut X c key st .kits 0 g (rid 0) (a .kits) a₀ y s₀ o₀ s₁ x₁ → Shut X c key st .nonces 1 (rid 0) (rid 1) (a .nonces) a₀ y s₁ o₁ s₂ x₂ →
      ∀ bare : p.Party → Vec 6 Fq, ∃ y₀ : p.Party → Pair,
        (∀ j ∈ p.signers c, y₀ j ∈ (d.draw (s₂.share j (p.signers c) (1, 0))).support ∧ ¬ Order.Void (bare j + image key.1.2 (y₀ j))) ∧
        ∀ o₂ s₃ x₃, Shut X c key st .attempts 2 (rid 1) (rid 2) (a .attempts) a₀ y₀ s₂ o₂ s₃ x₃ → ∃ V hd,
          ReadyAt c key 2 none hd s₃ V (leadOf a₀ o₂.2) ∧ Pass H key msg V ∧
          ∀ hl : p.Party → ℕ → Option (F.setting ∅ C').Result, ∀ j ∈ F.preparers c, hl j 0 = (x₁.runs j 1).result → hl j 1 = (x₂.runs j 2).result →
            let u := Frame.Home.points { s₃ with results := hl } key j 0 (1, 0) (0, 0)
            let v := hd.zip (Wire.values key ({ lead := update 0 (2, 0) (leadOf a₀ o₂.2) } : Wire.Desk F.rings) V (2, 0) (0, 0)) (F.rings.pointOf C'.1 j)
            u.product = v.product ∧ u.mask = v.mask ∧ u.cells = v.cells

/-! ## The second kind -/
/-- The honest coordinator. -/
def coordinator (pre : Prog B RB Unit) (run : K.setup.H → K.setup.Id) (g : F.Dg) (msg : Bytes) : K.Player B RB (Option Sig) := do
  setUp K pre run
  let some k ← act K (.inr (.key default 0)) | pure none
  let e ← prepare K X c write wrap lead back g
  (afterAt c 2 k msg (leadOf a₀ e)).via (lateOn _ _)
/-- The run of a coordinator that is shown no opened values, with `T` for the oracles after the message. The stock verifier accepts the output on `msg`, and `msg`
counts as signed. -/
def signing (T : (z : Wire.Table F.rings) → z.Val) (ν : Vec 5 Short → PMF Pair) (N : Counts) (P : K.Player B RB (Option Sig)) (msg : Bytes) :
    Prog (K.Port B) (Port.Ans RB) Prop := aside (fun _ => unif Out) <| Prog.via (answered T) do
    let key ← sample (ideal Stock.key)
    let (σ, s) ← P.serve (σ := F.Home ∅ C') (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turnWith ν N (K.ports B RB) key x s) {}
    match σ with
    | some σ => pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
    | none => pure False
/-- **An honest run of the second kind signs on the engine as specified,** with positive chance, on keys from a dealer and on a KEM. -/
def SignsSpecified : Prop := ∀ (p : Profile) (F : Frame p) (C' : Sets p.Party p.f) (K : F.Supply ∅ C') (X : F.Rules ∅ C') (c : p.Crew) write wrap lead back
  z N d a₀ τ run (ε : ℝ) (g : F.Dg) (msg : Bytes) T, Fits K X c write wrap lead back z N d a₀ τ run → F.tagged = false → F.rings.Ok ε →
  (∀ D : Specified.Dealing K.setup,
    0 < K.onDeal X D (signing K T d.draw N (coordinator K X c write wrap lead back a₀ (dealing K D τ run) run g msg) msg)) ∧
  ∀ (W : K.setup.Wiring) (D : Setup.Setting.Hedging W), loss K D < 1 →
    0 < K.onKem X D (signing K T d.draw N (coordinator K X c write wrap lead back a₀ (relaying K D τ run) run g msg) msg)

end MoulinCores.Run.Signs
