import MoulinUnaided.Requests.Statement
import MoulinUnaided.Witness.WholePlay
/-! # The game with lists on real messages can be played to a signature

The relay and the forger of `Witness/ActivePlay`, on the scheme with lists. Three parties hold the key at `T = 2`, and party 2 is corrupt. After key
generation and a batch of one block on the engine, the relay sends parties 0 and 1 one request with any list of attempts of this block. It sums their
padded messages in four rounds, and party 0 coordinates one listed attempt. The relay stops when a step is refused or a message that it waits
for is missing. The chances are shown to be positive along one path, on which the key, the matrix and the nonces are 0 and the hash is constant. They
show that each step can run in turn, and nothing on how often. Not played: a resharing, a list over two blocks, an attempt with no pick, a corrupt signer,
and two lists on one message. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined Suite
open MoulinUnaided.Lists (τ' rounds' State)
open OneKey (AtCaps)
open OneKey.Played (trio G₃ limits com made loaded Shown mine)
open Moulin.Engine (Crs Piece)
open EngineWire.Played (session nonces)
open IdealSigner (Oracle)

def caps : Caps := ⟨0, 1, 32, 1⟩
def crew : Committee τ' := ⟨2, {0, 1, 2}, 0⟩
def request (key : Key) (sid : ℕ) (msg : Bytes) (l : List Slot) : Request τ' := ⟨⟨key, crew⟩, {0, 1}, msg, .inr (sid, l)⟩
variable (T : Tools G₃)
abbrev Moves := Prog (Move (Real (closed caps T limits 4) T.suite)) Move.Reply
/-- The relay stops when a step is refused or a message that it waits for is missing. -/
abbrev Net := OptionT (Moves T)
variable {T}

/-! ## Moves -/
def oracle (z : Oracle) : Moves T z.Answer := call (Move.oracle (S := Real (closed caps T limits 4) T.suite) z)
def resource (y : Want caps T.engine ⊕ T.suite.Prim) : Moves T (Option ((Real (closed caps T limits 4) T.suite).Ans y)) :=
  call (Move.ideal (S := Real (closed caps T limits 4) T.suite) none y)
abbrev Asked (T : Tools G₃) := EngineWire.Move (rest caps trio {2} 256).face T.engine ⊕ EngineWire.Small T.engine
/-- A value in place of a reply that the game refuses. -/
def idle : (y : Asked T) → PMF (EngineWire.Asking _ _ y)
  | .inl (.base _) | .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..) => .pure none
  | .inl (.start ..) => .pure false | .inl (.key ..) => .pure ()
  | .inl (.G (.commit ..)) => .pure (0, 0) | .inl (.G (.toss ..)) => .pure EngineWire.Value.none.1 | .inl (.G (.crs _)) => .pure 0
  | .inr y => (T.engine.tables.σ y.1).β y.2
def inEngine (y : Asked T) : Moves T (EngineWire.Asking _ _ y) := do (← resource (.inl (.engine y))).join.elim (sample (idle y)) pure
/-- A step of party `i` in its run `n`: what it lists, and its messages. -/
def go (i n : ℕ) (x : Command τ' ⊕ In ⊕ Lists.Reply) (e : T.suite.Proof) : Net T (Shown × List T.suite.Msg) :=
  .mk (Option.map (·.1) <$> call (Move.step (S := Real (closed caps T limits 4) T.suite) i n (x.map id (·, e))))
def need {β : Type} (x : Option β) : Net T β := .mk (pure x)

/-! ## The later rounds -/
/-- A place outside the requests. -/
def spot (p : Place) : rounds'.At := (.inl p, p.task.S)
def known (x : T.suite.Input) : T.suite.Stream := T.suite.F default (T.suite.hashed x)
/-- The zero-share of party 2, which is the greater party of both its pairs. -/
def side {M : Type} [AddCommGroup M] (read : T.suite.Stream → M) (l : Label (Octets 64) Bits (Octets 64)) (v : T.suite.View) : M :=
  -(read (known (l, 0, 2, v)) + read (known (l, 1, 2, v)))
def padOf (ms : List T.suite.Msg) : Option rounds'.V := match ms.getLast? with | some (.padded m) => some m | _ => none
def vowOf : List T.suite.Msg → Option (T.suite.Com × T.suite.Tag) | [.commitment c (t :: _)] => some (c, t) | _ => none
def openingOf : List T.suite.Msg → Option (T.suite.Rnd × T.suite.Tag) | [.opening r (t :: _)] => some (r, t) | _ => none
def pick {β : Type} (a b c : β) (j : ℕ) : β := if j = 0 then a else if j = 1 then b else c
/-- A step of both honest parties, and the sum of their padded messages and `own`. -/
def round (n : ℕ) (x : Command τ' ⊕ In ⊕ Lists.Reply) (e : ℕ → T.suite.Proof) (own : rounds'.V) : Net T (Shown × Shown × rounds'.V) := do
  let y ← go 0 n x (e 0); let y' ← go 1 n x (e 1); pure (y.1, y'.1, (← need (padOf y.2)) + (← need (padOf y'.2)) + own)
/-- A step of both honest parties that ends a session. -/
def both (n : ℕ) (x : In) (e : ℕ → T.suite.Proof) : Net T Unit := do let _ ← go 0 n (.inr (.inl x)) (e 0); let _ ← go 1 n (.inr (.inl x)) (e 1)
/-- A check at the view `v` up to the openings, where party 2 commits to `own`. It gives the reply for each party and the new history. -/
def vow (n : ℕ) (x : In) (v : T.suite.View) (own : F) : Net T ((ℕ → T.suite.Proof) × T.suite.Hist) := do
  let m ← go 0 n (.inr (.inl x)) .none; let m' ← go 1 n (.inr (.inl x)) .none
  let y ← need (vowOf m.2); let y' ← need (vowOf m'.2)
  let g ← OptionT.mk (resource (.inr (.G (rounds'.ctx v.1.1) 2 default)))
  let c : T.suite.Com := (g.1, g.2 + shareBits (own + side (·.2.1) .check v)); let L := pick y.1 y'.1 c
  let e (i : ℕ) := Proof.commitments v.1 L (pick y.2 y'.2 (known (.commitment c, 2, i, v)).2.2)
  let m ← go 0 n (.inr (.inl .committed)) (e 0); let m' ← go 1 n (.inr (.inl .committed)) (e 1)
  let u ← need (openingOf m.2); let u' ← need (openingOf m'.2)
  let h := v.2 ++ [.inl (listOf v.1.2 L)]; let r := pick u.1 u'.1 default
  pure (fun i => .openings v.1 r (pick u.2 u'.2 (known (.opening default, 2, i, v.1, h)).2.2), h ++ [.inr (listOf v.1.2 r)])
/-- The rounds that open the key, where party 2 holds `me`. -/
def keygen (sid : ℕ) (me : Fetched) : Net T Key := do
  let at' (L : List In) := spot ⟨sid, .keygen com, none, L⟩; let pad (L) (h) : rounds'.V := side (T := T) (·.1) .pad (at' L, h)
  let (_, _, v, _) ← round 0 (.inl (.keygen crew (.inl (.keygen sid)))) (fun _ => .none) ((me.keying.first true me.wide 0, 0) + pad [] [])
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, _, s, _) ← round 0 (.inr (.inl x₁)) (fun _ => .none) ((me.keying.seed, 0) + pad [x₁] [])
  let sd : LateSeed := ungroup (s .seed)
  let (e, h) ← vow 0 (.seed sd) (at' [.seed sd, x₁], []) (me.keying.seedCheck true sd (v .load))
  let g ← OptionT.lift (oracle (.weights (label sid) sd)); let A ← OptionT.lift (oracle (.expandA sd.rho))
  let (l, l', o, _) ← round 0 (.inr (.inl .go)) e ((me.keying.opened true g A, 0) + pad [.go, .committed, .seed sd, x₁] h)
  let t := invFun slotsAt (o .opened).2.2; let Xi : Fin 21 → Fp := ungroup (o .opened).1; let x₃ := In.opened Xi (o .opened).2.1 t
  let (e, _) ← vow 0 x₃ (at' [x₃, .go, .committed, .seed sd, x₁], h)
    (me.keying.openedCheck true g A (Xi - shift g 0 (v .conv).2) (o .opened).2.1 t)
  let l ← need l; let l' ← need l'
  both 0 (.listed fun j => pick l.2.2 l'.2.2 (listing g me.dealt.2) j) e
  pure (keyOf sd t)
/-- The load of the batch `sid` on the share `old`. -/
def load (key : Key) (old sid : ℕ) : Net T Unit := do
  let (_, _, d, _) ← round 1 (.inl (.other (.inl (.batch sid old {0, 1} .small)))) (fun _ => .none) 0
  let y := In.loaded (d .load) (d .dw)
  let (e, _) ← vow 1 y (spot ⟨sid, .batch old ⟨key, com⟩ {0, 1} .small, none, [y]⟩, []) 0
  both 1 .go e
/-- One request with the list `l`, and the last step of party 0 on the attempt `a`. -/
def sign (key : Key) (sid : ℕ) (pub : Vec 5 Fp × Vec 6 Fp) (msg : Bytes) (l : List Slot) (a : Slot) : Net T Unit := do
  let none' (_ : ℕ) : T.suite.Proof := .none
  let (_, _, _, w) ← round 2 (.inl (.sign (request key sid msg l))) none' 0
  let (_, _, _, v) ← round 2 (.inr (.inr (.W fun b => w b .W))) none' 0
  let (_, _, _, s) ← round 2 (.inr (.inr (.v fun b => v b .v))) none' 0
  let (_, _, _, z) ← round 2 (.inr (.inr (.sum fun b => s b .masked))) none' 0
  let _ ← go 0 3 (.inl (.coordinate (request key sid msg l))) .none; let _ ← go 0 3 (.inr (.inl (.last .small pub (w a .W) (z a .z)))) .none

/-! ## The whole run -/
variable (T) (num : EngineWire.Name G₃ → ℕ → Piece → ℕ)
/-- The number codes the name, and it cites the seed `a`. -/
def Codes : Prop := ∀ s a d, T.name (num s a d) = s ∧ num s a d % 2 = a % 2
/-- Key generation on the engine, and the rounds that open the key. -/
def opening : Net T (Key × ℕ × Crs G₃) := do
  let s ← OptionT.mk (resource (.inl .crs))
  let sid := num (made, nonces made 0) 1
  let (passed, k, d, _) ← OptionT.lift
    ((session T.wider made 0 s (rules 4) 21 fun d => (⟨sid d, keyOf 0 0, 0, 0⟩ : Entry)).via inEngine)
  need passed
  pure (← keygen (sid d) (mine s (k 2)), sid d, s)
/-- Then a batch on the engine, whose public values give the public parts of the nonces, and its load. -/
def ready : Net T (Key × ℕ × (Slot → Vec 5 Fp × Vec 6 Fp)) := do
  let (key, old, s) ← opening T num
  let sid := num (loaded old, nonces (loaded old) 2) 0
  let (passed, _, d, told) ← OptionT.lift ((session T.wider (loaded old) 2 s (rules 4) ((Layout.kindOf (loaded old)).last + 4)
    fun d => (⟨sid d, key, 0, 0⟩ : Entry)).via inEngine)
  need passed
  let pub := pubOf (loaded old) (Layout.unlisted (← need told))
  load key old (sid d)
  pure (key, sid d, pub)
def signing (msg : Bytes) (l : List Slot) (a : Slot) : Net T (Key × ℕ) := do
  let (key, sid, pub) ← ready T num
  sign key sid (pub a) msg l a
  pure (key, sid)
def relay (msg : Bytes) (l : List Slot) (a : Slot) : Moves T (Session τ' × Request τ') :=
  (fun r => let x := r.getD (keyOf 0 0, 0); (⟨⟨x.1, crew⟩, 0, 3⟩, request x.1 x.2 msg l)) <$> (signing T num msg l a).run
/-- A bet that `t₁ = 0`: a short `z` with no hints. -/
def bet (key : Key) (msg : Bytes) : Moves T (Forgery τ') := do
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, crew⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
/-- The forger bets after key generation. -/
def forger (msg : Bytes) : Moves T (Forgery τ') := do bet T ((← (opening T num).run).elim (keyOf 0 0) (·.1)) msg
/-- This one bets after a request on another message has signed. -/
def second (msg' : Bytes) (l : List Slot) (a : Slot) (msg : Bytes) : Moves T (Forgery τ' × Request τ') := do
  let x := (← (signing T num msg' l a).run).getD (keyOf 0 0, 0)
  pure (← bet T x.1 msg, request x.1 x.2 msg' l)
/-- This one bets on the message of a request that party 0 alone has taken. -/
def half (msg : Bytes) (l : List Slot) : Moves T (Forgery τ' × Request τ') := do
  let x := (← (do let (key, sid, _) ← ready T num; let _ ← go 0 2 (.inl (.sign (request key sid msg l))) .none; pure (key, sid) : Net T _).run).getD (keyOf 0 0, 0)
  pure (← bet T x.1 msg, request x.1 x.2 msg l)
variable {T} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- Party 0 encapsulates in slot `a` and party 1 in slot `b` for the key generation, and each gets the ciphertext of the other. -/
def handing (a b : Fin σ.n) (p : Moves T α) : Player caps T limits 4 κ σ X α := fun _ =>
  let s : (plan T).S := ((made, nonces made 0), 0, 1)
  .ask (.inr (.inl (.send a))) fun c => .ask (.inr (.inl (.send b))) fun c' => .ask (.inr (.inr ((s, false), a, σ.host b, c'))) fun _ =>
    .ask (.inr (.inr ((s, true), b, σ.host a, c))) fun _ => p.via fun y => .ask (.inl y) .ret
/-- The coordinator notes a valid signature on the request, and each signer has taken this request in its run 2. -/
def taken : Goal (heard caps T limits 4).onBoard (Session τ' × Request τ') := fun x g => do
  pure ((← (board caps T limits 4).delivered x g) ∧ ∀ i ∈ x.2.signers, g.log.Started i 2 (.sign x.2) ∧ g.log.Noted i 2 (.release []))
/-- The goal of the claims is met, and party 0 has taken the request. -/
def despite : Goal (heard caps T limits 4).onBoard (Forgery τ' × Request τ') := fun x g => do
  pure ((← (board caps T limits 4).bearing.unanswered 4 x.1 g) ∧ g.log.Started 0 2 (.sign x.2) ∧ g.log.Noted 0 2 (.release []))
/-- **A request with a list is taken and signs on real messages, and the goal of the claims is no empty event**: before any request, after a request on
another message, and on a request that one of two honest signers took. This holds on any two encapsulations between parties 0 and 1, if the KEM fails with a
chance below one half. The goals read the log alone. That each listed attempt runs its own rounds is shown over ideal parts (`Lists.Relay.Delivers`). -/
def Passes : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ u v, Codes T num →
  party (σ.host u) = 1 → party (σ.host v) = 0 → κ.failure < 1 / 2 →
  (∀ l : List Slot, l.Nodup → (∀ b ∈ l, b.1 = 0) → ∀ a ∈ l, 0 < chance party F₀ Ψ taken (handing u v (relay T num msg l a)) ∧
    (∀ msg' ≠ msg, 0 < chance party F₀ Ψ despite (handing u v (second T num msg l a msg'))) ∧ 0 < chance party F₀ Ψ despite (handing u v (half T num msg l))) ∧
    0 < forgery party F₀ Ψ (handing u v (forger T num msg)) ∧
    ∀ A, forgery party F₀ Ψ A = chance party F₀ Ψ ((board caps T limits 4).bearing.unanswered 4) A
/-- **The forger meets the premises** of the claims and of the figure that speak of no advantage, with a corrupt party in the committee. The relay
keeps to the same caps on calls. -/
def Meets : Prop := trio.Ok {2} ∧ (∃ i, trio.card i ∈ ({2} : Finset ℕ)) ∧ IdealSigner.Range caps.signer 4096 ∧ AtCaps caps trio limits 4 0 256 512 512 ∧
  (∃ T num, Codes T num ∧ Nonempty (Storing T)) ∧
  (∃ (κ : Capsule (Octets 32)) (σ : Slots) (party : Fin σ.U → Fin 3) (a b : Fin σ.n), Injective party ∧ party (σ.host a) = 1 ∧
    party (σ.host b) = 0 ∧ σ.n ≤ 2 ^ 38 ∧ κ.failure ≤ 1 / 2 ^ 174 ∧ Crossed.Spread κ (1 / 2 ^ 240)) ∧
  ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) (a b : Fin σ.n),
    Bounded (handing (κ := κ) (X := X) a b (forger T num msg)) 8 64 256 512 512 2 ∧
    ∀ l c, Bounded (handing (κ := κ) (X := X) a b (relay T num msg l c)) 8 64 256 512 512 2
/-- **Control.** Whatever answers its calls, a party sends nothing, notes nothing and spends nothing on a list with a repeat or a spent attempt, and
it goes on only if the store says that all listed attempts are live. -/
def Refuses : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n i k h S msg sid (l : List Slot) (m : State × Set ℕ),
  let p := (heard Q T L n).step i k (.inl (.sign ⟨h, S, msg, .inr (sid, l)⟩)) () m
  ∃ f, p = .ask (.inl (.inr (.live sid l))) f ∧ f False = pure ((none, []), m) ∧
    (¬ l.Nodup ∨ (∃ a ∈ l, (sid, a) ∈ m.1.1.spent) → f True = pure ((none, []), m.1, insert k m.2)) ∧
    ∀ bad z, (heard Q T L n).ideal bad (some i) (.live sid l) z = pure (¬ bad i ∧ ∀ a ∈ l, z.2.1.2 sid a, z)
end MoulinUnaided.Requests.Played
