import MoulinUnaided.Statement.MadeKeys
import MoulinUnaided.Witness.EnginePlayed
import MoulinUnaided.Witness.Built
import MoulinUnaided.Witness.Tested
/-! # The whole game on real messages can be played to a signature

Three parties hold the key at `T = 2`, and party 2 is corrupt. The relay runs its code honestly in key generation, on the engine and in
the rounds that open the key. Parties 0 and 1 then run a batch on the matrices of the tossed seed, load the key and sign in four
online rounds, and party 0 also coordinates. All rounds use one key of the pair for the session and one for the stored share.
The number of each session codes its name and its digest after the final check. The relay reads the public part of the nonce from
the engine's replies, and it stops when a session of the engine does not pass, or when a later step is refused or a message that it waits for is missing. The
goal asks that the signature is built from
the messages of both signers in all four rounds. The chances are shown to be positive along one path, on which the key, the matrix
and the nonce are 0 and the hash is constant, and `Forced` gives a second path with a key and a matrix other than 0. They show that
each step can run in turn, and nothing on how often. No resharing is played. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined Suite
open Moulin.Engine (Crs Piece Kept)
open EngineWire (Limits)
open EngineWire.Played (session nonces)
open IdealSigner (Oracle)

@[reducible] def trio : Members := ⟨3, fun _ => 0, fun j => j, fun _ => 2⟩
abbrev G₃ := trio.setup {2} 256
def caps : Caps := ⟨0, 1, 1, 1⟩
def limits : Limits := ⟨0, 1⟩
def com : Committee τ := ⟨2, {0, 1, 2}, 0⟩
abbrev made : Job trio {2} 256 := ⟨.make 0⟩
abbrev loaded (old : ℕ) : Job trio {2} 256 := ⟨.batch {0, 1} 0 old 4⟩
def request (key : Key) (sid : ℕ) (msg : Bytes) : Request τ := ⟨⟨key, com⟩, {0, 1}, msg, .attempt sid 0⟩
variable (T : Tools G₃)
abbrev Moves := Prog (Move (Real (closed caps T limits 4) T.suite)) Move.Reply
/-- The relay stops when a step is refused or a message that it waits for is missing. -/
abbrev Net := OptionT (Moves T)
abbrev Shown := Option (ℕ × LateSeed × (Fin 21 → Fq))
variable {T}

/-! ## Moves -/
def oracle (z : Oracle) : Moves T z.Answer := call (Move.oracle (S := Real (closed caps T limits 4) T.suite) z)
def resource (y : JoinedWhole.Want caps T.engine ⊕ T.suite.Prim) : Moves T (Option ((Real (closed caps T limits 4) T.suite).Ans y)) :=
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
def go (i n : ℕ) (x : Command τ ⊕ In) (e : T.suite.Proof) : Net T (Shown × List T.suite.Msg) :=
  .mk (Option.map (·.1) <$> call (Move.step (S := Real (closed caps T limits 4) T.suite) i n (x.map id (·, e))))
def need {β : Type} (x : Option β) : Net T β := .mk (pure x)

/-! ## The later rounds -/
def known (x : T.suite.Input) : T.suite.Stream := T.suite.F default (T.suite.hashed x)
/-- The zero-share of party 2, which is the greater party of both its pairs. -/
def side {M : Type} [AddCommGroup M] (read : T.suite.Stream → M) (l : Label (Octets 64) Bits (Octets 64)) (v : T.suite.View) : M :=
  -(read (known (l, 0, 2, v)) + read (known (l, 1, 2, v)))
def padOf (ms : List T.suite.Msg) : Option Val := match ms.getLast? with | some (.padded m) => some m | _ => none
def vowOf : List T.suite.Msg → Option (T.suite.Com × T.suite.Tag) | [.commitment c (t :: _)] => some (c, t) | _ => none
def openingOf : List T.suite.Msg → Option (T.suite.Rnd × T.suite.Tag) | [.opening r (t :: _)] => some (r, t) | _ => none
def pick {β : Type} (a b c : β) (j : ℕ) : β := if j = 0 then a else if j = 1 then b else c
/-- A step of both honest parties, and the sum of their padded messages and `own`. -/
def round (n : ℕ) (x : Command τ ⊕ In) (e : ℕ → T.suite.Proof) (own : Val) : Net T (Shown × Shown × Val) := do
  let y ← go 0 n x (e 0); let y' ← go 1 n x (e 1); pure (y.1, y'.1, (← need (padOf y.2)) + (← need (padOf y'.2)) + own)
/-- A step of both honest parties that ends a session. -/
def both (n : ℕ) (x : In) (e : ℕ → T.suite.Proof) : Net T Unit := do let _ ← go 0 n (.inr x) (e 0); let _ ← go 1 n (.inr x) (e 1)
/-- A check at the view `v` up to the openings, where party 2 commits to `own`. It gives the reply for each party and the new history. -/
def vow (n : ℕ) (x : In) (v : T.suite.View) (own : F) : Net T ((ℕ → T.suite.Proof) × T.suite.Hist) := do
  let m ← go 0 n (.inr x) .none; let m' ← go 1 n (.inr x) .none
  let y ← need (vowOf m.2); let y' ← need (vowOf m'.2)
  let g ← OptionT.mk (resource (.inr (.G (rounds.ctx v.1.1) 2 default)))
  let c : T.suite.Com := (g.1, g.2 + shareBits (own + side (·.2.1) .check v)); let L := pick y.1 y'.1 c
  let e (i : ℕ) := Proof.commitments v.1 L (pick y.2 y'.2 (known (.commitment c, 2, i, v)).2.2)
  let m ← go 0 n (.inr .committed) (e 0); let m' ← go 1 n (.inr .committed) (e 1)
  let u ← need (openingOf m.2); let u' ← need (openingOf m'.2)
  let h := v.2 ++ [.inl (listOf v.1.2 L)]; let r := pick u.1 u'.1 default
  pure (fun i => .openings v.1 r (pick u.2 u'.2 (known (.opening default, 2, i, v.1, h)).2.2), h ++ [.inr (listOf v.1.2 r)])
/-- The rounds that open the key, where party 2 holds `me`. -/
def keygen (sid : ℕ) (me : Fetched) : Net T Key := do
  let at' (L : List In) := Place.at ⟨sid, .keygen com, none, L⟩; let pad (L) (h) : Val := side (T := T) (·.1) .pad (at' L, h)
  let (_, _, v) ← round 0 (.inl (.keygen com (.keygen sid))) (fun _ => .none) (me.keying.first true me.wide 0 + pad [] [])
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, _, s) ← round 0 (.inr x₁) (fun _ => .none) (me.keying.seed + pad [x₁] [])
  let sd : LateSeed := ungroup (s .seed)
  let (e, h) ← vow 0 (.seed sd) (at' [.seed sd, x₁], []) (me.keying.seedCheck true sd (v .load))
  let g ← OptionT.lift (oracle (.weights (label sid) sd)); let A ← OptionT.lift (oracle (.expandA sd.rho))
  let (l, l', o) ← round 0 (.inr .go) e (me.keying.opened true g A + pad [.go, .committed, .seed sd, x₁] h)
  let t := invFun slotsAt (o .opened).2.2; let Xi : Fin 21 → Fp := ungroup (o .opened).1; let x₃ := In.opened Xi (o .opened).2.1 t
  let (e, _) ← vow 0 x₃ (at' [x₃, .go, .committed, .seed sd, x₁], h)
    (me.keying.openedCheck true g A (Xi - shift g 0 (v .conv).2) (o .opened).2.1 t)
  let l ← need l; let l' ← need l'
  both 0 (.listed fun j => pick l.2.2 l'.2.2 (listing g me.dealt.2) j) e
  pure (keyOf sd t)
/-- The load of the batch `sid` on the share `old`, one attempt, and the last step of party 0, which coordinates in its run 3. -/
def sign (key : Key) (old sid : ℕ) (pub : Vec 5 Fp × Vec 6 Fp) (msg : Bytes) : Net T Unit := do
  let none' (_ : ℕ) : T.suite.Proof := .none
  let (_, _, d) ← round 1 (.inl (.other (.batch sid old {0, 1} .small))) none' 0
  let y := In.loaded (d .load) (d .dw)
  let (e, _) ← vow 1 y (Place.at ⟨sid, .batch old ⟨key, com⟩ {0, 1} .small, none, [y]⟩, []) 0
  both 1 .go e
  let (_, _, w) ← round 2 (.inl (.sign (request key sid msg))) none' 0
  let (_, _, v) ← round 2 (.inr (.W (w .W))) none' 0
  let (_, _, s) ← round 2 (.inr (.v (v .v))) none' 0
  let (_, _, z) ← round 2 (.inr (.sum (s .masked))) none' 0
  let _ ← go 0 3 (.inl (.coordinate (request key sid msg))) .none; let _ ← go 0 3 (.inr (.last .small pub (w .W) (z .z))) .none

/-! ## The whole run -/
variable (T) (num : EngineWire.Name G₃ → ℕ → Piece → ℕ)
/-- The number codes the name, and it cites the seed `a`. -/
def Codes : Prop := ∀ s a d, T.name (num s a d) = s ∧ num s a d % 2 = a % 2
/-- What party 2 makes of its outputs in key generation. -/
def mine (s : Crs G₃) (k : Option (Kept G₃)) : Fetched := (k.bind fun k => k.out.map fun out => let sh := Layout.unlisted out.told
  ⟨keyingOf false made sh (Layout.unlisted (out.held.map ((Engine.scene (rules 4) s made).share 2 k.σ))), 0, Join.upMv k.lo.2.2, 0, 0,
    dealtOf made sh k.given, 0⟩).getD default
/-- Key generation on the engine, and the rounds that open the key. -/
def opening : Net T (Key × ℕ × Crs G₃) := do
  let s ← OptionT.mk (resource (.inl .crs))
  let sid := num (made, nonces made 0) 1
  let (passed, k, d, _) ← OptionT.lift
    ((session T.wider made 0 s (rules 4) 21 fun d => (⟨sid d, keyOf 0 0, 0, 0⟩ : Entry)).via inEngine)
  need passed
  pure (← keygen (sid d) (mine s (k 2)), sid d, s)
/-- Then a batch on the engine, whose public values give the public part of the nonce, its load and one attempt. -/
def signing (msg : Bytes) : Net T (Key × ℕ) := do
  let (key, old, s) ← opening T num
  let sid := num (loaded old, nonces (loaded old) 2) 0
  let (passed, _, d, told) ← OptionT.lift ((session T.wider (loaded old) 2 s (rules 4) ((Layout.kindOf (loaded old)).last + 4)
    fun d => (⟨sid d, key, 0, 0⟩ : Entry)).via inEngine)
  need passed
  sign key old (sid d) (pubOf (loaded old) (Layout.unlisted (← need told)) 0) msg
  pure (key, sid d)
def relay (msg : Bytes) : Moves T (Session τ × Request τ) :=
  (fun r => let x := r.getD (keyOf 0 0, 0); (⟨⟨x.1, com⟩, 0, 3⟩, request x.1 x.2 msg)) <$> (signing T num msg).run
/-- After key generation, the forger bets that `t₁ = 0` and hands in a short `z` with no hints. -/
def forger (msg : Bytes) : Moves T (Forgery τ) := do
  let key := (← (opening T num).run).elim (keyOf 0 0) (·.1)
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
variable {T} in
/-- The same adversary, which first starts the exchange of parties 0 and 1 for the key generation on the slots `a` and `b`. -/
def starting {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots} (a b : Fin σ.n) (p : Moves T α) : MadeKeys.Starting caps T limits 4 κ σ X α := fun _ =>
  .ask (.inr (.inr (((made, nonces made 0), 0, 1), a, b))) fun _ => p.via fun y => .ask (.inl y) .ret

/-! ## The goal -/
abbrev Opened := Ora G₃ ⊕ T.suite.Handle × T.suite.Input
abbrev Opened.Ans : Opened T → Type := Two (Ora.Ans _) fun _ => T.suite.Stream
/-- The protocol on real messages, with all streams of honest pairs left open. -/
abbrev Wired : Scheme τ (Opened T) (Opened.Ans T) := (opened caps T limits 4).onWire T.suite (fun x => .ask (.inl x) .ret)
  ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩
abbrev model : Model (Wired T) := wired (τ := τ) (board caps T limits 4)
variable {T} in
/-- The game of `OneKey` under the rules `M`, for a goal that also reads the messages and the parties' states. -/
def played {α : Type} (M : Model (Wired T)) (win : Goal (Wired T) α) (A : Player caps T limits 4 α) : Prog Oracle Oracle.Answer Prop :=
  Prod.fst <$> ((M.game {2} win fun w => (lifted A w).via (carry (τ := τ))).via (merged T)).serve (underKeys T.prf) fun _ => none
variable {T} in
def watched {α : Type} (M : Model (Wired T)) (win : Goal (Wired T) α) (A : Player caps T limits 4 α) : ℝ :=
  (Env.random Oracle.law).Pr (played M win A)
/-- The session is live and notes a valid signature, which is built from the padded messages of all signers in four rounds. -/
def built : Goal (Wired T) (Session τ × Request τ) := fun x g => do
  pure ((← (logged (board caps T limits 4).delivered).onWire x g) ∧ ∃ n,
    Witness.Built g.log (·, .none) (fun i => (g.state i).1.1) (fun _ _ _ => Witness.padded g.log id n x.2) 0 x.1 x.2)
/-- Beside this, the signers' stored shares give `s₁` of a pair `s` with no bound on `s₂`, for which a noted signature passes the test at the table `ω`. -/
def forced (ω : (z : Oracle) → z.Answer) : Goal (Wired T) (Session τ × Request τ) := fun x g => do
  pure ((← built T x g) ∧ ∃ σ s sid a, g.log.Noted x.1.i x.1.run (.signature σ) ∧ Witness.Tested ω x.2.share.key x.2.msg σ s [] ∧
    x.2.aux = .attempt sid a ∧ ∃ b ∈ (g.state x.1.i).1.1.loaded sid,
      ∑ i ∈ x.2.signers, b.task.weight Fq i • (g.state i).1.1.sq b.old = modq s.1)
/-- The input that starts round 1, 2, 3 or 4 of an attempt. -/
def starts : Fin 4 → Command τ ⊕ In → Prop
  | 0, .inl (.sign _) | 1, .inr (.W _) | 2, .inr (.v _) | 3, .inr (.sum _) => True
  | _, _ => False
/-- The same rules, where party `i` is dead in round `k + 1`: it takes no step there. -/
def dead (i : ℕ) (k : Fin 4) : Model (Wired T) :=
  { model T with allows w j n x := (model T).allows w j n x ∧ ¬ (j = i ∧ starts k (x.map id (·.1))) }

/-- On a goal that reads the log alone, the two chances are the same. -/
def Watched : Prop := ∀ T (α : Type) win (A : Player caps T limits 4 α), chance win A = watched (model T) (logged win).onWire A
/-- **An honest run on real messages in all rounds can end in a valid signature** that the honest coordinator builds from the signers'
messages. -/
def Delivers : Prop := ∀ T num msg, Codes T num → 0 < watched (model T) (built T) fun _ => relay T num msg
/-- **At some table the same run signs under a key and a matrix other than 0**, with a signature that Verify tells from near misses. The
nonce and the wide masks are 0 on this path. -/
def Forced : Prop := ∃ ω msg, ∀ T num, Codes T num → 0 < fixed ω (played (model T) (forced T ω) fun _ => relay T num msg) True
/-- **Control.** If an honest signer is dead in one of the four rounds, no network meets this goal. -/
def Needed : Prop := ∀ T i k A, i ≠ 2 → watched (dead T i k) (fun x g => do pure ((← built T x g) ∧ i ∈ x.2.signers)) A = 0
/-- **The goal of the claims is no empty event.** -/
def Forges : Prop := ∀ T num msg, Codes T num → 0 < forgery fun _ => forger T num msg
/-- **Both runs pass under made keys**, on any two encapsulations to parties 0 and 1, where the goal of the relay reads the log alone.
The game gives both parties one key, so this tests no agreement of the KEM. -/
def Made : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (MadeKeys.plan T) κ σ X) → Octets 32) Ψ a b, Codes T num →
  party (σ.host a) = 0 → party (σ.host b) = 1 →
  0 < MadeKeys.chance party F₀ Ψ (board caps T limits 4).delivered (starting a b (relay T num msg)) ∧
    0 < MadeKeys.forgery party F₀ Ψ (starting a b (forger T num msg))
/-- **A number can code the name, the seed and the digest**, in any setup. -/
def Numbers : Prop := ∀ (G : Engine.Setup) (k : ℕ), ∃ (name : ℕ → EngineWire.Name G) (num : EngineWire.Name G → ℕ → Piece → ℕ),
  (∀ s a d, name (num s a d) = s ∧ num s a d % (k + 1) = a % (k + 1)) ∧ ∀ s a d s' a' d', num s a d = num s' a' d' → d = d'
/-- **The forger meets all premises** of the claims and of the figure, with a corrupt party in the committee. -/
def Meets : Prop := trio.Ok {2} ∧ (∃ i, trio.card i ∈ ({2} : Finset ℕ)) ∧ IdealSigner.Range caps.signer 4096 ∧ AtCaps caps trio limits 4 8 256 512 512 ∧
  (∃ T num, Codes T num ∧ Nonempty (MadeKeys.Storing T)) ∧ ∀ T num msg, Bounded (fun _ => forger T num msg) 8 32 256 512 512
end MoulinUnaided.OneKey.Played
