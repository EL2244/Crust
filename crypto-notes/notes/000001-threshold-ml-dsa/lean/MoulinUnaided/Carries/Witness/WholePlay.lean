import MoulinUnaided.Carries.Statement.OneKey
import MoulinUnaided.Carries.Witness.EnginePlayed
import MoulinUnaided.Witness.WholePlay
/-! # The whole game on real messages can be played to a signature

Three parties hold the key at `T = 2`, and party 2 is corrupt. The relay runs its code honestly in key generation, on the engine and in
the rounds that open the key. Parties 0 and 1 then run a batch on the matrices of the tossed seed, load the key and sign in four
online rounds, and party 0 also coordinates. All rounds use one key of the pair for the session and one for the stored share.
The number of each session codes its name and its digest after the final check. The relay reads the public part of the nonce from
the engine's replies, and it stops when a session of the engine does not pass, or when a later step is refused or a message that it waits for is missing. The
goal asks that the signature is built from
the messages of both signers in all four rounds. The chances are shown to be positive along one path, on which the key, the matrix
and the nonce are 0 and the hash is constant, and `Forced` gives a second path with a key and a matrix other than 0. They show that
each step can run in turn, and nothing on how often. No resharing is played.
Each definition repeats the one whose name lacks the last letter `C`. No claim says that a carry on these paths is other than 0. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined Suite
open Moulin.Engine (Crs Piece Kept)
open EngineWire (Limits)
open EngineWire.Played (sessionC nonces)
open IdealSigner (Oracle)

variable (T : Tools G₃)
abbrev MovesC := Prog (Move (Real (closedC caps T limits 4) T.suite)) Move.Reply
/-- The relay stops when a step is refused or a message that it waits for is missing. -/
abbrev NetC := OptionT (MovesC T)
variable {T}

/-! ## Moves -/
def oracleC (z : Oracle) : MovesC T z.Answer := call (Move.oracle (S := Real (closedC caps T limits 4) T.suite) z)
def resourceC (y : JoinedWhole.Want caps T.engine ⊕ T.suite.Prim) : MovesC T (Option ((Real (closedC caps T limits 4) T.suite).Ans y)) :=
  call (Move.ideal (S := Real (closedC caps T limits 4) T.suite) none y)
def inEngineC (y : Asked T) : MovesC T (EngineWire.Asking _ _ y) := do (← resourceC (.inl (.engine y))).join.elim (sample (idle y)) pure
/-- A step of party `i` in its run `n`: what it lists, and its messages. -/
def goC (i n : ℕ) (x : Command τ ⊕ In) (e : T.suite.Proof) : NetC T (Shown × List T.suite.Msg) :=
  .mk (Option.map (·.1) <$> call (Move.step (S := Real (closedC caps T limits 4) T.suite) i n (x.map id (·, e))))
def needC {β : Type} (x : Option β) : NetC T β := .mk (pure x)

/-! ## The later rounds -/
/-- A step of both honest parties, and the sum of their padded messages and `own`. -/
def roundC (n : ℕ) (x : Command τ ⊕ In) (e : ℕ → T.suite.Proof) (own : Val) : NetC T (Shown × Shown × Val) := do
  let y ← goC 0 n x (e 0); let y' ← goC 1 n x (e 1); pure (y.1, y'.1, (← needC (padOf y.2)) + (← needC (padOf y'.2)) + own)
/-- A step of both honest parties that ends a session. -/
def bothC (n : ℕ) (x : In) (e : ℕ → T.suite.Proof) : NetC T Unit := do let _ ← goC 0 n (.inr x) (e 0); let _ ← goC 1 n (.inr x) (e 1)
/-- A check at the view `v` up to the openings, where party 2 commits to `own`. It gives the reply for each party and the new history. -/
def vowC (n : ℕ) (x : In) (v : T.suite.View) (own : F) : NetC T ((ℕ → T.suite.Proof) × T.suite.Hist) := do
  let m ← goC 0 n (.inr x) .none; let m' ← goC 1 n (.inr x) .none
  let y ← needC (vowOf m.2); let y' ← needC (vowOf m'.2)
  let g ← OptionT.mk (resourceC (.inr (.G (rounds.ctx v.1.1) 2 default)))
  let c : T.suite.Com := (g.1, g.2 + shareBits (own + side (·.2.1) .check v)); let L := pick y.1 y'.1 c
  let e (i : ℕ) := Proof.commitments v.1 L (pick y.2 y'.2 (known (.commitment c, 2, i, v)).2.2)
  let m ← goC 0 n (.inr .committed) (e 0); let m' ← goC 1 n (.inr .committed) (e 1)
  let u ← needC (openingOf m.2); let u' ← needC (openingOf m'.2)
  let h := v.2 ++ [.inl (listOf v.1.2 L)]; let r := pick u.1 u'.1 default
  pure (fun i => .openings v.1 r (pick u.2 u'.2 (known (.opening default, 2, i, v.1, h)).2.2), h ++ [.inr (listOf v.1.2 r)])
/-- The rounds that open the key, where party 2 holds `me`. -/
def keygenC (sid : ℕ) (me : Fetched) : NetC T Key := do
  let at' (L : List In) := Place.at ⟨sid, .keygen com, none, L⟩; let pad (L) (h) : Val := side (T := T) (·.1) .pad (at' L, h)
  let (_, _, v) ← roundC 0 (.inl (.keygen com (.keygen sid))) (fun _ => .none) (me.keying.first true me.wide 0 + pad [] [])
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, _, s) ← roundC 0 (.inr x₁) (fun _ => .none) (me.keying.seed + pad [x₁] [])
  let sd : LateSeed := ungroup (s .seed)
  let (e, h) ← vowC 0 (.seed sd) (at' [.seed sd, x₁], []) (me.keying.seedCheck true sd (v .load))
  let g ← OptionT.lift (oracleC (.weights (label sid) sd)); let A ← OptionT.lift (oracleC (.expandA sd.rho))
  let (l, l', o) ← roundC 0 (.inr .go) e (me.keying.opened true g A + pad [.go, .committed, .seed sd, x₁] h)
  let t := invFun slotsAt (o .opened).2.2; let Xi : Fin 21 → Fp := ungroup (o .opened).1; let x₃ := In.opened Xi (o .opened).2.1 t
  let (e, _) ← vowC 0 x₃ (at' [x₃, .go, .committed, .seed sd, x₁], h)
    (me.keying.openedCheck true g A (Xi - shift g 0 (v .conv).2) (o .opened).2.1 t)
  let l ← needC l; let l' ← needC l'
  bothC 0 (.listed fun j => pick l.2.2 l'.2.2 (listing g me.dealt.2) j) e
  pure (keyOf sd t)
/-- The load of the batch `sid` on the share `old`, one attempt, and the last step of party 0, which coordinates in its run 3. -/
def signC (key : Key) (old sid : ℕ) (pub : Vec 5 Fp × Vec 6 Fp) (msg : Bytes) : NetC T Unit := do
  let none' (_ : ℕ) : T.suite.Proof := .none
  let (_, _, d) ← roundC 1 (.inl (.other (.batch sid old {0, 1} .small))) none' 0
  let y := In.loaded (d .load) (d .dw)
  let (e, _) ← vowC 1 y (Place.at ⟨sid, .batch old ⟨key, com⟩ {0, 1} .small, none, [y]⟩, []) 0
  bothC 1 .go e
  let (_, _, w) ← roundC 2 (.inl (.sign (request key sid msg))) none' 0
  let (_, _, v) ← roundC 2 (.inr (.W (w .W))) none' 0
  let (_, _, s) ← roundC 2 (.inr (.v (v .v))) none' 0
  let (_, _, z) ← roundC 2 (.inr (.sum (s .masked))) none' 0
  let _ ← goC 0 3 (.inl (.coordinate (request key sid msg))) .none; let _ ← goC 0 3 (.inr (.last .small pub (w .W) (z .z))) .none

/-! ## The whole run -/
variable (T) (num : EngineWire.Name G₃ → ℕ → Piece → ℕ)
/-- Key generation on the engine, and the rounds that open the key. -/
def openingC : NetC T (Key × ℕ × Crs G₃) := do
  let s ← OptionT.mk (resourceC (.inl .crs))
  let sid := num (made, nonces made 0) 1
  let (passed, k, d, _) ← OptionT.lift
    ((sessionC T.wider made 0 s (rules 4) 21 fun d => (⟨sid d, keyOf 0 0, 0, 0⟩ : Entry)).via inEngineC)
  needC passed
  pure (← keygenC (sid d) (mine s (k 2)), sid d, s)
/-- Then a batch on the engine, whose public values give the public part of the nonce, its load and one attempt. -/
def signingC (msg : Bytes) : NetC T (Key × ℕ) := do
  let (key, old, s) ← openingC T num
  let sid := num (loaded old, nonces (loaded old) 2) 0
  let (passed, _, d, told) ← OptionT.lift ((sessionC T.wider (loaded old) 2 s (rules 4) ((Layout.kindOf (loaded old)).last + 4)
    fun d => (⟨sid d, key, 0, 0⟩ : Entry)).via inEngineC)
  needC passed
  signC key old (sid d) (pubOf (loaded old) (Layout.unlisted (← needC told)) 0) msg
  pure (key, sid d)
def relayC (msg : Bytes) : MovesC T (Session τ × Request τ) :=
  (fun r => let x := r.getD (keyOf 0 0, 0); (⟨⟨x.1, com⟩, 0, 3⟩, request x.1 x.2 msg)) <$> (signingC T num msg).run
/-- After key generation, the forger bets that `t₁ = 0` and hands in a short `z` with no hints. -/
def forgerC (msg : Bytes) : MovesC T (Forgery τ) := do
  let key := (← (openingC T num).run).elim (keyOf 0 0) (·.1)
  let A ← oracleC (.expandA key.1)
  let mu ← Prog.via oracleC (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracleC (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩

/-! ## The goal -/
/-- The protocol on real messages, with all streams of honest pairs left open. -/
abbrev WiredC : Scheme τ (Opened T) (Opened.Ans T) := (openedC caps T limits 4).onWire T.suite (fun x => .ask (.inl x) .ret)
  ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩
abbrev modelC : Model (WiredC T) := wired (τ := τ) (boardC caps T limits 4)
variable {T} in
/-- The game of `OneKey` under the rules `M`, for a goal that also reads the messages and the parties' states. -/
def playedC {α : Type} (M : Model (WiredC T)) (win : Goal (WiredC T) α) (A : PlayerC caps T limits 4 α) : Prog Oracle Oracle.Answer Prop :=
  Prod.fst <$> ((M.game {2} win fun w => (liftedC A w).via (carry (τ := τ))).via (merged T)).serve (underKeys T.prf) fun _ => none
variable {T} in
def watchedC {α : Type} (M : Model (WiredC T)) (win : Goal (WiredC T) α) (A : PlayerC caps T limits 4 α) : ℝ :=
  (Env.random Oracle.law).Pr (playedC M win A)
/-- The session is live and notes a valid signature, which is built from the padded messages of all signers in four rounds. -/
def builtC : Goal (WiredC T) (Session τ × Request τ) := fun x g => do
  pure ((← (loggedC (boardC caps T limits 4).delivered).onWire x g) ∧ ∃ n,
    Witness.Built g.log (·, .none) (fun i => (g.state i).1.1) (fun _ _ _ => Witness.padded g.log id n x.2) 0 x.1 x.2)
/-- Beside this, the signers' stored shares give `s₁` of a pair `s` with no bound on `s₂`, for which a noted signature passes the test at the table `ω`. -/
def forcedC (ω : (z : Oracle) → z.Answer) : Goal (WiredC T) (Session τ × Request τ) := fun x g => do
  pure ((← builtC T x g) ∧ ∃ σ s sid a, g.log.Noted x.1.i x.1.run (.signature σ) ∧ Witness.Tested ω x.2.share.key x.2.msg σ s [] ∧
    x.2.aux = .attempt sid a ∧ ∃ b ∈ (g.state x.1.i).1.1.loaded sid,
      ∑ i ∈ x.2.signers, b.task.weight Fq i • (g.state i).1.1.sq b.old = modq s.1)
/-- The same rules, where party `i` is dead in round `k + 1`: it takes no step there. -/
def deadC (i : ℕ) (k : Fin 4) : Model (WiredC T) :=
  { modelC T with allows w j n x := (modelC T).allows w j n x ∧ ¬ (j = i ∧ starts k (x.map id (·.1))) }

/-- On a goal that reads the log alone, the two chances are the same. -/
def WatchedC : Prop := ∀ T (α : Type) win (A : PlayerC caps T limits 4 α), chanceC win A = watchedC (modelC T) (loggedC win).onWire A
/-- **An honest run on real messages in all rounds can end in a valid signature** that the honest coordinator builds from the signers'
messages. -/
def DeliversC : Prop := ∀ T num msg, Codes T num → 0 < watchedC (modelC T) (builtC T) fun _ => relayC T num msg
/-- **At some table the same run signs under a key and a matrix other than 0**, with a signature that Verify tells from near misses. The
nonce and the wide masks are 0 on this path. -/
def ForcedC : Prop := ∃ ω msg, ∀ T num, Codes T num → 0 < fixed ω (playedC (modelC T) (forcedC T ω) fun _ => relayC T num msg) True
/-- **Control.** If an honest signer is dead in one of the four rounds, no network meets this goal. -/
def NeededC : Prop := ∀ T i k A, i ≠ 2 → watchedC (deadC T i k) (fun x g => do pure ((← builtC T x g) ∧ i ∈ x.2.signers)) A = 0
/-- The forger meets the premises of the claims of `OneKey`, which have no copy. This is a step for `Active.Played.MeetsC`. -/
def MeetsC : Prop := trio.Ok {2} ∧ (∃ i, trio.card i ∈ ({2} : Finset ℕ)) ∧ IdealSigner.Range caps.signer 4096 ∧ AtCaps caps trio limits 4 8 256 512 512 ∧
  (∃ T num, Codes T num ∧ Nonempty (MadeKeys.Storing T)) ∧ ∀ T num msg, BoundedC (fun _ => forgerC T num msg) 8 32 256 512 512
end MoulinUnaided.OneKey.Played
