import Block.Active.Statement.Game
import Block.Active.Witness.Relay
import Common.Threshold.Abort
/-! # The game for blocks under an active network can be played to a signature

Three parties hold the key at `T = 2`, and party 2 is corrupt. The network first hands parties 0 and 1 the ciphertexts that their peers sent, and
each makes its own key. The relay runs the code of party 2 in key generation, on the engine and in the rounds that open the key. Parties 0 and 1 then
take up a block, run it on the matrices of the tossed seed, load the key and sign in four rounds. The relay reads the coin and the public part of the nonce
from toss 1 and the engine's replies, and it stops at a refused step or a missing message. The chances are shown to be positive along one path, on
which the key, the matrix and the nonce are 0, the hash is constant and toss 1 holds fixed signs. They show that each step can run in turn, and
nothing on how often. No resharing is played. -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Played
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf dealtOf pubOf Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
variable [Params]

@[reducible] def trio : Members := ⟨3, fun _ => 0, fun j => j, fun _ => 2⟩
abbrev G₃ := trio.setup {2} 256
def caps : Caps := ⟨0, 2, 1, 1⟩
def limits : Limits := ⟨0, 1⟩
def com : Committee τ := ⟨2, {0, 1, 2}, 0⟩
abbrev made : Job trio {2} 256 := ⟨.make 0⟩
abbrev loaded (old : ℕ) : Job trio {2} 256 := ⟨.batch {0, 1} 0 old 238⟩
/-- The request for the first attempt of the block, which has the number 2 of the run of party 0. -/
def request (key : Key) (msg : Bytes) : Request τ := ⟨⟨key, com⟩, {0, 1}, msg, .attempt 2 (0 : Fin 238)⟩
variable (T : Tools G₃)
abbrev Moves := Prog (Move (Real (closed caps T limits 4) T.suite)) Move.Reply
/-- The relay stops when a step is refused or a message that it waits for is missing. -/
abbrev Net := OptionT (Moves T)
abbrev Shown := Option (ℕ × LateSeed × (Fin 21 → Fq))
variable {T}

/-! ## Moves -/
def oracle (z : Oracle) : Moves T z.Answer := call (Move.oracle (S := Real (closed caps T limits 4) T.suite) z)
def resource (y : Want caps T.engine ⊕ T.suite.Prim) : Moves T (Option ((Real (closed caps T limits 4) T.suite).Ans y)) :=
  call (Move.ideal (S := Real (closed caps T limits 4) T.suite) none y)
/-- A value in place of a reply that the game refuses. -/
def idle : (y : Asked caps T.engine) → PMF (MoulinBlock.EngineWire.Asking _ _ y)
  | .inl (.base _) | .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..) => .pure none
  | .inl (.start ..) => .pure false | .inl (.key ..) => .pure ()
  | .inl (.G (.commit ..)) => .pure (0, 0) | .inl (.G (.toss ..)) => .pure MoulinBlock.EngineWire.Value.none.1 | .inl (.G (.crs _)) => .pure 0
  | .inr y => (T.engine.tables.σ y.1).β y.2
def inEngine (y : Asked caps T.engine) : Moves T (MoulinBlock.EngineWire.Asking _ _ y) := do (← resource (.inl (.engine y))).join.elim (sample (idle y)) pure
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
/-- Both honest parties take up the block 2 on the share `old`. -/
def taking (old : ℕ) : Net T Unit := do
  let _ ← go 0 1 (.inl (.other (.coin 2 old))) .none; let _ ← go 1 1 (.inl (.other (.coin 2 old))) .none
/-- The load of the block with the coin `k`, one attempt, and the last step of party 0, which coordinates in its run 4. -/
def sign (key : Key) (old : ℕ) (k : kit.Pub) (pub : Vec 5 Fp × Vec 6 Fp) (msg : Bytes) : Net T Unit := do
  let none' (_ : ℕ) : T.suite.Proof := .none
  let (_, _, d) ← round 2 (.inl (.other (.batch 2 old {0, 1} k))) none' 0
  let y := In.loaded (d .load) (d .dw)
  let (e, _) ← vow 2 y (Place.at ⟨2, .batch old ⟨key, com⟩ {0, 1} k, none, [y]⟩, []) 0
  both 2 .go e
  let (_, _, w) ← round 3 (.inl (.sign (request key msg))) none' 0
  let (_, _, v) ← round 3 (.inr (.W (w .W))) none' 0
  let (_, _, s) ← round 3 (.inr (.v (v .v))) none' 0
  let (_, _, z) ← round 3 (.inr (.sum (s .masked))) none' 0
  let _ ← go 0 4 (.inl (.coordinate (request key msg))) .none; let _ ← go 0 4 (.inr (.last pub (w .W) (z .z))) .none

/-! ## The whole run -/
variable (T) (num : MoulinBlock.EngineWire.Name G₃ → ℕ → Piece → ℕ)
/-- The number codes the name, and it cites the seed `a`. -/
def Codes : Prop := ∀ s a d, T.name (num s a d) = s ∧ num s a d % 2 = a % 2
/-- What party 2 makes of its outputs in key generation. -/
def mine (s : Crs G₃) (k : Option (Kept G₃)) : Fetched := (k.bind fun k => k.out.map fun out => let sh := Joined.Layout.opened out.told
  ⟨keyingOf false made sh (unlisted (out.held.map ((scene (rules 4) s made).share 2 k.σ))), 0, Join.upMv k.lo.2.2, 0, 0,
    dealtOf made sh k.given, 0⟩).getD default
/-- Key generation on the engine, and the rounds that open the key. -/
def opening : Net T (Key × ℕ × Crs G₃) := do
  let s ← OptionT.mk (resource (.inl .crs))
  let sid := num (made, nonces made 0) 1
  let (passed, k, d, _) ← OptionT.lift
    ((MoulinBlock.EngineWire.Played.session T.wider made 0 s (rules 4) 21 fun d => ((0, ⟨sid d, keyOf 0 0, 0, 0⟩) : ℕ × Entry)).via inEngine)
  need passed
  pure (← keygen (sid d) (mine s (k 2)), sid d, s)
/-- Then both parties take up the block, which runs on the engine. Its public values give the coin and the public part of the nonce. -/
def signing (msg : Bytes) : Net T Key := do
  let (key, old, s) ← opening T num
  taking old
  let (passed, _, _, told) ← OptionT.lift ((MoulinBlock.EngineWire.Played.session T.wider (loaded old) 2 s (rules 4) 15
    fun _ => ((2, ⟨0, key, 0, 0⟩) : ℕ × Entry)).via inEngine)
  need passed
  let told ← need told
  sign key old (coinOf told) (pubOf (loaded old) (Joined.Layout.opened told) (0 : Fin 238)) msg
  pure key
def relay (msg : Bytes) : Moves T (Session τ × Request τ) :=
  (fun r => let x := r.getD (keyOf 0 0); (⟨⟨x, com⟩, 0, 4⟩, request x msg)) <$> (signing T num msg).run
/-- After key generation, the forger bets that `t₁ = 0` and hands in a short `z` with no hints. -/
def forger (msg : Bytes) : Moves T (Forgery τ) := do
  let key := (← (opening T num).run).elim (keyOf 0 0) (·.1)
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩

/-! ## The claims -/
variable {T} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- Party 0 encapsulates in slot `a` and party 1 in slot `b` for the key generation, and each gets the ciphertext of the other. -/
def handing (a b : Fin σ.n) (p : Moves T α) : Player caps T limits 4 κ σ X α := fun _ =>
  let s : (plan T).S := ((made, nonces made 0), 0, 1)
  .ask (.inr (.inl (.send a))) fun c => .ask (.inr (.inl (.send b))) fun c' => .ask (.inr (.inr ((s, false), a, σ.host b, c'))) fun _ =>
    .ask (.inr (.inr ((s, true), b, σ.host a, c))) fun _ => p.via fun y => .ask (.inl y) .ret
/-- An honest coordinator notes a valid signature on the request, and each signer took up a block and released its first message of the attempt.
By `stepping`, a party takes that step only on a live attempt of a block that entered. The goal reads the log alone. -/
def signed : Goal (heard caps T limits 4).onBoard (Session τ × Request τ) := fun x g => do
  pure ((← (board caps T limits 4).delivered x g) ∧ ∀ i ∈ x.2.signers, g.log.Answered i x.2 ∧ ∃ n, g.log.Noted i n (.token ()))
/-- Both runs pass on any two encapsulations between parties 0 and 1, if the KEM fails with a chance below one half. -/
def Plays : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < chance party F₀ Ψ signed (handing a b (relay T num msg)) ∧ 0 < MoulinBlock.Active.forgery party F₀ Ψ (handing a b (forger T num msg))
omit [Params] in
/-- **A block signs on real messages, and the goal of the claims is no empty event**, at both parameter sets. -/
def Passes : Prop := @Plays .small ∧ @Plays .large
omit [Params] in
/-- **The relay and the forger meet the premises** of the claims and of the figure that speak of no advantage, the order of moves among them,
with a corrupt party in the committee. -/
def Meets : Prop := ∀ [Params], trio.Ok {2} ∧ (∃ i, trio.card i ∈ ({2} : Finset ℕ)) ∧ AtCaps caps limits 4 8 64 4 256 2048 ∧
  (∃ T num, Codes T num ∧ Nonempty (Storing T)) ∧
  (∃ (κ : Capsule (Octets 32)) (σ : Slots) (party : Fin σ.U → Fin 3) (a b : Fin σ.n), Injective party ∧ party (σ.host a) = 1 ∧
    party (σ.host b) = 0 ∧ σ.n ≤ 2 ^ 38 ∧ κ.failure ≤ 1 / 2 ^ 174 ∧ MoulinUnaided.Crossed.Spread κ (1 / 2 ^ 240)) ∧
  ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) (a b : Fin σ.n),
    MoulinBlock.Active.Bounded (handing (κ := κ) (X := X) a b (relay T num msg)) 8 64 4 256 1024 1024 2 ∧
    MoulinBlock.Active.Bounded (handing (κ := κ) (X := X) a b (forger T num msg)) 8 64 4 256 1024 1024 2
end Block.Active.Played
