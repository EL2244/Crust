import Nunatak.Engine.Witness.Reaches.Batch
import Nunatak.Witness.Signs
import Fips204.Witness.Parts
import Fips204.Proof.Model
import Common.Tools.Encoding
/-! # An honest run of the engine's games reaches a signature

`Statement.Delivers` shows that a first batch signs if both tests pass on the seeds' values and the challenge is whole. This
file shows that such seeds exist, and that a run of the games of `Statement.Real` and `Statement.Sim` can meet them.

**The runs.** A game answers whether the forger won. Its *run* (`realRun`, `randomRun`) is the same program with its end left
open: the forger's message and signature, the verifier's verdict, the log of signing and the slips. The game is its test on that
end (`RunsAreGames`). The *courier* is the forger that only carries messages: it runs the schedule of `Statement.Delivers` on
one nonce and one attempt, then the five steps of signing, and outputs what `E₁` outputs.

**The claims.** Let the challenge of the message at `w₁ = 0` be whole. Whatever two seeds hold, some third seed passes both
tests (`SeedsPass`). Under three pair keys that differ, some function in place of the PRF gives seeds that pass at every name,
so the premise of `DeliversAndSigns` holds on every path (`PremiseHolds`). With no corrupt party, the courier then gets a signature
with positive chance, which the stock verifier accepts and the log holds, in a run with no slip (`HonestReaches`). This holds in the
real game for some function in place of the PRF, and in the game with random seeds for every function. SHAKE256 meets the premise
on the challenge for the empty context and message, and the hash whose every byte is 0 meets it for all messages
(`HashesMeet`). As a control, under the hash whose every byte is 255 the courier never gets a signature in the real game
(`NeverReaches`).

**What is left out.** One point shows each positive chance, and the claims give no rate. The nonce is zero at that point, and
so is the key for the two hashes named. The real game fixes its function in advance, so its claim is for some function, and
nothing is claimed for the design's PRF. A corrupt party, a second attempt, and all that `Statement.Delivers` leaves out are left
out here. The claims hold for all fields. `Witness.Delivers` and `DesignMac` show that fields of the design's sizes exist. -/
noncomputable section
namespace Nunatak.Engine.Reaches
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine.Delivery
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## The runs and the courier -/
/-- The end of a run: the stock verifier's verdict on the forger's output, that output, the log of signing and the slips. -/
structure End where (accepted : Prop) (msg : Bytes) (sig : Sig) (log : Log) (slips : List SlipKind)
/-- The test of the games: a forgery, ordinary or strong, or a slip. -/
def End.won (strong : Bool) (e : End) : Prop :=
  (e.accepted ∧ if strong then (e.msg, some e.sig) ∉ e.log else e.msg ∉ e.log.map Prod.fst) ∨ e.slips ≠ []
/-- The output is a signature that the stock verifier accepts and that an opened attempt gave, and no slip came. So neither game
counts the run as won (`signed_not_won`). -/
def End.signed (e : End) : Prop := e.accepted ∧ (e.msg, some e.sig) ∈ e.log ∧ e.slips = []

section Runs
variable {F : Field₂} {M : EtaMac} [EarlyRule] (W : World) (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (B : Forger F M W)
/-- The run of the real game. -/
def realRun : W.Prog End := aside (ν F M) do
  let a ← (W.matrix).via fun y => call (Sum.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (B.first (a, image a.2 s)).via fun y => call (Sum.inl y)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
  let k ← sample (unif (Party → PairKey))
  let key : Party → PairKey := if c.active then fun p => if p = c.party then k p else keys p else k
  let ((m, σ), (z, st)) ← (B.rest x).serve (engine (Hook.real W c a s piece Fpr key) a.2 c piece)
    (RState.init F M, (⟨[], [], [], []⟩ : Protocol.State M))
  let ok ← (accepts W.hash 55 (.of a (image a.2 s)) m σ).via fun y => call (Sum.inl y)
  pure ⟨ok, m, σ, st.log, z.slips⟩
/-- The run of the game with random seeds. -/
def randomRun : W.Prog End := aside (ν F M) do
  let a ← (W.matrix).via fun y => call (Sum.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (B.first (a, image a.2 s)).via fun y => call (Sum.inl y)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)
  let ((m, σ), (z, st)) ← (B.rest x).serve (engine (Hook.random W c a s piece Fpr keys) a.2 c piece)
    (RState.init F M, RandState.init)
  let ok ← (accepts W.hash 55 (.of a (image a.2 s)) m σ).via fun y => call (Sum.inl y)
  pure ⟨ok, m, σ, st.proto.log, z.slips⟩
end Runs
/-- A triple that the verifier refuses, since its commitment hash is empty (`refuses_noSignature`). -/
def noSignature : Sig := ⟨[], 0, fun _ => false⟩
/-- **The courier.** It names the pieces `named` of the key, runs the schedule with the honest dealer on a plan with one fresh
nonce and one attempt, delivers the five steps on `msg`, and outputs the signature of `E₁`, or `noSignature` if there is none. -/
def courier (W : World) (F : Field₂) (M : EtaMac) (named : Party → ModPair) (roles : Roles) (msg : Bytes) : Forger F M W where
  σ := Unit
  first _ := pure (named, 0, ())
  rest _ := do
    let _ ← schedule askDealer ⟨roles, 1, [], [0]⟩ 0
    let σ ← Net.signing (deliver W msg 0 0 0)
    pure (msg, σ.getD noSignature)
/-- The two rules at step 3 that `Statement.Protocol` names. -/
def Named (E : EarlyRule) : Prop := E = .allLowBits ∨ E = .specified
/-- Under the key `s` and the matrix of `a`, the challenge of the message at `w₁ = 0` has its 49 nonzero coefficients. -/
def WholeAtZero (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes) : Prop :=
  Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) 0)
/-- Key generation can give a key under which that challenge is whole. -/
def CanBeWhole (H : Bytes → Out) (expandA : Rho → Mat) (msg : Bytes) : Prop :=
  ∃ rho, ∃ s ∈ Stock.key.support, WholeAtZero H (rho, expandA rho) s msg

/-! ## The claims -/
/-- **The games are tests on the runs.** For every forger and corruption, in every world, the real game and the game with random
seeds are their runs followed by the test `End.won`. -/
def RunsAreGames : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (c : Corruption)
    (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W),
  game W c Fpr strong B = End.won strong <$> realRun W c Fpr B ∧
    randGame W c Fpr strong false B = End.won strong <$> randomRun W c Fpr B
/-- **Seeds that pass exist.** Take any matrix, short key with its pieces, roles and message whose challenge at `w₁ = 0` is whole.
Whatever the seeds of two pieces are, some seed of the third piece `J` makes both tests pass on the first nonce and
attempt, under each named rule, with a whole challenge. A uniform seed takes each value with positive chance. -/
def SeedsPass : Prop := ∀ (H : Bytes → Out) (F : Field₂) (M : EtaMac) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (roles : Roles) (msg : Bytes) (J : Piece) (seed : Piece → Seed F M),
  size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) → WholeAtZero H a s msg →
  ∃ v σ, let X : Piece → NoncePiece := fun K => (update seed J v K).nonce 0
    let P : Piece → AttemptPiece := fun K => (update seed J v K).attempt 0
    (∀ E, Named E → PassesBoth E H a s piece roles J X P msg σ) ∧
      Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P))
/-- **The premise of `DeliversAndSigns` holds on every path for some function.** With the same premises and three pair keys
that differ, some function in place of the PRF gives seeds on which both tests pass with a whole challenge, at every name.
So on every path the schedule and the five steps output one signature, which the stock verifier accepts. -/
def PremiseHolds : Prop := ∀ [E : EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (key : Party → PairKey) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) (msg : Bytes)
    (m₁ : Msg1 M) (m₂ : Msg2 M) (m₃ : Msg3),
  Named E → Injective key → size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) → WholeAtZero H a s msg →
  let W : World := .plain H expandA
  ∃ (Fpr : PairKey → Sid → Seed F M) (J : Piece) (σ : Sig),
    (∀ sd, let X : Piece → NoncePiece := fun K => (seedOf F M Fpr key roles K sd).nonce 0
      let P : Piece → AttemptPiece := fun K => (seedOf F M Fpr key roles K sd).attempt 0
      PassesBoth E H a s piece roles J X P msg σ ∧ Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P))) ∧
    Leaves (fun r => r.1.2 = some σ) (Delivery.play W ⟨p, false⟩ a s piece Fpr key
      (do pure (← schedule askDealer ⟨roles, 1, [], [0]⟩ 0, ← Net.signing (deliver W msg m₁ m₂ m₃)))
      (RState.init F M) ⟨[], [], [], []⟩) ∧
    accepts W.hash 55 (.of a (image a.2 s)) msg σ = pure True
/-- The courier gets a signature with positive chance, with no corrupt party, under each named rule and for all fields, pieces
and roles: in the real game for some function in place of the PRF, and in the game with random seeds for every function. -/
def ReachesAt (H : Bytes → Out) (expandA : Rho → Mat) (msg : Bytes) : Prop := ∀ [E : EarlyRule] (F : Field₂) (M : EtaMac)
    (p : Party) (named : Party → ModPair) (roles : Roles), Named E →
  let W : World := .plain H expandA
  (∃ Fpr, 0 < W.Pr (End.signed <$> realRun W ⟨p, false⟩ Fpr (courier W F M named roles msg))) ∧
    ∀ Fpr, 0 < W.Pr (End.signed <$> randomRun W ⟨p, false⟩ Fpr (courier W F M named roles msg))
/-- **An honest run reaches a signature**, for every hash, ExpandA and message such that the challenge at `w₁ = 0` can be whole.
The signature is accepted by the stock verifier and logged, and the run has no slip. No rate is claimed. -/
def HonestReaches : Prop := ∀ H expandA msg, CanBeWhole H expandA msg → ReachesAt H expandA msg
/-- **The premise on the hash can be met**, for every function in place of ExpandA: by SHAKE256 on the empty context and
message, which FIPS 204 formats as two zero bytes, and by the hash whose every byte is 0 on every message. -/
def HashesMeet : Prop := ∀ expandA, CanBeWhole Fips204.real.out expandA [0, 0] ∧ ∀ msg, CanBeWhole (fun _ _ => 0) expandA msg
/-- **An honest run reaches a signature under SHAKE256**, on the empty context and message, for every function in place of
ExpandA. -/
def ReachesUnderShake : Prop := ∀ expandA, ReachesAt Fips204.real.out expandA [0, 0]
/-- **Control.** Under the hash whose every byte is 255 no challenge is whole. There the verifier never accepts what the courier
outputs in the real game, for any rule at step 3 and any function in place of the PRF. -/
def NeverReaches : Prop := ∀ [EarlyRule] (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (p : Party) (named : Party → ModPair) (roles : Roles) (msg : Bytes),
  let W : World := .plain (fun _ _ => 255) expandA
  W.Pr (End.accepted <$> realRun W ⟨p, false⟩ Fpr (courier W F M named roles msg)) = 0

/-! ## The proofs -/
theorem signed_not_won {e : End} (h : e.signed) (strong : Bool) : ¬ e.won strong := by
  rintro (⟨-, w⟩ | w)
  · cases strong
    exacts [w (List.mem_map.2 ⟨_, h.2.1, rfl⟩), w h.2.1]
  · exact w h.2.2
theorem refuses_noSignature (H : Bytes → Out) (expandA : Rho → Mat) (pk : PK) (msg : Bytes) :
    accepts (World.plain H expandA).hash 55 pk msg noSignature = pure False :=
  congrArg Prog.ret (eq_false fun h : (_ ∧ [] = take 48 _) ∧ _ => absurd (congrArg List.length h.1.2) (by rw [length_take]; all_goals simp))
theorem aside_map {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z)) (f : α → β)
    (p : Prog (Z ⊕ Z') (Two V V') α) : f <$> aside ν' p = aside ν' (f <$> p) := by
  simp only [aside, serve_map, Functor.map_map]
theorem runsAreGames : RunsAreGames := by
  intro _ W F M c Fpr strong B
  constructor
  · simp only [game, gameBody, realRun, aside_map, map_bind, map_pure, End.won]
  · simp only [randGame, randomRun, aside_map, map_bind, map_pure, End.won, Bad, Bool.false_eq_true, if_false, via_bind,
      via_pure]

theorem passes {E : EarlyRule} (hE : Named E) {H a s piece roles msg} (J : Piece) (X : Piece → NoncePiece)
    (P : Piece → AttemptPiece) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (h3 : ∑ p, piece p = (modq s.1, modq s.2))
    (hw : WholeAtZero H a s msg) : ∃ X P σ, PassesBoth E H a s piece roles J X P msg σ ∧
      Whole (cOf H (fixedMu H (.of a (image a.2 s)) msg) (highBitsOf a.2 X P)) := by
  obtain ⟨x, y, σ, e₁, e₂, e₃⟩ := canSign H a s piece roles J X P msg h1 h2 h3 hw
  exact ⟨_, _, σ, hE.elim (· ▸ e₁) (· ▸ e₂), e₃⟩
theorem seedsPass : SeedsPass := by
  intro H F M a s piece roles msg J seed h1 h2 h3 hw
  obtain ⟨x, y, σ, e₁, e₂, e₃⟩ := canSign H a s piece roles J (fun K => (seed K).nonce 0) (fun K => (seed K).attempt 0) msg
    h1 h2 h3 hw
  refine ⟨{ seed J with nonce := fun _ => x, attempt := fun _ => y }, σ, ?_⟩
  rw [show (fun K => (update seed J _ K).nonce 0) = _ from comp_update (fun v : Seed F M => v.nonce 0) seed J _,
    show (fun K => (update seed J _ K).attempt 0) = _ from comp_update (fun v : Seed F M => v.attempt 0) seed J _]
  exact ⟨fun E hE => hE.elim (· ▸ e₁) (· ▸ e₂), e₃⟩
theorem premiseHolds : PremiseHolds := by
  intro E H expandA F M key p a s piece roles msg m₁ m₂ m₃ hE hk h1 h2 h3 hw W
  obtain ⟨X, P, σ, pass, whole⟩ := passes (roles := roles) hE 0 0 (fun _ => Witness.piece0) h1 h2 h3 hw
  obtain ⟨Fpr, hF⟩ := exists_prf (F := F) (M := M) hk roles X P
  have all := leaves_mono (deliversAndSigns_holds H expandA F M Fpr key p a s piece roles msg m₁ m₂ m₃ h1 h2 h3)
    fun r ⟨_, sd, _, h⟩ => h 0 σ (by rw [(hF sd).1, (hF sd).2.1]; exact pass) (by rw [(hF sd).1, (hF sd).2.1]; exact whole)
  refine ⟨Fpr, 0, σ, fun sd => by rw [(hF sd).1, (hF sd).2.1]; exact ⟨pass, whole⟩, leaves_mono all fun _ h => h.1, ?_⟩
  exact (completes H expandA M p a s piece roles 0 X P 0 0 0 0 0 0 0 msg m₁ m₂ m₃ σ h1 h2 h3 pass whole).2

theorem courier_rest (W : World) (F : Field₂) (M : EtaMac) (named : Party → ModPair) (roles : Roles) (msg : Bytes) :
    (courier W F M named roles msg).rest () = (fun r => (msg, r.2.getD noSignature)) <$>
      (do pure (← schedule askDealer ⟨roles, 1, [], [0]⟩ 0, ← Net.signing (deliver W msg 0 0 0)) : Net W F M _) := by
  simp only [courier, map_bind, map_pure]
theorem sum_pieces (named : Party → ModPair) (p : Party) (v : ModPair) :
    ∑ q, update named p (v - ∑ q ∈ univ.erase p, named q) q = v := by
  rw [sum_update_of_mem (mem_univ p), sdiff_singleton_eq_erase, sub_add_cancel]
theorem honestReaches : HonestReaches := by
  rintro H expandA msg ⟨rho, s, hs, hw⟩ E F M p named roles hE W
  obtain ⟨h1, h2⟩ := Stock.key_short hs
  have h3 := sum_pieces named p (modq s.1, modq s.2)
  have hk : Injective fun q => mark q 0 := fun _ _ e => (mark_inj e).1
  obtain ⟨X, P, σ, pass, whole⟩ := passes (roles := roles) hE 0 0 (fun _ => Witness.piece0) h1 h2 h3 hw
  obtain ⟨f, hf⟩ := exists_prf (F := F) (M := M) hk roles X P
  let o : (y : Call F M) → Call.Reply F M y := fun y => match y with
    | .sid _ => 0
    | y => (ν F M y).support_nonempty.choose
  have ho (y) : o y ∈ (ν F M y).support := by cases y <;> simp [ν]
  let g : (y : W.Q) → W.R y := fun _ => ()
  have real := path_signs H expandA f (fun q => mark q 0) p (rho, expandA rho) s _ roles msg 0 0 0 o g h1 h2 h3
    (fun sd => (hf sd).1) (fun sd => (hf sd).2.1) pass whole
  refine ⟨⟨f, Path.pos (o := g) (path_aside ho ⟨rho, by simp, s, hs, fun q => mark q 0, by simp, ?_⟩)⟩,
    fun Fpr => Path.pos (o := g) (path_aside ho ⟨rho, by simp, s, hs, ?_⟩)⟩
  · refine (path_bind (p := ((courier W F M named roles msg).rest ()).serve _ _) _).2 ?_
    rw [courier_rest, serve_map, path_map]
    refine real.mono fun r ⟨⟨e₁, e₂, e₃⟩, e₄⟩ => ?_
    simp only [e₁, Option.getD_some]
    erw [e₂]
    exact ⟨trivial, e₃, e₄⟩
  · refine (path_bind (p := ((courier W F M named roles msg).rest ()).serve _ _) _).2 ?_
    rw [courier_rest, serve_map, path_map]
    refine (path_random p _ s _ Fpr 0 (fun _ => rfl) (only_bind (only_schedule ..) fun _ => only_bind (only_deliver ..)
      fun _ => by trivial) f _ (hf 0).2.2 (P := fun x st => x.2 = some σ ∧ _ ∧ (msg, some σ) ∈ st.log) real).mono
      fun r ⟨⟨e₁, e₂, e₃⟩, e₄⟩ => ?_
    simp only [e₁, Option.getD_some]
    erw [e₂]
    exact ⟨trivial, e₃, e₄⟩
theorem neverReaches : NeverReaches := by
  intro _ expandA F M Fpr p named roles msg W
  have all : Leaves (fun e => ¬ e.accepted) (realRun W ⟨p, false⟩ Fpr (courier W F M named roles msg)) := by
    refine leaves_aside _ fun o rho s k => (on_bind (p := ((courier W F M named roles msg).rest ()).serve _ _) o).2 ?_
    rw [courier_rest, serve_map, on_map]
    refine on_mono o (on_whole _ expandA Fpr k p (rho, expandA rho) s _ roles msg 0 0 0 o) fun r ⟨_, _, _, _, h⟩ => ?_
    have e : r.1.2 = none := Option.not_isSome_iff_eq_none.1 fun e =>
      let ⟨mu, w, x⟩ := (h e).2; Protocol.Witness.never_whole mu w x
    simp only [e, Option.getD_none]
    erw [refuses_noSignature]
    exact id
  have := pr_of_leaves W.env all
  rw [show ((fun e : End => ¬ e.accepted) <$> _ : W.Prog Prop) = Not <$> (End.accepted <$> _) from (Functor.map_map ..).symm,
    Env.pr_not] at this
  unfold World.Pr
  linarith

section Shake
open Fips204.Twin
set_option maxRecDepth 100000
theorem ball_check : (hash (List.replicate 1952 0) 64 fun tr => hash (tr ++ [0, 0]) 64 fun mu =>
    hash (mu ++ List.replicate 768 0) 48 fun ct => ball Fips204.ml65 zetasN ct fun _ => true) = true := by decide +kernel
theorem bitPack_zero {n : ℕ} (b : ℕ) : bitPack (n := n) b (fun _ => 0) = List.replicate (n * b / 8) 0 := by
  simp [bitPack, List.ofFn_const]
theorem shake_whole (A : Mat) : WholeAtZero Fips204.real.out (0, A) 0 [0, 0] := by
  have e := ball_check
  rw [hash_eq, hash_eq, hash_eq] at e
  obtain ⟨c, -, e, -⟩ := ball_spec e
  have pk : (PK.of (0, A) (image A 0)).encode = List.replicate 1952 0 := by
    have h : (fun i => ((PK.of (0, A) (image A 0)).t1 i).val) = fun _ => 0 := by
      funext i; simp [PK.of, image_zero, high_form, modpm]
    rw [PK.encode_form, h, bitPack_zero, show List.ofFn (PK.of (0, A) (image A 0)).rho = List.replicate 32 0 from
      List.ofFn_const 32 0, List.replicate_append_replicate]
  have w : w1Encode 0 = List.replicate 768 0 := by
    rw [w1Encode_form, show (fun i => ((0 : Vec 6 (ZMod 16)) i).val) = fun _ => 0 from funext fun _ => rfl, bitPack_zero]
  rw [← Fips204.take_out _ (by norm_num), ← Fips204.take_out _ (by norm_num), ← Fips204.take_out _ (by norm_num)] at e
  obtain ⟨one, sum⟩ := Fips204.sampleInBall_weight (by decide) e
  unfold WholeAtZero Whole cOf ctOf fixedMu
  rw [pk, w, Fips204.ball_out (by decide) e, card_filter]
  refine (sum_congr rfl fun k _ => ?_).trans sum
  have : (c.get k).natAbs ≤ 1 := one k
  show _ = (c.get k).natAbs
  split <;> omega
end Shake
theorem zero_key : (0 : Pair) ∈ Stock.key.support := by
  have box (n : ℕ) : (0 : Vec n ℤ) ∈ (boxInt n (-4) 8).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => 4, by simp, by funext i; rfl⟩
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨0, box 5, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, box 6,
    (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
theorem hashesMeet : HashesMeet := fun _ =>
  ⟨⟨0, 0, zero_key, shake_whole _⟩, fun _ => ⟨0, 0, zero_key, Protocol.Witness.whole_zero _ _⟩⟩
theorem reachesUnderShake : ReachesUnderShake := fun expandA => honestReaches _ _ _ (hashesMeet expandA).1
end Nunatak.Engine.Reaches
