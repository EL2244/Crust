import MoulinMajority.Model.Bytes.Combined
/-! # Majority Moulin: all keys at once

The problem here is the ideal signer with no attempts. It makes keys by its own key generation, with all that this
shows, and signs nothing. A caller wins with a signature or a key under any key that lives. The reduction toBare
passes key generation, resharing, ExpandA and "tie" on to that signer, and H but for its written cells. It answers the
attempts of all keys from t alone, with one table of written cells.

Bound has one advantage and no factor for the number of keys, but on two terms that lie under 2^-175 at 2^23 keys. The
caps on blocks and on first steps of attempts count over all keys. The theorem on the test is used once for each parameter
set, so tilt stands twice. Summed bounds the one advantage by a sum over keys. Combined is the claim of
Model/Bytes/Combined with this advantage as Y, for at most 2^60 attempts. No theorem bounds Y or Z by a number, Profile
gives no cap on written cells, and no work is counted. Y is an assumption: a game of the design itself and no published
problem. Summed brings the factor for keys back, and a floor term is 2^-87 here against 2^-110.9 in Combined, so with Y
equal to the advantage for one key the two bounds cross near Y = 2^-110.3, and one bit is gained at 2^-105 with no queries
and at about 2^-97 with 2^180 classical ones (computed). The solver draws the whole table of pairwise streams in each
session, no claim makes the reduction through toBare a quantum program, and the first term of Bound passes 1 at the
quantum gains with 2^180 quantum and 2^180 classical calls. The premises of Model/Reduction on QRACM, on exact
distributions and on 256 bytes of H stay. -/
open Moulin.Proof Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Constants TheoremG Mixes mlwe eTable eMatrix eKey eCell psibar dithered swapped)
open Shared.Gauss (Key selfTarget)
open Common (Game Layer Gains Nothing Sends)
variable (C : Box.Caps)

/-- The caps with no blocks and no attempts. -/
def bare : Box.Caps := { C with blocks := 0, opens := 0 }
/-- The chance that D wins against the ideal signer with no attempts. -/
def forging (D : IdealSigner.Caller) : ℝ := (idealGame (bare C)).chance D

/-- The caps over all keys leave room for this use. -/
def Room (l : List Attempts) : IdealSigner.Use → Prop
  | .block .. => (l.map (·.blocks.length)).sum < C.blocks
  | .commit .. => (l.map (·.mus.length)).sum < C.opens
  | _ => True
/-- The ideal signer, which also refuses a call that passes a cap over all keys. -/
def pooled : Game Unit IdealSigner.Call.Reply Box.Output := .on Ora.law (pure ((), [])) (fun
  | .under κ (.use u), l => if Room C (l.map KeyState.tries) u then IdealSigner.answer C (IdealSigner.step C) (.under κ (.use u)) l
      else pure (none, l)
  | x, l => IdealSigner.answer C (IdealSigner.step C) x l) verdict

/-- What the reduction keeps of a key. It holds no secret. -/
structure Seen where (cls : Moulin.Proof.Class) (rho : Key) (live : Option (PK × Vec 6 Fq)) (attempts : Attempts)
/-- A program that calls H, as a program that calls the signer below. -/
def below {α : Type} (p : P α) : Prog (IdealSigner.Call ⊕ Empty) (Two IdealSigner.Call.Reply Nothing) α :=
  p.via fun y => call (Sum.inl (IdealSigner.Call.ora (.h y)))
/-- The reduction to the signer with no attempts. -/
def toBare : Layer Unit IdealSigner.Call.Reply Box.Output Unit IdealSigner.Call.Reply Box.Output where
  σ := List Seen × Cover
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), [], fun _ => none)
  host
    | .ora (.h y), s => (·, s) <$> below (Chain.read s.2 y)
    | .ora z, s => .ask (.inl (.ora z)) fun v => .ret (v, s)
    | .key cls, s => .ask (.inl (.key cls)) fun v =>
        .ret (v, if v.isSome then s.1 ++ [⟨cls, 0, none, ⟨[], []⟩⟩] else s.1, s.2)
    | .under κ (.seed 0), s => .ask (.inl (.under κ (.seed 0))) fun v =>
        .ret (v, v.elim s.1 fun ω => s.1.modify κ ({ · with rho := rhoOf ω }), s.2)
    | .under κ .publish, s => .ask (.inl (.under κ .publish)) fun v => match v, s.1[κ]? with
      | some (b, Tz), some k => if Lives b Tz then .ask (.inl (.ora (.a k.rho))) fun A =>
          .ret (v, s.1.set κ { k with live := some (⟨k.rho, A, high (Moulin.Proof.reduced Tz)⟩, Moulin.Proof.reduced Tz) }, s.2) else .ret (v, s)
      | _, _ => .ret (v, s)
    | .under κ (.use u), s => match s.1[κ]? with
      | some k@{ live := some (pk, T), .. } => if Room C (s.1.map (·.attempts)) u then
          (fun | some x => (some x.1, s.1.set κ { k with attempts := x.2.1 }, x.2.2) | none => (none, s)) <$>
            below (Reduction.simulate C k.cls.row pk T u (k.attempts, s.2))
        else pure (none, s)
      | _ => pure (none, s)
    | .under κ x, s => .ask (.inl (.under κ x)) fun v => .ret (v, s)
  last o _ := pure o

variable (L : Constants)
/-- One use of the theorem on the test, on the attempts of one parameter set. -/
def tilt (x : ℝ) : ℝ := let N := min C.blocks C.opens
  (L.s0 ^ N * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * x ^ (511 / 512 : ℝ) + N * L.eps
/-- The bound, where Y is the one advantage and n counts the signer's own calls of H. -/
def bound (v : Gains) (Y : ℝ) : ℝ := let n := 34 * C.opens + 7
  v.collide 1 n (1 / 2 ^ 512) + C.keys ^ 2 / 2 ^ 250 + C.keys * eMatrix + dithered ^ (4 * C.blocks) * tilt C L (tilt C L
    ((√(swapped ^ C.opens * Y + v.freshE 1 n C.opens eCell) + v.freshX 1 n C.opens eCell) ^ 2))
/-- The chance of beating the pooled signer is at most bound, at the advantage against the signer with no attempts. -/
def Bound : Prop := ∀ C L, TheoremG L → Mixes → ∀ B v, v.Bounds IdealSigner.Call.isOra B →
  (pooled C).chance B ≤ bound C L v (forging C ((toBare C).run B))
open MoulinMajority.Reduction in
/-- The one advantage is at most a sum over keys of MLWE and SelfTargetMSIS terms. -/
def Summed : Prop := ∀ (C : Box.Caps) (a : ℝ) (D : IdealSigner.Caller), 1 < a → a ≤ 2 ^ 16 → let C' := bare C
  forging C D ≤ ∑ κ ∈ range C.keys, let E := (keyFree C').run ((oneKey C' κ).run D)
    eTable + psibar a ^ ((1 + C.resharings) / a) *
      (mlwe ((toMLWE C').run E) + selfTarget ((toSelfTarget C').run E) + eKey) ^ (1 - 1 / a)
/-- The reduction answers a query from its written cells or by one call. A step makes at most 18 oracle calls and sends at
most one message below. -/
def Profile : Prop := ∀ C, (∃ ans, (toBare C).Reads IdealSigner.Call.isOra IdealSigner.Call.isOra (·.2) ans id) ∧
  (toBare C).Steps IdealSigner.Call.isOra (onBelow IdealSigner.Call.isOra) (fun _ => True) 18 ∧
  (toBare C).Steps IdealSigner.Call.isOra (onBelow (!IdealSigner.Call.isOra ·)) (fun _ => True) 1
/-- The simulation of the game over ideal links, over the signer with caps over all keys. -/
def Pooled : Prop := ∀ (G : Setup) (A : Adversary G Win), G.Ok →
  (game (adversaryWins true)).chance A ≤ checkError G + samplerFactor G * (pooled G.caps).chance ((simulator G).run A)

/-- The concrete bound, with Y the advantage against the signer with no attempts. -/
def concrete (q d h e Y Z : ℝ) : ℝ := (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 + √(Z + h / 2 ^ 254 + 1 / 2 ^ 82 + 1 / 2 ^ 87 + e +
  1.001 * (1.003 * (1.003 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139))) ^ 2
section
open MoulinMajority.ByteMove MoulinMajority.OnBytes
variable {G : Setup} (k : Kit G)
/-- The bound at a level, for one adversary. -/
def BoundAt (level n : ℕ) (A : CombinedAdversary G) (q d h : ℕ) : Prop := ∀ Y Z : ℝ, let B := front k n A
  ManyKeys.advantage k ((safe k false).run ((probed k level).run B)) ≤ Z →
  forging G.caps ((toBare G.caps).run ((simulator G).run (reduced (k := k) fun i => (·.2.1.2) <$> B i))) ≤ Y →
  (OnBytes.whole k level).chance (met k n A) ≤ concrete q d h (if level < 2 then 0 else n / 2 ^ (22.88 : ℝ)) Y Z
/-- The bound at a level, for quantum and for classical adversaries. -/
def Combined (level : ℕ) : Prop := ∀ (G : Setup) (k : Kit G) (n M : ℕ), k.Ok → OnBytes.Caps k M →
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Play G) Play.Reply Aim) (q d h : ℕ), A.Caps Play.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → Sends Play.isOra A.shadow M → BoundAt k level n A.shadow q d h) ∧
  ∀ (A : CombinedAdversary G) h, (∀ i, Law.Calls Play.isOra (A i) h) → h ≤ 2 ^ 180 → Sends Play.isOra A M → BoundAt k level n A 0 0 h
end
def Claims : Prop := Bound ∧ Summed ∧ Profile ∧ Pooled ∧ ∀ level, Combined level
end MoulinMajority.AllKeys
