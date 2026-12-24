import Refine.Nilas.Witness.Host
import Refine.Nilas.Statement.Stock
import Nilas.Witness.Network
/-!
# An honest run through the host of the game reaches a signature

The coordinator below is an adversary of the game on the code that follows the protocol. It leads two parties through key
generation and one session by the moves of the game (`session`), forms the signature from their two answers as the model's coordinator
does, and outputs it with the certificate (`output`). The outside calls are FIPS 204 on the game's tables.

`OnTables` carries the claim. It fixes any tables and matrix, and two identities that the crate made, whose keys differ and do not
hold the seed of the matrix (`Enrolled`). It speaks of each path of the run. Both parties answer,
and the key is that of the drawn shares. If the session is calm, `z` is the sum of the true responses and the shift. If also both vouches
are given and SampleInBall ends, the verifier takes the output, which is no win. Each choice of draws occurs, and calm draws exist
under all tables and matrices. The positive chance over random tables shows less, since a path may then choose each hash value.
Its proof takes a table under which the identities have the secret 0. The calm nonces shown are far from typical, and no rate is given.
-/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Common Rust nilas MeasureTheory
open _root_.Nilas (Network.Draws Network.Quiet)
open _root_.Nilas.Network (Job Values values)

/-- The key vector, the two vouches and the signature. -/
abbrev Ends := Vec 6 Fq × Bytes × Bytes × Sig
/-- The steps of `honest` up to both answers, and then the sum of the responses with its hint. -/
def session (Y : Setting) (i : (Rho × Mat) × List Bytes) : Prog (Move Y) Move.Reply Ends := do
  let L : Nilas.Committee Bytes := ⟨2, 2, 0, i.2⟩; let list := slice (encodeList Y.set L); let τ := terms Witness.plainTerms
  let o₁ ← move (.offer 0 list 1#u8); let o₂ ← move (.offer 1 list 2#u8)
  let offers := [offerOf (got o₁), offerOf (got o₂)]; let ds := offers.map (·.1)
  let h ← move (.point (.list L)); let kid ← move (.point (.key h [1, 2] ds 0 τ)); let r ← move (.point (.turn kid))
  let sum := Nilas.turned r (offers.map (·.2))
  let opening := slice (τ.bytes ++ (byteList [1, 2] ++ (joined ds ++ (List.ofFn (0 : Nilas.Salt) ++ bodyBytes sum))))
  let p₁ ← move (.open 0 opening Witness.plainTerms); let p₂ ← move (.open 1 opening Witness.plainTerms)
  let f₁ ← move (.finish 0 (slice (got p₁ ++ got p₂))); let f₂ ← move (.finish 1 (slice (got p₁ ++ got p₂)))
  let c₁ ← move (.commit 0); let c₂ ← move (.commit 1)
  let u₁ ← move (.point (.share h 1 (fix 48 (got p₁)))); let u₂ ← move (.point (.share h 2 (fix 48 (got p₂))))
  let t := sum - Nilas.turned r [u₁.2, u₂.2]
  let mu ← digest (fun x => move (.point (.h x))) (PK.of i.1 t) (Nilas.formatted [] [])
  let nonces := [commitmentOf Y.row.b (got c₁), commitmentOf Y.row.b (got c₂)]; let ds' := nonces.map (·.1)
  let g ← move (.point (.spin kid mu 0 ds')); let sum' := Nilas.turned g (nonces.map (·.2))
  let message := slice (List.ofFn (0 : Nilas.Salt) ++ joined ds' ++ padBytes sum' ++ [0])
  let v₁ ← move (.reveal 0 0 message (slice []) (slice [])); let v₂ ← move (.reveal 1 0 message (slice []) (slice []))
  let z₁ ← move (.answer 0 0 (slice (got v₁ ++ got v₂))); let z₂ ← move (.answer 1 0 (slice (got v₁ ++ got v₂)))
  let e₁ ← move (.point (.nonce kid 1 (fix 48 (got v₁)))); let e₂ ← move (.point (.nonce kid 2 (fix 48 (got v₂))))
  let W := ShortLived.dec (sum' - Nilas.turned g [e₁.2, e₂.2]); let w₁ := ShortLived.steered Y.row.R i.1.2 W
  let c ← challengeOf (fun x => move (.point (.h x))) mu w₁
  let z := modq (responseOf Y.zBits (got z₁) + responseOf Y.zBits (got z₂) + Nilas.unit (ShortLived.pick Y.row.R i.1.2 W))
  pure (t, got f₁, got f₂, ⟨c.1, z, Nilas.hintsFor (i.1.2.app z - scale c.2 (scaleUp (high t))) w₁⟩)
/-- The list, the certificate and the signature on the empty message, in bytes. -/
def output (Y : Setting) (i : (Rho × Mat) × List Bytes) (d : Ends) : Output :=
  ⟨slice (encodeList Y.set ⟨2, 2, 0, i.2⟩), slice (Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of i.1 d.1).encode ++
    (terms Witness.plainTerms).bytes ++ [d.2.1, d.2.2.1].flatten), 0#u64, slice [], slice [], [slice (Fips204.encodeSig d.2.2.2)]⟩
/-- Each party holds its key and has answered once. -/
def Answered (s : State) : Prop := ∀ ℓ < 2, ∃ r ∈ s.runs ℓ, ∃ x, r.stage = .signer x ∧ x.answered.val = 1
/-- All calls returned, nobody is corrupt, each party approved and answered once, the verifier takes the output, and it is no win. -/
def Signed (Y : Setting) [nilas.Ext] (o : Output) (s : State) : Prop :=
  s.broke = false ∧ s.corrupt = [] ∧ s.log.map (·.1) = [1, 0] ∧ Answered s ∧ (∃ v, verdict o = some (some v)) ∧ ¬ wins Y o s
/-- The high part of the key vector and the response are not 0. -/
def Live (d : Ends) : Prop := high d.1 ≠ 0 ∧ d.2.2.2.z ≠ 0
/-- The game of `Statement/Game.lean` with two parties and this coordinator, judged by `Signed` and `Live`. -/
def signing {Y : Setting} (C : Outside Y) (g : Y.Table) : Nilas.Code Bytes Y.row.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let coins ← each 2 fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting)
  match (List.ofFn coins).mapM (@enrol (C.X (C.O g a)) Y.ids) with
  | none => pure False
  | some ps => do
    let r ← (session Y (a, ps.map Party.key)).serve (host C.X (C.O g a)) ⟨ps, [], fun _ => none, 0, [], false, []⟩
    pure (@Signed Y (C.X (C.O g a)) (output Y (a, ps.map Party.key) r.1) r.2 ∧ Live r.1)

/-! ## Fixed tables -/
/-- The places 1 and 2, all dates 0, and the empty context and message. -/
def job : Job := ⟨0, [1, 2], ⟨0, 0, []⟩, 0, [], [], ⟨0, 0, 0, 0, 0, 0, 0⟩⟩
/-- The bytes that the two runs drew give the shares, nonces and openings of `d`. The coordinator's salts are 0. -/
def Drew (Y : Setting) (d : Network.Draws) (s : State) : Prop := d.salt = 0 ∧ d.salt' = 0 ∧ ∀ ℓ < 2, ∃ r ∈ s.runs ℓ, ∃ e ∈ r.nonces 0,
  Y.shareFrom r.share.2 = (d.s (ℓ + 1), d.op (ℓ + 1)) ∧ Y.nonceFrom e.2 = (d.y (ℓ + 1), d.op' (ℓ + 1))
/-- The crate made two identities with different keys, and neither key has the seed of the matrix. -/
def Enrolled {Y : Setting} (C : Outside Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party) : Prop :=
  (∃ c₀ c₁, [c₀, c₁].mapM (@enrol (C.X (C.O g a)) Y.ids) = some ps) ∧ (ps.map Party.key).Nodup ∧
    ∀ x ∈ ps, x.id.isSome ∧ fix 32 x.key ≠ a.1
variable {Y : Setting} {G : Stream} {Λ : Layout} (S : Stock Y G Λ) (g : Y.Table) (a : Rho × Mat) (ps : List Party)
/-- The model's values of an honest run on the draws `d`. -/
def worth (d : Network.Draws) : Values := values job a g Y.row.R ⟨2, 2, 0, ps.map Party.key⟩ d
/-- The session is quiet as in `Nilas.Network.Quiet`, and each response fits its field on the wire. -/
def Calm (Y : Setting) (a : Rho × Mat) (d : Network.Draws) (v : Values) : Prop := Network.Quiet job a Y.row.R d v ∧
  ∀ z ∈ Nilas.responses v.g v.r v.c [1, 2] d.s d.y, size z < 2 ^ (Y.zBits - 1)
/-- SampleInBall ends on `c~` within its bound. -/
def BallEnds (σ : Sig) : Prop := (Fips204.sampleInBall Fips204.ml65 (Fips204.xofOf (Λ.long fun x => g (.h x)) (S.G' a)) Mldsa.used σ.ct).isSome
/-- Each identity signs the statement on the key `pk` under some coins. -/
def Vouching (pk : PK) : Prop := ∀ x ∈ ps, ∀ i ∈ x.id, ∃ rnd, ((S.O g a).sign Y.set (bytes i.secret.val) (Nilas.formatted
  Nilas.vouchContext (Nilas.Vouch.bytes ⟨g (.list ⟨2, 2, 0, ps.map Party.key⟩), [1, 2], pk, ⟨0, 0, []⟩⟩)) rnd).isSome
/-- What holds at the end of each path, where `done` says that the output passes. -/
def EachPath (d : Ends) (s : State) (done : Prop) : Prop := s.broke = false ∧ Answered s ∧ (∃ w, Drew Y w s) ∧
  ∀ w, Drew Y w s → let v := worth g a ps w
    PK.of a d.1 = v.pk ∧ (Calm Y a w v → d.2.2.2.z = v.z ∧ (s.coins.length = 2 → BallEnds S g a d.2.2.2 → done))
/-- Each choice of draws occurs at some end in `ends`, with both vouches if the identities sign. -/
def Reached (ends : Set State) : Prop := ∀ w : Network.Draws, w.salt = 0 → w.salt' = 0 →
  (∀ i ∈ [1, 2], w.s i ∈ Y.row.share.support ∧ w.y i ∈ Y.row.nonce.support) →
  ∃ s ∈ ends, Drew Y w s ∧ (Vouching S g a ps (worth g a ps w).pk → s.coins.length = 2)
/-- For shares with values -1, 0 and 1, which can be drawn, some nonces that can be drawn give a calm session. -/
def CanBeCalm : Prop := ∀ w : Network.Draws, (∀ i, size (w.s i).1 ≤ 1 ∧ size (w.s i).2 ≤ 1) → (∀ i, w.s i ∈ Y.row.share.support) ∧
  ∃ y, (∀ i, y i ∈ Y.row.nonce.support) ∧ Calm Y a { w with y := y } (worth g a ps { w with y := y })
/-- **On fixed tables each calm path signs.** -/
def OnTables : Prop := ∀ g a ps, Enrolled S.toOutside g a ps → let i := (a, ps.map Party.key)
  let run := Common.fixed g ((session Y i).serve (host S.X (S.O g a)) ⟨ps, [], fun _ => none, 0, [], false, []⟩)
  (∀ r ∈ run.support, EachPath S g a ps r.1 r.2 (@Signed Y (S.X (S.O g a)) (output Y i r.1) r.2)) ∧
    Reached S g a ps ((·.2) '' run.support) ∧ CanBeCalm g a ps
/-- Elements whose coefficients are all 1. -/
def ones (n : ℕ) : Vector Fips204.R n := .replicate n (.replicate 256 1)
open Fips204 in
/-- The public key of the secrets that hold only ones. -/
def keyOfOnes (p : Fips204.Params) (ρ : Rho) (A : Vector (Vector Rq p.l) p.k) : Bytes := pkEncode p (List.ofFn ρ)
  ((add ((matrixVectorNTT A ((Fips204.modq (ones p.l)).map ntt)).map intt) (Fips204.modq (ones p.k))).map (·.map fun r => (power2Round r).1))
/-- ExpandA of the set `p` ends on two seeds, where this key passes the test on listed keys, so that two identities can be made. -/
def Expands (G : Stream) (p : Fips204.Params) : Prop := ∃ ρ₁ ρ₂ : Rho, ρ₁ ≠ ρ₂ ∧
  ∀ ρ ∈ [ρ₁, ρ₂], ∃ A ∈ Fips204.expandA p ⟨fun _ _ => 0, G⟩ Mldsa.used (List.ofFn ρ), Mldsa.Filled p (keyOfOnes p ρ A)

/-- **An honest run signs**, at threshold two, with identity keys of ML-DSA-65 or ML-DSA-87 and for all outside calls that are FIPS 204:
on each calm path under fixed tables, and with positive chance over the tables and all draws under a key that is not 0. The premise
on `G` can be met. -/
def HostSigns : Prop := (∃ G, ∀ p ∈ [Fips204.ml65, Fips204.ml87], Expands G p) ∧ ∀ row K s G Λ, let Y : Setting := ⟨2, row, K, s⟩
  Y.Ok → s ≠ .MlDsa44 → K.Standard G Λ (Mldsa.par s) → ∀ S : Stock Y G Λ, OnTables S ∧ (Expands G (Mldsa.par s) →
    letI : ∀ z : Nilas.Point Bytes row.b, MeasurableSpace z.Ans := fun _ => ⊤
    0 < ∫⁻ g, Common.fixed g (signing S.toOutside g) True ∂Measure.infinitePi fun z => (Nilas.Point.law z).toMeasure)
end Refine.Nilas.Code
