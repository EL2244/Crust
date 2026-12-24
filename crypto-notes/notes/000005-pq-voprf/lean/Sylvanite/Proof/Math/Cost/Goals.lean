import Sylvanite.Proof.Math.Cost.Mid
import Sylvanite.Proof.Math.Cost.Erase
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Protocol.Omu.Main
import Sylvanite.Proof.Math.Live.RateDefs
/-! The steps from the typed reduction to the reduction on strings, as statements. -/
open ENNReal
namespace Sylvanite.Cost
open Suite Seeding Bridge
variable {S : Suite} {Z : Seeding S}

/-- The law of the output from the tables `L`. -/
noncomputable def outS {α} (c : S.M α) (L : S.Logs) : PMF α := (c.run S.rom L).map Prod.fst

/-- The law of the output from the tables `t` with the symbols `G`. -/
noncomputable abbrev outU {α} (c : U S α) (G : S.SymQ → S.P.F) (t : Tabs) : PMF α :=
  Upper.out G c t

/-- Independent uniform words. -/
noncomputable def wordsLaw : List ℕ → PMF (List (List Word))
  | [] => PMF.pure []
  | n :: ns => (Sampler.words n).dist.bind fun ws => (wordsLaw ns).map (ws :: ·)

/-- What follows the publication of the key, over typed oracles. -/
noncomputable def serveT (X : S.OwnExt) (A : S.OmuAdv) (M : S.P.MatA) (G : S.SymQ → S.P.F)
    (pk : PubKey S.H) (π : S.pk.Proof) : S.M Bool :=
  hash (.kid pk π) >>= fun kid => (X.play A ⟨pk, π, kid, M⟩).at G

/-- Publication from the tables `T`, then `D`. -/
noncomputable def published (Y : Parts S) (M : S.P.MatA) (mat : S.P.PubMat)
    (D : PubKey S.H → S.pk.Proof → S.M Bool) (T : S.Logs) : PMF Bool :=
  (wordsLaw Y.sizes).bind fun ws => ((Y.publish M mat ws).run S.rom T).bind fun
    | (none, _) => PMF.pure false
    | (some (pk, π, E), L) => outS (D pk π) (E.foldr Logs.add L)

/-- What is needed of `star A`, the adversary that makes the verifier's calls itself before it asks for an
evaluation: it makes at most `qE * cpre + 1` more hashes, it wins at least as often as `A`, and the extractor
`ext` on the whole table acts as `X` on the queries of `A`, both up to `εs`. -/
structure StrictHyp (X : S.OwnExt) (star : S.OmuAdv → S.OmuAdv) (ext : S.Ext) (cpre : ℕ)
    (εs : ℕ → ℕ → ℝ≥0∞) : Prop where
  bounded : ∀ {A qH qE qV}, A.Bounded qH qE qV → (star A).Bounded (qH + qE * cpre + 1) qE qV
  real : ∀ {A qH qE qV}, A.Bounded qH qE qV → S.omuAdv A ≤ S.omuAdv (star A) + εs qH qE
  play : ∀ {A qH qE qV}, A.Bounded qH qE qV → ∀ pk π M G (L : S.Logs), L.2.1 = [] →
    Close (εs qH qE)
      ((S.onLogs (hash (.kid pk π)) L >>= fun o =>
        S.extPlay (star A) ext ⟨pk, π, o.1, M⟩ o.2).eval G)
      (outS (serveT X A M G pk π) L)

/-- Queries for the matrix `A` and of the key proof. -/
def IsKey : S.Q → Prop
  | .inl (.expA _) => True
  | .inr (.inr _) => True
  | _ => False

open Classical in
/-- The program asks such queries only. -/
def KeyOnly {α} (c : S.M α) : Prop := c.Cost (fun q => if IsKey q then 0 else 1) 0

/-- `publish` is the start of `Setup.play`. -/
structure PubHyp (Y : Parts S) (X : S.pk.Sim) (Zl : PMF X.Z) (res : S.P.MatA → PMF S.H.RA)
    (δ : ℕ → ℝ≥0∞) : Prop where
  only : ∀ M mat ws, KeyOnly (Y.publish M mat ws)
  keys : ∀ M mat ws L pk π E L', (some (pk, π, E), L') ∈ ((Y.publish M mat ws).run S.rom L).support →
    ∀ e ∈ E, IsKey e.1
  close : ∀ T₀ T, S.Leftover T₀ T → ∀ M mat D, Close (δ T₀) (published Y M mat D T)
    ((PMF.uniformOfFintype S.H.Seed).bind fun seed => (res M).bind fun raw =>
      X.Dchal.bind fun ρ => Zl.bind fun z => (X.sim ⟨seed, mat⟩ M ρ z T.2.2).bind fun
        | (none, _) => PMF.pure false
        | (some π, L) => outS (D ⟨seed, mat⟩ π) (⟨.expA seed, raw⟩ :: T.1, T.2.1, L))

variable (W : S.Codec) (β : Bridge Bytes Block Z.Q Z.R) (Y : Parts S)

/-- What the bridge must offer: kept queries are single strings, and the shared strings are
those of key queries or of no query. -/
structure Fits : Prop where
  single : ∀ q, Y.X.keep q = true → Subsingleton (β.I (.inl (.inr (.inl q))))
  shared : ∀ q i, Y.shared (β.enc ⟨q, i⟩) = true ↔ ∃ q', q = .inl q' ∧ IsKey q'

/-- The adversary without its ticks. -/
def eraseW (A : Adv S) : WireOmuAdv S Bytes Block := fun pk => erase (A pk)

/-- The typed forger whose own tables start at `t`. -/
noncomputable def typedFrom (t₀ : S.H.Tag) (A : Adv S) (t : β.Tab) : S.OmuAdv :=
  Z.typedOmu fun pk π => Prod.fst <$> (Z.parseOmu W t₀ (eraseW A) pk π).sim (raiseStr β toOmu) t

/-- A typed program read from strings. -/
noncomputable def strs {α} (p : S.M α) : Comp Bytes (RB Bytes Block) α := (Z.lift p).subst β.read

def Shared (L : Table) : Prop := ∀ e ∈ L, Y.shared e.1 = true

/-- A table of shared strings stands for a law of typed tables. -/
def LowerPlain : Prop := ∀ L, Shared Y L → ∃ μ : PMF S.Logs,
  (∀ T ∈ μ.support, S.Leftover L.length T) ∧
  ∀ p : S.M Bool, KeyOnly p → out (unif _) (strs β p) L = μ.bind (outS p)

def LowerIdeal (t₀ : S.H.Tag) (A : Adv S) (δ : ℝ≥0∞) : Prop := ∀ L, Shared Y L →
  ∃ μ : PMF (S.Logs × β.Tab), (∀ x ∈ μ.support, S.Leftover L.length x.1) ∧ ∀ M mat G sv pr,
    Close δ (outU (after W β Y A M mat) G ⟨L, sv, pr⟩)
      (μ.bind fun x => published Y M mat (serveT Y.X (typedFrom W β t₀ A x.2) M G) x.1)

def LowerReal (t₀ : S.H.Tag) (A : Adv S) (δ : ℝ≥0∞) : Prop := ∀ p : S.M Bool, KeyOnly p →
  ∀ M mat G,
    ((p.run S.rom S.noLogs).bind fun o => if o.1 then
      published Y M mat (serveT Y.X (typedFrom W β t₀ A ([], [])) M G) o.2 else PMF.pure false) true
    ≤ outU (onPub (strs β p) >>= fun b => if b then after W β Y A M mat else pure false) G {} true
      + outS p S.noLogs true * δ

/-- The code's attempt: it decides as attempt `a` on the seed `sd ws`, with at most `c₀` hashes. -/
structure CodeLaw (c : List Word → Comp Bytes (RB Bytes Block) Bool) (sd : List Word → Z.Sd)
    (a : Fin S.P.keyTries) (c₀ : ℕ) : Prop where
  bound : ∀ ws, (c ws).QBound c₀
  eval : ∀ ws H, ws.length = num(digestWords) → (c ws).eval H = ((succeeds Z a (sd ws)).subst β.read).eval H

open Classical in
/-- `keyAttempt` without the key id: does it succeed? -/
noncomputable def attemptOk (S : Suite) : S.M Bool := do
  let seed ← Comp.coin (PMF.uniformOfFintype S.H.Seed)
  let some A := S.H.toA (← hash (.expA seed)) | pure false
  let c ← Comp.coin S.keyCoins
  if ¬ (S.cert c.wit ∧ c.K2) then pure false else
  let mask ← Comp.coin S.DpkMask
  Option.isSome <$> liftPk (S.pk.prove ⟨seed, c.pub A⟩ A c.wit mask)

/-- Do `j` attempts in a row fail? -/
noncomputable def fails (S : Suite) : ℕ → S.M Bool
  | 0 => pure true
  | j + 1 => attemptOk S >>= fun b => if b then pure false else fails S j

/-- The program uses neither the private table nor `mark` and `undo`. -/
def Public {α} (k : U S α) : Prop :=
  k.Cost (fun | .inl (.priv _) => 1 | .inl .mark => 1 | .inl .undo => 1 | _ => 0) 0

/-- The attempts of the code against `j` failed attempts of the specification. -/
def RateReal (c : List Word → Comp Bytes (RB Bytes Block) Bool) (a δ : ℝ≥0∞) : Prop :=
  ∀ (k : U S Bool), Public k → ∀ G,
    a * ∑ j ∈ Finset.range S.P.keyTries,
      outU (onPub (strs β (fails S j)) >>= fun b => if b then k else pure false) G {} true
    ≤ outU (tries Y c k S.P.keyTries) G {} true + δ

def RateIdeal (c : List Word → Comp Bytes (RB Bytes Block) Bool) (T₀ : ℕ) : Prop :=
  ∀ {I : Type} (ν : PMF I) (k : U S Bool) (G : I → S.SymQ → S.P.F) y,
    (∀ L sv pr, Shared Y L → L.length ≤ T₀ → (Ex ν fun i => outU k (G i) ⟨L, sv, pr⟩ true) ≤ y) →
    (Ex ν fun i => outU (tries Y c k S.P.keyTries) (G i) {} true) ≤ y

/-- KeyGen is bounded by a sum over the number `j` of failed attempts. Failed attempts leave a `Leftover` table,
and the chances of `j` failures add up to at most `1 / a`. -/
def RateTyped (S : Suite) (T₀ : ℕ) (a : ℝ≥0∞) : Prop :=
  (∀ j < S.P.keyTries, ∀ o ∈ ((fails S j).run S.rom S.noLogs).support, o.1 = true →
    S.Leftover T₀ o.2) ∧
  a * ∑ j ∈ Finset.range S.P.keyTries, outS (fails S j) S.noLogs true ≤ 1 ∧
  ∀ g : Option S.ServerKey × S.Logs → ℝ≥0∞, (∀ L, g (none, L) = 0) →
    Ex (S.keyGen.run S.rom S.noLogs) g ≤ ∑ j ∈ Finset.range S.P.keyTries,
      Ex ((fails S j).run S.rom S.noLogs) fun o =>
        if o.1 then Ex (S.keyAttempt.run S.rom o.2) g else 0

end Sylvanite.Cost
