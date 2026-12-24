import Refine.Serac.Statement.Terms
/-! # The messages of the first kind are the model's

Each message of the specification is the byte form of MoulinCores.Run.First.ownSend or ownGive, with all holders as the panel and
pads toward all other signers, where the model's tables give the values that the streams give. The model has 256 places for Γ and 64 for
cell bits. The code has 128 and 63 products beside the constant 1, from which spread and cells give those of the model. -/
noncomputable section
namespace Refine.Serac.Terms.First
open Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (block Ident)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes Vec scale)
open Fips204 (ntt)
open Refine.Mldsa (read)
open _root_.MoulinCores (Name View Place)
open _root_.MoulinCores.Wire.First (Table Named tagOf tagKey twinPoint)
open _root_.MoulinCores.Run.First (ownSend ownGive)

variable {π : Model} (sh : key.Share) (M : Tools sh.group.profile π) (layer : List Bytes) (S : ℕ) (d : Bytes) (j : π.Party)
abbrev R := rings M atRoots
/-- The entries for the signers, in order. -/
def toward {β : Type} [Zero β] (y : π.Party → β) : List β := (listed S).map (entry y)
/-- Values at the places of a pool, of a kit with its pool, and of a nonce, as those of the model. -/
def IsPool (x : Both) (y : (Fin 256 → Six) × Twin) : Prop := x.p.length = 129 ∧ x.k.length = 1 ∧ y = (spread (x.p[·]!), x.p[128]!, x.k[0]!)
def IsKit (pool x : Both) (y : Six × (Fin 64 → K) × (π.Party → Twin)) : Prop :=
  x.p = y.1 :: (toward S y.2.2).map (·.1) ∧ x.k.drop 63 = (toward S y.2.2).map (·.2) ∧ 63 ≤ x.k.length ∧ y.2.1 = cells ((pool.k[0]! :: x.k)[·]!)
def IsNonce (x : Both) (y : Fin 256 → Six) : Prop := x = ⟨List.ofFn y, []⟩
variable (T : (z : Table (R sh M)) → z.Val) (C' : Finset π.Party) (m : Named (R sh M))
/-- The table gives the hand pads of helper h and signer l under their key, for a kit with its pool and for a nonce. -/
def KitHands (κ : Name) (kit : Ident) (key : Bytes) (h l : π.Party) : Prop := let t := Serac.T sh.group.profile
  ∃ x y, handed (sealedKid sh.group) key kit.1 .pool h.val l.val (.zeros (Lot.pool.sizes t)) = some x ∧
    handed (sealedKid sh.group) key kit.1 (.kit kit.2) h.val l.val (.zeros ((Lot.kit kit.2).sizes t)) = some y ∧
    IsPool x (T (.hands (.pool κ.1)) h l) ∧ IsKit S x y (T (.hands (.kit κ)) h l)
def NonceHands (ν : Name) (pool : Bytes) (nonce : Ident) (key : Bytes) (h l : π.Party) : Prop :=
  ∃ x, handed (sealedKid sh.group) key pool (.nonce nonce.1 nonce.2) h.val l.val (.zeros (256, 0)) = some x ∧ IsNonce x (T (.hands (.nonce ν)) h l)
/-- The holder's blinds β, and the screens and factors of its kit, are the model's points. -/
def Blinded (κ : Name) (β : Twin) : Prop := twinPoint (R := R sh M) C' j 0 (m.blind 0) (T (.blinds κ.1)) = β
def Screened (κ : Name) (y : items.Kit) : Prop := twinPoint (R := R sh M) C' j 0 m.screen (T (.screens κ)).1 = twin y.screens ∧
  toward S (fun i => twinPoint (R := R sh M) C' j 0 (m.factor i) ((T (.screens κ)).2 i)) = y.factors.val.map twin
/-- The masks ζ of the tags are those of the attempt, and the model's points of σ are the stored ones, read at the powers of X. -/
def Tagged (s₂ : Vec 6 F) (ζ : π.Party → F × K) (a : attempts.Attempt) : Prop :=
  toward S ζ = a.zeta.val.map (fun z => (elF z.1, elK z.2)) ∧ ∀ i : π.Party, S.testBit i.val → ∀ k, (m.sigma i k).1 = 0 ∧
    (R sh M).pointOf C' j .low (m.sigma i k) (-16 * (tagOf (tagKey C' m.tagKey (T .tagKeys) i) 0 (scale (n := 6) (Pi.single k 1) s₂)).1) =
      dot (elsF ((sh.sigmas.val.drop (256 * i.val)).take 256)) ((ntt (power k.val)).toList.map inF)
/-- The streams with signer l give the pads y of the tags, of Open and of Answer. -/
def TagPad (l : ℕ) (y : π.Party → F × K) : Prop := ∀ i : π.Party, S.testBit i.val → let t := (padsOf sh layer S d).tape "serac/tag" i.val l
  (do let a ← nextF t; let b ← nextK t; pure (a, b) : Draws _).run' 0 = some (y i)
def OpenPad (l : ℕ) (y : Twin) : Prop :=
  (Both.zeros (1, 1)).shift (pairTape sh layer d "serac/open-p" l) (pairTape sh layer d "serac/open-k" l) 1 = some ⟨[y.1], [y.2]⟩
def AnswerPad (l : ℕ) (y : (π.Party → Six) × (π.Party → K) × Vec 5 Fq) : Prop := let t := (listed S).length
  (Both.zeros (t, t)).shift (pairTape sh layer d "serac/answer-p" l) (pairTape sh layer d "serac/answer-k" l) 1 =
    some ⟨toward S y.1, toward S y.2.1⟩ ∧
  (padQ (pairTape sh layer d "serac/answer-mask" l) 1 (.replicate 1280 0)).run' 0 = some (List.ofFn y.2.2)
/-- The table gives the own keys, the wrap and the lock of an answer on the second view d. -/
def Covers (a : Name) (v : View) (e : Twin) : Prop :=
  let ξ := T (.keys a v e) j
  (nextSix (keyTapes sh d).1).run' 0 = some ξ.1 ∧ kOf (read (keyTapes sh d).2 0 32) = ξ.2 ∧
  lockOf d j.val ξ = some (List.ofFn (T (.hash (.lock a v e j ξ)))) ∧
  toward S (T (.hash (.wrap a v e j ξ.1))) = (List.range (listed S).length).map fun n =>
    kOf (read (oracle "serac/answer-wrap" (d ++ le 1 j.val ++ sixBytes ξ.1)) (32 * n) 32)

/-- **Top, stages with Mask and tags, Open and Answer.** -/
def Sends : Prop := ∀ π sh (M : Tools sh.group.profile π) layer S d j (T : (z : Table (R sh M)) → z.Val) C' c (m : Named (R sh M)) s₂ ζ a x
    (u : List Fp) κ α ν, let p := sh.group.profile
  At π sh c S j → S.testBit j.val → p.kind = .First → FitAttempt p a → FitKit p κ → κ.signers.val = S → InSlots sh M atRoots m.holds κ →
  let values := points sh M atRoots a x u κ
  let send := ownSend (fun _ => Finset.univ) ∅ C' c m s₂ values ζ (fun i => (resQ a.y.val)[i.val]!) ν j
  (∀ msg, Padded c j (T (.pads (.top α msg))) (TopPad sh layer S d) →
    ∃ y, Returns T (send (.top α msg)) y ∧ topMessage sh layer S d a = writeTop sh S y) ∧
  ∀ (k : Shown) μ v, v.chal = chal k.c →
    (∀ s (rest : List Fq) point, s < stages p → rest.length = block p.cores → values.masked v.chal = inSix point →
      (∀ i : Place, i.val / block p.cores = s → values.low v.chal i = inF (rest[i.val % block p.cores]! + μ i)) → Tagged sh M S j T C' m s₂ ζ a →
      Padded c j (T (.pads (.stage α s v))) (fun l y => StagePad sh layer S d s l y.1 ∧
        (s + 1 = stages p → MaskPad sh layer S d l y.2.1 ∧ TagPad sh layer S d l y.2.2)) →
      ∃ y, Returns T (send (.stage α s v)) y ∧ stageMessage sh layer S d s rest = some (writeStage sh S s (y.1 - weighted sh S μ)) ∧
        (s + 1 = stages p → maskMessage sh layer S d point = some (pBytes [y.2.1]) ∧ tagsMessage sh layer S d k.c a =
          some (((padsOf sh layer S d).others.map (entry y.2.2)).flatMap fun z => fBytes z.1 ++ kBytes z.2,
            y.2.2 j + (elF a.shown.1, elK a.shown.2)))) ∧
    ∀ lead kit, Views k lead μ v → Screened sh M S j T C' m v.kit κ →
      (∀ h : π.Party, ¬ S.testBit h.val → KitHands sh M S T v.kit kit layer[h.val]! h j) →
      (∀ nonce β, u.length = 256 → Blinded sh M j T C' m v.kit β → (∀ h : π.Party, ¬ S.testBit h.val → NonceHands sh M T ν kit.1 nonce layer[h.val]! h j) →
        Padded c j (T (.pads (.open α v))) (OpenPad sh layer d) →
        ∃ y, Returns T (send (.open α v)) y ∧ openMessage sh layer κ kit d nonce (chal k.c) k.d β u = some (Both.write ⟨[y.1], [y.2]⟩)) ∧
      ∀ reply (e : Both), let e' : Twin := (e.p[0]!, e.k[0]!)
        Padded c j (T (.pads (.answer α v e'))) (AnswerPad sh layer S (second d reply)) → Covers sh M S (second d reply) j T α v e' →
        ∃ y, Returns T (send (.answer α v e')) y ∧ answerMessage sh layer κ kit d reply e (response sh S k.c a) =
          some (Both.write ⟨toward S y.1, toward S y.2.1⟩ ++ qBytes (List.ofFn y.2.2))

/-- **Check** tests the sums against the model's tags, for the tag key χ of the share, on the low part less μ. The test of Wire.First keeps μ, that of Run.First
takes it off, and no claim joins this test to either. -/
def Checks : Prop := ∀ π sh (M : Tools sh.group.profile π) (χ : (R sh M).Weights) k lead μ v (mine sums : F × K),
  FitShare sh → sh.group.profile.kind = .First → Views k lead μ v →
  (List.range 24).map (entry₂ χ.1 0) = elsK sh.tag.2.val → List.ofFn χ.2 = elsF sh.tag.1.val →
  (Check sh k mine sums ↔ sums + mine =
    tagOf χ (fun e => (R sh M).upTop ((R sh M).digitsOf lead v.top e)) fun i => (R sh M).upLow (v.low i - μ i))

/-- **Deposits** of a helper, for a pool with one of its kits and for a nonce. -/
def Gives : Prop := ∀ π sh (M : Tools sh.group.profile π) layer S j (T : (z : Table (R sh M)) → z.Val) C' c (m : Named (R sh M)) a x κ α β
    (y : items.Nonce), let p := sh.group.profile
  At π sh c S j → p.kind = .First → InSlots sh M atRoots m.holds κ → Blinded sh M j T C' m α β →
  let give := ownGive (fun _ => Finset.univ) ∅ C' c m (points sh M atRoots a x (resPs y.u.val) κ) α j
  (∀ kit, FitKit p κ → Screened sh M S j T C' m α κ →
    (∀ l : π.Party, S.testBit l.val → KitHands sh M S T α kit layer[l.val]! j l) → ∃ X Y X' Y',
      deposit sh layer S kit.1 .pool (atPool sh β) = some X.write ∧ deposit sh layer S kit.1 (.kit kit.2) (atKit sh β κ) = some Y.write ∧
      Returns T (give (.pool α.1)) X' ∧ Returns T (give (.kit α)) Y' ∧ IsPool X X' ∧ IsKit S X Y Y') ∧
  ∀ ν pool nonce, y.u.val.length = 256 → (∀ l : π.Party, S.testBit l.val → NonceHands sh M T ν pool nonce layer[l.val]! j l) → ∃ Z Z',
    deposit sh layer S pool (.nonce nonce.1 nonce.2) (atNonce β y) = some Z.write ∧ Returns T (give (.nonce ν)) Z' ∧ IsNonce Z Z'

end Refine.Serac.Terms.First
