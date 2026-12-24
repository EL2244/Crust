import Refine.Serac.Statement.Coordinator
import Refine.Serac.Statement.Terms
/-! # Honest messages give the true values

Sections 4 and 6 of specs/serac.md, on the specification alone. If the points of honest holders lie on polynomials of degree f, the
coordinator's sums are the shared values, Check holds, and on true replies with a pass the release gives the sum of y_j plus c s₁. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Polynomial
open Refine.NunatakCores (block deg slotE slotOf Ident slotF byPlace)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms (entry plain)
open Common (Bytes Vec scale)
open Fips204 (Rq ntt ml65 real assemble)
open Refine.Mldsa (used)

/-- T signers hold shares of one group, and each two hold one layer key. -/
structure Team (g : key.Group) (S : ℕ) (sh : ℕ → key.Share) (layer : ℕ → List Bytes) : Prop where
  row : Row g.profile
  signers : Chosen g.profile S
  own : ∀ j ∈ members S, (sh j).group = g ∧ (sh j).me.val = j ∧ FitShare (sh j)
  keys : ∀ j ∈ members S, ∀ l ∈ members S, (layer j)[l]! = (layer l)[j]!
/-- So do the helpers, toward the signers. -/
def Helped (g : key.Group) (S : ℕ) (sh : ℕ → key.Share) (layer : ℕ → List Bytes) : Prop := ∀ h ∈ helpers g.profile S,
  (sh h).group = g ∧ (sh h).me.val = h ∧ FitShare (sh h) ∧ ∀ l ∈ members S, (layer h)[l]! = (layer l)[h]!

/-- The points y j of the holders in O lie on a polynomial of degree at most d with the value v at z. -/
def Lies {R : Type} [CommRing R] (x : ℕ → R) (z : R) (d O : ℕ) (y : ℕ → R) (v : R) : Prop :=
  ∃ P : R[X], P.natDegree ≤ d ∧ P.eval z = v ∧ ∀ j ∈ members O, y j = P.eval (x j)
section
variable (p : profile.Profile) (O : ℕ)
/-- The same at degree f: in K at slot s, and modulo q, in F, modulo P and over P at 0. -/
def InK (s : ℕ) := Lies (pointE (deg p.cores)) (slotE p.cores s) (f p) O
def InQ := Lies pointQ 0 (f p) O
def InF := Lies (fun j => inF (pointQ j)) 0 (f p) O
def InP := Lies pointP 0 (f p) O
def InSix := Lies (fun j => inSix (pointP j)) 0 (f p) O
def InTwin (y : ℕ → Twin) (v : Twin) : Prop := InSix p O (y · |>.1) v.1 ∧ InK p O 0 (y · |>.2) v.2
end

/-- What a holder keeps for one attempt: its data, a block for each stage, the nonce, the kit and the blinds of the pool. -/
structure Holding where
  a : attempts.Attempt
  x : ℕ → attempts.Block
  y : items.Nonce
  κ : items.Kit
  β : Twin
/-- The shared values: the bits of W by digit and place, ξ', the key, û, Γ, the mask, slot and products of the kit, and in the first kind
its blinds, screens and factors. -/
structure Values where
  top : ℕ
  (ξ s₂ : Vec 6 Fq) (s₁ : Vec 5 Fq) (u Γ : List Fp) (mask : Fp)
  slot : ℕ
  products : ℕ → K
  (blinds screens : Twin) (factors : ℕ → Twin)
namespace Values
variable (v : Values)
/-- ξ' - 16 c s₂, D = T(c) + r̂, and b(D) + 1. -/
def low (c : Rq) : Vec 6 Fq := v.ξ - 16 * scale (chal c) v.s₂
def masked (k : ℕ) (c : Rq) : Fp := statistic k (chal c) v.u v.Γ + v.mask
def failing (D : ℕ) : K := ∑ a ∈ Finset.range 64 with (verdict D ^^^ 1).testBit a, v.products a
/-- The replies in the view s are the true ones. -/
def Shows (k : ℕ) (s : Shown) : Prop := s.top = v.top ∧ s.low = List.ofFn (fun i => (v.low s.c i).val) ∧ s.d = (v.masked k s.c).val
end Values
/-- The two tags of a low part and a top under the keys of a share. -/
def tagQ (sh : key.Share) (ψ : Vec 6 Fq) : F :=
  dot (elsF sh.tag.1.val) ((List.range 256).map (slotF (byPlace 5 0) ((byPlace 6 (entry ψ)).map ntt)))
def tagK (sh : key.Share) (top : ℕ) : K := dot (elsK sh.tag.2.val) ((List.range 24).map fun i => digits gen (top / 2 ^ (256 * i) % 2 ^ 256))

section
variable (g : key.Group) (S : ℕ) (sh : ℕ → key.Share) (h : ℕ → Holding) (v : Values)
/-- The signers share W, ξ' and the key, and the holders in O share û, Γ and the kit. -/
structure Shared (O : ℕ) : Prop where
  fit : ∀ j ∈ members S, FitAttempt g.profile (h j).a ∧ ∀ s < stages g.profile, FitBlock g.profile ((h j).x s) ∧ ((h j).x s).stage.val = s
  kit : ∀ j ∈ members O, FitNonce g.profile j (h j).y ∧ (h j).y.signers.val = S ∧ FitKit g.profile (h j).κ ∧ (h j).κ.signers.val = S ∧
    (h j).κ.slot.val = v.slot
  sizes : v.top < 2 ^ 6144 ∧ v.u.length = 256 ∧ v.Γ.length = 128
  top : let c := g.profile.cores
    ∀ i < 6144, InK g.profile S (slotOf c (block c) (i % 1536 % block c))
      (fun j => lane (deg c) 24 ((h j).a.w.val[i / 1536]!).val (i % 1536)) (v.top.testBit i).toNat
  ξ : let n := block g.profile.cores
    ∀ i, InQ g.profile S (fun j => (resQ ((h j).x (i.val / n)).points.val)[i.val % n]!) (v.ξ i)
  key : (∀ i, InQ g.profile S (fun j => plain (sh j).s1.val i.val) (v.s₁ i)) ∧ ∀ i, InQ g.profile S (fun j => plain (sh j).s2.val i.val) (v.s₂ i)
  test : (∀ i < 256, InP g.profile O (fun j => (resPs (h j).y.u.val)[i]!) v.u[i]!) ∧
    (∀ i < 128, InP g.profile O (fun j => (resPs (sh j).gamma.val)[i]!) v.Γ[i]!) ∧ InP g.profile O (fun j => resP (h j).κ.mask) v.mask
  products : ∀ a < 64, InK g.profile O v.slot (fun j => inE (deg g.profile.cores) (nats (h j).κ.products.val)[a]!) (v.products a)
/-- In the first kind the signers share, for each signer l, the tags of ξ' and W less what l was shown, and σ_l. -/
def Tagged : Prop := ∀ l ∈ members S, let i := (listed S).idxOf l
  InF g.profile S (fun j => elF (h j).a.zeta.val[i]!.1) (tagQ (sh l) v.ξ - elF (h l).a.shown.1) ∧
  InK g.profile S 0 (fun j => elK (h j).a.zeta.val[i]!.2) (tagK (sh l) v.top - elK (h l).a.shown.2) ∧
  ∀ s < 256, InF g.profile S (fun j => (elsF (sh j).sigmas.val)[256 * l + s]!)
    ((elsF (sh l).tag.1.val)[s]! * (slotF (byPlace 5 0) ((byPlace 6 (entry v.s₂)).map ntt) s * inF (-16)))
/-- All holders share the blinds, screens and factors. -/
def Screened : Prop := let O := everyone g.profile
  InTwin g.profile O (h · |>.β) v.blinds ∧ InTwin g.profile O (fun j => twin (h j).κ.screens) v.screens ∧
  ∀ i < T g.profile, InTwin g.profile O (fun j => twin (h j).κ.factors.val[i]!) (v.factors i)
/-- In the second kind the signers share the keys of each keeper, and blinds. -/
def Keyed (σ : ℕ → Secrets) : Prop := let p := g.profile
  ∀ i ≤ f p, let k := (σ (listed S)[i]!).own
    InK p S 0 (fun j => ((σ j).keys i).1) k.1 ∧ InF p S (fun j => ((σ j).keys i).2.1) k.2.1 ∧
    InSix p S (fun j => ((σ j).keys i).2.2.1) k.2.2.1 ∧ InK p S 0 (fun j => ((σ j).keys i).2.2.2) k.2.2.2 ∧
    (∀ s < slots p, ∃ b, InK p S s (fun j => (σ j).top s i) b) ∧ ∃ b : F × Six × K, InF p S (fun j => ((σ j).blinds i).1) b.1 ∧
      InSix p S (fun j => ((σ j).blinds i).2.1) b.2.1 ∧ InK p S v.slot (fun j => ((σ j).blinds i).2.2) b.2.2
/-- A signer's points of ξ' - 16 c s₂ on all stages and of D, and the sum of all y_j plus c s₁. -/
def restAll (c : Rq) (j : ℕ) : List Fq := (List.range (stages g.profile)).flatMap fun s => restOf (sh j) c ((h j).x s)
def pointOf (c : Rq) (j : ℕ) : Fp := statistic g.profile.scale.val (chal c) (resPs (h j).y.u.val) (resPs (sh j).gamma.val) + resP (h j).κ.mask
def responded (c : Rq) : List Fq := List.ofFn fun i => ∑ j ∈ members S, (resQ (h j).a.y.val)[i.val]! + scale (chal c) v.s₁ i
end

/-- **The sums are true.** The replies to the top, to a stage and to Mask hold W, ξ' - 16 c s₂ and D, and Check holds on true replies. Each
message of a stage or of Mask may be followed by bytes that the sum does not read. -/
def TrueSums : Prop := ∀ g S O sh layer h v d (c : Rq), let p := g.profile
  Team g S sh layer → members S ⊆ members O → Shared g S sh h v O →
  (∃ bits, tops p (blocks p S) (topReply p S ((listed S).map fun j => topMessage (sh j) (layer j) S d (h j).a)) = some bits ∧
    topOf p (blocks p S) bits = v.top) ∧
  ∀ s < stages p, ∀ b : ℕ → Bytes, (∀ j ∈ members S, stageMessage (sh j) (layer j) S d s (restOf (sh j) c ((h j).x s)) = some (b j)) →
    (∀ more : ℕ → Bytes, stageReply p S ((listed S).map fun j => b j ++ more j) =
      some (pack 23 ((List.range (block p.cores)).map fun k => (entry (v.low c) (s * block p.cores + k)).val))) ∧
    ∀ m : ℕ → Bytes, (∀ j ∈ members S, maskMessage (sh j) (layer j) S d (pointOf g sh h c j) = some (m j)) →
      (∀ more : ℕ → Bytes, maskReply p S ((listed S).map fun j => b j ++ m j ++ more j) = some (pack 49 [(v.masked p.scale.val c).val])) ∧
      ∀ (t : ℕ → Bytes) (own : ℕ → F × K), p.kind = .First → Tagged g S sh h v →
        (∀ j ∈ members S, tagsMessage (sh j) (layer j) S d c (h j).a = some (t j, own j)) → ∃ sums : ℕ → F × K,
          tagReplies p S ((listed S).map fun j => b j ++ m j ++ t j) = some ((listed S).map fun l => fBytes (sums l).1 ++ kBytes (sums l).2) ∧
          ∀ k, k.c = c → v.Shows p.scale.val k → ∀ l ∈ members S, Check (sh l) k (own l) (sums l)

/-- **The coordinator takes the seals off.** It reads the messages b j from what the signers send, if all take one digest d and step i.
That the coordinator's digest is that of the signers is not claimed. -/
def Unseals : Prop := ∀ g S sh layer d i (b : ℕ → Bytes), Team g S sh layer →
  unsealAll g.profile S d i ((listed S).map fun j => sealMessage (sh j) (layer j) S d i (b j)) = (listed S).map b

/-- **The second kind releases** on true replies and a pass. -/
def ReleaseOpens : Prop := ∀ g S sh layer h v vw (k : Shown) σ (msg : ℕ → Bytes), let p := g.profile
  Team g S sh layer → p.kind = .Second → Shared g S sh h v S → Keyed g S v σ → v.Shows p.scale.val k → v.failing k.d = 0 →
  (∀ j ∈ members S, releaseMessage (sh j) (layer j) S vw k (h j).a (restAll g sh h k.c j) (pointOf g sh h k.c j) (h j).κ (σ j) = some (msg j)) →
  released (f p + 1) vw S ((listed S).map msg) = some (.ok (responded S h v k.c))

/-- **The first kind.** The helpers deposit for a pool with the kit at number i and for a batch with the nonce at number n. On their sums,
Open gives λ Δ₁ - a and λ' Δ' + a' for each reported D. On the reply (-a, a'), Answer releases. -/
def AnswerOpens : Prop := ∀ g S sh layer h v vw (c : Rq) pool batch (kits : ℕ → List items.Kit) (nonces : ℕ → List items.Nonce) (i n a b : ℕ)
    (sent more : ℕ → Bytes), let p := g.profile
  Team g S sh layer → Helped g S sh layer → p.kind = .First → Shared g S sh h v (everyone p) → Screened g h v →
  (∀ j ∈ helpers p S, (kits j).length = a ∧ (kits j)[i]? = some (h j).κ ∧ (∀ κ ∈ kits j, FitKit p κ) ∧
    (nonces j).length = b ∧ (nonces j)[n]? = some (h j).y ∧ (∀ y ∈ nonces j, FitNonce p j y) ∧
    poolDeposits (sh j) (layer j) S pool (h j).β (kits j) = some (sent j) ∧
    nonceDeposits (sh j) (layer j) S pool (h j).β batch (nonces j) = some (more j)) →
  ∃ X Y, summed ((129, 1) :: .replicate a (1 + T p, 63 + T p)) ((helpers p S).map sent) = some X ∧
    summed (.replicate b (256, 0)) ((helpers p S).map more) = some Y ∧
    (∀ D (o : ℕ → Bytes), (∀ j ∈ members S,
        openMessage (sh j) (layer j) (h j).κ (pool, i) vw (batch, n) (chal c) D (h j).β (resPs (h j).y.u.val) = some (o j)) →
      openReply p.scale.val (chal c) D (X.getD 0 none') (X.getD (1 + i) none') (Y.getD n none') ((listed S).map o) = some (Both.write
        ⟨[v.blinds.1 * inSix (v.masked p.scale.val c - D) - v.screens.1], [v.blinds.2 * v.failing D + v.screens.2]⟩)) ∧
    ∀ reply (m : ℕ → Bytes), (∀ j ∈ members S, answerMessage (sh j) (layer j) (h j).κ (pool, i) vw reply ⟨[-v.screens.1], [v.screens.2]⟩
        (response (sh j) S c (h j).a) = some (m j)) →
      answered vw reply S (X.getD (1 + i) none') ((listed S).map m) = some (.ok (responded S h v c))

/-- **Layer keys agree** between two holders of one set-up that hold one pair key and one mark. -/
def Agrees : Prop := ∀ (k k' : seed_engine.keys.Keys) kid, Either k → Either k' → k.terms = k'.terms → k.«name» = k'.«name» →
  (keyList k.pairs)[k'.me.val]! = (keyList k'.pairs)[k.me.val]! → markOf k k'.me.val = markOf k' k.me.val →
  (layerKeys k kid)[k'.me.val]! = (layerKeys k' kid)[k.me.val]!

/-- **The end.** On a view whose top gave a challenge, the coordinator gives each signature that Fips204.assemble forms from the sum z,
since Verify accepts it. -/
def Finishes : Prop := ∀ (c : coordinator.Coordinator) (b : Board) (x : Live) z M (s : Shown) top, let s' := afterTop c.group.profile s top
  FitGroup c.group → b.message = some M → s.mu = M.2 → x.view.w1 = s'.w1 → x.view.ct = s'.ct → x.view.c = s'.c →
  ∀ sig ∈ assemble ml65 real used (bytes c.group.pk.val) (s'.ct.take 48) (byPlace 5 (z[·]!)) s'.w1, (b.finish c x z).1 = .ok (.signed sig)

end Refine.Serac
