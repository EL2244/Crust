import Refine.Frazil.Statement.Coordinator
import Refine.Frazil.Statement.List
import Refine.Frazil.Statement.Moved
/-! # The messages of holders and the sums of the coordinator fit

Sections 1 to 3 and 5 to 7 of specs/frazil.md, on the specification alone, for holders that follow it. -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Polynomial Desk
open frazil.profile (Profile)
open seed_engine.keys (Keys)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P Fp Six inSix pointP sixBytes)

/-! ## Sharings -/
section
variable {R : Type} [CommRing R] (π : ℕ → R) (z : R)
/-- The points y j of the members of S lie on a polynomial of degree d or less with the value v at z. -/
def Shares (d S : ℕ) (y : ℕ → R) (v : R) : Prop := ∃ g : R[X], g.natDegree ≤ d ∧ g.eval z = v ∧ ∀ j ∈ members S, g.eval (π j) = y j
/-- The same for points that are numbers. -/
def SharesN (d S : ℕ) (y : ℕ → ℕ) (v : R) : Prop := Shares π z d S (fun j => (y j : R)) v
/-- The points of n holders differ from one another and from z by units. -/
def Apart (n : ℕ) : Prop := ∀ j < n, IsUnit (z - π j) ∧ ∀ l < n, l ≠ j → IsUnit (π j - π l)
end
/-- all lists each set of f holders with its seed. Holder j keeps k j, with the seeds of the sets that avoid j, and each two holders have
one pair key. The totals of a source on all are the shared values. -/
structure Dealt (all : Keys) (k : ℕ → Keys) : Prop where
  sets : nats all.sets.val = sets all.terms.n.val all.terms.f.val 0
  held : ∀ j < all.terms.n.val, Fit (k j) ∧ (k j).terms = all.terms ∧ (k j).«name» = all.«name» ∧ (k j).me.val = j ∧
    (nats (k j).sets.val).zip (keyList (k j).seeds) ⊆ (nats all.sets.val).zip (keyList all.seeds)
  pairs : ∀ j < all.terms.n.val, ∀ l < all.terms.n.val, (keyList (k j).pairs)[l]! = (keyList (k l).pairs)[j]!
/-- T signers hold shares of one group on such keys, and lists with one view. -/
structure Team (g : key.Group) (all : Keys) (S : ℕ) (s : ℕ → list.Signer) (d : Bytes) (o : ℕ → Opened) : Prop where
  row : Listed g.profile ∧ Serves all.terms g.profile
  keys : Dealt all fun j => (s j).keys
  signers : (rising S).length = g.profile.t.val ∧ S < 2 ^ g.profile.n.val
  own : ∀ j ∈ members S, (s j).share.group = g ∧ (s j).share.me.val = j ∧ (o j).signers = S ∧ (o j).d = d
  plain : ∀ j ∈ members S, (o j).index = false
  alone : ∀ j ∈ members S, (s j).second = none

/-- **Forms are sharings.** More than d weighted points give the value. A form, on any pieces that read the key of their stream, shares the
total over all sets that avoid the owner, which the owner holds. The points of the six rings are apart. -/
def Forms : Prop := (∀ (R : Type) [CommRing R] (π : ℕ → R) z n, Apart π z n → n ≤ 32 →
    (∀ d S y v, S < 2 ^ n → d < (members S).card → Shares π z d S y v → ∑ j ∈ members S, weight π z S j * y j = v) ∧
    ∀ aes all k title (φ : Bytes → R) owner, Dealt all k → all.terms.n.val = n →
      let total (x : Keys) := Source.total ⟨aes, x, title⟩ owner (φ <| pieceKey x title ·)
      Shares π z all.terms.f.val (2 ^ n - 1) (fun j => Source.form ⟨aes, k j, title⟩ π z owner (φ <| pieceKey (k j) title ·)) (total all) ∧
      ∀ l < n, owner = 2 ^ l → total (k l) = total all) ∧
  ∀ p, Tabled p → let n := p.n.val
    (∀ s < p.slots.val, Apart (pointE (deg p)) (slotK p s) n ∧ ∀ w, Apart (pointG (deg p) w) (inG (deg p) w (slotAt p s)) n) ∧
    (∀ s ≤ 32, Apart pointQ (-(s : ℕ)) n) ∧ Apart pointP 0 n ∧ Apart (inSix <| pointP ·) 0 n ∧ Apart (pointM (M₀ p)) 0 n

/-- The same on a family, without terms and pair keys: all lists its members with their seeds. -/
structure DealtOn (F : seed_engine.family.Family) (all : Keys) (k : ℕ → Keys) : Prop where
  sets : all.sets = F.sets
  held : ∀ j < F.n.val, FitOn F (k j) ∧ (k j).«name» = all.«name» ∧ (k j).me.val = j ∧
    (nats (k j).sets.val).zip (keyList (k j).seeds) ⊆ (nats all.sets.val).zip (keyList all.seeds)
/-- **Forms on a family** (specs/moulin-on-coverings.md, section 3). The wide form shares the total among all holders with the size of the
members as its degree. If each V_S has f members or fewer and holds the signers of V, the signers' form shares it among the signers
with degree f. -/
def FormsOn : Prop := ∀ (R : Type) [CommRing R] (π : ℕ → R) z aes F all k title (φ : Bytes → R) owner, Kin.Ok F → DealtOn F all k →
  Apart π z F.n.val → let total (x : Keys) := Source.total ⟨aes, x, title⟩ owner (φ <| pieceKey x title ·)
  Shares π z F.size.val (2 ^ F.n.val - 1) (fun j => Source.form ⟨aes, k j, title⟩ π z owner (φ <| pieceKey (k j) title ·)) (total all) ∧
  (∀ l < F.n.val, owner = 2 ^ l → total (k l) = total all) ∧
  (F.signers.val ≠ 0 → F.signers.val < 2 ^ F.n.val → (∀ x ∈ (nats F.sets.val).zip (nats F.signed.val),
      (members x.2).card ≤ F.f.val ∧ members x.1 ∩ members F.signers.val ⊆ members x.2) →
    Shares π z F.f.val F.signers.val (fun j => Source.signersForm ⟨aes, k j, title⟩ π z owner (φ <| pieceKey (k j) title ·)) (total all))

/-- **The move of the key.** The points of the mask modulo P share the sum r of its pieces. If a coefficient x of size 4 or less opens as
x + r, the moved points share x modulo q at each lane, and in the Galois ring at each slot. -/
def Moves : Prop := ∀ aes all k p rid i, Dealt all k → Listed p → Serves all.terms p →
  let σ j := ofMove aes (k j) rid; let r := ∑ a ∈ (ofMove aes all rid).giving 0, (ofMove aes all rid).moving i a
  Shares pointP 0 p.f.val (everyone p) (fun j => (σ j).overM P 0 ((σ j).moving i)) r ∧ ∀ x : ℤ, |x| ≤ 4 →
    let e := MoulinTables.unwrapped (x + r)
    (∀ s ≤ lanes p, Shares pointQ (-(s : ℕ)) p.f.val (everyone p) (fun j => e - (σ j).overQ s ((σ j).moving i)) x) ∧
    ∀ s < p.slots.val, ∀ w, let π := pointG (deg p) w; let z := inG (deg p) w (slotAt p s)
      Shares π z p.f.val (everyone p) (fun j => (e : GR (deg p) w) - (σ j).form π z 0 fun a => (σ j).moving i a) x

/-- **The coin and its keys.** The answers to List add up to κ. The terms for signer l add up to ξ_l + λ₀ (κ₀ + κ*₀) + λ₁ (κ₁ + κ*₁), so on
the true coin the coordinator starts each chain as its signer did. -/
def Coins : Prop := ∀ aes g all S s μ coin rid positions digests, let x j := starts aes (s j) S μ coin rid positions digests
  let value block owner := (ofBatch aes all rid).ownK block owner
  let κ b := value (coinAt coin.2 + 2 * b) 0
  (∀ d, Team g all S s d (x · |>.1) → xorAt ((rising S).map (x · |>.2)) 0 64 = kBytes (κ 0) ++ kBytes (κ 1)) ∧
  ∀ d o shown, Team g all S s d o → (∀ j ∈ members S, (o j).points = (x j).1.points ∧ (o j).shown = shown) → ∀ i, ∀ l ∈ (rising S)[i]?,
    let gap b := κ b + kOf ((shown.drop (32 * b)).take 32)
    let key := xorAt ((rising S).map fun j => (o j).coinKeys (s j)) (32 * i) 32
    key = kBytes (value (coinKeyAt coin.2 l) (2 ^ l) + (value (coinKeyAt coin.2 l + 2) 0 * gap 0 + value (coinKeyAt coin.2 l + 4) 0 * gap 1)) ∧
    (shown = kBytes (κ 0) ++ kBytes (κ 1) → chainStart (listDigest g S μ coin digests) l key = (x l).1.chain)

/-- **Masked numbers and keepers.** The numbers share T(c) plus the mask, the masked terms add up to these values v, and the terms for keeper
l add up to ξ'_l + Σ λ'_l (v - D*). So on true reports the coordinator holds the key of each keeper. -/
def Numbers : Prop :=
  (∀ m (π : ℕ → ZMod m) d S c (u γ : ℕ → List ℕ) (r : ℕ → ℕ) (U : Fin 256 → ZMod m) (Γ : Fin 128 → ZMod m) (ρ : ZMod m), 0 < m →
    (∀ i, SharesN π 0 d S (fun j => (u j)[i.val]!) (U i)) → (∀ i, SharesN π 0 d S (fun j => (γ j)[i.val]!) (Γ i)) → SharesN π 0 d S r ρ →
    SharesN π 0 d S (fun j => maskedPoint m c (u j) (γ j) (r j)) (MoulinTables.Two.weigh c U Γ + ρ)) ∧
  ∀ aes g all S s d o, Team g all S s d o → ∀ (v : ℕ → Fp) i c (answers : List Bytes) at',
    (∀ n < c, SharesN pointP 0 g.profile.f.val S (fun j => (o j).numbers[i + n]!) (v n)) →
    ((rising S).mapM (fun j => (o j).masks (s j) i c) = some (answers.map (·.drop at')) →
      maskedSums answers at' c = some (pack 49 ((List.range c).map fun n => (v n).val))) ∧
    ∀ (kits : List (Bytes × ℕ × ℕ)) (w : ℕ → Waiting) (l : ℕ → List Waiting) (y : ℕ → Opened × Bytes) first, kits.length = c → first ∈ kits.head? →
      (∀ j ∈ members S, (o j).accept.length = i ∧ w j ∈ (l j).head? ∧
        (l j).map (fun x => (x.σ, x.index, x.told)) = kits.map (fun x => (ofBatch aes (s j).keys x.1, x.2)) ∧
        (o j).keepers (s j) (w j) (l j) = some (.ok (y j))) →
      let G := (rising S).take (g.profile.f.val + 1)
      let ξ l := (ofBatch aes all first.1).ownSix (keeperKeyAt first.2.1 l) (2 ^ l)
      cutAt answers at' (37 * G.length) = (rising S).map (y · |>.2) →
      keeperKeys answers at' G.length = some (G.map fun l => sixBytes (ξ l + (kits.zipIdx.map fun x =>
        (ofBatch aes all x.1.1).ownSix (keeperBlindAt x.1.2.1 l) 0 * inSix (v x.2 - x.1.2.2)).sum)) ∧
      ∀ l ∈ G, (y l).1.chain = chainKept (o l).chain (sixBytes (ξ l))

/-- **Bodies.** Covers come off. In three rounds the terms add up to σ_l + b δ_l for the shared verdict bit b: the reject key of signer l at
b = 0, and its accept key at b = 1. In two rounds they add up to v and to the labels K + v Δ of each garbler. The points of a response give
e + μ + c s₁. -/
def Bodies : Prop := (∀ d i j key x, wrapped d i key (wrapped d i key x) = x ∧ locked d i j key (locked d i j key x) = x) ∧
  ∀ aes g all S s d o, Team g all S s d o → let p := g.profile; let f := p.f.val
  (Three p → ∀ (m : ℕ → Store) (w : ℕ → Waiting) (y : ℕ → Opened × Bytes) rid i index slot told (b : K) x h, slot < p.slots.val → h.tables = none →
    (∀ j ∈ members S, (o j).accept.length = i ∧ (w j).σ = ofBatch aes (s j).keys rid ∧ (w j).index = index ∧ (w j).told = told ∧
      (w j).kit.slot.val = slot ∧ (o j).bodyThree (s j) (m j) (w j) = some (.ok (y j))) →
    Shares (pointE (deg p)) (slotK p slot) f S (fun j => inE (deg p) (nats (w j).kit.bits.val)[firstCell p told]!) b →
    let key l := kBytes ((ofBatch aes all rid).ownK (seedAt index l) (2 ^ l) + b * (ofBatch aes all rid).ownK (seedAt index l + 2) (2 ^ l))
    Board.keysOf g S x h (cutAt ((rising S).map fun j => wrapped d i (o j).chain (y j).2) 0 (termsBytes p)) =
      some (some ((rising S).map key, (rising S).map key)) ∧ ∀ l ∈ members S,
      (b = 0 → (y l).1.chain = chainRejected (o l).chain (key l)) ∧ (b = 1 → (y l).1.accept = (o l).accept ++ [key l ++ List.replicate 32 0])) ∧
  (¬ Three p → ∀ G i (v : ℕ → ℕ) (labels steps : ℕ → List ℕ) (V : ZMod (M₀ p)) (K Δ : ℕ → List ℕ) terms, (rising G).length = f + 1 →
    SharesN (pointM (M₀ p)) 0 f S v V → (∀ a ≤ f, ∀ n < 52, SharesN (pointM (M₀ p)) 0 f S (fun j => (labels j)[52 * a + n]!) (nth _ (K a) n) ∧
      SharesN (pointM (M₀ p)) 0 f S (fun j => (steps j)[52 * (rising G)[a]! + n]!) (nth _ (Δ a) n)) →
    (rising S).mapM (fun j => bodyTerms p j S G (v j) (labels j) (steps j) ((o j).pads (s j) 3 i)) = some terms →
    sumTerms p terms = some (V.val, (List.range (5 * (f + 1))).map fun n => primeLabel p (K (n / 5)) (Δ (n / 5)) (n % 5) V.val)) ∧
  ∀ (μ : ℕ → Vec 5 Fq) (M s₁ e : Vec 5 Fq) c, let κ := lanes p
    (∀ i, Shares pointQ (-(i.val % κ + 1 : ℕ)) f S (μ · i) (M i)) → (∀ l < κ, ∀ i, Shares pointQ (-(l + 1 : ℕ)) f S (fun j => lanePoints (s j).share l i) (s₁ i)) →
    let Z j := respond κ (laneWeight p · j) (lanePoints (s j).share)
      (fun t => ∑ i : Fin (5 * 256) with i.val / κ = t, laneWeight p (i.val % κ) j * μ j i) c
    let z := e + M + Common.scale c s₁
    response p S ((rising S).map fun j => pack 23 ((List.range (bundles p)).map fun t => (Z j t).val)) e =
      if Common.size (Common.centred z) < 2 ^ 21 then some z else none

/-- **The walk.** Layer keys are symmetric. Let all holders send their parts of attempt a in two rounds, with shared verdict bits β. The
terms of row i add up to the seeds σ_l + β_i δ_l of the garblers l. On v and their labels K + v Δ the walk gives the keys k^b of all
holders, for the bit b of the arc of v. -/
def Walks : Prop := (∀ all k kid, Dealt all k → ∀ j < all.terms.n.val, ∀ l < all.terms.n.val, (layerKeys (k j) kid)[l]! = (layerKeys (k l) kid)[j]!) ∧
  ∀ aes (g : key.Group) all k rid γ τ a (x : ℕ → Garbling) parts L (β : ℕ → Bool), let p := g.profile; let G := rising (garblers p τ a)
  Listed p ∧ ¬ Three p → Serves all.terms p → Dealt all k → keepParts p τ a parts = .ok L →
  (∀ j < p.n.val, (x j).share.group = g ∧ (x j).me = j ∧ (x j).layer = layerKeys (k j) (bytes g.kid.val) ∧ (x j).source = ofBatch aes (k j) rid ∧
    bytes (x j).made.digest.val = γ ∧ (x j).made.order.turn.val = τ ∧ FitMade p j (x j).made ∧ a < (x j).made.order.attempts.val ∧
    (x j).sent a = parts[j]?) →
  (∀ i < cells p, Shares (pointE (deg p)) (slotK p (a % p.slots.val)) p.f.val (everyone p)
    (fun j => inE (deg p) (((x j).made.kits.val[a]?.map (nats ·.bits.val)).getD [])[i]!) (β i).toNat) →
  (∀ i < cells p, (rising (rowPanel p τ a)).foldl (init := List.replicate (32 * (p.f.val + 1)) 0)
    (fun r j => xorBytes r (chunk (32 * (p.f.val + 1)) ((x j).terms a) i)) = G.flatMap fun l => (x l).seed a (β i).toNat) ∧
  ∀ terms v, let b := β (arcOf p (endOf p v))
    sumTerms p terms = some (v, (List.range (5 * (p.f.val + 1))).map fun n => let y := (x G[n / 5]!).made
      primeLabel p ((y.nonces.val[a]?.map (nats ·.own.val)).getD []) (nats y.own_step.val) (n % 5) v) →
    ∃ y, openKeys g (γ, a) L terms = some (some y) ∧ (if b then y.2 else y.1) = (List.range p.n.val).map fun l => (x l).key a b.toNat

/-- **Commit.** All holders read their common streams alike, and the pads cancel. At a place i of piece k the first parts add up to the
rounded terms of the panel less μ. The values under these roundings add up to the scale of the part times x, modulo 2^n in the first part and 2^(n - 1) in the second. -/
def Commits : Prop := ∀ g (sh : ℕ → key.Share) (x : ℕ → items.Nonce), let p := g.profile; let n := p.n.val
  Listed p → (∀ j < n, (sh j).group = g ∧ (sh j).me.val = j) →
  (∀ (layer : ℕ → List Bytes) γ a (seed : ℕ → Bytes) (h : ℕ → Heads) (y : ℕ → Bytes × Heads),
    (∀ j < n, (∀ l < n, (layer j)[l]! = (layer l)[j]! ∧ h j l = h l j) ∧
      attemptMessage (sh j) (commitTape (sh j) (layer j) γ) (x j) a (seed j) (h j) = some (y j)) →
    (∀ j < n, ∀ l < n, (y j).2 l = (y l).2 j) ∧ ∃ e w, addParts g a ((List.range n).map (y · |>.1)) = .ok (e, w) ∧
      ∀ k < n, let U := panel p 0 a k; ∀ (i : Fin (5 * 256)) M, i.val ∈ placesOf p 0 k →
        SharesN pointQ 0 p.f.val U (fun j => (nats (x j).mask.val)[i.val]!) M → e i = ∑ j ∈ members U,
          (rounding (ringBits p 0) (ringShare (sh j) (x j) 0 U i) (noiseAt p (seed j) 0 ((sentPlaces p 0 a j).idxOf i.val)) : Fq) - M) ∧
  ∀ a < 2, ∀ (U i s : ℕ) (v : ℤ), let m := deg p; let r := ringBits p a
    s < p.slots.val → U < 2 ^ n → p.f.val < (members U).card → (∀ j < n, (x j).slot.val = s) →
    Shares (pointG m r) (inG m r (slotAt p s)) p.f.val U (fun j => laneG m r (places a) ((x j).x.val[a]!).val i) v →
    ((∑ j ∈ members U, ringShare (sh j) (x j) a U i : ℕ) : Zn r) = scaleOf p a * v

end Refine.Frazil.Honest
