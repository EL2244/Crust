import Refine.Frazil.Statement.Batch
import Refine.Frazil.Statement.Honest
import Refine.Frazil.Statement.Tables
/-! # What a batch has made is shared

Section 4 of specs/frazil.md, on the specification alone. The points that honest holders keep at the pass are sharings, in the
forms that Honest asks for. Values are totals over all sets, on the streams of all. -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Batch
open frazil.profile (Profile)
open seed_engine.run (Run)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (scaled near)

/-- All holders have drawn their sources on dealt keys, from the streams of the batch rid, and hold what a pass makes of them with one layout and one list of replies. -/
structure AllMade (aes : Cipher) (p : Profile) (all : seed_engine.keys.Keys) (k : ℕ → seed_engine.keys.Keys) (rid : Bytes) (o : items.Order)
    (L : batch.Layout) (shown : alloc.vec.Vec seed_engine.store.Data) (B : ℕ → batch.Batch) (m : ℕ → items.Made) : Prop where
  row : Listed p ∧ Serves all.terms p ∧ Admits p o ∧ Shaped p o L
  keys : Dealt all k
  each : ∀ j < p.n.val, (B j).order = o ∧ (B j).layout = L ∧ (B j).run.store.publics = shown ∧
    (ofBatch aes (k j) rid).Drew p o (B j).drawn ∧ ∃ γ, IsMade p (B j) (B j).run γ (m j)

section
variable (σ : Source) (p : Profile)
/-- μ, the sum of the second forms of the pieces of r, and the sum of the scaled pieces of γ, at place i of attempt y. -/
def mu (y i : ℕ) : Fq := σ.total 0 (σ.residue · (muString p y i))
def secondSum (y i : ℕ) : ZMod (m₀ p) := σ.total 0 fun a => (if Three p then near P (σ.r y i a : ZMod (2 ^ ringBits p 0))
  else scaled (M₀ p) ((σ.r y i a, σ.toss y i a) : ZMod (2 ^ ringBits p 0) × ZMod (2 ^ ringBits p 0)) : ℕ)
def gammaSum (y i : ℕ) : ZMod (M₀ p) := σ.total 0 (σ.piece P (M₀ p) (4 * (attemptAt y + 448) + 2 * i) (4 * (attemptAt y + 512) + 2 * i) ·)
/-- Place c of the label of holder l at a block, and the mask of kit y. -/
def labelOf (block l c : ℕ) : ZMod (M₀ p) := σ.total (2 ^ l) (σ.value (M₀ p) · (4 * block + 2 * c))
def maskOf (y : ℕ) : ZMod (m₀ p) := σ.total 0 (σ.value (m₀ p) · (4 * kitAt y))
end

/-- **Attempts, steps and kits.** The points share μ at 0 and in its lane, û and Γ̂ (a sum of scaled pieces plus the scaled reply), the labels K
and steps Δ with the values that their owners hold, and the mask of a kit. Verdict bits are shared if the points of their wires are. -/
def MadeShared : Prop := ∀ aes p all k rid o L shown B m, AllMade aes p all k rid o L shown B m →
  let σ := ofBatch aes all rid; let f := p.f.val; let U := everyone p; let n := p.n.val; let π := pointM (M₀ p)
  (∀ y (x : ℕ → items.Nonce) (z : ℕ → items.Attempt), (∀ j < n, (m j).nonces.val[y]? = some (x j) ∧ (m j).attempts.val[y]? = some (z j)) →
    (∀ i < 1280, SharesN pointQ 0 f U (fun j => (nats (x j).mask.val)[i]!) (mu σ p y i)) ∧
    (∃ μ : ℕ → Vec 5 Fq, (∀ i, Shares pointQ (-(i.val % lanes p + 1 : ℕ)) f U (μ · i) (mu σ p y i)) ∧ ∀ j < n, ∀ t < bundles p,
      ((nats (z j).packed.val)[t]! : Fq) = ∑ i : Fin (5 * 256) with i.val / lanes p = t, laneWeight p (i.val % lanes p) j * μ j i) ∧
    (∀ l ∈ L.nonces.val[y % p.slots.val]?, ∀ i < 256, SharesN (pointM (m₀ p)) 0 f U (fun j => (nats (z j).u.val)[i]!) (secondSum σ p y i +
      near (m₀ p) ((nats (numbers shown l.shown))[256 * (y / p.slots.val) + i]! : ZMod (2 ^ ringBits p 0)))) ∧
    (¬ Three p → (∀ g ∈ L.gammas.val[y]?, ∀ i < 128, SharesN π 0 f U (fun j => (nats (z j).gamma.val)[i]!)
        (gammaSum σ p y i + near (M₀ p) ((nats (numbers shown g.2))[i]! : ZMod P))) ∧
      ∀ g ≤ f, ∀ c < 52, let l := (rising (garblers p o.turn.val y))[g]!; let K := labelOf σ p (labelAt y g) l c
        SharesN π 0 f U (fun j => (nats (z j).labels.val)[52 * g + c]!) K ∧ nth _ (nats (x l).own.val) c = K)) ∧
  (¬ Three p → ∀ l < n, ∀ c < 52, let Δ := labelOf σ p (stepAt l) l c
    SharesN π 0 f U (fun j => (nats (m j).steps.val)[52 * l + c]!) Δ ∧ nth _ (nats (m l).own_step.val) c = Δ) ∧
  ∀ y (x : ℕ → items.Kit), (∀ j < n, (m j).kits.val[y]? = some (x j)) → ∀ l ∈ L.kits.val[y % p.slots.val]?,
    SharesN (pointM (m₀ p)) 0 f U (fun j => (x j).mask.val)
      (maskOf σ p y + near (m₀ p) ((nats (numbers shown l.shown))[y / p.slots.val]! : ZMod (2 ^ 22))) ∧
    ∀ i : ℕ, ∀ w ∈ l.verdicts.val[i]?, ∀ s b, Shares (pointE (deg p)) s f U (fun j => lane (deg p) ((kitsIn p o (y % p.slots.val) + 63) / 64)
      (packedBits (B j).run.store.points w) (y / p.slots.val)) b → Shares (pointE (deg p)) s f U (fun j => inE (deg p) (nats (x j).bits.val)[i]!) b

section
variable (m n count i d S : ℕ) (z : GR m n) (r : ℕ → Run) (r₀ : Run)
/-- The points under a lift, in lane i, share the value that r₀ holds, modulo 2^(n - e). -/
def Lifting (e : ℕ) (l : batch.Lift) : Prop := Shares (pointG m n) z d S (fun j => 2 ^ e * laneG m n count (numbers (r j).store.points l.drawn) i)
  (2 ^ e * laneG m n count (numbers r₀.store.points l.drawn) i)
/-- So do those of a place with the weight 2^c: bit number e modulo 2^(n - c - e), and the sign modulo 2^(n - c). -/
def UnderLifts (c : ℕ) (lifts : List batch.Lift) : Prop :=
  (∀ e : ℕ, ∀ l ∈ lifts.dropLast[e]?, Lifting m n count i d S z r r₀ (c + e) l) ∧ ∀ l ∈ lifts.getLast?, Lifting m n count i d S z r r₀ c l
end
/-- **Nonces.** Let r₀ hold values where the runs r j hold points, with the same replies. If the points under the lifts share these values, then
the points of a place share its value in r₀, which Places names. So do the points of x that holders keep for Commit. -/
def LiftsShared : Prop :=
  (∀ m n count i d S z (r : ℕ → Run) (r₀ : Run) c lifts, (∀ j ∈ members S, (r j).store.publics = r₀.store.publics) →
    UnderLifts m n count i d S z r r₀ c lifts →
    Shares (pointG m n) z d S (fun j => 2 ^ c * Batch.signed (r j) m n count lifts i) (2 ^ c * Batch.signed r₀ m n count lifts i)) ∧
  ∀ aes p all k rid o L shown B m, AllMade aes p all k rid o L shown B m → ∀ (r : ℕ → Run) (r₀ : Run) y (x : ℕ → items.Nonce) l,
    let s := y % p.slots.val
    (∀ j < p.n.val, (m j).nonces.val[y]? = some (x j) ∧ (B j).x.val.val = formed p o L (r j) ∧ dueNonces L (r j) = L.nonces.val.zipIdx ∧
      ¬ Refuses L (r j) ∧ (r j).store.publics = r₀.store.publics) → L.nonces.val[s]? = some l →
    ∀ a < 2, ∀ i < places a, ∀ z, let n := ringBits p a; let lane := places a * (y / p.slots.val) + i
      UnderLifts (deg p) n (places a * tries p o s) lane p.f.val (everyone p) z r r₀ 0 (ofNonces l a) →
      Shares (pointG (deg p) n) z p.f.val (everyone p) (fun j => laneG (deg p) n (places a) ((x j).x.val[a]!).val i) (nonce p o r₀ n (l, s) a lane)

/-- Point i among count points, from planes of numbers. -/
def laneN (m n count : ℕ) (l : List ℕ) (i : ℕ) : GR m n := along (genG m n) m fun c => l[c * count + i]!
/-- The sum of the pieces x of all sets. -/
def sumAll (σ : Source) (x : ℕ → ℕ) : ℕ := ∑ a ∈ σ.giving 0, x a
/-- **Gifts.** The points that holders give between rounds share x₁ and 2 x₂, o - E_lo - ϱ, g₀ Γ - γ, -r and the key, for the values of a run r₀
in the clear and the totals of the pieces. The first three ask that the points under their lifts share the values of r₀, and g₀ Γ - γ and the key ask that the stored points are shared. -/
def GiftsShared : Prop := ∀ aes p all k rid o (d : ℕ → draw.Drawn) (r : ℕ → Run) (r₀ : Run), Listed p → Serves all.terms p → Admits p o → Dealt all k →
  (∀ j < p.n.val, (ofBatch aes (k j) rid).Drew p o (d j) ∧ (r j).store.publics = r₀.store.publics) →
  let σ := ofBatch aes all rid; let f := p.f.val; let U := everyone p; let m := deg p; let h := heldAt p o (ringBits p 0)
  (∀ x z, ∀ t < tries p o x.2, ∀ a < 2, ∀ i < places a, let lane := places a * t + i
    UnderLifts m h (places a * tries p o x.2) lane f U z r r₀ a (ofNonces x.1 a) → Shares (pointG m h) z f U
      (fun j => laneN m h (2816 * tries p o x.2) (both p o (r j) x).2 (2816 * t + 1280 * a + i)) (2 ^ a * nonce p o r₀ h x a lane)) ∧
  (∀ x : batch.Kits × ℕ, x.2 < p.slots.val → let c := kitsIn p o x.2; let z := inG m 22 (slotAt p x.2)
    ∀ i < c, let y := p.slots.val * i + x.2
      (∀ e : ℕ, ∀ l ∈ x.1.circle.val[e]?.toList ++ x.1.low.val[e]?.toList, Lifting m 22 c i f U z r r₀ e l) →
      Shares (pointG m 22) z f U (fun j => laneN m 22 c (Batch.covered p o (d j) (r j) x).2 i) (binary r₀ m 22 c x.1.circle.val i -
        binary r₀ m 22 c x.1.low.val i - sumAll σ (σ.piece (m₀ p) (2 ^ 22) (4 * kitAt y) (4 * kitAt y + 2)))) ∧
  ∀ (sh : ℕ → key.Share) L, ∃ gap minus key : ℕ → ℕ → List ℕ,
    (∀ j, afterJoin p o (sh j) L (d j) = L.gammas.val.mapIdx (fun y g => (g.1, gap j y)) ++
      L.nonces.val.zipIdx.flatMap fun x => [(x.1.minus, minus j x.2), (x.1.key, key j x.2)]) ∧
    (¬ Three p → ∀ y < o.attempts.val, ∀ i < 128, ∀ G, SharesN Large.pointP 0 f U (fun j => (nats (sh j).gamma.val)[i]!) G →
      SharesN Large.pointP 0 f U (fun j => (gap j y)[i]!) (G - sumAll σ (σ.value P · (4 * (attemptAt y + 448) + 2 * i)))) ∧
    ∀ s < p.slots.val, let z := inG m h (slotAt p s)
      (∀ i < 256 * tries p o s, Shares (pointG m h) z f U (fun j => laneN m h (256 * tries p o s) (minus j s) i)
        (-sumAll σ (σ.r (p.slots.val * (i / 256) + s) (i % 256)))) ∧
      ∀ i < 2816, ∀ v, Shares (pointG m h) z f U (fun j => laneG m h 2816 ((sh j).ring.val[s]!).val i) v →
        Shares (pointG m h) z f U (fun j => laneN m h 2816 (key j s) i) v

/-- **One nonce.** Modulo 2^n, the points that a holder keeps for Commit and those that it gives are points of the same x. -/
def OneNonce : Prop := ∀ p o L (r : Run) n, Listed p → Admits p o → 1 ≤ n → ∀ a < 2,
  (n ≤ 64 → ∀ v ∈ (formed p o L r).zip (dueNonces L r), ∀ i < places a * tries p o v.2.2,
    laneG (deg p) n (places a * tries p o v.2.2) (v.1.val[a]!).val i = nonce p o r n v.2 a i) ∧
  (n ≤ heldAt p o (ringBits p 0) → ∀ x, ¬ OddIn r (ofNonces x.1 a) → ∀ t < tries p o x.2, ∀ i < places a,
    laneN (deg p) n (2816 * tries p o x.2) (both p o r x).2 (2816 * t + 1280 * a + i) = 2 ^ a * nonce p o r n x a (places a * t + i))

/-- In lane i a run in the clear holds x modulo 2^(n - e) under the lift, the true square, and the reply x + b modulo 2. -/
def TrueLift (r : Run) (m n count i e : ℕ) (l : batch.Lift) (x : ℕ) (b : ZMod 2) : Prop :=
  e < n ∧ 2 ^ e * laneG m n count (numbers r.store.points l.drawn) i = 2 ^ e * x ∧ match l.square with
    | none => e + 1 = n ∧ b = x
    | some s => (nats (numbers r.store.publics s))[i]! ≡ x ^ 2 + x [MOD 2 ^ (n - e)] ∧
        ((l.kept.any fun u => bit (packedBits r.store.publics u) i).toNat : ZMod 2) = x + b
/-- **Places in the clear.** Lifts of the bits b give their number. If the bits are those of a magnitude M plus the sign s, as Tables.Values gives
for the forms of rows and alias tables, the place holds the value whose law Tables.Laws names. -/
def Places : Prop := ∀ (r : Run) m n count i c (lifts : List batch.Lift) (x : ℕ → ℕ) (b : ℕ → ZMod 2), let w := lifts.length
  (∀ e : ℕ, ∀ l ∈ lifts[e]?, TrueLift r m n count i (c + e) l (x e) (b e)) →
  2 ^ c * binary r m n count lifts i = 2 ^ c * (Tables.number ((List.range w).map b) : ℕ) ∧
  ∀ sign y s M, TrueLift r m n count i c sign y s → (∀ e, b e = MoulinCores.Circuits.bitAt M e + s) →
    2 ^ c * Batch.signed r m n count (lifts ++ [sign]) i = 2 ^ c *
      ((Tables.number ((List.range w).map fun e => MoulinCores.Circuits.bitAt M e + s) - (2 ^ w - 1) * s.val : ℤ) : GR m n)

end Refine.Frazil.Honest
