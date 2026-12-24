import Refine.Frazil.Statement.MadeShared
import Refine.Frazil.Statement.Round
/-! # Before and after an honest list

On the specification alone. Honest batches that the signers still hold as stocked (Kept) give Holds at one position. Kept, Sound and the
sharing of the key do not follow, and no claim ties s₁ to t, the cell that is read to the nonce, or the gap of Assembles to w*. The
signature follows from a short response and a small gap, for a group that fits and where SampleInBall ends within 256 bytes. -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Desk Holder
open Common (Bytes Vec)
open Fips204 (ml65 real ofVec R)
open Refine.Mldsa (used)

/-- **A new list** has the view that Begins asks for if the profile has no (I) and the index does not go first, and Fit.Lists reads its entry. -/
def Resumes : Prop := ∀ g (b : Board) S μ out b', b.task = some (S, μ) → Suits b.schedule → b.resume g = (.ok (.list out), b') →
  ∃ coin positions digests, let d := withForm g.profile (listDigest g S μ coin digests) b.index
    b'.run = some ⟨coin, positions, d, d, [], [], [], 0, 0, 0, b.index, []⟩ ∧ 0 < positions.length ∧ positions.length ≤ 16 ∧ b'.task = b.task ∧
    b'.schedule = b.schedule ∧ b'.batches = b.batches ∧ (∀ j ∈ members S, b'.owed[j]! = unpaid g.profile b.owed[j]!) ∧
    out = (rising S).map (paid g.profile b.owed[·]! ++ formEntry b.index (listEntry g.profile S coin positions)) ∧
    List.Forall₂ (fun x y => y.2 = x.2 ∧ ∃ h ∈ b.kept x.1, h.d = y.1) positions digests ∧ coin ∈ b.coins ∧
    ∀ x ∈ positions, x.1 ∈ b.attempts ∧ if Three g.profile then x.2 ∈ b.kits else x.2 = x.1

/-- **Commit at all holders.** The coordinator takes the messages of holders that have passed one batch. For attempt a it keeps the sums of
the terms that Commits and Shown describe and, in two rounds, the parts that Walks and Supplies ask for. -/
def Gathers : Prop := ∀ aes g (b : Board) (s : ℕ → list.Signer) (made : ℕ → items.Made) (fresh : ℕ → Bytes)
    (y : ℕ → Bytes × List (List Bytes)) γ o, let p := g.profile; let n := p.n.val
  let layer j := layerKeys (s j).keys (bytes g.kid.val)
  let G j : Garbling := ⟨(s j).share, layer j, ofBatch aes (seedKeys (s j)) (bytes (made j).rid.val), made j, fresh j⟩
  Listed p → New b γ → (∀ j < n, (s j).share.group = g ∧ (s j).share.me.val = j ∧ (s j).keys.«seal» = none ∧ FitMade p j (made j) ∧ (made j).order = o ∧
    bytes (made j).digest.val = γ ∧ (∀ l < n, (layer j)[l]! = (layer l)[j]!) ∧ committed aes (s j) (made j) (fresh j) = some (y j)) →
  ∃ out b', b.committed g γ o ((List.range n).map (y · |>.1)) = (.ok out, b') ∧ ∀ a < o.attempts.val, ∃ h ∈ b'.kept (γ, a),
    (∃ (x : ℕ → items.Nonce) (heads : ℕ → Heads) (u : ℕ → Bytes × Heads), addParts g a ((List.range n).map (u · |>.1)) = .ok (h.e, h.w) ∧
      ∀ j < n, (made j).nonces.val[a]? = some (x j) ∧ (∀ l < n, heads j l = heads l j) ∧ attemptMessage (s j).share
        (commitTape (s j).share (layer j) γ) (x j) a ((x j).seed.elim (freshSeed (s j).share "frazil/noise" (fresh j) γ a) (bytes ·.val)) (heads j) = some (u j)) ∧
    if Three p then h.tables = none
    else ∃ parts T, keepParts p o.turn.val a parts = .ok T ∧ h.tables = some T ∧ ∀ j < n, (G j).sent a = parts[j]?

/-- The memory holds attempt y of a batch as Commit stocked it, with the commitment w. Took and Fit.Commitments give the values, Final keeps
them, and Rules keeps a listed attempt held. No claim joins these. -/
def Kept (p : profile.Profile) (m : Store) (made : items.Made) (keys : List (List Bytes)) (y : ℕ) (w : _root_.Moulin.Digits) : Prop :=
  ∃ h, Stocked p made keys h ∧ ∃ a : stock.Ready, h.attempts.val[y]? = some (some a) ∧ ∃ a' ∈ m.attempt (bytes made.digest.val, y),
    a'.1 = { a with w := a'.1.w, d := a'.1.d, mark := a'.1.mark } ∧ a'.2.turn = h.turn ∧ a'.2.steps = h.steps ∧ IsDigits a'.1.w.val w
/-- **Honest batches supply the items of one position,** if the signers have kept them. Its attempt y comes from the batch made, and its kit z from the batch made', which is the same in two
rounds. The verdict bits β and, in three rounds, g₀Γ are shared (MadeShared and KeyHeld), and in two rounds the coordinator keeps the parts
that all holders sent. -/
def Supplies : Prop := ∀ (x : Scene) (m : ℕ → Store) i rid o L shown B made rid' o' L' shown' B' made' γ y γ' z (held : Held) (β : ℕ → Bool)
    (fresh : ℕ → Bytes), let p := x.p; let k j := (x.s j).keys
  let G j : Garbling := ⟨(x.s j).share, layerKeys (k j) (bytes x.g.kid.val), ofBatch x.aes (k j) rid, made j, fresh j⟩
  AllMade x.aes p x.all k rid o L shown B made → AllMade x.aes p x.all k rid' o' L' shown' B' made' → x.S < 2 ^ p.n.val →
  x.positions[i]! = ((γ, y), (γ', z)) → y < o.attempts.val → z < madeKits p o' →
  (∀ j < p.n.val, FitMade p j (made j) ∧ FitMade p j (made' j) ∧ bytes (made j).digest.val = γ ∧ bytes (made' j).rid.val = rid') →
  (∀ j ∈ members x.S, Kept p (m j) (made j) (G j).keys y held.w) →
  (∀ c < cells p, Shares (pointE (deg p)) (slotK p (z % p.slots.val)) p.f.val (everyone p)
    (fun j => inE (deg p) (((made' j).kits.val[z]?.map (nats ·.bits.val)).getD [])[c]!) (β c).toNat) →
  (if Three p then held.tables = none ∧ (∀ j ∈ members x.S, ∃ t ∈ (m j).kit (γ', z), (made' j).kits.val[z]? = some t.1.1 ∧ t.2.rid = (made' j).rid) ∧
      ∀ c < 128, ∃ v, SharesN Large.pointP 0 p.f.val x.S (fun j => (nats (x.s j).share.gamma.val)[c]!) v
    else made' = made ∧ z = y ∧ ∃ parts T, keepParts p o.turn.val y parts = .ok T ∧ held.tables = some T ∧
      ∀ j < p.n.val, (x.s j).share.group = x.g ∧ (x.s j).share.me.val = j ∧ (G j).sent y = parts[j]?) →
  ∃ v : Shared, v.held = held ∧ v.bit = β ∧ (∀ l, v.μ l = mu (ofBatch x.aes x.all rid) p y l) ∧ { x with shared := fun _ => v }.Holds m i

/-- **The signature.** For a group that fits and after a pick, Verify accepts all that Assemble gives. For such a group, and where SampleInBall ends
within 256 bytes, Assemble succeeds if the response is short and the gap e between
A z - c t₁ 2^13 and the cells of w₁ lies in (-2γ₂, 2γ₂] in all places, and in (-γ₂, γ₂] in all but ω. Where SampleInBall of FIPS 204 ends within 256 bytes, it gives the
challenge of the pick. -/
def Assembles : Prop := ∀ g μ w s y z, FitGroup g → chosen (matrix g) μ w s = some y →
  let v := ofVec (z + y.shift); let w₁ : Vector R 6 := ofVec fun i => ((y.w₁ i).val : ℤ)
  signature g μ z y = Fips204.assemble ml65 real used (bytes g.pk.val) y.pick.ct v w₁ ∧
  ∀ (e : Vector R 6), ∀ c ∈ Fips204.sampleInBall ml65 real used y.pick.ct, y.pick.c = c.get ∧ (Fips204.norm (Fips204.centre v) < ml65.gamma1 - ml65.beta →
    Fips204.approximation ml65 (hat g) (Fips204.centre v) c ((tOf g).map (·.map fun r => (Fips204.power2Round r).1)) =
      Fips204.add (Fips204.modq (w₁.map (·.map (· * (2 * ml65.gamma2))))) (Fips204.modq e) →
    Fips204.Within (-(2 * ml65.gamma2)) (2 * ml65.gamma2) e →
    (Finset.univ.filter fun x : Fin 6 × Fin 256 => ¬ (-ml65.gamma2 < e[x.1][x.2] ∧ e[x.1][x.2] ≤ ml65.gamma2)).card ≤ ml65.omega →
    (signature g μ z y).isSome)

end Refine.Frazil.Honest
