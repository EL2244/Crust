import RimeWider.Statement
import Refine.RimeWider.Statement.Named
/-! # What the shares, rests and masks add up to

These claims are on the functions of the specification alone. Modelled joins three definitions to RimeWider at the eight
rows with all holder sets, and Widths puts the numbers of the five rows that draw no family into the premises of its lemmas on
widths. No bound of that model is carried to the code. -/
noncomputable section
namespace Refine.RimeWider
open Classical Finset Common
open Rust (le)
open AllLive (V₀ wt shift Filter coef)
open _root_.RimeWider (PieceSet Splits Sets RampWidths sumPrecision largestCount)

/-- Rows that draw no family have sets of their sizes, whatever the hashes. -/
def Plain : Prop := ∀ φ, ∀ ρ ∈ rows, ρ.family = 0 → (∀ count, ρ.estimates = .family count → count = 0) → Fills φ ρ
/-- The sum of the pieces p over all places. -/
def Row.total (ρ : Row) (φ : Fns) (p : ℕ → Pair) : Pair := ∑ m ∈ range (ρ.holders φ).length, p m
/-- The scaled shares of a signer set add up to L times the sum of all pieces. -/
def Adds : Prop := ∀ φ, ∀ ρ ∈ rows, Fills φ ρ → ∀ S, ρ.Quorum S → ∀ p, ∑ i ∈ S, share φ ρ p i S = (ρ.L : ℤ) • ρ.total φ p
/-- A signer whose pieces and noises are those of a whole key has the rest of that key. -/
def Local : Prop := ∀ φ (a : Signer) p ζ S, (∀ m ∈ a.g.ρ.held φ a.i, a.piece m = p m) → (∀ n ∈ a.g.ρ.own φ a.i, a.noise n = ζ n) →
  a.share φ S = share φ a.g.ρ p a.i S ∧ a.rest φ S = rest φ a.g.ρ p a.i S ζ
/-- Lemmas 2 and 4 at all rows, the drawn family of holder sets among them: the rests of the signers outside any set C, less L times
the pieces that C misses, are fixed by all estimates, those of groups that miss C among them, and by the pieces that a party of C
holds. -/
def Rests : Prop := ∀ φ, ∀ ρ ∈ rows, Fills φ ρ → ∀ S, ρ.Quorum S → ∀ (C : Parties) (p p' ζ ζ' : ℕ → Pair),
  let missed := (range (ρ.holders φ).length).filter (Disjoint (ρ.holders φ)[·]! C)
  (∀ m ∉ missed, p m = p' m) → estimate φ ρ p ζ = estimate φ ρ p' ζ' →
  ∑ i ∈ S \ C, rest φ ρ p i S ζ - (ρ.L : ℤ) • ∑ m ∈ missed, p m = ∑ i ∈ S \ C, rest φ ρ p' i S ζ' - (ρ.L : ℤ) • ∑ m ∈ missed, p' m

/-- A set of the model, with its parties numbered from 1. -/
def numbered {N : ℕ} (U : Finset (Fin N)) : Parties := U.image (·.val + 1)
/-- The even split of a piece among its holders in S. -/
def evenly {N T : ℕ} (S : Finset (Fin N)) (U : PieceSet N T) (x : ℚ) (_ : Fin N) : ℚ := x / #(S \ U.1)
/-- With all holder sets, each coefficient of the estimates, shares and rests is that of the model, which names a piece by the
parties that do not hold it. The split is the even one, and the rest subtracts cut, a function of the estimates. The ramp row with
30,000 drawn holder sets lies outside. -/
def Modelled : Prop := ∀ φ, ∀ ρ ∈ rows, ρ.family = 0 → ∀ (p ζ : ℕ → Pair) (c : ℕ),
  let s (U : PieceSet ρ.N ρ.T) : ℤ := coef (p ((ρ.holders φ).idxOf (numbered U.1ᶜ))) c
  (∀ n G, (ρ.groups φ)[n]? = some (numbered G) →
    coef (estimate φ ρ p ζ n) c = _root_.RimeWider.estimate s (coef (ζ n) c) G) ∧
  ∀ S : Finset (Fin ρ.N), #S = ρ.T → Splits (T := ρ.T) S (evenly S) ∧ ∀ i ∈ S,
    (coef (share φ ρ p (i.val + 1) (numbered S)) c : ℚ) / ρ.L = RimeWider.shareOf (evenly S) (s ·) i ∧
    (coef (rest φ ρ p (i.val + 1) (numbered S) ζ) c : ℚ) / ρ.L = _root_.RimeWider.rest (evenly S)
      (fun j e => (coef (cut φ ρ (j.val + 1) (numbered S) e) c : ℚ) / ρ.L) (s ·) (estimate φ ρ p ζ) i
/-- A variance of the row in units of w², where a step of the grid is 2^-grid. -/
def Row.units (ρ : Row) (v : ℕ × ℕ) (w : ℝ) : ℝ := v.1 / (v.2 * 4 ^ ρ.grid * w ^ 2)
/-- In both parts, the four ramp rows with all holder sets meet the setting of Lemma 3 against f corrupt parties with a precision of
at most 1, and the row 3 of 10 with all groups meets the premise of Lemma 1. Lemmas and widths are those of proofs/rime-wider.md. -/
def Widths : Prop := ∀ ρ ∈ nine, ρ.family = 0 →
  (ρ.form = 1 → ∀ x ∈ [(ρ.piece.1, ρ.noise.1, (7.04 : ℝ)), (ρ.piece.2, ρ.noise.2, 1.403)],
    let v := ρ.units x.1 x.2.2; let σ (_ : ℕ) := √(ρ.units x.2.1 x.2.2)
    RampWidths (ρ.N - ρ.f) ρ.g v σ {ρ.s} ∧ sumPrecision (ρ.N - ρ.f) ρ.g v σ {ρ.s} ≤ 1) ∧
  (ρ.estimates = .family 0 → ∀ x ∈ [(ρ.piece.1, ρ.noise.1, (7.2 : ℝ)), (ρ.piece.2, ρ.noise.2, 1.475)],
    1 / ρ.units x.1 x.2.2 + largestCount ρ.N ρ.T (fun G : Sets ρ.N ρ.s => G.1) / ρ.units x.2.1 x.2.2 ≤ 1)
/-- At the rows with a family of groups, the sampler gives pieces within 2^9 and noises within 2^13. -/
def Bounded : Prop := ∀ ρ ∈ nine, ρ.form = 2 → ∀ x c,
  (∀ y ∈ sample ρ.piece x, |coef y c| ≤ 2 ^ 9) ∧ ∀ y ∈ sample ρ.noise x, |coef y c| ≤ 2 ^ 13
/-- With a family of groups, 64 bits hold each mean whole if the weights have size at most 2^25, that is 2 in units of 1, and pieces
and noises lie within the bounds of Bounded. No claim bounds the weights. -/
def Exact : Prop := ∀ φ, ∀ ρ ∈ rows, ρ.form = 2 → ∀ i m (p ζ : ℕ → Pair), (∀ n, |φ.weights ρ.plain.title i m n| ≤ 2 ^ 25) →
  (∀ m c, |coef (p m) c| ≤ 2 ^ 9) → (∀ n c, |coef (ζ n) c| ≤ 2 ^ 13) →
  mean φ ρ i (estimate φ ρ p ζ) m = ((ρ.own φ i).map fun n => φ.weights ρ.plain.title i m n • estimate φ ρ p ζ n).sum
/-- The challenge of a pick passes the filter and is one of SampleInBall cut at 256 bytes, so it may lack terms. Short asks this. -/
def Picks : Prop := ∀ φ (g : Group) mu w, ∀ p ∈ g.steer φ mu w, (∃ o, p.c = sampleInBall o) ∧ Filter p.c
/-- What the key check on a matched table gives: for each challenge that passes the filter, the shift leaves the reserve V₀ of the
nonce's variance to the pad. -/
def Short : Prop := ∀ (ρ : Row) b d m tab r o, ρ.test = .matched b d m tab → KeyCheck ρ r → Filter (sampleInBall o) →
  let v := shift (sampleInBall o) r; d ^ 2 * wt v v ≤ 32 * b ^ 2 * (ρ.V - V₀) * ρ.D ^ 2
/-- Let the signers of S hold pieces of one key and agree on the keys of their pairs and on the label, and let the record hold the
fraction of the sum σ of all pieces. Then the masks cancel, and the coordinator's sum of the responses less c times the
fraction is the sum of the nonces plus c times the first part of the key, σ >> grid. -/
def Cancels : Prop := ∀ φ (g : Group), g.ρ ∈ rows → Fills φ g.ρ → ∀ S, g.ρ.Quorum S → ∀ p (a : ℕ → Signer) (f : ℕ → Flagged) lb k c,
  let σ := (g.ρ.total φ p).1
  (∀ i ∈ S, (a i).i = i ∧ (f i).S = S ∧ (f i).lb = lb ∧ (f i).x = (g.ρ.D : Fq)⁻¹ • modq (share φ g.ρ p i S).1 ∧
    ∀ j ∈ S, (a i).key j = (a j).key i) →
  g.fraction = (2 ^ g.ρ.grid : Fq)⁻¹ • modq (fun x => σ x % 2 ^ g.ρ.grid) →
  ∑ i ∈ S, (a i).response φ (f i) k c - scale c g.fraction =
    ∑ i ∈ S, modq ((f i).y k).1 + scale c (modq fun x => σ x / 2 ^ g.ρ.grid)
/-- Let all parties make their entries of round 5 on one view, one salt and one matrix, with the pieces p from the seeds that they
deal and with keys of pairs that agree, and let w see these entries and, in round 7, their seeds. Then its record is that of the key
σ >> grid and its fraction, as a dealer would make it from the sum σ of all pieces. -/
def Images : Prop := ∀ φ (w : Run) (u : ℕ → Run) (p : ℕ → Pair), let ρ := w.d.ρ; ρ ∈ rows → Fills φ ρ →
  (∀ i ∈ ρ.parties, (u i).d = w.d ∧ (u i).i = i ∧ (u i).toss φ = w.toss φ ∧ (u i).view φ 4 = w.view φ 4 ∧
    (∀ l ∈ ρ.parties, l ≠ i → (u i).pair l = (u l).pair i) ∧
    (∀ m ∈ ρ.held φ i, ρ.Deals φ i m → piece φ ρ ((u i).seeds m) (w.salt φ) m = some (p m)) ∧
    (∃ u', (u i).fifth φ = .ok (u', w.body φ 5 i)) ∧ w.body φ 7 i = (u i).sd φ) →
  let σ := ρ.total φ p
  w.record φ = record φ w.d.row (w.rho φ) (image (φ.mat (w.rho φ)) (onEach (· / 2 ^ ρ.grid) σ)) (fun x => (coef σ x % 2 ^ ρ.grid).toNat)
    (w.salt φ) (w.d.did φ) (ρ.parties.flatMap fun i => φ.H "opening" [w.opening φ i])
/-- On one view of round 4, the entry that a party makes in round 5 and its seed pass (V5). -/
def Passes : Prop := ∀ φ (w u u' : Run) i, u.d = w.d → u.i = i → u.view φ 4 = w.view φ 4 → u.fifth φ = .ok (u', w.body φ 5 i) →
  w.body φ 7 i = u.sd φ → w.Opens φ i
/-- A group reads back what Record wrote. -/
def ReadsBack : Prop := ∀ φ, ∀ ρ ∈ rows, ∀ rho t phi salt origin digests, rho.length = 32 → salt.length = 64 → origin.length = 64 →
  (∀ x, phi x < 2 ^ ρ.grid) → let g : Group := ⟨ρ, record φ ρ rho t phi salt origin digests⟩
  g.pk = PK.encode ⟨(rho.getD · 0), 0, high t⟩ ∧ g.t0 = low t ∧
    g.fraction = (2 ^ ρ.grid : Fq)⁻¹ • (fun x => (phi x.val : Fq)) ∧ g.salt = salt ∧ g.origin = origin ∧
    (∀ i, g.digest i = Fips204.part digests (64 * (i - 1)) 64) ∧ g.head φ = φ.H "head" [record φ ρ rho t phi salt origin []] ∧
    (digests.length = 64 * ρ.N → φ.whole rho → Group.on φ ρ g.bytes = .ok g ∧ (ρ ∈ nine → Group.read φ g.bytes = .ok g))
/-- A dealer's record is that of the sum of the pieces of its seeds. If ExpandA ends on the seed of the matrix and decapsulation inverts the dealer's one encapsulation to party
i, with a ciphertext of 1,568 bytes, then its parcel loads on the seeds of the pieces that i holds. -/
def Delivers : Prop := ∀ φ, ∀ ρ ∈ rows, ∀ e bytes rec parcels, deal φ ρ e bytes = .ok (rec, parcels) →
  ∃ (seed p : _) (rho digests : Bytes), let g : Group := ⟨ρ, rec⟩; let σ := ρ.total φ p
    (∀ m, (seed m).length = 32) ∧ (∀ m < (ρ.holders φ).length, piece φ ρ (seed m) g.salt m = some (p m)) ∧ rho.length = 32 ∧
    rec = record φ ρ rho (image (φ.mat rho) (onEach (· / 2 ^ ρ.grid) σ)) (fun x => (coef σ x % 2 ^ ρ.grid).toNat) g.salt
      (origin φ e) digests ∧
    ∀ i ∈ ρ.parties, ∀ own, φ.whole rho →
      (let y := φ.enc (e[i - 1]!.drop 2592) (φ.H "deal" [φ.H "deal-key" [bytes, ρ.digest φ, origin φ e], le 1 3, le 8 i] 32)
       y.1.length = 1568 ∧ φ.dec (kemSeed φ own) y.1 = y.2) →
      load φ ρ own i rec e parcels[i - 1]! = assemble φ g i ((ρ.held φ i).flatMap seed)
/-- On a name, a set and digests of their sizes, the request of Reveal has the head of its name. A party that takes it for the same group, context and message answers under the head that the
coordinator waits for, itself waits for the head of the coordinator's next request, and holds the coordinator's set and digests. -/
def Matches : Prop := ∀ φ (a : Signer) (n n' : Front) c ctx msg q, n.nm.length = 16 → n.d.S ⊆ Finset.Icc 1 64 →
  n.d.digests.length = 64 * a.g.ρ.T → n.reveal φ a.g ctx msg = .ok (q, n') →
  head 2 0 n.nm <+: q ∧ ∀ r m, a.onReveal φ (a.reveal φ c · ctx msg) (c, n.nm) q = .ok (.done (r, m)) →
    head 2 a.i n'.ssid <+: m ∧ head 3 0 r.ssid = head 3 0 n'.ssid ∧ r.S = n'.d.S ∧ r.digests = n'.d.digests
/-- The coordinator names a signer only if all values have the heads of this step and session. A run that comes back names nobody,
a party names no signer at Flag, and no coordinator whose own test passed the seeds on its group, set and digests. A round of the relay names a
party only if it is round 7, on entries that it takes. -/
def Naming : Prop := (∀ φ (n : Front) g v j,
    (n.revealed φ g v = .error (.party j) → ∀ i ∈ members n.d.S, head 2 i n.ssid <+: valueOf n.d.S v i) ∧
    (n.flagged φ g v = .error (.party j) → ∀ i ∈ members n.d.S, head 3 i n.ssid <+: valueOf n.d.S v i) ∧
    (n.responded φ g v = .error (.party j) → ∀ i ∈ members n.d.S, head 4 i n.ssid <+: valueOf n.d.S v i) ∧
    ∀ S nm, Front.committed φ g S nm v = .error (.party j) → ∀ i ∈ members S, head 1 i nm <+: valueOf S v i) ∧
  (∀ φ (u : Run) b w, u.onReply φ b = .ok (.back w) → w = .malformed ∨ w = .nobody) ∧
  (∀ φ (a : Signer) r seeds j, a.flag φ r seeds ≠ .error (.party j) ∧ ∀ Λ, a.flagIn φ Λ r seeds ≠ .error (.party j)) ∧
  (∀ φ (a : Signer) (r : Revealed) (d d' : Desk) v seeds, d.revealed φ a.g v = .ok (seeds, d') → r.S = d.S → r.digests = d.digests →
    a.flag φ r seeds ≠ .error .coordinator ∧ ∀ Λ, a.flagIn φ Λ r seeds ≠ .error .coordinator) ∧
  ∀ φ (t : Relay) v j, t.step φ v = .error (.party j) → t.seen.round = 7 ∧ ∀ i ∈ t.d.ρ.parties, t.Takes φ i v[i - 1]!
/-- A reply of the relay passes (V2) at each party that took its earlier replies and whose own entry it holds. -/
def Relays : Prop := ∀ φ (t t' : Relay) v b (u : Run), t.step φ v = .ok (b, t') → u.d = t.d → u.replies = t.replies →
  u.i ∈ u.d.ρ.parties → v[u.i - 1]!.take (u.d.ρ.bodyLen φ u.round u.i) = u.mine → u.tests φ b = .ok ()
/-- A parcel that opens under two records of one row has one seal for both names, and under another seal it names the coordinator. -/
def Sealed : Prop := ∀ φ (g : Group) seed i parcel x, unwrap φ g seed i parcel = .ok x →
  let ss := φ.dec (kemSeed φ seed) (parcel.take 1568)
  (∀ g' x', g'.ρ = g.ρ → unwrap φ g' seed i parcel = .ok x' →
    φ.H "record-tag" [ss, le 2 i, g.gid φ] 32 = φ.H "record-tag" [ss, le 2 i, g'.gid φ] 32) ∧
  ∀ front tag tag', parcel = front ++ tag → tag.length = 32 → tag'.length = 32 → tag' ≠ tag →
    unwrap φ g seed i (front ++ tag') = .error .coordinator
/-- Parties that load from one list of seeds hold pieces and noises of one key, and the two parties of a pair hold one key. -/
def Agree : Prop := ∀ φ (g : Group) (seed : ℕ → Bytes) i a, (∀ m, (seed m).length = 32) →
  assemble φ g i ((g.ρ.held φ i).flatMap seed) = .ok a → a.g = g ∧ a.i = i ∧
    (∀ m ∈ g.ρ.held φ i, piece φ g.ρ (seed m) g.salt m = some (a.piece m)) ∧
    (∀ n ∈ g.ρ.own φ i, noise φ g.ρ seed g.salt n = some (a.noise n)) ∧ ∀ j ≠ i, a.key j = keyOf φ g.ρ seed {i, j}
end Refine.RimeWider
