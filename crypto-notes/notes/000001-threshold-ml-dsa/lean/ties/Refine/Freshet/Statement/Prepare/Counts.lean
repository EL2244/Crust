import Refine.Freshet.Statement.Prepare.Unnamed
/-!
# The counts of rows and sums, from 2f + 1 honest replies

Unnamed takes the numbers of true and false rows and sums as premises. Here they follow, in the specification, if a list of at most f
parties holds the corrupt ones, each other party does its part or sends nothing, and 2f + 1 do their part. A party does its part if its
run meets the premises of Stays so far and it replies. These premises stay.
* The duties of host and links (Blame), and Hears, Shows and Bares, which speak of the bytes of corrupt parties too: digests of parcels and
  roots bind, and Decaps agrees under the key of a party that complains. So a party that follows the protocol can fall outside (Framed).
* One family of rows of degree f holds the low points of all parties that do their part.
* The honest senders hold the high points that an honest dealer dealt them (Hold). A party gets them if it takes the true parcel first
  and ML-KEM gives it the dealer's secret (Gets). That no other parcel passes under the dealer's front is the binding of the digest.
* The weighted sums part the false rows (Apart). For uniform hidden coins Caught.FoldsMiss bounds a miss by 1/q^2 for each false row,
  so by f/q^2 a round, about 2^-45, 2^-43 and 2^-41 at N = 7, 25 and 100 (computed). No claim carries this chance to a run.
* A run that reaches the plan has met Near, Apart and the count of false sums in round 6.

Limits. The 2f + 1 honest replies are a premise. At N = 3f + 1 with f corrupt parties they are those of all honest parties, so a host
that goes on at N - f replies of rounds 4 to 8 is not covered. One corrupt dealer can stop all replies unless the host leaves it out
(Stalled). No claim says that the preparation ends: that a plan passes is a premise, a corrupt maker can end round 8 with a bad lot,
and the host may leave out an honest dealer. No claim reads a call of the crate, and no chance is bounded.
-/
noncomputable section
namespace Refine.Freshet.Prepare.Counts
open Common Rust Spec Classical Honest Blame Unnamed
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Spec (Vals)
variable (O : Oracles) (g : Group)

/-- The list C of at most f parties holds the corrupt ones. Each other party does its part or sends nothing, and 2f + 1 do their part. -/
def Mostly (C : List ℕ) (replies : List Bytes) (Does : ℕ → Prop) : Prop := C.length ≤ g.s.f ∧
  (∀ l ∈ g.s.parties, l ∉ C → Does l ∨ replies[l - 1]! = []) ∧ 2 * g.s.f < (g.s.parties.filter fun l => l ∉ C ∧ Does l).length
section
variable (C : List ℕ) (y : ℕ → Drawn) (out : ℕ → Deal) (x : ℕ → Dealt) (d : ℕ → ℕ → Vals) (req : Bytes)
/-- Party l drew y l, sent out l and held x l after round 4. Its run met the premises of Stays up to the count k, and it replied in round 6. -/
def SentSpares (k : Counted) (replies : List Bytes) (l : ℕ) : Prop :=
  me (y l) = l ∧ Reached O g (y l) (out l) d (.counted (x l) req k) ∧ ∃ s, Sends O g (x l) req replies s
/-- Its run met these premises up to the plan p, and it replied in round 8. -/
def SentKeys (p : Planned) (plan : Bytes) (replies : List Bytes) (l : ℕ) : Prop :=
  me (y l) = l ∧ Reached O g (y l) (out l) d (.planned (x l) req p plan) ∧ Answers O g (x l) req plan replies
/-- The senders outside C hold the high points that dealer i dealt them. -/
def Hold (j : Judging) (i : ℕ) : Prop := ∀ l ∈ j.senders, l ∉ C → (x l).held.high[i - 1]! = (y i).dealing.highAt g i l
/-- The false sums for dealer i come from C, more than 2f senders give true ones, and i serves in each plan that its run reaches from j. -/
def Serves (replies : List Bytes) (j : Judging) (i : ℕ) : Prop :=
  falseSums O g (y i) j ⊆ C ∧ (falseSums O g (y i) j).length + 2 * g.s.f < j.senders.length ∧
    ∀ j' es s p, Reached O g (y i) (out i) d (.judging (x i) req replies j j' es) → j'.plan O g es s = .ok p → i ∈ p.1.plan.passing
variable (replies : List Bytes) (seed : Bytes)
/-- **Round 6.** The false rows come from C, 2f + 1 rows are true, and the call passes. Let i be outside C, with Hold if it was counted. A
counted i serves. If the sums part the false rows, the premise Sifts holds for i. If its run reached the count, spares and examine do not
name i, and the run goes on, so that Stays covers the showings. -/
def Sixth (k : Counted) : Prop := let ρ := sixth O k replies seed (spareRow g d k)
  ρ.liars g ⊆ C ∧ ρ.Near g ∧ ∃ j, k.spares O g replies seed = .ok j ∧ ∀ i ∈ g.s.parties, i ∉ C → me (y i) = i →
    (i ∈ k.dealers → Hold g C y x j i) → (i ∈ k.dealers → Serves O g C y out x d req replies j i) ∧
      (ρ.Apart g → Sifts O g (y i) d (x i) req k replies seed j ∧
        (Reached O g (y i) (out i) d (.counted (x i) req k) → i ∉ j.named (results O g j) ∧
          Reached O g (y i) (out i) d (.judging (x i) req replies j j (results O g j))))
/-- **Round 8.** The same for the rows. If the sums part the false rows, the premise Unlocks holds for each i outside C, and i is not named
if its run reached the plan. The call passes and names the false senders if this holds for each maker of keys. The plan draws the f + 1
makers by a shuffle, so where f corrupt dealers pass, all makers are honest only with chance 0.29, 0.012 and 2^-25 at 7, 25 and 100
parties (computed). -/
def Eighth (p : Planned) (plan : Bytes) : Prop := let ρ := eighth O p replies seed (keyRow g d p)
  ρ.liars g ⊆ C ∧ ρ.Near g ∧ (∀ i ∈ g.s.parties, i ∉ C → me (y i) = i → ρ.Apart g → Unlocks O g (y i) d (x i) req p plan replies seed ∧
    (Reached O g (y i) (out i) d (.planned (x i) req p plan) → i ∉ (Stage.opened (p.open O g replies seed)).names)) ∧
  (ρ.Apart g → (∀ i ∈ p.plan.makers, i ∈ g.s.parties ∧ i ∉ C ∧ me (y i) = i ∧ Reached O g (y i) (out i) d (.planned (x i) req p plan)) →
    ∃ t, p.open O g replies seed = .ok t ∧ ρ.liars g ⊆ t.planned.counted.dealt.named)
end

/-- **False rows and false sums come from corrupt parties.** -/
def Counts : Prop := ∀ O g, g.s.Ok → Lengths O.toRange → ∀ C y out x d req replies seed,
  (∀ k, Mostly g C replies (SentSpares O g y out x d req k replies) → Sixth O g C y out x d req replies seed k) ∧
  ∀ p plan, Mostly g C replies (SentKeys O g y out x d req p plan replies) → Eighth O g C y out x d req replies seed p plan
/-- **A true parcel gives the true points.** A dealer y and a party y' follow the protocol beside c. If y' has no verdict on y yet, takes
the true parcel under the front that c holds, and Decaps gives it the dealer's secret, then it finds y good and holds the points that y
dealt. Each later take keeps the points of a dealer that is good. A party holds its own high points. -/
def Gets : Prop := ∀ O g, g.s.Ok → Lengths O.toRange → ∀ c y' out' x', Facing O g y' out' c x' → let l := me y'
  (∀ y out x, Facing O g y out c x → let i := me y; i ≠ l → c.fronts[i - 1]! ≠ [] → x'.verdicts[i - 1]! = 1 →
    O.decaps x'.seeds[i - 1]! y.keys.ciphertexts[l - 1]! = y.keys.secrets[l - 1]! →
    ∃ z, x'.take O g i c.fronts[i - 1]! out.parcels[l - 1]! = .ok (0, z) ∧ z.verdicts[i - 1]! = 0 ∧
      z.held.low[i - 1]! = y.dealing.lowAt g i l ∧ z.held.high[i - 1]! = y.dealing.highAt g i l) ∧
  (∀ i ∈ g.s.parties, x'.verdicts[i - 1]! = 0 → ∀ j front pc v z, x'.take O g j front pc = .ok (v, z) →
    z.verdicts[i - 1]! = 0 ∧ z.held.low[i - 1]! = x'.held.low[i - 1]! ∧ z.held.high[i - 1]! = x'.held.high[i - 1]!) ∧
  x'.held.high[l - 1]! = y'.dealing.highAt g l l
/-- **The premises of Gets can be met**, on cSHAKE256 under labels, some matrix (zero in the proof) and the stand-ins of HonestLive, with
seven parties. -/
def GetsLive : Prop := ∃ O g c y' out' x' y out x, Hashed [] O ∧ g.s = ⟨7⟩ ∧ Lengths O.toRange ∧ Facing O g y' out' c x' ∧
  Facing O g y out c x ∧ me y ≠ me y' ∧ c.fronts[me y - 1]! ≠ [] ∧ x'.verdicts[me y - 1]! = 1 ∧
    O.decaps x'.seeds[me y - 1]! y.keys.ciphertexts[me y' - 1]! = y.keys.secrets[me y' - 1]!
/-- **One run meets the premises**, on 64-bit words, the standards' hashes and the stand-ins of HonestLive, with seven parties, the crate's counts of
spare lots, seeds of 64 bytes and the corrupt parties 6 and 7. The five honest parties are the counted dealers, so no corrupt dealer is
counted. Party 6 gives a false row and a false sum in round 6, and a false row in round 8, where it is named already. The host plans with
no showing. -/
def CountsLive : Prop := Wide → ∃ X O grp g y out x d req k r₆ s₆ j s₇ p plan r₈ s₈, Hashed [] O ∧ Made X O 7#usize grp g ∧
  k.dealt.shape = ⟨[1], 0, 1, 1, 48, 15, 0⟩ ∧ (∀ s ∈ [s₆, s₇, s₈], s.length = 64) ∧ [s₆, s₇, s₈].Nodup ∧ k.dealers = [1, 2, 3, 4, 5] ∧
  Mostly g [6, 7] r₆ (SentSpares O g y out x d req k r₆) ∧ (let ρ := sixth O k r₆ s₆ (spareRow g d k); ρ.Apart g ∧ ρ.liars g = [6]) ∧
  k.spares O g r₆ s₆ = .ok j ∧
  (∀ i ∈ k.dealers, Hold g [6, 7] y x j i ∧ Reached O g (y i) (out i) d (.judging (x i) req r₆ j j (results O g j))) ∧
  falseSums O g (y 1) j = [6] ∧ j.plan O g (results O g j) s₇ = .ok (p, plan) ∧ Mostly g [6, 7] r₈ (SentKeys O g y out x d req p plan r₈) ∧
  let ρ := eighth O p r₈ s₈ (keyRow g d p); ρ.Apart g ∧ ρ.liars g = [6]
/-- **Control: a dealer that gives no parcels must be left out.** On cSHAKE256 under labels, some matrix (zero in the proof) and the same
stand-ins, the host counts dealer 6, from which
the five honest parties hold no points. Their runs reach the count, and none of them can reply in round 6. -/
def Stalled : Prop := ∃ O g, ∃ (y : ℕ → Drawn) (out : ℕ → Deal) (x : ℕ → Dealt), ∃ d req k, Hashed [] O ∧ g.s = ⟨7⟩ ∧ Lengths O.toRange ∧ k.dealers = [1, 2, 3, 4, 5, 6] ∧
  ∀ l ∈ [1, 2, 3, 4, 5], me (y l) = l ∧ (x l).held.low[5]! = [] ∧ Reached O g (y l) (out l) d (.counted (x l) req k) ∧
    ∀ replies s, ¬ Sends O g (x l) req replies s
/-- **A false complaint on an honest dealer**, on chosen outside calls. Of seven parties, party 6 complains of party 1 with the seed of
its listed key and the true parcel. The premises of Hears, Judged.lies and Judged.stays hold, judge names party 6 alone, and the dealer
stays. The calls of the proof bind nothing, so this shows that the premises agree with one another, and nothing on real hashes. -/
def FalseComplaint : Prop := ∃ O g y out d c x seed pc, g.s = ⟨7⟩ ∧ Lengths O.toRange ∧ me y = 1 ∧
  Reached O g y out d (.checking c x) ∧ c.shape = ⟨[1], 0, 1, 1, 48, 15, 0⟩ ∧ c.named = [] ∧ c.Joined 6 ∧ c.fronts[0]! = out.front ∧
  out.front ≠ [] ∧ (∀ i, (seed i).length = 64 ∧ (pc i).length = c.shape.parcelLen g i 6) ∧
  keyDig O (O.kemKey (seed 1)) = y.keys.digests[5]! ∧ pc 1 = out.parcels[5]! ∧ Named O out.front 6 y.keys.digests[5]! (pc 1) ∧
  ¬ c.Convicts O g 1 6 (seed 1) (pc 1) ∧ let b := reply g [2, 0, 0, 0, 0, 0, 0] seed pc
  (∀ s p, s ++ p <:+: b → let key := keyDig O (O.kemKey s); key = y.keys.digests[5]! → Named O out.front 6 key p →
    p = out.parcels[5]! ∧ O.decaps s y.keys.ciphertexts[5]! = y.keys.secrets[5]!) ∧ Hears O g y out c x 6 b ∧
  let z := c.judge O g 6 b; z.named = [6] ∧ z.fronts = c.fronts ∧ Reached O g y out d (.checking z x)
/-- **Control: Hears is needed**, on chosen outside calls. Party 1 follows the protocol. Party 6 complains of it with the seed of its listed
key, under which Decaps agrees, and with another parcel that has the named digest, and judge names party 1. No control is on Decaps. -/
def Framed : Prop := ∃ O g y out c x seed pc, g.s = ⟨7⟩ ∧ Lengths O.toRange ∧ me y = 1 ∧ Facing O g y out c x ∧ c.named = [] ∧
  keyDig O (O.kemKey (seed 1)) = y.keys.digests[5]! ∧ O.decaps (seed 1) y.keys.ciphertexts[5]! = y.keys.secrets[5]! ∧
  pc 1 ≠ out.parcels[5]! ∧ Named O out.front 6 y.keys.digests[5]! (pc 1) ∧
  let b := reply g [2, 0, 0, 0, 0, 0, 0] seed pc; let z := c.judge O g 6 b
  ¬ Hears O g y out c x 6 b ∧ z.named = [1] ∧ Facing O g y out z x ∧ ∀ d, ¬ Reached O g y out d (.checking z x)

end Refine.Freshet.Prepare.Counts
