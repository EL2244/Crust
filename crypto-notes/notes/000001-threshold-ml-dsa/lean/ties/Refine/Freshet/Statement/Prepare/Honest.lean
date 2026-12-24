import Refine.Freshet.Statement.Prepare.Claims
import Refine.RangeKeys.Statement.Game
/-!
# An honest preparation

The parties of a set S and the coordinator follow the protocol, and each step reads the bytes that the steps before it gave. The
other parties are silent from the start. This file states the run on the specification, Ends states how it ends, and Played states it
on the translated calls. There is one schedule: all parties of S reply in each round, and dealings and verdicts arrive in rising order.
So no complaint is heard and no showing is asked for. Parties that fail or lie later are not covered. The run has conditions on ML-DSA
and ML-KEM, and no claim bounds the chance that they fail.
-/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical
open Refine.RangeKeys (A32 A64)
open Refine.RangeKeys.Spec (Fault)

/-- The parties that take part, the shape, the lasting secrets, the fresh seeds by party and round (party 0 is the coordinator), the
salt, what the identity key of a party gives on a body, the number of shifts in units of 512, and the number of vouches on the card. -/
structure Inputs where
  (S : List ℕ) (sh : prepare.shape.Shape) (lasting : ℕ → A32) (seed : ℕ → ℕ → A64) (salt : A32) (sign : ℕ → Bytes → Bytes)
  (shifts : U16) (count : Usize)
/-- What a run leaves: the draws, the verdicts, the states after round 6, the test on spares, the table, the holdings and the card. -/
structure Ended where
  (drawn : ℕ → Drawn) (verdicts : ℕ → Bytes) (spared : ℕ → Spared) (judging : Judging) (examined : List Examined)
  (tabling : Tabling) (table : Table) (done : ℕ → Finished) (card : Bytes)
variable (O : Oracles) (g : Group) (u : Inputs)
/-- T parties or more of 4 to 128 take part, the shape fits, the shifts are at most 16 times 512, and the card has more than f vouches and no more vouches than parties that take part. -/
structure Fair : Prop where
  (ok : g.s.Ok) (rising : g.s.Rising u.S) (quorum : g.s.t ≤ u.S.length) (fits : (shapeOf u.sh).Fits g) (shifts : u.shifts.val ≤ 16)
  (count : g.s.f < u.count.val ∧ u.count.val ≤ u.S.length)
/-- The calls meet Lengths, ML-KEM takes the keys that it makes (none is blank), Verify takes each signature under a one-time key and refuses an empty
signature, and ExpandA ends on the seed of the group within the bound of the crate mldsa. The hashes, the matrix and the score are any functions. -/
structure Lawful : Prop where
  lengths : Refine.RangeKeys.Code.Lengths O.toRange
  kem : ∀ s r, O.kemValid (O.kemKey s) = true ∧ (O.encaps (O.kemKey s) r).isSome
  once : ∀ s, ∀ k ∈ O.keygen 87 s, ∀ m r, ∀ σ ∈ O.sign 87 k.2 m r, O.verify 87 k.1 m σ = true
  empty : ∀ k m, O.verify 65 k m [] = false
  seed : (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn g.a.1)).isSome

/-- One string for each party, empty for those outside S. -/
def among (x : ℕ → Bytes) : List Bytes := g.s.parties.map fun l => if l ∈ u.S then x l else []
/-- The step of each party of S passes, and the values meet k. -/
def All {α : Type} (r : ℕ → Except Spec.Abort α) (k : (ℕ → α) → Prop) : Prop := ∃ x, (∀ l ∈ u.S, r l = .ok (x l)) ∧ k x
/-- The same for a step of the coordinator. -/
def One {α ε : Type} (r : Except ε α) (k : α → Prop) : Prop := ∃ x, r = .ok x ∧ k x
/-- The signature of each party of S on its body has 3,309 bytes and verifies under its listed key. -/
def Signs (body : ℕ → Bytes) : Prop := ∀ l ∈ u.S, (u.sign l (body l)).length = 3309 ∧ g.m.Signed O l (body l) (u.sign l (body l))
/-- The run. Given joins a condition to the rest of the run: KeyGen and Sign of one-time keys end within their bounds, the identity
signatures verify, and Decaps gives each receiver the secret of its dealer. The parties' values after round k are xₖ. -/
def Ran [Lock] (given : Prop → Prop → Prop) (last : Ended → Prop) : Prop :=
  let sh := shapeOf u.sh; let seed l k := bytes (u.seed l k).val; let lasting l := bytes (u.lasting l).val
  let ends {α : Type} (r : ℕ → Except Spec.Abort α) (k : (ℕ → α) → Prop) := given (∀ l ∈ u.S, r l ≠ .error .Signature) (All u r k)
  -- Rounds 1 and 2: lives and joins
  ends (fun l => hello O g l (seed l 1) (lasting l)) fun x₁ => let ls := lives g (among g u fun l => (x₁ l).2)
  All u (fun l => (x₁ l).1.join O g sh ls (seed l 2) (lasting l)) fun x₂ => given (Signs O g u fun l => (x₂ l).2.2) <|
  One (Checking.new O g sh ls (among g u fun l => (x₂ l).2.1 ++ u.sign l (x₂ l).2.2)) fun c₂ =>
  -- Round 3: dealings
  All u (fun l => (x₂ l).1.draw O g c₂.2[l - 1]! (seed l 3) (lasting l)) fun d => ends (fun l => (d l).«seal» O g) fun x₃ =>
  given (∀ i ∈ u.S, ∀ l ∈ u.S, l ≠ i → O.decaps (x₂ l).1.seeds[i - 1]! (d i).keys.ciphertexts[l - 1]! = (d i).keys.secrets[l - 1]!) <|
  let c₃ := u.S.foldl (fun c i => (c.take O g i (x₃ i).2.front (x₃ i).2.back).2) c₂.1; let parcel i l := (x₃ i).2.parcels[l - 1]!
  (∀ i ∈ u.S, ∀ l ∈ u.S, l ≠ i → c₃.Fits O g i l (parcel i l)) ∧
  -- Rounds 4 and 5: verdicts, and echoes of the counted dealers
  All u (fun l => Dealt.check <$> u.S.foldlM (fun x i => Prod.snd <$> x.take O g i c₃.fronts[i - 1]! (parcel i l)) (x₃ l).1) fun x₄ =>
  One ((u.S.foldl (fun c l => c.judge O g l (x₄ l).2) c₃).count O g (bytes u.salt.val)) fun c₅ =>
  All u (fun l => (x₄ l).1.echo O g c₅.2) fun x₅ =>
  -- Round 6: spares and columns
  All u (fun l => (x₅ l).1.spares O g (relay g (among g u fun i => (x₅ i).2))[l - 1]!) fun x₆ =>
  One (c₅.1.spares O g (among g u fun l => (x₆ l).2.1) (seed 0 6)) fun j =>
  let es := (List.range c₅.1.dealers.length).map (j.examine O g)
  -- Rounds 7 and 8: the plan, its echoes and the openings
  One (j.plan O g es (seed 0 7)) fun p => All u (fun l => (x₆ l).1.echo O g p.2) fun x₇ =>
  All u (fun l => (x₇ l).1.open O g (relay g (among g u fun i => (x₇ i).2))[l - 1]!) fun x₈ =>
  One (p.1.open O g (among g u fun l => (x₈ l).2) (seed 0 8)) fun t =>
  -- Round 9: the table, the vouches and the card
  One (t.close O g ((List.range (t.nonces g)).map (t.entry O g · u.shifts.val))) fun T =>
  All u (fun l => (x₈ l).1.vouch O g T.2 (among g u fun i => (x₆ i).2.2[l - 1]!) (seed l 9) (lasting l)) fun y =>
  given (Signs O g u fun l => (y l).body) <| One (card O g T.1 (among g u fun l => u.sign l (y l).body) u.count.val) fun k =>
  last ⟨d, fun l => (x₄ l).2, fun l => (x₆ l).1, j, es, t, T.1, y, k⟩
/-- **Control.** With fewer than T parties, no run that meets its conditions ends. -/
def NeedsQuorum : Prop := ∀ [Lock] O g u last, Ran O g u (· ∧ ·) last → g.s.t ≤ u.S.length

end Refine.Freshet.Prepare.Honest
