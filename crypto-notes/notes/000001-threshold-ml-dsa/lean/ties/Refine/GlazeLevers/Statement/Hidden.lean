import Refine.GlazeLevers.Statement.Check
/-! # Verdicts, marks and lengths in the texts of session and Check (section 4 of specs/glaze-lasting-levers.md)

These claims are on one value of a load. The value from before a test, a second load under the same name with an older list, or a call of written with no
write on disk opens a verdict. The moves of Rust bar the first, the new name of each load, which no claim gives, the second, and the host the third.
No claim says that messages and other refusals read no digit or mark, and none joins these texts to the model in Glaze.Samples. -/
noncomputable section
namespace Refine.GlazeLevers
open Classical Finset
open Common (Bytes)
open GlazeLasting (ZQ)
open GlazeLasting.Check (joined)
open GlazeSamples (Loaded dot hashed)
variable [glaze_lasting_levers.Ext]

namespace Session
/-- The message m of partner number k fails the digit test of step 5, on the weights w and the table f of its keys. -/
def Fails (σ : Sess) (l : Loaded) (dg : Bytes) (w : Early) (f : ℕ → ZQ) (m : List ZQ × Bytes × Bytes) (k : ℕ) : Prop := let j := σ.partners[k]!; let p := l.partner j
  hashed dg j σ.pairs.party m.2.1 (((columns σ w f).mapIdx fun x s => s - ((p.digits[x / 2]! : ℤ) : ZQ) * m.1[3 + x % 2]!) ++
    (List.range 3).map fun e => claimed w e σ.keys[k]!.joined σ.weights[σ.others[k]!]! p.keys.joined - p.digit * m.1[e]!) ≠ m.2.2
/-- K4 on the messages m, in each of the three lanes. -/
def Balanced (σ : Sess) (w : Early) (m : List (List ZQ × Bytes × Bytes)) : Prop := ∀ e < 3,
  (m.map (·.1[e]!)).sum + joined w.beta (σ.pads.drop (σ.plan.pads * σ.pairs.place)) e = ∑ r ∈ range σ.plan.rows, (w.chi[e]!)[r]! * (σ.z[r]! : ℤ) - dot w.back[e]! σ.rest
/-- **The early test sets its verdicts and marks just on failure.** It also drops the weights of this test, the tables of keys and the six pads of this test. -/
def Exact : Prop := ∀ σ l dg y i x σ', (testEarly σ l dg y i).run = some (.ok (x, σ')) → ∃ m w, ∃ tables : List (ℕ → ZQ),
  σ.read 5 dg (y.own.getD i []) 5 = .ok m ∧ σ.early = some w ∧ σ.keys.map (·.columns) = tables.map some ∧ let bad k := Fails σ l dg w tables[k]! m[k]! k
  (σ'.failed ↔ ∃ k < σ.partners.length, bad k) ∧ (∀ j, x.2.marks.testBit j ↔ l.marks.testBit j ∨ ∃ k < σ.partners.length, σ.partners[k]! = j ∧ bad k) ∧
  (σ'.off ↔ ¬ Balanced σ w m) ∧ σ'.early = none ∧ (∀ a ∈ σ'.keys, a.columns = none) ∧ ∀ j, ∀ e < 6, σ'.pads[σ.plan.pads * j + e]! = 0
/-- **Each message that Upload hands has under 2^16 bytes**, so the two bytes before it hold its length. -/
def Framed : Prop := ∀ (σ : Sess) l V key cx listed k, σ.plan.Fits → ∃ m : Bytes, (hand σ l V key cx listed k).2 = Glaze.two m.length ++ m ∧ m.length < 2 ^ 16
end Session
/-- **A test of Check marks just the partners that failed** its digit test or the caller's. -/
def Check.Exact : Prop := ∀ σ L r more y, Check.test σ L r more = .ok y → ∀ j,
  y.2.2.marks.testBit j ↔ L.marks.testBit j ∨ ∃ k < σ.partners.length, σ.partners[k]! = j ∧ (more[k]! = true ∨ Check.Fails σ L r k)
/-- **While a write is owed, accept and Multiply show no verdict.** On the session's load they give Unwritten, and on another load Task. -/
def Hidden : Prop := ∀ (σ : Sess) (L : Loaded), L.owed → let e := if σ.load = L.load then glaze_lasting.error.Abort.Unwritten else .Task
  (∀ t, Check.accept σ L t = .error e) ∧ (σ.stage = 6 → (Session.multiply σ L).run = some (.error e))
def Guarded : Prop := Hidden ∧ Session.Exact ∧ Check.Exact ∧ Session.Framed

end Refine.GlazeLevers
