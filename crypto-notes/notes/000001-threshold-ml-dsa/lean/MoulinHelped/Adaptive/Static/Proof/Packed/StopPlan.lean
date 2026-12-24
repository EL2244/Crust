-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopPlan`.
import MoulinHelped.Adaptive.Static.Proof.Packed.Plan
import MoulinHelped.Adaptive.Static.Proof.Soundness.Plan
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt
open Classical Finset Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup}

structure StopFacts : Prop where
  (sizes : Sizes) (shapes : Shapes) (stages : Stages) (shifts : Shifts) (weighed : Weighed)
structure Blind (t : Task G) (i : Party G) (e : Vals) (o o' : PartyState G) : Prop where
  keys : ∀ j u, (∀ b, u ≠ .point b) → (o'.streams j).1 u = (o.streams j).1 u ∧ (o'.streams j).2 u = (o.streams j).2 u
  dith : o'.dither = o.dither
  entry : ∀ b, entry t i o' b = entry t i o b
  told : toldCovers t i o' = toldCovers t i o
  covers : ∀ n < width t * coverDealings t, covers t i o' n = covers t i o n
  plain : points t i o' false = points t i o false
  kept : points t i o' true = points t i o true + if i ∈ t.holders then vanishing t.committee i • e else 0
def KeptShift (t : Task G) (shift : Vals →ₗ[Twin] Table G) : Prop := (∀ e i j u, (∀ b, u ≠ .point b) → shift e i j u = 0) ∧
  ∀ S : SessionView G, S.Keyed t.parties t.parties → ∀ T v e, Hidden t v e → ∀ j ∈ t.parties \ G.corrupt, Blind t j e (S.holds T j) (S.holds (T + shift e) j)
def KeptShifts : Prop := Each fun _ t => ∃ shift, KeptShift t shift
def BlindFly : Prop := Each fun G t => ∀ γ (i : Party G) v e o o' n, Hidden t v e → Blind t i e o o' → Goes t γ (n - 1) →
  (i ∈ t.holders → n ≤ 11 + Stop.place v) → (sentAt t γ i n).body o' = (sentAt t γ i n).body o
def MovedBad : Prop := Each fun G t => (∀ u : Kp × Kp, Hidden t 0 (spikeP t 0 u.1 + spikeP t 8 u.2)) ∧
  (∀ u, Hidden t 1 (spikeP t 16 u) ∧ Hidden t 2 (spikeP t 24 u)) ∧ (∀ u, Hidden t 3 (spikeQ t u)) ∧
  ∀ (x : Bool → Party G → Vals) γ, Test t γ 3 → let V := values t x
    (∀ u : Kp × Kp, Bad t (moved t x (spikeP t 0 u.1 + spikeP t 8 u.2)) γ 0 ↔ (ch t V true 0, ch t V true 8) + u ∈ bad0 t x γ) ∧
    (∀ u, Bad t (moved t x (spikeP t 16 u)) γ 1 ↔ ch t V true 16 + u ∈ Bad1 t (upTo t γ 1) V) ∧
    (∀ u, Bad t (moved t x (spikeP t 24 u)) γ 2 ↔ ch t V true 24 + u ∈ Bad2 t (upTo t γ 2) V) ∧
    ∀ u, Bad t (moved t x (spikeQ t u)) γ 3 ↔ coinQ t x + u ∈ badQ t x
def Counted : Prop := Each fun G t => (∀ (x : Bool → Party G → Vals) γ, Test t γ 3 → let V := values t x;
    #(bad0 t x γ) ≤ 2 ^ 22 * Fintype.card Kp ∧ #(Bad1 t (upTo t γ 1) V) ≤ 2 * (plan t).k1 - 2 ∧
    #(Bad2 t (upTo t γ 2) V) ≤ 2 * (plan t).k2 ∧ #(badQ t x) ≤ 2 ^ 18) ∧
  ((2 ^ 22 * Fintype.card Kp : ℕ) : ℝ≥0∞) / Fintype.card (Kp × Kp) + ((2 * (plan t).k1 - 2 : ℕ) : ℝ≥0∞) / Fintype.card Kp +
    ((2 * (plan t).k2 : ℕ) : ℝ≥0∞) / Fintype.card Kp + ((2 ^ 18 : ℕ) : ℝ≥0∞) / Fintype.card Kq ≤ .ofReal (2 ^ (-329.2 : ℝ))
def BadReads : Prop := Each fun G t => ∀ (x x' : Bool → Party G → Vals) γ γ' v, (∀ b, ∀ j ∈ dealtTo t b, j ∉ G.corrupt → x' b j = x b j) →
  (∀ n ≤ 11 + Stop.place v, γ' n = γ n) → (Bad t x' γ' v ↔ Bad t x γ v)
def BadOfChecked : Prop := Each fun G t => ∀ (d : Transcript G) (o : Party G → PartyState G), d.task = t → Goes t d.reply 17 →
  (∀ j ∈ t.parties \ G.corrupt, ∀ n ∈ Icc 12 17, (sentAt t d.reply j n).lists → (d.reply n).list j = ((sentAt t d.reply j n).body (o j)).entry j) →
  ¬ Sound d (fun b j => points t j (o j) b) → ∃ v < 4, Bad t (fun b j => points t j (o j) b) d.reply v
def Chain : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (w : World G), G.Ok → Fitting ρ → w.Sane ρ →
  ∀ (c : ℕ) (a : PrepRun G) k (r : Broadcast G) (l : Party G → Vals) (κ : PrepResult G) p, a.transcript.task.slots ≠ 0 → w.runs[c]? = some a →
    a.wait = some k → k r l = .done κ → a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr (k r l)) →
    (∀ I ∈ a.transcript.sid, w.committed.lookup I = none) → ¬ w.Sound ρ ⟨a.transcript.task, r :: a.transcript.past⟩ →
    ∃ k < G.maxRuns, ∃ I ∈ w.ridAt k, ∃ v < 4, w.Hit ρ I v
end MoulinHelped.Adaptive.Packed.Halt
