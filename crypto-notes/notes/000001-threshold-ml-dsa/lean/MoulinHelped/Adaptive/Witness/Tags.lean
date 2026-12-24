import MoulinHelped.Adaptive.Witness.Midway
/-! # The tag test stops a false share after a fall

Paths and tables are as in `Witness/Spec`. A resharing may run among T old parties, of which f ≤ T - 1 may fall, so the new parties test the tags before
they store. In the proof there are two committees of three parties with T = 2 and f = 1, the tag key, the coin and the multiplier of the test are 1, and
all masks and pads of the resharing are 0, so each new party holds the key whole. The claim bounds no chance: at other draws such an error passes if the tag key,
the coin or the multiplier is 0 in the field of the error. No new party falls, no error lies outside the key or on two coefficients, which can cancel at the coin 1, and the lists
of the test are the true ones. The old party that falls is not the least, and it deals 0. The products that the new parties add to the sum are 0. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinHelped.Correct (Tables)
variable {G : Setup}

/-- An error on one coefficient of the key, mod P or mod q. -/
def OneError (e : Vals) : Prop := (∃ k < 2816, ∃ x ≠ 0, e = ofP (Pi.single k x)) ∨ ∃ k < 1280, ∃ x ≠ 0, e = ofQ (Pi.single k x)
/-- The message of old party j after the commit point of the resharing t, on the share v and the streams that o holds. -/
def handedOver (t : Task G) (j : Party G) (v : Vals) (o : PartyState G) : Vals := let n := (5912, 2608)
  cut n (weightIn t.parties j • v + cut n (padOver j t.parties o.streams .online - t.plan.outputs t true [j] fun _ => o.curve t j true 0))
/-- A control on the tag test. For each table and each key that passes the key test: a resharing I runs from T = f + 1 old parties, and old party j falls
when each party has sent its commit echo. The others pass the commit point and send their first messages m on the transcript D₀. The sum d adds the message of j, formed
on the share and the streams that the fall shows. The adversary returns d + e to the new parties, where e is 0 or an error on one coefficient of the key. In both cases each
new party i sends the four lists of the test, the last with the entry l i, and no share for the new committee is stored yet. These entries fit
degree f, and their value at 0, which the test reads, is 0 exactly when e is 0. Take any reply that lists these
entries and spoils no authentication tag of a message. If e is 0, party i stores its point of polynomials through the same key, tag key and tags, where the tag key is other than 0 in the extension field mod P and in
that mod q. If not, it says nothing, stores nothing, and its run ends. -/
def FalseShareStops : Prop := ∃ G : Setup, G.Fit ∧ ∀ (g : Tables) (s : Pair), InRange s → bits Class.c32.row s = (true, true) →
  ∃ (xs ys : List (Act G)) (z₀ z₁ : Stand G) (key : KeyInfo) (S : Finset (Party G)) (ρ no : ℕ) (c c' : ℕ → Vals) (j : Party G) (I : SessionId G)
    (shown : Shown G) (v : Vals) (o : PartyState G) (D₀ : Transcript G) (m : Party G → Vals), let t : Task G := .reshare S key ρ; let N := G.members ρ
  let d := ∑ i ∈ (S ∪ N).erase j, m i + handedOver t j v o
  t.Ok ∧ #S = G.threshold key.committee ∧ #S = G.f key.committee + 1 ∧ Path g .init xs z₀ ∧ z₀.falls = [] ∧ HoldsBut g z₀ ∅ key s c ∧ I.1 = t ∧
  (∀ i ∈ S ∪ N, ∃ a ∈ z₀.w.runs, a.party = i ∧ a.transcript.sid = some I ∧ a.transcript.past.length = 2 ∧ a.wait.isSome) ∧
  j ∈ S ∧ z₀.answer (.fall j) = pure (some shown, z₀.without j) ∧ (key, v) ∈ shown.stored ∧ (I, o.streams) ∈ shown.rows ∧
  Path g (z₀.without j) ys z₁ ∧ D₀.sid = some I ∧ (∀ i ∈ (S ∪ N).erase j, ∃ a ∈ z₁.s.runs, a.party = i ∧ a.transcript = D₀ ∧ a.log.map (·.2.sum) = [m i]) ∧
  IsUnit (tagKey (c 0)) ∧ c' 0 = cut (5912, 2608) (c 0) ∧ Tagged (G.params ρ).row s (c' 0) ∧ ∀ e, e = 0 ∨ OneError e → ∃ (zs : _) (z₂ : Stand G) (D : Transcript G) (l : Party G → Vals),
    Path g z₁ zs z₂ ∧ z₂.falls = [j] ∧ (∀ y ∈ z₂.s.stored, y.2.1.committee ≠ ρ) ∧ D.past.drop 4 = D₀.past ∧ (∃ r ∈ D.past[3]?, r.sum = d + e) ∧
    (∃ u, (∀ i ∈ N, l i = curve (G.f ρ) u (G.point i)) ∧ (wide (u 0) = 0 ↔ e = 0)) ∧
    ∀ i ∈ N, ∃ run, ∃ a ∈ z₂.s.runs[run]?, a.party = i ∧ a.transcript = D ∧ a.log.length = 5 ∧ (∃ y ∈ a.log.head?, y.2.entry = fun _ => l i) ∧
      ∀ (r : Broadcast G) (p : Private G), (∀ i ∈ N, r.list i = l i) → p.spoiled = ∅ → ∀ u ∈ (fixed g (z₂.answer (.move (.online (.next run r p))))).support,
        if e = 0 then u.2.s.stored = (i, { key with runNo := no, committee := ρ }, curve (G.f ρ) c' (G.point i)) :: z₂.s.stored
        else u.1 = .quiet ∧ u.2.s.stored = z₂.s.stored ∧ ∀ b ∈ u.2.s.runs[run]?, b.wait = none ∧ b.result = none
end MoulinHelped.Adaptive.Witness
