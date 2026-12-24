import ExactSeeds.Robust.Proof.Check
import ExactSeeds.Robust.Proof.Facts
import ExactSeeds.Robust.Proof.Sums
import ExactSeeds.Robust.Proof.Rules
/-! What the act of taking a reply changes in the ideal engine and in the table. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}

/-- The two states agree but for errors and shown values. -/
def Same (st st' : X.St) : Prop := st = { st' with errors := st.errors, seen := st.seen }
/-- Party `i` has moved its run `n` on the request `r` from the view `v` to the view `w`, or has closed it. -/
structure Moved (st st₁ : X.St) (i : X.G.H) (n : ℕ) (r : Request X.Γ) (v w : List Reply) (live : Bool) : Prop where
  reach : Reach X.C X.cap (hintOf X.H X.pk) X.topOf st → Reach X.C X.cap (hintOf X.H X.pk) X.topOf st₁
  keeps : Keeps st st₁
  batches : st₁.batches = st.batches
  values : st₁.values = st.values
  errors : st₁.errors = st.errors
  old : (st.party i).runs[n]? = some ⟨r, v, true⟩
  pre : v <+: w
  runs : ∀ j, (st₁.party j).runs = if j = i then (st.party i).runs.set n ⟨r, w, live⟩ else (st.party j).runs
  low : ∀ w' a g, w' <+: w → ¬ w' <+: v → stepAt (hintOf X.H X.pk) r w' = .low a g →
    (r, w', a, .residues (lowOf st.values r w' a g)) ∈ st₁.seen
  band : ∀ w' a g D, w' <+: w → ¬ w' <+: v → stepAt (hintOf X.H X.pk) r w' = .band a g D →
    (r, w', a, .residues fun k => if k ∈ D then ((st.values.gate (r.gates.getD g default) k : ℤ) : Fq) else 0) ∈ st₁.seen
/-- The two tables differ at calls on tallies only. -/
def Beside (T T' : X.Tb) : Prop := ∀ z, (∀ w, z ≠ .tally w) → T' z = T z
/-- The check that the view `u` reveals may pass in the ideal engine. -/
def Allows (st : X.St) (u : X.G.Sight) : Prop := ∀ r k a g, u.key = .inl r → u.step X.t = .reveal k a g →
  MayPass X.C st r u.view k a (X.topOf (r.name a) st.values)
/-- If the view is a reveal, all honest online parties have sent on it, and the last commit fixed the honest sum. -/
def Cleared (p : X.Pub) (u : X.G.Sight) : Prop := u.Reveals X.t → p.Whole u ∧ p.tally.tight u.prev
/-- The memory differs in tasks, closed attempts and sent rounds only. -/
def Noted (m m' : X.Mem) : Prop := ∃ a b c, m' = { m with tasks := a, ended := b, trail := c }
/-- The parties with a new state of items and runs. -/
abbrev withSt (s : X.Party) (st : X.St) : X.Party := ((st, s.1.2), s.2)
/-- The answers are equal and the invariant holds. -/
def Agree (μ : X.G.Streams) (r : (X.G.Answer X.ρ × X.Mem × X.Party) × X.BoxLog × X.Tb)
    (r' : (X.G.Answer X.ρ × X.Mem × X.G.Log) × (X.St × VaultLog X.G) × X.Tb) : Prop :=
  r.1.1 = r'.1.1 ∧ Inv μ none (r.1.2, r.2) (r'.1.2, r'.2)

section Couplings
variable {α β : Type} {Rel : α → β → Prop} {q : PMF α} {q' : PMF β}
theorem coupled_left (h : ∀ a ∈ q.support, ∀ b, Rel a b) : Coupled Rel 1 0 q q' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  calc mean q F = mean q' (fun _ => mean q F) := (mean_const _ _).symm
    _ ≤ mean q' F' := mean_mono q' fun b _ => mean_le q fun a ha => hF a b (h a ha b)
theorem coupled_self (q : PMF α) : Coupled (fun a b => a = b ∧ a ∈ q.support) 1 0 q q := fun F F' _ hF => by
  simpa using mean_mono q fun a ha => hF a a ⟨rfl, ha⟩
theorem coupled_pick (h : Coupled Rel 1 0 q q') {a : α} (ha : a ∈ q.support) : ∃ b ∈ q'.support, Rel a b := by
  by_contra no
  have k := h (fun z => ind (z = a)) (fun b => ind (Rel a b)) (fun _ => ind_le_one _) fun z b r => ind_mono fun e => e ▸ r
  have z : mean q' (fun b => ind (Rel a b)) ≤ 0 := mean_le _ fun b hb => (ind_neg fun r => no ⟨b, hb, r⟩).le
  rw [one_mul, add_zero, mean_ind_eq] at k
  exact ha (le_zero_iff.1 (k.trans z))
theorem coupled_bind {α' β' : Type} {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ : α' → β' → Prop} (h : Coupled Rel 1 0 q q')
    (h₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) : Coupled Rel₂ 1 0 (q.bind f) (q'.bind f') := by
  simpa using h.bind h₂
end Couplings
end ExactSeeds.Robust.Proof.Setup.Taking
