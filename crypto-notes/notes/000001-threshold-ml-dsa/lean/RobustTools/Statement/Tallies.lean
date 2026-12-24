import RobustTools.Statement.Words
import RobustTools.Statement.Commits
import SeedEngine.Statement.Check
/-! # Tools for robust signers on seeds: tallies

The entry of sender `j` in a ring is `m_j = Σ_s L_{j,s} Σ_i b_i(j) Δ_i(j) + L_{j,1} w_j`, for tested wires `Δ_i`, blinds `b_i` and a word on slot 1.
The proof fixes a set `C⁺` of `f` holders that holds `C`, and reads the piece `β_i` of `C⁺` in each blind as hidden. `EntryForm` writes `m_j` as
`t + Σ_i β_i e_i` plus the hidden part of the word. In the games the caller passes `t` and `e` with each commit, so it may choose views,
tested wires and known streams as the run goes. The sum of the `e_i` over the honest senders is the value of `Δ_i`.

Check rings are finite local rings. In a field the honest sum is a known offset or uniform, and else it is uniform on a class of the
ideal of the tested values. A blind has a label of its own, which tallies on several views may share. A second completion under a
label that has not opened is a foul, so Join takes a label of its own. The draw at an opening is conditional, and its work is not counted. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Points Sets Slots residues)
open scoped ENNReal

section Entry
variable {H K S I : Type} [Fintype H] [CommRing K] [Fintype S] [Fintype I] {π : Points H K} (T : Slots π S) {f : ℕ} (s₁ : S) (P : Finset H)
/-- `m_j` in one ring, from the pieces `b` of the blinds, the points `Δ i s` of `j` on the parts of the tested wires, and the streams `r`. -/
def entry (b : I → Sets H f → K) (Δ : I → S → K) (r : Sets H f → Coeffs H K) (j : H) : K :=
  ∑ s, π.weight (T.a s) P j * ∑ i, π.point (T.a s) (b i) j * Δ i s + π.weight (T.a s₁) P j * word T P {s₁} r j
/-- The factor `e_i` of the piece of the set `U` in `m_j`. -/
def factor (U : Sets H f) (Δ : S → K) (j : H) : K := ∑ s, π.weight (T.a s) P j * (π.phi (T.a s) U.1 (π.x j) * Δ s)
end Entry

/-- **The form of an entry.** It is the entry with zeros for the pieces of `U = C⁺` and for the words of the family `F`, plus these two
parts. Let the parts of each tested wire be shared with degree `d`, where `f + d < |P|`. Then the factors of the honest senders sum to the
value of the wire, and all entries sum to `Σ_i b_i Δ_i`, which is zero if the tested wires are zero (the sum in Lemma T (c)). -/
def EntryForm : Prop := ∀ (H K S I : Type) [Fintype H] [CommRing K] [Fintype S] [Fintype I] (π : Points H K) (T : Slots π S) (f d : ℕ)
    (s₁ : S) (C P : Finset H) (U : Sets H f) (F : Finset (Sets H f)) (b : I → Sets H f → K) (Δ : H → I → S → K) (Δ₀ : I → S → K)
    (r : Sets H f → Coeffs H K),
  (∀ j, entry T s₁ P b (Δ j) r j = entry T s₁ P (fun i => update (b i) U 0) (Δ j) (only Fᶜ r) j +
    ∑ i, b i U * factor T P U (Δ j i) j + π.weight (T.a s₁) P j * word T P {s₁} (only F r) j) ∧
  (f + d < #P → (∀ i s, π.Shares (T.a s) P d (Δ · i s) (Δ₀ i s)) →
    (C ⊆ U.1 → ∀ i, ∑ j ∈ P \ C, factor T P U (Δ j i) j = ∑ s, Δ₀ i s) ∧
    ∑ j ∈ P, entry T s₁ P b (Δ j) r j = ∑ i, (∑ U, b i U) * ∑ s, Δ₀ i s)

/-- **The offset is known.** The true entry of a corrupt sender reads no hidden piece. If the tested wires are zero, the parts `t` of the
honest senders sum to minus the true entries of the corrupt ones. -/
def KnownOffset : Prop := ∀ (H K S I : Type) [Fintype H] [CommRing K] [Fintype S] [Fintype I] (π : Points H K) (T : Slots π S) (f d : ℕ)
    (s₁ : S) (C P : Finset H) (U : Sets H f) (F : Finset (Sets H f)) (b : I → Sets H f → K) (Δ : H → I → S → K) (Δ₀ : I → S → K)
    (r : Sets H f → Coeffs H K), C ⊆ U.1 → (∀ V ∈ F, C ⊆ V.1) →
  let t (j : H) := entry T s₁ P (fun i => update (b i) U 0) (Δ j) (only Fᶜ r) j
  (∀ l ∈ C, entry T s₁ P b (Δ l) r l = t l) ∧
  (f + d < #P → (∀ i s, π.Shares (T.a s) P d (Δ · i s) (Δ₀ i s)) → (∀ i, ∑ s, Δ₀ i s = 0) → ∑ j ∈ P \ C, t j = -∑ l ∈ C ∩ P, t l)

/-- Keys, labels of blinds, check rings with their points, slots and tested wires, salts and digests. `plain` asks for the simulation
for fields, in which a last entry before an opening reads whether the tested values are zero, and reads the parts `t` only then. -/
structure Tallying (H : Type) (f : ℕ) where
  (Key Blind Rg Salt Dg S : Type)
  (K I : Rg → Type)
  [keys : Fintype Key] [blinds : Fintype Blind] [rings : Fintype Rg] [ring : ∀ c, CommRing (K c)] [isLocal : ∀ c, IsLocalRing (K c)]
  [fin : ∀ c, Fintype (K c)] [wires : ∀ c, Fintype (I c)] [salt : Fintype Salt] [salt' : Nonempty Salt] [dg : Fintype Dg] [dg' : Nonempty Dg]
  pts : ∀ c, Points H (K c)
  slots : ∀ c, Slots (pts c) S
  base : S
  corrupt : Finset H
  hidden : Finset (Sets H f)
  least : ℕ
  large : ∀ c, least ≤ Fintype.card (K c)
  plain : Prop

attribute [instance] Tallying.keys Tallying.blinds Tallying.rings Tallying.ring Tallying.isLocal Tallying.fin Tallying.wires
  Tallying.salt Tallying.salt' Tallying.dg Tallying.dg'

namespace Tallying
variable {H : Type} [Fintype H] {f : ℕ} (G : Tallying H f)
/-- The setting of the steps of commit and reveal. -/
abbrev commits : Committing H :=
  { Key := G.Key, Blind := G.Blind, Rg := G.Rg, Salt := G.Salt, Dg := G.Dg, V := G.K, corrupt := G.corrupt, least := G.least,
    large := G.large }
/-- A hidden family, residue fields with `least` or more elements, and fields if `plain` holds. -/
def Ok : Prop := Hides G.corrupt G.hidden ∧ (∀ c, G.least ≤ residues (G.K c)) ∧ (G.plain → ∀ c, IsField (G.K c))
abbrev Entry := G.commits.Entry
abbrev Frame := G.commits.Frame
/-- An element for each tested wire. -/
abbrev Blinds := (c : G.Rg) → G.I c → G.K c
/-- What a sender adds: `t` and the factors `e`. -/
structure Own where (t : G.Entry) (e : G.Blinds)
/-- The streams of words by key, and the hidden pieces of blinds by label. -/
abbrev Table := (G.Key → (c : G.Rg) → Sets H f → Coeffs H (G.K c)) × (G.Blind → G.Blinds)

/-! ## Entries alone -/

/-- Sender `j` forms its entry, or the blinds under a label open. -/
inductive Ask | enter (κ : G.Key) (j : H) (a : G.Frame) (d : G.Own) | «open» (b : G.Blind)
variable {G}
@[reducible] def Ask.Ans : G.Ask → Type | .enter .. => G.Entry | .open _ => G.Blinds
/-- The true answers. -/
def real (w : G.Table) : (x : G.Ask) → x.Ans
  | .enter κ j a d => fun c => if c ∈ a.rings then d.t c + ∑ i, w.2 a.blind c i * d.e c i +
      (G.pts c).weight ((G.slots c).a G.base) a.P j * word (G.slots c) a.P {G.base} (only G.hidden (w.1 κ c)) j else 0
  | .open b => w.2 b
variable (G) in
/-- The entries so far, the blinds that have opened, and whether the caller has fouled. -/
structure Log where (made : G.Key → H → Option (G.Frame × G.Own × G.Entry)) (shown : G.Blind → Option G.Blinds) (foul : Prop)
def Log.start : G.Log := ⟨fun _ _ => none, fun _ => none, False⟩
namespace Log
variable (L : G.Log) (κ : G.Key)
/-- All honest members of `P` but `j` have an entry. -/
def Others (P : Finset H) (j : H) : Prop := ∀ l ∈ (P \ G.corrupt).erase j, L.made κ l ≠ none
/-- A sum over the entries under this key. -/
def total {A : Type} [AddCommMonoid A] (φ : G.Own × G.Entry → A) : A := ∑ l, ((L.made κ l).map fun y => φ y.2).getD 0
/-- All honest senders under this key have an entry, with blinds under the label `b`, and the ring `c` is in use. -/
def Done (b : G.Blind) (c : G.Rg) : Prop := ∃ j y, L.made κ j = some y ∧ y.1.blind = b ∧ c ∈ y.1.rings ∧ L.Others κ y.1.P j
/-- What the last entry makes of the honest sum: the sum of the terms plus `Σ β_i Δ_i`. This value is known after an opening. Before it,
the value is uniform on the ideal of the `Δ_i`, so the sum is fixed exactly if all tested wires are zero. -/
def goal (a : G.Frame) (d : G.Own) : G.commits.Goal := fun c =>
  let t := d.t c + L.total κ (·.1.t c)
  let Δ := d.e c + L.total κ (·.1.e c)
  match L.shown a.blind with
  | some β => some (t + ∑ i, β c i * Δ i, ⊥)
  | none => if G.plain ∧ Δ ≠ 0 then none else some (t, (Ideal.span (Set.range Δ)).toAddSubgroup)
/-- The promises: an honest sender among `2f + 1` or more, one entry and one frame for each key, and one completion for each blind
before it opens. -/
def Fouls (j : H) (a : G.Frame) : Prop := j ∉ a.P \ G.corrupt ∨ #a.P < 2 * f + 1 ∨ L.made κ j ≠ none ∨
  (∃ l y, L.made κ l = some y ∧ y.1 ≠ a) ∨ (L.Others κ a.P j ∧ L.shown a.blind = none ∧ ∃ κ' c, L.Done κ' a.blind c)
end Log
/-- The simulation. At an opening it draws the hidden pieces, subject to the honest sum of a completed tally. -/
def ideal : (x : G.Ask) → G.Log → PMF (x.Ans × G.Log)
  | .enter κ j a d, L => (unif G.Entry).map fun u =>
      let m := (L.goal κ a d).entry a.rings (L.Others κ a.P j) (L.total κ (·.2)) u
      (m, { L with made := update L.made κ (update (L.made κ) j (some (a, d, m))), foul := L.foul ∨ L.Fouls κ j a })
  | .open b, L => match L.shown b with
    | some β => .pure (β, L)
    | none => (given (unif G.Blinds) fun β => ∀ κ c, L.Done κ b c →
        ∑ i, β c i * L.total κ (·.1.e c i) = L.total κ fun y => y.2 c - y.1.t c).map fun β =>
        (β, { L with shown := update L.shown b (some β) })

/-! ## The steps on these entries -/

/-- The steps, with entries and blinds from `source`. `tight` tells whether a commit fixes the honest sum. -/
def steps {τ : Type} (source : (x : G.Ask) → τ → PMF (x.Ans × τ)) (tight : τ → G.Key → H → G.Frame → G.Own → Prop) (strict : Prop) :
    (x : G.commits.Act G.Own) → G.commits.State × τ → G.commits.Code (x.Ans G.Blinds × G.commits.State × τ)
  | .hash z, s => (·, s) <$> call z
  | .commit κ j a d, (s, L) => if s.Open κ j a then do
      let y ← sample (source (.enter κ j a d) L)
      let r ← Committing.State.commitTo { s with tight := update s.tight κ (tight L κ j a d) } κ j a y.1
      pure (r.1, r.2, y.2)
    else pure (none, s, L)
  | .root κ j ρ, (s, L) => pure ((s.reveal κ j ρ).1, (s.reveal κ j ρ).2, L)
  | .list κ j E, (s, L) => (fun r => (r.1, r.2, L)) <$> s.test κ strict j E
  | .free b, (s, L) => (fun y => (y.1, { s with freed := update s.freed b True }, y.2)) <$> sample (source (.open b) L)
  | .give κ j, (s, L) => pure ((s.give κ j).1, (s.give κ j).2, L)
variable (G)
/-- A caller. -/
abbrev Caller := Prog (G.commits.Act G.Own) (Committing.Act.Ans G.Blinds)
/-- The honest steps on a uniform table. -/
def played {α : Type} (A : G.Caller α) : PMF α := (unif G.Table).bind fun w =>
  (G.commits.oracle.law (A.serve (steps (fun x _ => .pure (real w x, ())) (fun _ _ _ _ _ => True) False) (.start _, ()))).map Prod.fst
/-- The simulation: drawn entries, and a party that may not pass fails. It calls the hash as the parties do. -/
def simulated {α : Type} (A : G.Caller α) : PMF (α × G.commits.State × G.Log) :=
  G.commits.oracle.law (A.serve (steps ideal (fun L κ j a d => L.Others κ a.P j ∧ (L.goal κ a d).Tight a.rings) True) (.start _, .start))
end Tallying

/-- **Entries** (Lemma T (b), with openings). Off a foul, each caller that sees each entry at once gets one distribution from the true
entries on a uniform table and from the simulation. -/
def Entries : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Tallying H f), G.Ok → ∀ (α : Type) (A : Prog G.Ask Tallying.Ask.Ans α),
  Within ((unif G.Table).bind fun w => fixed (Tallying.real w) A) (lawWith Tallying.ideal A .start) (·.foul) 0

/-- **Tallies** (Lemma T (a) and (b), for many names, views and roots). Off a foul, each caller with counted calls gets results within
`bound` from the honest steps and from the simulation. -/
def Tallies : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Tallying H f), G.Ok → ∀ (α : Type) (A : G.Caller α) (n : Committing.Counts),
  n.Bound A → Within (G.played A) (G.simulated A) (·.2.foul) (G.commits.bound n)

end RobustTools
