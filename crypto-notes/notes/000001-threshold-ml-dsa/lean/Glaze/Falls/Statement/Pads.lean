import Adaptive.Statement.ZeroSum

/-!
# Late pads: edges that an opening reads in new variables

This is the first of two parts (late pads, then rows) on the lasting key under falls. Parties send values under zero-sum pads, and a fall shows
all edges of a party. A *plain* label has a pad of its own. A *mixed* label gets a map when it opens, and a party then sends
under its own pad plus this map of its pads under plain labels. Two cases have this form.
* A block opens on the attempt `k`. The plain labels are the pads on the `u_k`, the mixed label is the pad on `μ_b`, and the
  map is `λ'_k` times the pad on `u_k`. Plain labels may be sent before the opening.
* A group opens toward `h`. The mixed label is its first pad, the plain label is its second, and the map is `β`.

The claim says that the simulator of zero sums serves, on the edges `b + φ a` in place of `b`. It learns the sum of the values
under a label when the label closes, and the values of a party when it falls.

What the model takes and leaves.
* A mixed label opens once, with one map for all who send. The single chain of a pool, which gives this with its gates and seals, is not in Lean.
* A party sends once under a label, and each set keeps a party that never falls. A map reads only plain labels with the set of its label.
* Labels and their sets are fixed before the run. Labels that are indexed by session and set serve for a protocol that names them during the run. No offset is added to a closing sum.
* Edges are uniform and show only at a fall. All labels use one group, with one mask for each ordered pair.
  The system Pad in section 6 of proofs/adaptive-tools.md has a group for each label and one edge for a pair, which are parts of the product of the groups and
  differences of two masks; this step is not in Lean. Streams, rejection and the writing of bytes at a fall are outside.
* The environment picks each value, map and fall after all that it has seen. Here nothing else reads the pads. Rows that hold
  pads come in `Statement.Joined`, and leaves of proofs, which are formed late, are outside.
-/

noncomputable section

namespace Glaze.Falls.Pads

open Finset Adaptive
open scoped Classical

variable {N : ℕ} {A B Γ : Type} [AddCommGroup Γ]

/-- The mixed label `ℓ` opens with the map `φ`, or a party sends or falls. Plain labels are `A`, and mixed labels are `B`. -/
inductive Act (N : ℕ) (A B Γ : Type) [AddCommGroup Γ]
  | opens (ℓ : B) (φ : (A → Γ) →+ Γ)
  | pad (a : ZeroSum.Act N (A ⊕ B) Γ)

/-- A masked value, the edges of a party, or nothing. -/
abbrev Out (N : ℕ) (A B Γ : Type) := ZeroSum.Out N (A ⊕ B) Γ
/-- All edges. -/
abbrev Tape (N : ℕ) (A B Γ : Type) := ZeroSum.Tape N (A ⊕ B) Γ

/-- The parties that fell. -/
def fallen : List (Act N A B Γ) → Finset (Fin N)
  | [] => ∅
  | .pad (.corrupt i) :: as => insert i (fallen as)
  | _ :: as => fallen as

/-- The map of a mixed label, with the parties that fell before it opened. The first opening counts. -/
def opening : List (Act N A B Γ) → B → Option (((A → Γ) →+ Γ) × Finset (Fin N))
  | [], _ => none
  | .opens ℓ' φ :: as, ℓ => if opening as ℓ = none ∧ ℓ' = ℓ then some (φ, fallen as) else opening as ℓ
  | .pad _ :: as, ℓ => opening as ℓ

/-- The act that the system of zero sums gets. A send under a mixed label that has not opened is refused. -/
def taken (as : List (Act N A B Γ)) : Act N A B Γ → Option (ZeroSum.Act N (A ⊕ B) Γ)
  | .opens _ _ => none
  | .pad (.send i (.inr ℓ) v) => if opening as ℓ = none then none else some (.send i (.inr ℓ) v)
  | .pad a => some a

/-- All acts that the system of zero sums gets. -/
def padActs : List (Act N A B Γ) → List (ZeroSum.Act N (A ⊕ B) Γ)
  | [] => []
  | a :: as => (taken as a).toList ++ padActs as

/-- The map of `ℓ` on a list of values for the plain labels. It reads only those with the set of `ℓ`. -/
def mix (S : A ⊕ B → Finset (Fin N)) (ℓ : B) (φ : (A → Γ) →+ Γ) (x : A ⊕ B → Γ) : Γ :=
  φ fun k => if S (.inl k) = S (.inr ℓ) then x (.inl k) else 0

/-- The real system. Under a mixed label a party adds the map of its own pads to its value. -/
def real (S : A ⊕ B → Finset (Fin N)) : System (Act N A B Γ) (Out N A B Γ) (Tape N A B Γ) := fun as a t =>
  match taken as a with
  | none => .nothing
  | some a' => ZeroSum.real S (fun ℓ i => match ℓ with
      | .inl _ => 0
      | .inr ℓ => ((opening as ℓ).map fun o => mix S ℓ o.1 fun k => ZeroSum.pad S t k i).getD 0) (padActs as) a' t

/-- The edges that the fall of `j` showed, and zero if it has not fallen. -/
def shown : List (ZeroSum.Act N (A ⊕ B) Γ × Out N A B Γ) → Fin N → A ⊕ B → Fin N → Γ × Γ
  | [], _ => 0
  | (.corrupt i, .masks e) :: v, j => if i = j then e else shown v j
  | _ :: v, j => shown v j

/-- A system of zero sums, read in the new variables. The edges of a mixed label are `b + φ a` between parties that stood
when it opened, and `b` at a party that fell before. So a send adds the map of the plain edges that these falls showed, and
a fall takes the map off again. This reads openings, falls and outputs, and no value. -/
def read (S : A ⊕ B → Finset (Fin N)) (sys : System (ZeroSum.Act N (A ⊕ B) Γ) (Out N A B Γ) (Tape N A B Γ)) :
    System (Act N A B Γ) (Out N A B Γ) (Tape N A B Γ) := fun as a t =>
  match taken as a with
  | none => .nothing
  | some a' =>
    let past := shown (replay sys t (padActs as))
    match a', sys (padActs as) a' t with
    | .send i (.inr ℓ) _, .message m => .message (m + ((opening as ℓ).map fun o =>
        ∑ j ∈ S (.inr ℓ) ∩ o.2, mix S ℓ o.1 fun k => (past j k i).2 - (past j k i).1).getD 0)
    | .corrupt _, .masks e => .masks fun k j => match k with
      | .inl _ => e k j
      | .inr ℓ => e k j - ((opening as ℓ).map fun o =>
          if j ∈ o.2 then 0 else (mix S ℓ o.1 fun k => (e k j).1, mix S ℓ o.1 fun k => (e k j).2)).getD 0
    | _, o => o

/-- The ideal system: the simulator of zero sums behind its functionality, read in the new variables. -/
def ideal (S : A ⊕ B → Finset (Fin N)) : System (Act N A B Γ) (Out N A B Γ) (Tape N A B Γ) := read S (ZeroSum.ideal S 0)

/-- **Late pads.** An event that leaves a standing party in each set has the same chance in the real system and
in the ideal one, for each environment. -/
def Claim : Prop :=
  ∀ (N : ℕ) (A B Γ : Type) [Fintype A] [Fintype B] [AddCommGroup Γ] [Fintype Γ] (S : A ⊕ B → Finset (Fin N))
    (env : Env (Act N A B Γ) (Out N A B Γ)) (n : ℕ) (W : List (Act N A B Γ × Out N A B Γ) → Prop),
    (∀ v, W v → ∀ ℓ, ∃ j ∈ S ℓ, j ∉ fallen (v.map Prod.fst)) →
    chance (real S) env n W = chance (ideal S) env n W

end Glaze.Falls.Pads

end
