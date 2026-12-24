import RobustTables.Statement.Joined.Forms
import RobustTables.Statement.Both.Game

/-! # Robust Frazil: the account of a run with joined products

This is the account of section 2 of proofs/frazil-robust.md on the run for `u`, in its second form, on the wires of `Both/Wires`. The shared factors are the 2,816 places of the key in each slot of
the batch. The rows of round 1, of the levels and, with no fold, the inner forms of the entry all give their other factors to these places. A level multiplies by folded points of the
key, so its row is written out by places, with the public factor `reach` of each place. The products of blinds stay single. A row of round 1 is on a *bundle*, a sum of elements with
public factors, which the profile lists. Bundles of one element with the factor 1 give rows with the values of those of `Both/Wires`. Rows run over the slots of the batch, and over
the first slot for kept values.

**Which bundles.** `joinedRun` takes any list for each name of a batch, and it is a cheap rule only if this map is cheap. It is the account of
proofs/frazil-robust.md only for bundles that cover round 1, share no element and have independent factors. With no bundle it has no
row on round 1.

**Departures.** The check of the run has the second form of proofs/frazil-robust.md, so the key stands on the right, and `x₀` of the check is part of the other
factors. The word of a bundle is the same
sum of the words of its elements. Parties still send and record single elements, each under its own word, where that file sends one element and one word for a
bundle. For covering, independent bundles that share no element, Lemma 1 of proofs/tables-forms-steps.md shows that in `Joined/Game` and `Joined/Blame` this
departure costs one more call for each run and terms for collisions, and for forgery also a term for guessed bundles and one more EUF-CMA term for each holder.
Two false elements may keep the sum of their bundle, and so a true account. The one
coordinator that the witnesses write reads single elements, and for larger bundles Lean only shows that a first reply which meets `Gathers` exists (rule (B3) of
proofs/tables-forms-steps.md gives one). The specification, specs/frazil-robust.md, calls a bundle of this file
a point of a bundle, and its layout of bundles is not written out here. The weights `ω_g ζ^i` of the first shortcut in section 5 of proofs/frazil-robust.md,
which the specification takes, are not covered. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Quad Claim Checks Accounting basis)
open Groups (Row Grouped)
namespace Firm.Joint
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁]

/-- A statement with joined products, in all rings. -/
abbrev Grouping (J : X.Joint) := (c : Ring) → Grouped (J.WireOf c → J.Y.carrier c) (J.Y.carrier c)
/-- Its rows, with all products one by one. -/
abbrev flat (C : Finset p.Party) (S : J.Grouping) := Groups.spread (G := (J.accounting C).toChecks) S
/-- The statement is valid, of degree two and within the caps. -/
def Allowed (C : Finset p.Party) (S : J.Grouping) : Prop := let G := (J.accounting C).toChecks
  Groups.Valid (G := G) S ∧ Checks.Straight (G := G) (flat C S) ∧ Checks.depth (G := G) (flat C S) ≤ J.Y.deep ∧ ∀ c, (flat C S c).inner.length ≤ J.Y.wide
/-- On each hand on which the rows of `T` are zero, those of `S` are zero too, both with true inputs. -/
def Follows (C : Finset p.Party) (S : J.Grouping) (T : J.Statement) : Prop := let G := (J.accounting C).toChecks
  ∀ h : G.Hand, Checks.Sound (G := G) T h (Checks.part (G := G) T [] h) → Checks.Sound (G := G) (flat C S) h (Groups.part (G := G) S [] h)
/-- A bundle: elements of round 1, by group and coefficient, each with a factor. -/
abbrev Bundle (J : X.Joint) := List (X.R.R₁ × Fin J.R.most × Fin 256)

section OnHand
variable (b : Name) (j : p.Party) (u : J.R.Sight)
variable (J) in
/-- The slot and the place of the key that stand at the number `g`. -/
def placeOf (g : ℕ) : X.R.Slot × ℕ := ((J.R.zone b).toList.getD (g / 2816) default, g % 2816)
/-- Entry `k` of a vector in two parts. -/
def entryAt (x : Vec 5 J.Y.Λ) (y : Vec 6 J.Y.Λ) (k : ℕ) : J.Y.Λ := (List.ofFn x ++ List.ofFn y).getD k 0
variable (J) in
/-- The shared factors: the points of the key, slot by slot. -/
def keyPlaces : List (J.Held → J.Y.Λ) := (List.range (#(J.R.zone b) * 2816)).map fun g v => let y := placeOf J b g
  entryAt (fun i => v (.inr (.key₁ y.1 i))) (fun i => v (.inr (.key₂ y.1 i))) y.2
/-- The factors of place `k` of the key in the right vector of the check after `n` levels. -/
def reach (l : List ℕ) (k : ℕ) : ℕ → ℕ → J.Y.Λ
  | 0 => fun i => if i = k then 1 else 0
  | n + 1 => fold (J.ι ∘ J.R.node) (l.getD n 0) (l.drop (n + 1)).prod (reach l k n) (J.ι (u.coin n))
/-- The factor beside place `k` of the key in slot `s`, in the form for the element at position `x`. -/
def besideKey (x : J.R.Pos) (s : X.R.Slot) (k : ℕ) (v : J.Held) : J.Y.Λ := let n := u.said.length; let l := (J.R.blocks b).getD []
  match x with
  | .inl x => ∑ a ∈ (X.attempts b).toFinset with J.R.group a = x.1 ∧ J.R.slotOf a = s,
      J.Y.in₁ (basis J.R.slots₁ (J.R.zone b) s (X.R.pts₁.x j)) * entryAt (Course.raised x.2 (nonce₁ v a)) (Course.raised x.2 (nonce₂ v a)) k
  | .inr (.inl i) => let at' (y : ℕ → J.Y.Λ) := fold (J.ι ∘ J.R.node) (l.getD (n - 1) 0) (l.drop n).prod y (J.ι (J.R.node i))
      weightAt b j s * SeedEngine.inner (l.drop n).prod (at' ((foldedOn b u v l (n - 1)).X s)) (at' (reach u l k (n - 1)))
  | .inr (.inr _) => 0
/-- The row for a sum of elements of the message `m`, with factors. Beside no shared factor the other factor is zero. -/
def onSum (m : J.R.Msg) (B : List (J.Y.Λ × J.R.Pos)) : Row J.Held J.Y.Λ where
  prods := []
  rest v := (B.map fun y => y.1 * (onElement b j u m y.2).rest v).sum
  other g v := if g < #(J.R.zone b) * 2816 then (B.map fun y => y.1 * besideKey b j u y.2 (placeOf J b g).1 (placeOf J b g).2 v).sum else 0
/-- The elements of a bundle that `j` has sent on the view `u`. -/
def sentOf (B : J.Bundle) : J.Bundle := B.filter fun y => decide (j ∈ (u.frame b (.inl y.2)).P)
/-- The rows for a message: one for each bundle of round 1, and one for each element of a level or of Open. -/
def onMessage (θ : List J.Bundle) (m : J.R.Msg) : List (Row J.Held J.Y.Λ) :=
  (((θ.map (sentOf b j u)).filter (· ≠ [])).map fun B => onSum b j u m (B.map fun y => (J.Y.in₁ y.1, .inl y.2))) ++
    (univ.toList.filter fun x => decide (j ∈ (u.frame b (.inr x)).P)).map fun x => onSum b j u m [(1, .inr x)]
/-- The inputs and the row for the entry `e`, on the slots of the batch. Kept values stand in the first slot. -/
def onTally (e : J.R.Λ) : List (Row J.Held J.Y.Λ) × Row (J.Held × (ℕ → J.Y.Λ)) J.Y.Λ :=
  let slots := (J.R.zone b).toList; let rest := (onEntry b j u e).2.rest
  let blind (i : Option X.R.Slot) (s : X.R.Slot) (v : J.Held × (ℕ → J.Y.Λ)) := weightAt b j s * v.1 (.inr (.blind b u.name i s))
  match J.R.blocks b with
  | some l => let tested (i : Option X.R.Slot) (s : X.R.Slot) (v : J.Held × (ℕ → J.Y.Λ)) := (foldedOn b u v.1 l l.length).tested (fun t => J.ι (u.opened b t)) i s
    ([], ⟨⟨(slots.map fun s => (blind (some s) s, tested (some s) s)) ++ (insert default (J.R.zone b)).toList.map fun s => (blind none s, tested none s), rest⟩, 0⟩)
  | none => (slots.map fun s => ⟨⟨[], fun v => -(startOn b u v).Z s⟩, fun g v => let y := placeOf J b g
        if g < #(J.R.zone b) * 2816 ∧ y.1 = s then (startOn b u v).X s y.2 else 0⟩,
      ⟨⟨slots.zipIdx.map fun y => (blind none y.1, fun v => v.2 y.2), rest⟩, 0⟩)
end OnHand
/-- The account of a run, for the bundles `θ b` of each batch. -/
def joinedRun (θ : Name → List J.Bundle) (b : Name) (j : p.Party) (r : J.Record) : J.Grouping
  | .word =>
    let sent := r.said.flatMap fun y => onMessage b j y.1 (θ b) y.2
    let last := r.entry.map (onTally b j r.now)
    let x : Grouped J.Held J.Y.Λ := ⟨keyPlaces J b, (last.map (·.1)).getD [], 0,
      (sent.map fun q => ⟨⟨[], q.rest ∘ Prod.fst⟩, fun g => q.other g ∘ Prod.fst⟩) ++ (last.map (·.2)).toList, []⟩
    { x with blocks := if x.spread.Plain then [] else J.Y.blocks x.count }
  | .key => ⟨[], [], 0, [], []⟩ | .wide => ⟨[], [], 0, [], []⟩ | .lane => ⟨[], [], 0, [], []⟩
/-- The sum of a bundle in a message. -/
def Bundle.sum (B : J.Bundle) (m : J.R.Msg) : X.R.R₁ := (B.map fun y => y.1 * m (.inl y.2)).sum
/-- The reply is what an honest coordinator forms from the bundles and elements of the messages `m`. If a bundle decodes in a slot to a sum of values modulo `2^17` along its
factors, the first reply holds these values. -/
def Gathers (θ : List J.Bundle) (b : Name) (u : J.R.Sight) (m : p.Party → J.R.Msg) : J.R.Reply → Prop
  | .first e _ => ∀ B ∈ θ, ∀ s ∈ J.R.zone b, ∀ y : Name → Fin 256 → Short, let B : J.Bundle := B.filter fun z => decide (z.2.1.val < J.R.width b)
      let here (g : Fin J.R.most) := {a ∈ (X.attempts b).toFinset | J.R.group a = g ∧ J.R.slotOf a = s}
      J.R.slots₁.decode (X.crew b) (fun j => B.sum (m j)) s = (B.map fun z => z.1 * ∑ a ∈ here z.2.1, X.R.up₁ (y a z.2.2)).sum →
        ∀ z ∈ B, ∀ a ∈ here z.2.1, e a z.2.2 = y a z.2.2
  | y => Adds b u m y
end Firm.Joint
open Firm Firm.Joint

/-- **The rows of the joined account say what was sent.** On the points of `j`, and with true inputs, they are zero just if each bundle and each later element is that of the terms of
`Run/Forms` under their words, and a revealed entry is the entry of the tally. -/
def JoinedRunRows : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (ε : ℝ) (W : J.World C)
  (G : J.R.Ground) (θ : Name → List J.Bundle) (b : Name) (j : p.Party) (r : J.Record) (h : (J.accounting C).Hand), X.Fine C U.1 ε → J.Ok C → j ∈ X.crew b → Ties W G b →
  (∀ c, (h c).1 = hand U W j c) →
  let K := (J.accounting C).toChecks; let S := joinedRun θ b j r
  (Checks.Sound (G := K) (flat C S) h (Groups.part (G := K) S [] h) ↔
    (∀ y ∈ r.said, let m := RobustTools.Wording.real W.2.words (y.1.sending C U.1 G b j)
      (∀ B ∈ θ b, (sentOf b j y.1 B).sum y.2 = (sentOf b j y.1 B).sum m) ∧ ∀ x, j ∈ (y.1.frame b (.inr x)).P → y.2 (.inr x) = m (.inr x)) ∧
    ∀ e ∈ r.entry, e = RobustTools.Tallying.real W.2.tally (.enter r.now.last j ⟨X.crew b, univ, r.now.name⟩ (r.now.entering C G b j U)) ())
/-- **The joined account follows from the rows for single elements,** on each hand. -/
def JoinedFollows : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] (C : Finset p.Party) (ε : ℝ) (θ : Name → List J.Bundle) (b : Name) (j : p.Party)
  (r : J.Record), X.Ok ε → J.Ok C → Follows C (joinedRun θ b j r) (onRun b j r)
/-- **Under an honest coordinator, entries that do not sum to zero leave a false or missing account,** on values, as in `RunCleared`, if each element of round 1 lies in a bundle.
It has content for bundles whose factors are independent over the values modulo `2^17` and that share no element. For other bundles no reply may meet `Gathers`. -/
def JoinedCleared : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f) (ε : ℝ) (W : J.World C)
  (G : J.R.Ground) (θ : Name → List J.Bundle) (b : Name) (u : J.R.Sight) (d : ℕ → J.R.Dg) (m : ℕ → p.Party → J.R.Msg) (e : p.Party → J.R.Λ)
  (h : p.Party → (J.accounting C).Hand) (y : p.Party → (J.accounting C).Part), X.Fine C U.1 ε → J.Ok C → Ties W G b → (∀ j c, (h j c).1 = hand U W j c) →
  u.said.length = Course.Sight.rounds J.R b → (∀ a ∈ X.attempts b, ∀ c, ∃ B ∈ θ b, ∃ z ∈ B, z.2 = (J.R.group a, c)) →
  let v (n : ℕ) : J.R.Sight := { u with last := d n, said := u.said.take n }
  (∀ n (hn : n < u.said.length), (v n).Takes b u.said[n].1 ∧ Gathers (θ b) b (v n) (m n) u.said[n].1) →
  (∀ j ∈ X.crew b, Checks.Sound (G := (J.accounting C).toChecks)
    (flat C (joinedRun θ b j ⟨u, (List.range u.said.length).map fun n => (v n, m n j), some (e j)⟩)) (h j) (y j)) →
  ∑ j ∈ X.crew b, e j = 0
/-- **The joined account is small, and honest statements are allowed within caps.** It folds at most 2,818 products for each slot of the batch and one more, whatever the number of
attempts. Among up to 25 holders these are at most 25,363, under `8^5`, so a profile may fold them in five levels. It is allowed under caps that hold its rows, its inputs and its folds. A statement of
`Sworn/Wires` keeps what it had. *Small* counts folded products alone. One by one they are rows times places, and the other factors are still formed from `256 · 2,816` terms for each
attempt. The bound on rows counts the bundles once for each message, though round 1 alone has them. -/
def JoinedAdmitted : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] (C : Finset p.Party) (ε : ℝ), X.Ok ε → J.Ok C →
  (∀ (θ : Name → List J.Bundle) (b : Name) (j : p.Party) (r : J.Record), let S := joinedRun θ b j r; let n := (S .word).count; let z := #(J.R.zone b)
    let rows := (flat C S .word).all.length
    n ≤ 2818 * z + 1 ∧ z ≤ p.f + 1 ∧ (p.N ≤ 25 → n ≤ 25363) ∧ rows ≤ r.said.length * ((θ b).length + 14 + z) + z + 1 ∧
    (rows ≤ J.Y.cap → z ≤ J.Y.wide → (0 < n → (∀ k ∈ J.Y.blocks n, 1 ≤ k ∧ k ≤ 8) ∧ n < (J.Y.blocks n).prod ∧ (J.Y.blocks n).length ≤ J.Y.deep) → Allowed C S)) ∧
  (∀ S : J.Statement, Admitted C S → Allowed C fun c => Groups.lone (S c)) ∧ 25363 < 8 ^ 5

end RobustTables
