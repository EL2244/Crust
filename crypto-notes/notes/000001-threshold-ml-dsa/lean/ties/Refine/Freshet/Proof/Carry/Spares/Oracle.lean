import Refine.Freshet.Proof.Carry.Values
/-! # The oracles of the step that opens the spares -/
noncomputable section
namespace Refine.Freshet.Whole.Spares
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label)
open Refine.RangeKeys (list_ext! range_map_get cut_get append_get! take_get! drop_get! lagrange_length cut_length)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get ofFn_get flatten_get flatten_length cut_flatten)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points blend subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}

variable {T : Y.Table} {a : Rho × Mat} {κ : Fin Y.U} {sid own : Bytes} {pd : Dig}
/-- The labels under which the tables answer. -/
def tabledLabels : List String := ["freshet/commit", "freshet/draw", "freshet/table", "freshet/digest", "freshet/multipliers",
  "freshet/tag", "freshet/check", "freshet/key", "freshet/salt", "freshet/pad", "freshet/rho"]
theorem form_label {z : Point Y.G} {s x} (h : form κ sid own pd z = some (s, x)) : s ∈ tabledLabels := by
  unfold form at h
  split at h <;> (try split at h) <;> cases h <;> simp [tabledLabels]
/-- Under another label the oracles of a call answer by its marks alone. -/
theorem tabled_at {k : Mark} {s : String} {x : Bytes} (hs : label s ∉ tabledLabels.map label)
    (hk : ∀ s', label s' = label s → (k s' x).isSome → s' = s) :
    (tabled a T κ sid own pd k).g (label s) x = ((k s x).elim (Y.O.g (label s) x) fun e => (e.1[·]!)) ∧
    ∀ n, (tabled a T κ sid own pd k).values (label s) x n = (k s x).elim (Y.O.values (label s) x n) fun e => (e.2[·]!) := by
  have no : ∀ s', label s' = label s → ¬ ∃ z, form κ sid own pd z = some (s', x) := fun s' e ⟨z, hz⟩ =>
    hs (e ▸ List.mem_map_of_mem (form_label hz))
  have rho : ∀ s', label s' = label s → s' ≠ "freshet/rho" := fun s' e c =>
    hs (e ▸ c ▸ List.mem_map_of_mem (by simp [tabledLabels]))
  obtain ⟨b1, -, b2⟩ := marked_g (O := Y.O) (k := fun s _ => if s = "freshet/rho" then some (.ofFn a.1, []) else none) (s := s) (x := x)
    fun s' e c => by simp [rho s' e] at c
  simp only [if_neg (rho s rfl), Option.elim_none] at b1 b2
  obtain ⟨c1, -, c2⟩ := marked_g (O := based Y a) (k := k.or fun s x =>
      if h : ∃ z, form κ sid own pd z = some (s, x) then some (shown h.choose (T h.choose)) else none) (s := s) (x := x)
    fun s' e c => hk s' e (by simpa only [Mark.or, dif_neg (no s' e), Option.or_none] using c)
  simp only [Mark.or, dif_neg (no s rfl), Option.or_none] at c1 c2
  exact ⟨c1.trans (congrArg (fun y => (k s x).elim y _) b1), fun n => (c2 n).trans (congrArg (fun y => (k s x).elim y _) (b2 n))⟩
theorem padMark_other {k : List Bytes} {pads : Party Y → Option Vals} {s : String} (h : s ≠ "freshet/column") (x : Bytes) :
    padMark k pads s x = none := by
  refine List.findSome?_eq_none_iff.2 fun m hm => ?_
  obtain ⟨j, -, e⟩ := List.mem_filterMap.1 hm
  obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact if_neg fun c => h c.1
theorem padMark_at {k : List Bytes} {pads : Party Y → Option Vals} {j : Party Y} (h : ∀ j' : Party Y, k[j'.val]! = k[j.val]! → pads j' = pads j) :
    padMark k pads "freshet/column" k[j.val]! = (pads j).map fun v => ([], v) := by
  have one : ∀ m ∈ (List.finRange Y.s.n).filterMap fun j => (pads j).map fun v => Mark.on "freshet/column" (· = k[j.val]!) ([], v),
      ∀ y, m "freshet/column" k[j.val]! = some y → (pads j).map (fun v => ([], v)) = some y := fun m hm y hy => by
    obtain ⟨j', -, e⟩ := List.mem_filterMap.1 hm
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
    unfold Mark.on at hy
    split at hy
    · rename_i c; rw [← h j' c.2.symm, hv]; exact hy
    · cases hy
  cases e : padMark k pads "freshet/column" k[j.val]! with
  | some y => obtain ⟨m, hm, e⟩ := List.exists_of_findSome?_eq_some e; exact (one m hm y e).symm
  | none =>
    cases hv : pads j with
    | none => rfl
    | some v =>
      have := List.findSome?_eq_none_iff.1 e (Mark.on "freshet/column" (· = k[j.val]!) ([], v))
        (List.mem_filterMap.2 ⟨j, List.mem_finRange j, by rw [hv]; rfl⟩)
      simp [Mark.on] at this
variable {k : List Bytes} {pads : Party Y → Option Vals}
theorem padded_plain {s : String} (hs : label s ∉ tabledLabels.map label) (h : label s ≠ label "freshet/column") :
    (∀ x n, bytesG (tabled a T κ sid own pd (padMark k pads)) s x n = bytesG Y.O s x n) ∧
    ∀ x e n, valsG (tabled a T κ sid own pd (padMark k pads)) s x e n = valsG Y.O s x e n := by
  have none : ∀ s', label s' = label s → ∀ x, padMark k pads s' x = none := fun s' e => padMark_other fun c => h (by rw [← e, c])
  have both x := tabled_at (T := T) (a := a) (κ := κ) (sid := sid) (own := own) (pd := pd) (k := padMark k pads) (x := x) hs
    fun s' e c => by simp [none s' e] at c
  simp only [none s rfl, Option.elim_none] at both
  exact ⟨fun x n => by rw [bytesG, (both x).1, bytesG], fun x e n => by rw [valsG, (both x).2, valsG]⟩
/-- The pad of a column is the marked one, if there is one. -/
theorem padded_column {j : Party Y} (h : ∀ j' : Party Y, k[j'.val]! = k[j.val]! → pads j' = pads j) {n : ℕ} (hn : ∀ v ∈ pads j, v.length = n) :
    columnPad (tabled a T κ sid own pd (padMark k pads)) k[j.val]! n = (pads j).getD (columnPad Y.O k[j.val]! n) := by
  have := (tabled_at (T := T) (a := a) (κ := κ) (sid := sid) (own := own) (pd := pd) (k := padMark k pads) (s := "freshet/column")
    (x := k[j.val]!) (by decide) fun s' _ c => by_contra fun e => by simp [padMark_other e] at c).2 0
  rw [columnPad, valsG, this, padMark_at h]
  cases e : pads j with
  | none => rfl
  | some v => exact list_ext! (by simp [hn v e]) fun i hi => range_map_get _ (by simpa using hi)

/-- The tests of the step, and the shares that it opens. -/
def gate (O : Oracles) (g : Group) (x : DealEchoed) (tags : Bytes) : Except Spec.Abort Unit := do
  x.session.on g
  x.held.links.hold O g x.deal tags
def shares (O : Oracles) (g : Group) (x : DealEchoed) : Bytes :=
  let sh := x.session.shape; let sorted := sortAll O g sh x.deal x.counted
  pack (x.counted.flatMap (fun i => seedsOf x.held.low[i - 1]! sorted[i - 1]!.spare ++
      seedsOf (x.held.low[i - 1]!.drop (sh.openingsAt g)) (sorted[i - 1]!.spare.take (sh.keys * sh.spareKeys))) ++
    x.counted.flatMap fun i => spotSums O g sh x.deal i (gather g x.held.high[i - 1]! sorted[i - 1]!.spare))
theorem spares_eq (O : Oracles) (g : Group) (x : DealEchoed) (tags : Bytes) : x.spares O g tags = (gate O g x tags).map fun _ =>
    (⟨x, sortAll O g x.session.shape x.deal x.counted, x.counted.take g.s.t⟩, shares O g x,
      g.s.parties.map (x.covered O g (x.counted.take g.s.t))) := by
  unfold DealEchoed.spares gate
  cases x.session.on g with
  | error e => rfl
  | ok _ => cases h : x.held.links.hold O g x.deal tags <;> simp only [h] <;> rfl
theorem padded_spares (g : Group) (x : DealEchoed) : let O := tabled a T κ sid own pd (padMark k pads)
    (∀ tags, gate O g x tags = gate Y.O g x tags) ∧ sortAll O g = sortAll Y.O g ∧ shares O g x = shares Y.O g x ∧ stamp O = stamp Y.O := by
  intro O
  have e1 : echoTag O = echoTag Y.O := by funext k d; exact (padded_plain (by decide) (by decide)).1 ..
  have e2 : sort O = sort Y.O := by
    funext g sh d i; simp only [sort, O, (padded_plain (s := "freshet/spares") (by decide) (by decide)).2]
  have e3 : spotSums O = spotSums Y.O := by
    funext g sh d i v; simp only [spotSums, O, (padded_plain (s := "freshet/spot") (by decide) (by decide)).2]
  have e4 : sortAll O g = sortAll Y.O g := by funext sh d S; simp only [sortAll, e2]
  refine ⟨fun tags => by simp only [gate, Links.hold, e1], e4, by simp only [shares, e3, e4], ?_⟩
  funext k d; exact (padded_plain (by decide) (by decide)).1 ..

end Refine.Freshet.Whole.Spares
