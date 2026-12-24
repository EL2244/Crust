import Refine.Freshet.Proof.Carry.Spares.Core
import Refine.Freshet.Proof.Carry.Echo.Agree
/-! # Spares and columns -/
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
open Columns Frame

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {g : Group} {d : Dealing.Deal Y.G} {tags : Slice U8}
  {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {R R' : Fresh Y} {p p' : Proc} {r : Told} {grp : prepare.shape.Group}
theorem add_ofFn {n : ℕ} {u : Vals} (h : u.length = n) (w : Fin n → Fq) : addVals u (.ofFn w) = .ofFn ((fun i : Fin n => u[i.val]!) + w) := by
  subst h
  exact List.ext_getElem (by simp [addVals]) fun i h1 h2 => by simp [addVals]
theorem sub_ofFn {n : ℕ} {u : Vals} (h : u.length = n) (w : Fin n → Fq) : subVals (.ofFn ((fun i : Fin n => u[i.val]!) + w)) (.ofFn w) = u := by
  subst h
  exact List.ext_getElem (by simp [subVals]) fun i h1 h2 => by simp [subVals]
theorem sub_sub {u v : Vals} (h : u.length = v.length) : subVals u (subVals u v) = v :=
  List.ext_getElem (by simp [subVals, h]) fun i h1 h2 => by simp [subVals]
theorem parties_map {α : Type} (f : ℕ → α) : Y.s.parties.map f = .ofFn fun j : Party Y => f (j.val + 1) :=
  List.ext_getElem (by simp [Spec.Setting.parties]) fun i h1 h2 => by simp [Spec.Setting.parties, Nat.add_comm]
/-- A refusal ends the process and changes nothing else. -/
theorem refused (h : Rel T a k s t m) (hg : s.group = some grp) (hl : l ∉ Y.C) {x z : DealEchoed} (hx : (s.hall.proc κ l).read = .echoed x)
    (hz : t.hall.proc κ l = .echoed z) (good : p'.Good (groupOf Y a grp)) (gone : p'.read = .gone) (e : Spec.Abort) :
    none = (closed (groupOf Y a grp) T a s κ l (.spares tags) R (s.hall.proc κ l) p' (some (.error e))).1 ∧
      Rel T a k (closed (groupOf Y a grp) T a s κ l (.spares tags) R (s.hall.proc κ l) p' (some (.error e))).2
        (relayed (groupOf Y a grp) κ l R' t (t.hall.proc κ l) (.spares tags) (plainly (.gone, some (.error e)) t)) m := by
  refine ⟨by simp only [closed, hx, gone], rel_quiet h hg hl (c := .spares tags) trivial good rfl (by rw [hx, gone]; rfl)
    (by rw [relayed_notes, hz]; rfl) (by simp only [closed, hx, gone]; exact ⟨rfl, rfl, rfl⟩) (by rw [gone]; trivial) fun b hb => by cases hb⟩
/-- What the reduction gives once the tests pass. -/
theorem below_shows (hl : l ∉ Y.C) (hd : m.HoldsDeal κ l d) {z : DealEchoed} (pass : gate Y.O g z (bytes tags.val) = .ok ())
    (hb : ∀ j : Party Y, j ∈ d.base ↔ j.val + 1 ∈ z.counted.take g.s.t) :
    let base := z.counted.take g.s.t; let z' := filled l (t.out κ) (spareVals T κ d) z; let part (j : Party Y) := z.column g base (j + 1)
    ∀ v ∈ (below T a k (shows g κ l R t z (.spares tags) (bytes tags.val)) m).support, ∃ cols : Party Y → Bytes,
      v.1 = (.spared ⟨z, sortAll Y.O g z.session.shape z.deal z.counted, base⟩, some (.ok (shares Y.O g z' :: .ofFn cols, none)), none, 0,
        { t with
          filled := update t.filled κ (update (t.filled κ) l z'.held.high), parts := update t.parts κ (update (t.parts κ) l part)
          pads := update t.pads κ (update (t.pads κ) l fun j => subVals (.ofFn (R.pad j)) (part j)) }) ∧
      ModelAt κ l m v.2 ∧ v.2.proc κ l = m.proc κ l ∧ ∀ j, let key := z.held.links.out[j.val]!
        let y := pack (if j ∈ Y.C then addVals (rowVals (columnAt (m.proc κ l) d j)) (columnPad Y.O key (36 * Y.G.V)) else .ofFn (R.pad j))
        cols j = (if j = l ∨ j.val + 1 ∈ base then [] else y ++ stamp Y.O key y) ∧
          (¬ (j = l ∨ j.val + 1 ∈ base) → j ∉ Y.C → (v.2.proc κ j).inbox l = some (columnAt (m.proc κ l) d j)) := by
  intro base z' part v hv
  rw [shows, spares_eq, pass] at hv
  simp only [Except.map] at hv
  rw [below_bind, below_ask T a k κ hl, act_spares hd, PMF.pure_bind, below_bind, PMF.mem_support_bind_iff] at hv
  obtain ⟨u, hu, hv⟩ := hv
  obtain ⟨a1, a2, a3⟩ := below_columns hl hd (skip := fun j => j = l ∨ j.val + 1 ∈ base) (fun j => by rw [hb]) _ u hu
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hv
  refine ⟨u.1, ?_, a1, a2, fun j => ⟨(a3 j).1.trans ?_, (a3 j).2⟩⟩
  · have : under g κ l R Y.O (.echoed z') (.spares tags) = next .gone (z'.spares Y.O g (bytes tags.val)) fun y =>
        (.spared y.1, y.2.1 :: y.2.2, none) := rfl
    rw [spares_eq, show gate Y.O g z' (bytes tags.val) = .ok () from pass] at this
    exact congrArg (fun w : Local × Told => ((_, some (.ok (((w.2.bind (·.toOption)).elim [] (·.1[0]!)) :: _, none)), none, 0, _) : Served Y)) this
  · by_cases c : j ∈ Y.C <;> simp only [c, if_true, if_false] <;> rfl
theorem echoed_notes {N N' : Party Y → Notes Y} {q : Dealing.Process Y.G} {z x : DealEchoed} (h : EchoedRel T a g κ l N q z x) {c : Party Y → Bytes}
    (hl : N' l = { N l with columns := c }) (hn : ∀ i ≠ l, N' i = N i) : EchoedRel T a g κ l N' q z x := by
  have links (i) : (N' i).links = (N i).links := by
    by_cases e : i = l
    · rw [e, hl]
    · rw [hn i e]
  refine ⟨by rw [hl]; exact h.session, h.same, { h.held with none := ?_, some := ?_, out := ?_, linked := ?_, sieved := ?_ }, by rw [hl]; exact h.deal⟩
  · rw [hl]; exact h.held.none
  · simp only [links]; rw [hl]; exact h.held.some
  · rw [hl]; exact h.held.out
  · rw [hl]; exact h.held.linked
  · rw [hl]; exact h.held.sieved

end Refine.Freshet.Whole.Spares
