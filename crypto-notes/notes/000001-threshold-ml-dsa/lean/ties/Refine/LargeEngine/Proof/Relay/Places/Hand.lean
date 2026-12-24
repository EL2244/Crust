import Refine.LargeEngine.Proof.Relay.Read
import Refine.LargeEngine.Proof.Run.Facts
import Refine.LargeEngine.Proof.Supply.Kit
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof Calls
namespace Places

/-! ## Refusals -/
theorem branch_ok {T : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch (E := Abort) (.Ok x) = ok (.Continue x) := rfl
theorem branch_err {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = ok (.Break (.Err e)) := rfl
theorem residual {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-! ## Readers and corrections -/
theorem allWeights_length (t : Terms) (ρ : Ring) : (allWeights t ρ).length = t.slots.val * t.n.val := by
  simp [allWeights, weightTable, slotsAt, pointsOf, List.length_flatMap, Function.comp_def]
theorem values_rows (d : Desk) (ρ : Ring) : (d.values ρ).rows = d.plan.terms.slots.val * lanes ρ := rfl
theorem values_cols {d : Desk} (h : Valid d.plan.terms) (ρ : Ring) : (d.values ρ).cols = d.plan.terms.n.val * coords ρ := by
  show _ / _ * _ = _
  rw [allWeights_length, Nat.mul_div_cancel_left _ h.slots.1]
theorem reader_spec {r : relay.Relay} {d : Desk} (h : List.Forall₂ (fun a ρ => IsMat ρ a (d.values ρ)) r.readers.val [.Bit, .Small, .Wide, .Q])
    {ρ : Ring} (ne : ρ ≠ .Huge) (i : Usize) (hi : i.val = numberOf ρ) :
    r.readers.index_usize i ⦃ m => IsMat ρ m (d.values ρ) ⦄ := by
  have l : r.readers.val.length = 4 := h.length_eq
  have lt : i.val < 4 := by cases ρ <;> simp only [numberOf] at hi <;> first | omega | exact absurd rfl ne
  step as ⟨m, hm⟩
  subst hm
  have := h.get (i := i.val) (by omega) lt
  cases ρ <;> simp only [numberOf] at hi <;> first | exact absurd rfl ne | simpa [hi] using this
/-- A part of a pool that keeps words beside its drawn vectors. -/
theorem held_sized {P : Plan} {held : List (List Vector)} (h : HeldOk P held) {k i : ℕ} {ρ : Ring} {κ : supply.Kind}
    (hk : k < P.pools.val.length) (e : (partsOf (poolAt P k).1)[i]? = some (ρ, some κ))
    (spare : i = 0 → drawnLanes P k < (poolAt P k).2.val) :
    Sized ((held.getD k []).getD i none) ρ (Desk.keptPlanes P.terms ρ κ) (poolAt P k).2.val := by
  have f := h.2 k (h.1 ▸ hk)
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 e
  have l := f.length_eq
  rw [List.length_zipIdx] at l
  have := f.get (i := i) (by omega) (by simpa using hi)
  simp only [List.get_eq_getElem, List.getElem_zipIdx, e, Desk.Keeps, zero_add] at this
  rw [if_neg fun c => (spare c.1).ne c.2] at this
  rwa [List.getD_eq_getElem _ _ (by omega)]
theorem spare_sized {P : Plan} {held : List (List Vector)} (h : HeldOk P held) {w : Words} {code : program.Code} {n : ℕ} {ρ : Ring}
    {κ : supply.Kind} (s : Spare P w code n) (hn : 1 ≤ n) (e : (partsOf code)[0]? = some (ρ, some κ)) :
    Sized ((held.getD w.pool.val []).getD 0 none) ρ (Desk.keptPlanes P.terms ρ κ) (poolAt P w.pool.val).2.val :=
  held_sized h s.1.1 (s.1.2.1 ▸ e) fun _ => by have := s.2; omega
theorem words_planes {held : List (List Vector)} {w : Words} {i n planes count : ℕ} {ρ : Ring}
    (h : Sized ((held.getD w.pool.val []).getD i none) ρ planes n) : (wordsIn held w i count).planes = planes := by
  obtain ⟨g, e, p, -⟩ := h
  rw [wordsIn, gridAt, e]; exact p
theorem words_count (held : List (List Vector)) (w : Words) (i count : ℕ) : (wordsIn held w i count).count = count := rfl
theorem held_data {r : relay.Relay} {held : List (List Vector)} (h : List.Forall₂ (fun a b => AreData a.val b) r.held.val held) {k i : ℕ}
    {ρ : Ring} {g : Grid} (e : (held.getD k []).getD i none = some (ρ, g)) :
    ∃ v x, r.held.val[k]? = some v ∧ v.val[i]? = some x ∧ IsData x (some (ρ, g)) := by
  have hk : k < held.length := by
    by_contra c
    rw [List.getD_eq_default held _ (by omega)] at e
    cases e
  rw [List.getD_eq_getElem held _ hk] at e
  have hi : i < held[k].length := by
    by_contra c
    rw [List.getD_eq_default _ _ (by omega)] at e
    cases e
  rw [List.getD_eq_getElem _ _ hi] at e
  have l := h.length_eq
  have a : List.Forall₂ IsData _ _ := h.get (i := k) (by omega) hk
  have l' := a.length_eq
  simp only [List.get_eq_getElem] at a l'
  have b := a.get (i := i) (by omega) hi
  simp only [List.get_eq_getElem] at b
  exact ⟨_, _, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), e ▸ b⟩

/-! ## The table -/
section
variable {r : relay.Relay} {d : Desk} {texts texts' replies : List Text} {z : Table} {calls lanes : ℕ}
theorem _root_.Refine.LargeEngine.OnTable.read (h : OnTable r d texts replies z calls lanes) {l : List Bits}
    (ht : List.Forall₂ Reads texts' l) (hl : l.length = d.plan.terms.n.val) : OnTable r d texts' replies { z with texts := l } calls lanes :=
  { h with texts := ⟨ht, hl⟩ }
theorem _root_.Refine.LargeEngine.OnTable.more (h : OnTable r d texts replies z calls lanes) {c l : ℕ} (hc : calls ≤ c) (hl : lanes ≤ l) :
    OnTable r d texts replies z c l :=
  { h with fits := ⟨h.fits.1, by have := h.fits.2; omega⟩
           replies := ⟨h.replies.1, h.replies.2.1, fun x hx => by have := h.replies.2.2 x hx; omega⟩ }
end
/-- What stands before a class: the table, the rules and room for its slices. -/
structure Scene (r : relay.Relay) (d : Desk) (texts replies : List Text) (z : Table) (calls lanes k : ℕ) : Prop where
  table : OnTable r d texts replies z calls lanes
  plan : Formed d.plan
  held : HeldOk d.plan z.held
  room : calls < 2 ^ 50 ∧ lanes < 2 ^ 45 ∧ d.round + k < 2 ^ 50
theorem Scene.read {r d texts texts' replies z calls lanes k} (h : Scene r d texts replies z calls lanes k) {l : List Bits}
    (ht : List.Forall₂ Reads texts' l) (hl : l.length = d.plan.terms.n.val) : Scene r d texts' replies { z with texts := l } calls lanes k :=
  { h with table := h.table.read ht hl }

theorem hand_spec {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ] {r : relay.Relay} {d : Desk}
    {texts : List Text} {replies : Slice Text} {z : Table} {calls lanes : ℕ} {k : Usize} (h : Scene r d texts replies.val z calls lanes k.val)
    (shape : Shape) {x : Option (Planes Self (UScalar ty))} {g : Option Grid} {v : Planes Self (UScalar ty)} {V : Grid} (hx : MayHold ρ x g)
    (hv : Holds ρ v V) (hu : CodeOk d.plan.terms.slots.val (.Source ρ shape))
    (hg : ∀ a ∈ g, a.planes = d.plan.terms.n.val * coords ρ ∧ a.count = V.count)
    (hV : V.planes = (unknowns d.plan.terms ρ (.Wire shape) []).length) :
    relay.Relay.hand H r (shape, k) x v replies ⦃ r' replies' => r'.view = r.view ∧
      OnTable r' d texts replies'.val (d.handed z ρ (.Aimed shape) V.count (d.round + k.val) g (some V)) (calls + 1) (lanes + V.count) ⦄ := by
  have w := Calls.wide (W := words64 H.BaseInst)
  obtain ⟨t, hP, -, c1, c2, c3⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := t.names
  have hf := t.fits.2
  unfold relay.Relay.hand
  step as ⟨a, _, ha⟩
  step with seen_spec H a V ((ha V).2 hv) as ⟨u, hu', _⟩
  step as ⟨i, hi⟩
  have key := (handed_holds.2 H.BaseInst ρ d.plan.terms (.Aimed shape) i hP.terms (informs_holds _ hP.terms).1 hu nofun (by omega)).1
    r.fits u.count x (some u) g (some V) replies z.replies t.fits.1 (by omega) hx hu'
    ⟨hu'.count ▸ hv.caps.2, hu'.count ▸ hg, fun a ha => by cases ha; exact ⟨hV, hu'.count.symm⟩⟩ t.replies.1 t.replies.2.1
    fun l hl => by have := t.replies.2.2 l hl; omega
  rw [← e1] at key
  step with key as ⟨s, f, out, _, k2, k3, k4⟩
  rw [e1, hu'.count, hi, e3] at k2
  refine ⟨⟨e1, e2, e3, e4⟩, t.held, ⟨e1 ▸ k3, by dsimp only; omega⟩, t.readers, t.texts, k2, by simpa [Desk.handed] using t.replies.2.1,
    fun l hl => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
  have := t.replies.2.2 y.1 (List.fst_mem_of_mem_zipIdx hy)
  have := (hand_shape d.plan.terms ρ (.Aimed shape) V.count (d.round + k.val) g (some V) hP.terms).2.2 y.2
  rw [List.length_append]; omega

end Places
end Refine.LargeEngine
