import Refine.Freshet.Proof.Carry.Echo.Agree
import Refine.Freshet.Proof.Carry.Oracles
import Refine.Freshet.Proof.Carry.Columns
/-! # Both decisions exist as values of the model -/
noncomputable section
namespace Refine.Freshet.Whole.Echo
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {g : Group} {κ : Fin Y.U} {l : Party Y}

omit [Lock] in
theorem chosen_spec {α : Type} {p : α → Prop} (h : ∃ x, p x) : ∃ x, chosen p = some x ∧ p x := ⟨h.choose, dif_pos h, h.choose_spec⟩
theorem keyLots_lt (ok : Y.Ok) : Y.shape.keyLots < Y.lots := by
  have n := ok.size.1
  have v : 1 ≤ Y.K * Y.row.L * (Y.s.f + 1) := Nat.mul_pos (Nat.mul_pos ok.keys.1 ok.keys.2) (Nat.succ_pos _)
  have : 1 ≤ Y.G.ny := (Nat.le_div_iff_mul_le (by show 0 < Y.s.n; omega)).2 (by
    show 1 * Y.s.n ≤ Y.K * Y.row.L * (Y.s.f + 1) + Y.s.n - 1; omega)
  show _ < Y.shape.keyLots + Y.G.ny + _
  omega
/-- The lots that a digest makes dealer i keep. -/
theorem sort_facts (ok : Y.Ok) (hg : g.s = Y.s) (deal : Bytes) (i : ℕ) : let t := sort Y.O g Y.shape deal i
    (∀ k < Y.K, t.keys[k]! < Y.shape.keyLots ∧ t.keys[k]! / (1 + Y.shape.spareKeys) = k) ∧ t.kept.length = Y.G.ny ∧ t.kept.Nodup ∧
      ∀ n, Y.shape.keyLots ≤ t.kept.getD n Y.shape.keyLots ∧ t.kept.getD n Y.shape.keyLots < Y.lots := by
  intro t
  have z := Oracle.sizes_shape ok hg
  obtain ⟨a1, -, a3, a4, a5⟩ := Laying.sort_parts (O := Y.O) (g := g) (sh := Y.shape) deal i
  rw [z.keys] at a4
  refine ⟨fun k hk => ⟨?_, a4 k hk⟩, a3.trans z.kept, (List.nodup_append.1 (a1.nodup_iff.2 List.nodup_range)).2.1, fun n => ?_⟩
  · rw [Shape.keyLots, z.keys, ← Nat.div_lt_iff_lt_mul (by omega), a4 k hk]; exact hk
  · by_cases h : n < t.kept.length
    · rw [List.getD_eq_getElem _ _ h]
      exact ⟨a5 _ (List.getElem_mem _), z.lots ▸ List.mem_range.1 (a1.subset (List.mem_append_right _ (List.getElem_mem _)))⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
      exact ⟨le_rfl, keyLots_lt ok⟩
theorem deal_exists (ok : Y.Ok) (hg : g.s = Y.s) (x : DealEchoed) (got : Party Y → Option (Got Y)) : ∃ d, DealIs g x got d := by
  have f := fun i : Party Y => sort_facts ok hg x.deal (i.val + 1)
  let S := Finset.univ.filter fun i : Party Y => i.val + 1 ∈ x.counted
  let v (i : Party Y) : Got Y := if i ∈ S then (got i).getD 0 else 0
  exact ⟨⟨S, fun i => (v i).1, fun i => (v i).2, fun i k => ⟨_, ((f i).1 k k.isLt).1.trans (keyLots_lt ok)⟩, fun i n => ⟨_, ((f i).2.2.2 n).2⟩⟩,
    fun i => ⟨by simp [S], rfl, fun _ => rfl, fun _ => rfl⟩⟩
theorem deal_ok (ok : Y.Ok) (hg : g.s = Y.s) {x : DealEchoed} {got : Party Y → Option (Got Y)} {d : Dealing.Deal Y.G} (h : DealIs g x got d)
    (hr : g.s.Rising x.counted) (hc : g.s.t ≤ x.counted.length) : d.Ok := by
  refine ⟨?_, fun i => ?_⟩
  · have : x.counted.toFinset ⊆ d.counted.image fun i => i.val + 1 := fun i hi => by
      have hi := List.mem_toFinset.1 hi
      obtain ⟨j, rfl⟩ := party_of hg hr hi
      exact Finset.mem_image.2 ⟨j, (h j).1.2 hi, rfl⟩
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [List.toFinset_card_of_nodup (hr.1.imp Nat.ne_of_lt)] at this
    rw [hg] at hc
    exact hc.trans this
  · obtain ⟨f1, f2, f3, f4⟩ := sort_facts ok hg x.deal (i.val + 1)
    obtain ⟨-, -, h3, h4⟩ := h i
    refine ⟨fun k => h3 k ▸ (f1 k k.isLt).1, fun k k' e => Fin.ext ?_, fun n => h4 n ▸ (f4 n).1, fun n hn n' hn' e => ?_⟩
    · rw [← (f1 k k.isLt).2, ← (f1 k' k'.isLt).2, ← h3, ← h3, e]
    · have hn : n < Y.G.ny := hn
      have hn' : n' < Y.G.ny := hn'
      have e := congrArg Fin.val e
      rw [Dealing.Deal.kept, Dealing.Deal.kept, h4, h4] at e
      dsimp only at e
      rw [min_eq_left hn.le, min_eq_left hn'.le, List.getD_eq_getElem _ _ (f2 ▸ hn), List.getD_eq_getElem _ _ (f2 ▸ hn')] at e
      exact f3.getElem_inj_iff.1 e

omit [Lock] in
theorem readPlan_ok {sh : Shape} {S : List ℕ} {r : Bytes} {y : Plan} (h : readPlan g sh S r = .ok y) :
    y.makers.length = g.s.f + 1 ∧ g.s.Rising y.makers ∧ y.passing.Nodup ∧ y.passing ⊆ S ∧ y.makers ⊆ y.passing := by
  unfold readPlan at h
  dsimp only at h
  split_ifs at h with c d
  cases h
  refine ⟨?_, d⟩
  have := not_lt.1 fun e => c (.inl e)
  simp only [numbers, cut, List.length_map, List.length_take, List.length_drop]
  omega
omit [Lock] in
theorem readPlan_keys {sh sh' : Shape} (h : sh.keys = sh'.keys) : readPlan g sh = readPlan g sh' := by
  funext S r; unfold readPlan; rw [h]
theorem listed_parties {L : List ℕ} (nd : L.Nodup) (hL : ∀ i ∈ L, 1 ≤ i ∧ i ≤ Y.s.n) {n : ℕ} (hn : L.length = n) :
    ∃ e : Fin n ↪ Party Y, L = List.ofFn fun i => (e i).val + 1 := by
  subst hn
  have b (i : Fin L.length) := hL _ (List.getElem_mem i.isLt)
  refine ⟨⟨fun i => ⟨L[i.val] - 1, by have := b i; omega⟩, fun i j e => ?_⟩, List.ext_getElem (by simp) fun i h _ => ?_⟩
  · have := congrArg Fin.val e; have := b i; have := b j
    refine Fin.ext ((nd.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).1 ?_)
    dsimp only at *; omega
  · have := b ⟨i, h⟩
    rw [List.getElem_ofFn]
    exact (Nat.sub_add_cancel this.1).symm
theorem plan_exists (hg : g.s = Y.s) {sh : Shape} {S : List ℕ} (hS : g.s.Rising S) {r : Bytes} {y : PlanEchoed} (h : readPlan g sh S r = .ok y.plan)
    (d : Dealing.Deal Y.G) : ∃ π, PlanIs y d π := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := readPlan_ok h
  rw [hg] at a1 a2 hS
  have p : 0 < y.plan.passing.length := List.length_pos_of_mem (a5 (List.getElem_mem (show 0 < y.plan.makers.length by omega)))
  obtain ⟨P, hP⟩ := listed_parties (Y := Y) a3 (fun i hi => hS.2 i (a4 hi)) (Nat.sub_add_cancel p).symm
  obtain ⟨K, hK⟩ := listed_parties (Y := Y) (a2.1.imp Nat.ne_of_lt) a2.2 a1
  exact ⟨⟨d, _, P, fun _ => K, fun k => y.plan.sums[k.val]!, fun v j => spin Y.O y.digest v j⟩, rfl, hP, fun _ => hK, fun _ => rfl, fun _ _ => rfl⟩
theorem plan_ok {sh : Shape} {S : List ℕ} {r : Bytes} {y : PlanEchoed} (h : readPlan g sh S r = .ok y.plan) {π : Dealing.Plan Y.G}
    (hπ : PlanIs y π.deal π) (hd : ∀ i : Party Y, i ∈ π.deal.counted ↔ i.val + 1 ∈ S) : π.Ok := by
  obtain ⟨-, -, -, a4, a5⟩ := readPlan_ok h
  obtain ⟨-, b2, b3, -⟩ := hπ
  refine ⟨fun i => (hd _).2 (a4 (b2 ▸ List.mem_ofFn.2 ⟨i, rfl⟩)), fun k i => ?_⟩
  obtain ⟨j, e⟩ := List.mem_ofFn.1 (b2 ▸ a5 (b3 k ▸ List.mem_ofFn.2 ⟨i, rfl⟩))
  exact ⟨j, Fin.ext (Nat.succ_injective e)⟩

variable {N N' : Party Y → Notes Y} {p p' : Dealing.Process Y.G} {z x : Held}
/-- What a party holds stays tied while it notes further strings. -/
theorem held_mono (h : HeldRel T a g κ l N p z x) (sid : (N' l).sid = (N l).sid) (got : (N' l).got = (N l).got)
    (hashed : (N l).hashed ⊆ (N' l).hashed) (links : ∀ i, (N' i).links = (N i).links) (same : p'.got = p.got) : HeldRel T a g κ l N' p' z x :=
  { h with
    none := by rw [got, same]; exact h.none
    some := fun i y hy => by
      obtain ⟨u, m, a1, a2, a3, a4, a5, ⟨f, b1, b2⟩, a7⟩ := h.some i y (got ▸ hy)
      rw [sid, links, same]
      exact ⟨u, m, a1, a2, a3, a4, a5, ⟨f, List.Subset.trans b1 hashed, b2⟩, a7⟩
    out := by rw [sid, links]; exact h.out
    linked := by rw [sid]; exact h.linked
    sieved := by rw [sid]; exact h.sieved }
/-- Points are missing on both sides or on none. -/
theorem low_nil (ok : Y.Ok) (hg : g.s = Y.s) (h : HeldRel T a g κ l N p z x) (i : Party Y) :
    (x.low[i.val]! = [] ↔ (N l).got i = none) ∧ (z.low[i.val]! = [] ↔ (N l).got i = none) := by
  cases e : (N l).got i with
  | none => exact ⟨iff_of_true (h.none i e).2.1 rfl, iff_of_true (h.none i e).2.2.2.1 rfl⟩
  | some y =>
    obtain ⟨u, m, -, a2, -, -, -, -, a7⟩ := h.some i y e
    have pos : 0 < Y.shape.low g := Nat.succ_pos _
    have hx : x.low[i.val]! ≠ [] := List.ne_nil_of_length_pos (by rw [a2, lowOf_length ok hg]; exact pos)
    refine ⟨iff_of_false hx nofun, iff_of_false ?_ nofun⟩
    split_ifs at a7
    · exact a7.1 ▸ hx
    · exact List.ne_nil_of_length_pos (by rw [a7.2.2.2.1, List.length_replicate]; exact pos)
/-- A dealer whose points are held was taken under the noted header. -/
theorem took_of (h : HeldRel T a g κ l N p z x) {i : Party Y} (hi : (N l).got i ≠ none) : Took T a g κ (N l) i x.headers[i.val]! := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨u, m, -, -, -, -, -, ⟨f, b1, b2, b3, b4, b5⟩, a7⟩ := h.some i y e
  refine ⟨f, b1, b2, b3, b4, e.trans (congrArg some ?_)⟩
  by_cases c : i ∈ Y.C
  · exact (b5 c).trans (if_pos c).symm
  · rw [if_neg c] at a7
    exact a7.2.2.1.trans (if_neg c).symm
theorem took_mono {n n' : Notes Y} {i : Party Y} {hd : Bytes} (h : Took T a g κ n i hd) (sid : n'.sid = n.sid) (got : n'.got = n.got)
    (hashed : n.hashed ⊆ n'.hashed) : Took T a g κ n' i hd := by
  obtain ⟨f, b1, b2⟩ := h
  rw [Took, sid, got]
  exact ⟨f, List.Subset.trans b1 hashed, b2⟩

end Refine.Freshet.Whole.Echo
