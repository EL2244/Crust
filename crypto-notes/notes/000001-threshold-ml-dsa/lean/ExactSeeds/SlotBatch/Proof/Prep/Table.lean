import ExactSeeds.SlotBatch.Proof.Prep.TableWires
import ExactSeeds.SlotBatch.Proof.ValuesBase
import ExactSeeds.SlotBatch.Statement.KeyEngine
/-! # Sharings of outputs, carried parts, and the slots of Table 1 -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Batch Lines Design Table
open SlotBatch.Proof.Batch (byStock_some)

theorem out_some {N : ℕ} {D : Design N} {y : D.Order} {s x t u} (h : (program y).out s (x, t) = some u) :
    y.slots.holds x t ∧ ∃ w, outWire y s x = some w ∧ u = ⟨inSlot t w, some x, ∅⟩ := by
  obtain ⟨u', a, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨b, a⟩ := Option.ite_none_right_eq_some.1 a
  obtain ⟨w, c, rfl⟩ := Option.map_eq_some_iff.1 a
  exact ⟨b, w, c, rfl⟩
theorem out_of {N : ℕ} {D : Design N} {y : D.Order} {s x t w} (h : y.slots.holds x t) (e : outWire y s x = some w) :
    (program y).out s (x, t) = some ⟨inSlot t w, some x, ∅⟩ :=
  congrArg (Option.map _) ((if_pos h).trans (congrArg (Option.map _) e))
theorem sharings : Sharings := fun N D y s x t => ⟨⟨fun h => by
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨a, w, b, -⟩ := out_some hu
    exact ⟨a, b.trans_ne nofun⟩, fun ⟨a, b⟩ => by
    obtain ⟨w, b⟩ := Option.ne_none_iff_exists'.1 b
    exact (out_of a b).trans_ne nofun⟩, fun u hu => by
  obtain ⟨-, w, b, rfl⟩ := out_some hu
  refine ⟨rfl, rfl, fun t' u' hu' => ?_⟩
  obtain ⟨-, w', b', rfl⟩ := out_some hu'
  cases b.symm.trans b'
  exact fun _ _ => rfl⟩
theorem carriedMade : Carried := fun _ _ _ z _ _ _ _ _ s c _ fits reads outs => by
  obtain ⟨u, hu, tag, slot⟩ := outs _ _ (fits.2.2.2.2.1 _ _ _ reads)
  obtain ⟨a, w, b, rfl⟩ := out_some (x := (z.source s c).2.1) (t := (z.source s c).2.2) hu
  exact Option.some.inj tag ▸ ⟨(Option.ite_none_right_eq_some.1 b).1, slot ▸ a⟩

theorem inSlots : InSlots := fun N D y Λ node table near => by
  have lin {k : SeedEngine.Kind D.base.H D.base.σ} {w : D.setting.Wire k} {t} (h : (program y).Placed False (inSlot t w)) :
      (formIn t ⟨[], [w]⟩).All fun w => w.slot = t ∧ (program y).Placed False w :=
    ⟨nofun, fun _ hw => List.mem_singleton.1 hw ▸ ⟨rfl, h⟩⟩
  refine ⟨fun p => ?_, fun j l i => ?_, fun ι => (within_side y ι).free _, fun s o u hu => ?_⟩
  · have e : (program y).role p = roleIn (G := D.setting) (y.slots.place p) (role y p) := rfl
    rw [e]
    cases p with
    | enter x => simp only [role]; split_ifs <;> trivial
    | node x =>
      simp only [role]
      split_ifs
      swap
      · trivial
      refine ⟨fun t ht => ?_, fun w hw => List.mem_singleton.1 hw ▸ ⟨rfl, (within_bit ..).free _⟩⟩
      obtain ⟨_, hx, rfl⟩ := List.mem_map.1 ht
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨⟨rfl, (within_bit ..).free _⟩, ⟨rfl, (within_bit ..).free _⟩, rfl⟩
    | opens x =>
      simp only [role]
      split_ifs
      exacts [lin ((within_bit ..).free _), trivial]
    | diff l =>
      simp only [role]
      split_ifs with c
      · refine lin ((within_diff y l).placed fun x ⟨a, b⟩ => ?_)
        rw [(table.residues x.1 _ (List.getElem?_eq_getElem b.1)).1 l a.symm]
        exact reads_carried near b
      · trivial
    | power u l e =>
      simp only [role]
      split_ifs
      · exact ⟨fun _ ht => List.mem_singleton.1 ht ▸ ⟨⟨rfl, (within_power ..).free _⟩, ⟨rfl, (within_power ..).free _⟩, rfl⟩, nofun⟩
      · trivial
    | sum l =>
      simp only [role]
      split_ifs
      · exact fun _ hw => List.mem_singleton.1 hw ▸ ((within_drawn _).map _).free _
      · trivial
  · rcases l with c | x
    · show (program y).Placed False (inSlot _ (if _ then _ else _))
      split_ifs
      exacts [(within_kept ..).free _, (within_public _).free _]
    · exact (within_leader y x.1 x.2 i).free _
  · obtain ⟨-, w, b, rfl⟩ := out_some (x := o.1) (t := o.2) hu
    exact (within_out y _ _ _ b).free _

theorem oneSharing : OneSharing := fun N D y Λ node drops keeps table => by
  have home (a : In D.n D.ι ⊕ D.Node) : y.slots.place (a.elim .enter .node) =
      a.elim (fun i => Λ.group y.r i.1.1 i.1.2.1) (node y.r) := by
    cases a
    exacts [(table.entered _).1, table.bits.1 _]
  refine ⟨fun x => ⟨fun t ht => ⟨fun o a h => ?_, fun o a h => ?_⟩, fun o a h => ?_⟩, fun x o a h => ?_, fun x o a h => ?_,
    fun top P i t l h => ?_, fun shown u p l h => ?_⟩
  · rw [home, table.bits.1]; exact ((keeps.nodes y.r x).1 t ht).1 o a h
  · rw [home, table.bits.1]; exact ((keeps.nodes y.r x).1 t ht).2 o a h
  · rw [home, table.bits.1]; exact (keeps.nodes y.r x).2 o a h
  · rw [home, table.bits.2]; exact keeps.opens y.r x o a h
  · rw [home]; exact keeps.gives y.r x o a h
  · exact (byStock_some (drops.nonces y.r ▸ (Option.ite_none_right_eq_some.1 h).2 :)).2.2.2
  · obtain ⟨m, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 h).2
    have := Prod.mk.inj (byStock_some (drops.digits y.r ▸ e :)).2.2.2
    exact ⟨this.1, fun e => ((table.digits u p).1 e).trans this.2.symm⟩

theorem keyOut_some {D : Key.Design} {y : D.Order} {s x t u} (h : (Key.Design.program y).out s (x, t) = some u) :
    y.slots.holds s x t ∧ ∃ w, Key.Design.out y s x = some w ∧ u = ⟨inSlot t w, some x, ∅⟩ := by
  obtain ⟨u', a, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨b, a⟩ := Option.ite_none_right_eq_some.1 a
  obtain ⟨w, c, rfl⟩ := Option.map_eq_some_iff.1 a
  exact ⟨b, w, c, rfl⟩
theorem keySharings : Key.Design.Sharings := fun D y s x t => ⟨⟨fun h => by
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨a, w, b, -⟩ := keyOut_some hu
    exact ⟨a, fun e => by subst e; cases b⟩, fun ⟨a, b⟩ => by
    have e : (Key.Design.program y).out s (x, t) = ((Key.Design.out y s x).map _).map _ := congrArg (Option.map _) (if_pos a)
    rw [e]
    cases s
    exacts [(b rfl).elim, nofun, nofun]⟩, fun u hu => by
  obtain ⟨-, w, b, rfl⟩ := keyOut_some hu
  refine ⟨rfl, rfl, fun t' u' hu' => ?_⟩
  obtain ⟨-, w', b', rfl⟩ := keyOut_some hu'
  cases b.symm.trans b'
  exact fun _ _ => rfl⟩
end ExactSeeds.SlotBatch.Prep.Proof
