import Refine.Yedoma.Proof.Party
/-! # The premises on names in the claims on joins and passes can be met -/
namespace Refine.Yedoma.Witness
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.ExactSeeds (BatchReq)
open _root_.ExactSeeds.Protocol (Local Item)

/-- **Names for a batch.** Take a sound pool, an order, numbers for the batch and the run, sets for the request, and a last digest that no held item, attempt or carried part bears. Some naming
reads the pool in a memory that has not joined the batch, reads the order as a request with these sets, and numbers the items of a pass. -/
theorem asks_met (p : Profile) (P : Pool) (S : P.Sound p) (o : Order) (N b n : ℕ) (prep online) (g : Tag)
    (new : ∀ y ∈ P.parts.map (·.name) ++ P.gates.map (·.name) ++ P.attempts.map (·.name) ++ o.carried.map (·.1), y.batch ≠ g) :
    ∃ (ν : Naming) (L : Local N) (r : BatchReq N), ν.Reads b n P L ∧ L.joined b = none ∧ ν.Asks b P o r ∧ r.prep = prep ∧ r.online = online ∧
      ν.Numbers b o g := by
  obtain ⟨code, inj⟩ : ∃ f : Name → ℕ, Function.Injective f := by
    have : Countable Name := (show Function.Injective fun x : Name => (x.batch.val.map (·.val), x.index) from fun x y e => by
      cases x; cases y
      simp only [Prod.mk.injEq] at e
      obtain ⟨e, rfl⟩ := e
      congr 1
      exact Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ h => UScalar.eq_of_val_eq h) e)).countable
    exact exists_injective_nat Name
  let number (first : ℕ) (x : Name) : ℕ × ℕ := if x.batch = g ∧ first ≤ x.index then (b, x.index - first) else (b + 1 + code x, 0)
  have apart (first) : Function.Injective (number first) := fun x y e => by
    simp only [number] at e
    split_ifs at e with c d d <;> obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    · cases x; cases y
      simp only [Name.mk.injEq] at *
      exact ⟨c.1.trans d.1.symm, by omega⟩
    · omega
    · omega
    · exact inj (by omega)
  have old (first) {x : Name} (h : x.batch ≠ g) : (number first x).1 ≠ b := by
    simp only [number, if_neg fun c : x.batch = g ∧ first ≤ x.index => h c.1]
    omega
  let first : Item → ℕ | .kept => 0 | .fresh => o.index .Fresh 0 | .gate => o.gate 0
  let ν : Naming := ⟨fun k => number (first k), number (o.index .Low 0), fun _ => apart _, apart _⟩
  simp only [List.forall_mem_append, List.forall_mem_map] at new
  refine ⟨ν, ⟨[], [], fun k y =>
    if h : ∃ x ∈ P.parts, itemOf x.item.kind = k ∧ ν.part x = y then ν.hold b h.choose.state
    else if h : k = .gate ∧ ∃ x ∈ P.gates, ν.item k x.name = y then ν.hold n h.2.choose.state else .gone,
    fun y => decide (∃ a ∈ P.attempts, a.started = false ∧ ν.attempt a.name = y), fun _ => none, []⟩,
    ⟨prep, online, o.kept.length, o.fresh.length, o.gates, _⟩, ⟨fun x hx => ?_, fun x hx => ?_, fun k y ne => ?_, fun y => by simp⟩, rfl,
    ⟨⟨rfl, rfl, rfl⟩, rfl, fun c h => old _ (new.2 c h), fun x h => old _ (new.1.1.1 x h), fun x h => old _ (new.1.1.2 x h),
      fun x h => old _ (new.1.2 x h)⟩, rfl, rfl, ?_⟩
  · have h : ∃ z ∈ P.parts, itemOf z.item.kind = itemOf x.item.kind ∧ ν.part z = ν.part x := ⟨x, hx, rfl, rfl⟩
    dsimp only
    rw [dif_pos h, Proof.part_inj S h.choose_spec.1 hx h.choose_spec.2.1 h.choose_spec.2.2]
  · have h : Item.gate = .gate ∧ ∃ z ∈ P.gates, ν.item .gate z.name = ν.item .gate x.name := ⟨rfl, x, hx, rfl⟩
    dsimp only
    rw [dif_neg (fun ⟨z, _, e, _⟩ => Proof.item_not_gate _ e), dif_pos h,
      Proof.same_of_name S.names.2.1 h.2.choose_spec.1 hx (ν.apart.1 _ h.2.choose_spec.2)]
  · dsimp only at ne
    split at ne
    · exact .inl ‹_›
    · split at ne
      · exact .inr (.inl ‹_›)
      · exact (ne rfl).elim
  · refine ⟨fun i _ => ?_, fun i _ => ?_, fun i _ => ?_, fun i _ => ?_⟩ <;> simp [ν, number, first, Order.gate, Order.index] <;> omega
end Refine.Yedoma.Witness
