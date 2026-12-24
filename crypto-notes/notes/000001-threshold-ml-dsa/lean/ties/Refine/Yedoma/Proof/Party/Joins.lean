import Refine.Yedoma.Proof.Party.Model
import Refine.Yedoma.Proof.Pool.Rules
import Refine.Yedoma.Proof.Pool.PassesMembers
/-! # A request that passes is one that the model admits, and each pool has a reading -/
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.ExactSeeds.Protocol (Local Hold Item partsOf newOf)
open profile (Kind)

theorem inside {a b : U32} (h : a &&& b = a) {j : ℕ} (hj : a.val.testBit j) : b.val.testBit j := by
  have : (a.val &&& b.val).testBit j := by rw [← UScalar.val_and, h]; exact hj
  rw [Nat.testBit_and] at this
  simpa [hj] using this

theorem named_inj {ν : Naming} {b : ℕ} {k : Kind} {x y : Named} (hx : ∀ z, x = .carried z → (ν.item (itemOf k) z).1 ≠ b)
    (hy : ∀ z, y = .carried z → (ν.item (itemOf k) z).1 ≠ b) (e : ν.named b k x = ν.named b k y) : x = y := by
  cases x <;> cases y <;> simp only [Naming.named] at e
  · cases e; rfl
  · exact (hy _ rfl (by rw [← e])).elim
  · exact (hx _ rfl (by rw [e])).elim
  · rw [ν.apart.1 _ e]

theorem joinsAsModel : JoinsAsModel := by
  intro p τ st i ν b n P L k admitted salt bytes q o places r valid fits me S R ad asks prep online party joined made
  obtain ⟨-, adm, out, formed, sets, ok, -⟩ := admit_ok ad
  have sz := valid.sizes
  have small : q.preparers.val < 2 ^ p.n := by
    rw [← fits.2.1]
    refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
    by_contra bit
    have j32 : j < 32 := by
      by_contra big
      exact bit (Nat.testBit_lt_two_pow (q.preparers.hBounds.trans_le (Nat.pow_le_pow_right (by omega) (by simpa using big))))
    have := adm.1.2.2.2.2.1 j (Finset.mem_union_left _ (by simpa [SeedEngine.members, j32] using bit))
    omega
  have cM : (among p.n q.preparers).card = p.m := (card_among (by omega) small).trans sets.1
  obtain ⟨held, -⟩ := Proof.join_reads (Γ := p.model) rfl S R ok asks
  have old (c : Kind) (a : Named) (ha : (a, c) ∈ o.named) (z) (e : a = .carried z) : (ν.item (itemOf c) z).1 ≠ b :=
    asks.old.1 (z, c) (Proof.mem_carried.2 (e ▸ ha))
  have sub (f : Named × Named → Named) (c : Kind) (hf : ∀ a, [(f a, c)].Sublist [(a.1, Kind.Kept), (a.2, Kind.Fresh)]) :
      (o.attempts.map fun a => ν.named b c (f a)).Nodup ∧ ∀ a ∈ o.attempts, (f a, c) ∈ o.named := by
    have s : (o.attempts.map fun a => (f a, c)).Sublist o.named := by
      unfold Order.named
      induction o.attempts with
      | nil => simp
      | cons a l ih => simpa using (hf a).append ih
    have mem : ∀ a ∈ o.attempts, (f a, c) ∈ o.named := fun a ha => s.subset (List.mem_map_of_mem ha)
    refine ⟨List.Nodup.of_map (f := id) ?_, mem⟩
    rw [List.map_id]
    have nd := formed.once.1.sublist s
    refine (List.nodup_map_iff_inj_on (List.Nodup.of_map _ nd)).2 fun x hx y hy e => ?_
    exact List.inj_on_of_nodup_map nd hx hy (by rw [named_inj (old c _ (mem x hx)) (old c _ (mem y hy)) e])
  refine ⟨?_, by rw [prep]; exact cM, by rw [party]; exact joined, ?_, fun c => ⟨?_, fun x hx => ?_⟩⟩
  · rw [prep]
    refine mem_among.2 ?_
    rw [← me]
    have := adm.1.2.2.2.2.2.1
    simp only [SeedEngine.targets, out, Finset.mem_union, SeedEngine.members, Finset.mem_filter] at this
    simpa using this.resolve_right (by simp) |>.2
  · rw [online, prep]
    change if p.fixed = true then _ else _
    split
    · next f =>
      refine ⟨_, rfl, ?_⟩
      split
      · next lt =>
        refine ⟨fun j hj => mem_among.2 (inside sets.2.1 (mem_among.1 hj)), ?_⟩
        refine (card_among (by omega) ?_).trans (by rw [sets.2.2, if_pos ⟨f, lt⟩]; rfl)
        exact Nat.lt_pow_two_of_testBit _ fun j hj => by
          by_contra bit
          have := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by omega) hj))
          rw [inside sets.2.1 (by simpa using bit)] at this
          cases this
      · exact ⟨subset_rfl, cM.trans (by change p.m = p.t; omega)⟩
    · rfl
  · cases c <;> simp only [partsOf, asks.attempts, List.map_map, Function.comp_def]
    · exact (sub (·.1) .Kept (by simp)).1
    · exact (sub (·.2) .Fresh (by simp)).1
    · exact List.nodup_nil
  · split
    · next e =>
      have one (f : Named × Named → Named) (c : Kind) (hm : ∀ a ∈ o.attempts, (f a, c) ∈ o.named) (a) (ha : a ∈ o.attempts)
          (e : (ν.named b c (f a)).1 = b) : (ν.named b c (f a)).2 < (o.news c).length := by
        have := formed.range _ (hm a ha)
        cases z : f a with
        | new j => simpa [z, Naming.named] using this
        | carried y => exact (old c _ (hm a ha) y z (by simpa [z, Naming.named] using e)).elim
      cases c <;> simp only [partsOf, asks.attempts, List.map_map, Function.comp_def, List.mem_map, List.not_mem_nil] at hx
      all_goals obtain ⟨a, ha, rfl⟩ := hx
      · simpa [newOf, asks.counts.1, Order.news] using one (·.1) .Kept (sub (·.1) .Kept (by simp)).2 a ha e
      · simpa [newOf, asks.counts.2.1, Order.news] using one (·.2) .Fresh (sub (·.2) .Fresh (by simp)).2 a ha e
    · next ne =>
      obtain ⟨free, y, hy, -, rfl, e1, e2⟩ := held c x hx ne
      refine ⟨by rw [party]; exact free, ?_⟩
      have := made y hy
      rwa [Origin.Made, e1, e2, ← prep, ← online] at this

theorem readable : Readable := by
  intro p P S N b n
  obtain ⟨code, inj⟩ : ∃ f : Name → ℕ, Function.Injective f := by
    have : Countable Name := (show Function.Injective fun x : Name => (x.batch.val.map (·.val), x.index) from fun x y e => by
      cases x; cases y
      simp only [Prod.mk.injEq] at e
      obtain ⟨e, rfl⟩ := e
      congr 1
      exact Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ h => UScalar.eq_of_val_eq h) e)).countable
    exact exists_injective_nat Name
  let ν : Naming := ⟨fun _ x => (code x, 0), fun x => (code x, 0), fun _ _ _ e => inj (Prod.mk.inj e).1, fun _ _ e => inj (Prod.mk.inj e).1⟩
  refine ⟨ν, ⟨[], [], fun k y =>
    if h : ∃ x ∈ P.parts, itemOf x.item.kind = k ∧ ν.part x = y then ν.hold b h.choose.state
    else if h : k = .gate ∧ ∃ x ∈ P.gates, ν.item k x.name = y then ν.hold n h.2.choose.state else .gone,
    fun y => decide (∃ a ∈ P.attempts, a.started = false ∧ ν.attempt a.name = y), fun _ => none, []⟩, fun x hx => ?_, fun x hx => ?_,
    fun k y ne => ?_, fun y => by simp⟩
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

end Refine.Yedoma.PartyProof
