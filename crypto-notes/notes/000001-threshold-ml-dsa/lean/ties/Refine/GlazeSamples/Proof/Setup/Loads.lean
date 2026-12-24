import Refine.GlazeSamples.Statement.SetupRounds
import Refine.GlazeLasting.Proof.Setup.Loads
/-! # The store of a set-up is one that loads -/
noncomputable section
namespace Refine.GlazeSamples.Setup.Loading
open Classical Rust
open Common (Bytes)
open GlazeLasting (Member need)
open GlazeLasting.Setup (Go Plan)
open GlazeLasting.Setup.Loading (Only Only.bind Only.ite Only.map Only.run refused ret skip)
open Refine.MoulinUnaided.Wire (Calls Engine)
attribute [local irreducible] Only
variable [moulin_core.Ext] {ε ω : Type} {O : Calls} {E : Engine ε ω} {plan : Plan ω} {G : GlazeLasting.Trees.Grown} {K : Keys.Fns} {μ : Member} {r : Run ε ω} (h : Named μ r)
include h
theorem toward (k round turn) : Only (r.toward G K k round turn) fun x => Named μ x.2 := by
  unfold Run.toward
  refine skip fun key => ?_
  dsimp only
  split
  swap; exact refused
  exact skip fun out => Only.ite (skip fun _ => skip fun _ => skip fun ⟨_, _, _⟩ => skip fun _ => ret h) (ret h)
omit h in
theorem each {out step} (hs : ∀ s k, Named μ s → Only (step s k) fun x => Named μ x.2) (h : Named μ r) : Only (r.each out step) fun x => Named μ x.2 := by
  unfold Run.each
  generalize List.range _ = l
  induction l generalizing r out with
  | nil => exact ret h
  | cons k l ih => rw [List.foldlM_cons]; exact ((hs r k h).map (Q := fun x => Named μ x.2) fun _ p => p).bind fun x p => ih p
theorem answer (k inner) : Only (r.answer G K k inner) fun x => Named μ x.2 := by
  have next {s : Run ε ω} (p : Named μ s) {t} : Only (if s.round < 18 then s.toward G K k (s.round + 1) t else pure ([], s)) fun x => Named μ x.2 :=
    Only.ite (toward p _ _ _) (ret p)
  unfold Run.answer
  dsimp only
  split
  swap; exact next h
  split
  swap; exact refused
  exact skip fun _ => skip fun _ => Only.bind (P := Named μ) (ret h) fun _ q => next q
theorem onLinks (b y s) : Only (r.onLinks O E G K b y s) fun x => Named μ x.2 := by
  have next {s : Run ε ω} (p : Named μ s) {out} {opened : List Bytes} : Only (do
      let (out, r) ← s.each out fun r k => r.answer G K k opened[k]!
      pure (if r.round < 18 then (out, r) else { r with ends := [], samples := [] }.send O E 19 [r.rnds.getD 0 []])) fun x => Named μ x.2 :=
    (each (fun _ _ q => answer q _ _) p).bind fun ⟨_, t⟩ q => ret (by split <;> exact q)
  unfold Run.onLinks
  dsimp only
  split
  swap; exact refused
  exact Only.ite (Only.bind (P := fun x => Named μ x.2) (skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun ⟨_, _⟩ => ret h) fun ⟨_, _⟩ q => next q) (next h)
theorem engine (ready l) : Only (r.engine O E plan ready l) fun x => Named μ x.2 := by
  unfold Run.engine
  refine skip fun _ => Only.ite (skip fun _ => skip fun ⟨_, _⟩ => skip fun ⟨_, _⟩ => ret h) (Only.ite (skip fun ⟨_, _⟩ => ret h)
    (Only.ite (skip fun ⟨_, _⟩ => ret h) (Only.ite (skip fun _ => skip fun ⟨_, _⟩ => ret h) ?_)))
  refine Only.ite (Only.bind (P := Named μ) ((GlazeLasting.Setup.Loading.owed_is _).map fun _ _ => h) fun s p => ?_) ?_
  · exact skip fun _ => skip fun ⟨_, _, _⟩ => ret p
  · exact Only.bind (P := Named μ) (ret h) fun s p => skip fun _ => skip fun ⟨_, _, _⟩ => ret p
theorem rest (b l y) : (Only (r.handOver O E) fun x => Named μ x.2) ∧ (Only (r.deal G K l y) fun x => Named μ x.2) ∧ (Only (r.claim O E l) fun x => Named μ x.2) ∧
    (Only (r.claimed O E b l) fun x => Named μ x.2) ∧ (Only (r.tie O E l) fun x => Named μ x.2) ∧ Only (r.tied O E b l) fun x => Named μ x.2 := by
  refine ⟨skip fun _ => skip fun _ => skip fun ⟨_, _⟩ => skip fun ⟨_, _⟩ => ret h,
    skip fun _ => skip fun ⟨_, _⟩ => skip fun _ => skip fun _ => each (fun _ _ q => toward q _ _ _) h,
    skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun _ => ret h, skip fun _ => ?_,
    skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun ⟨_, _⟩ => ret h, skip fun _ => ?_⟩ <;> split
  exacts [skip fun _ => skip fun _ => skip fun _ => skip fun _ => ret h, refused, skip fun _ => skip fun _ => skip fun _ => ret h, refused]
theorem store (l) : Only (r.store O l) fun σ => ∀ s, IsStore s σ → Load.Of σ μ := skip fun _ => skip fun _ => skip fun _ => ret fun s g =>
  ⟨g.fine, ⟨by rw [← g.strings.1]; simp, by rw [← g.strings.2.1]; simp, by rw [← g.strings.2.2.1]; simp⟩, h⟩
omit h in
theorem begun {ready a task count fresh y} (sized : μ.Sized) (e : Run.start O E ready μ a task count fresh = .ok y) : Named μ y.2 := by
  unfold Run.start at e
  simp only [need] at e
  split_ifs at e with c1 c2 c3 c4 <;> try cases e
  refine ⟨c1.2.2.symm, ?_, c2.1.symm, c2.2.symm, rfl⟩
  have := List.nodup_range.idxOf_getElem (xs := List.range a.N) μ.party (by simpa [← c2.2] using sized.2.2.2.2)
  rwa [List.getElem_range] at this
theorem taken {ready y} : Only (r.take O E plan G K ready y) fun z => (∀ s ∈ z.2, Named μ s) ∧ ∀ σ s, z.1 = .done σ → IsStore s σ → Load.Of σ μ := by
  have next {x : Go (Bytes × Run ε ω)} (p : Only x fun x => Named μ x.2) : Only ((fun x => (Step.send x.1, some { x.2 with round := r.round + 1 })) <$> x)
      fun z => (∀ s ∈ z.2, Named μ s) ∧ ∀ σ s, z.1 = .done σ → IsStore s σ → Load.Of σ μ :=
    p.map fun x q => ⟨by rintro _ ⟨⟩; exact q, fun _ _ e => Step.noConfusion e⟩
  unfold Run.take
  dsimp only
  split
  swap; exact refused
  refine skip fun _ => Only.ite (next (onLinks h _ _ _)) (skip fun ⟨l, ch⟩ => ?_)
  have p : Named μ { r with ch } := h
  obtain ⟨a, b, c, d, f, g⟩ := rest (O := O) (E := E) (G := G) (K := K) p r.ch.dg l _
  dsimp only
  refine Only.ite (next (engine p ready l)) (Only.ite (next a) (Only.ite (next b) (Only.ite (next (onLinks (r := { r with ch, samples := _ }) h _ _ _))
    (Only.ite (next c) (Only.ite (next d) (Only.ite (next f) (Only.ite (next g) ?_)))))))
  exact (store p l).map fun σ q => ⟨fun _ e => Option.noConfusion rfl (heq_of_eq e), fun _ s e => Step.done.inj e ▸ q s⟩
omit h [moulin_core.Ext] in
theorem loads : Loads := fun _ _ _ _ _ _ _ _ _ => ⟨fun _ _ _ _ _ => begun, fun _ _ z h => (taken h).run z⟩
end Refine.GlazeSamples.Setup.Loading
