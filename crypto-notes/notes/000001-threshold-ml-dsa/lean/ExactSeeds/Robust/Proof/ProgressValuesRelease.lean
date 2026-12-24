import ExactSeeds.Robust.Proof.ProgressCourse
import ExactSeeds.Robust.Proof.SchedElems
/-! Progress: true points of Release give the true response. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Values
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg Place)
/-- True points of `f + 1` holders at a bare place decode to the true value. -/
theorem decode_bare {X : Setup} {u : X.G.Sight} {a : Fin X.G.most} {P : Finset X.G.H} {k : X.G.H → X.G.Packet} {V : X.Vals}
    (named : X.G.H → X.G.Wires) {t : X.G.Streams} (hm : t.mask = V.t.mask) {x}
    (e : u.places X.t (.bare x : X.G.Elem .long) = {(a, x)}) (card : #P = X.Γ.f + 1)
    (tr : ∀ j ∈ P, k j .long (.bare x) = u.message X.A X.t j (store (wires V.val named j) t j) .long (.bare x)) :
    X.G.slotsQ.decode P (fun j => k j .long (.bare x)) (u.seen a).slot = V.plain (u.seen a) u.full .long x := by
  refine Eq.trans (sum_congr rfl fun j hj => ?_) ((((Total.spread named hm).part_long X.A (u.seen a) u.full x
    (u.home .long (a, x))).interpolate (P := P) (Set.subset_univ _) (by omega)).trans (V.part_home _ u.full (.inr rfl)))
  refine Eq.trans (congrArg _ ((tr j hj).trans (Total.message_bare e _))) ?_
  cases x <;> rfl
variable {Y : Scene} {J : Turn Y} {m : Y.X.Mem} {w : Desk Y} {u : Y.G.Sight}

/-- The values hold the parts that the view names for the attempt. -/
theorem parts (P : J.Paused m u w) (pin : Acc.Pinned w.m u) :
    w.st.values.parts (u.seen 0).name = ((u.seen 0).kept, (u.seen 0).fresh) := by
  obtain ⟨-, -, count, name, -⟩ := P.course.facts P.named
  have l : 0 < u.count := by omega
  obtain ⟨q, hq, -⟩ := P.made
  have book := P.base.good.book
  have out : w.m.Out .two (.top (u.seen 0).name 0 0) := (pin 0 l).1 _ _ ⟨.inr ⟨_, List.mem_cons_self, rfl⟩, fun _ e => (Option.some.inj e).symm⟩
  have req : reqOf w.st J.b = some q := by
    rw [reqOf, ← List.getElem?_map, ← book.reqs, P.base.reqs, hq]
  rw [((P.course.leads P.named).seen l).2.2.2, name, book.parts (J.b, 0) q
    (book.stock.batches.passed ((book.passed _).1 (name ▸ out.1))) req, hq, List.getD_eq_getElem?_getD]
  rfl
theorem release_true (P : J.Paused m u w) (pin : Acc.Pinned w.m u) (s : u.step Y.X.t = .release 0) {S : Finset Y.G.H}
    (card : #S = Y.Γ.f + 1) {k : Y.G.H → Y.G.Packet}
    (t : ∀ j ∈ S, ∀ i, k j .long (.bare (.release i)) = u.message Y.X.A Y.X.t j (w.held j) .long (.bare (.release i))) :
    (fun i => Y.G.slotsQ.decode S (fun j => k j .long (.bare (.release i))) (u.seen 0).slot) =
      modq (w.st.values.nonce (J.b, 0)) + scale (u.seen 0).c (modq Y.s.1) := by
  funext i
  obtain ⟨-, a, e⟩ := Total.places_bare ((P.course.release P.named s).2.2.2 i)
  have held : u.Holds Y.X.t a (.plain .long (.release i)) :=
    (mem_filter.1 (show (a, .release i) ∈ u.places Y.X.t (.bare (.release i) : Y.G.Elem .long) from e ▸ mem_singleton_self _)).2.1
  have zero : (a : ℕ) = 0 := Total.holds_long (w := .release i) held s
  have := decode_bare (V := w.vals) (t := Y.μ.mix w.m.streams) w.m.named rfl e card fun j hj => t j hj i
  rw [zero] at this
  rw [← (P.course.facts P.named).2.2.2.1]
  exact this.trans (truth_release _ _ (parts P pin) i)
end ExactSeeds.Robust.Proof.Progress.Values
