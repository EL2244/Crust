import Moulin.Proof.Majority.Roster.LoneChainPut
import MoulinUnaided.Proof.Whole.Crs.ChainAfter
import MoulinUnaided.Proof.Whole.Crs.ChainKeep
open Moulin.Engine MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical Finset
open scoped ENNReal
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
open MoulinUnaided.Whole.KeyStore.Chain (Values look_map look_none look_cons look_filter)
variable {G : Setup} {ι : Type} {D : Finset (Fin 256)} {ρ : Rules G} {n : ℕ} {k : Supply D G} {u : Book G ι} {w w' : World G}
  {T T' : Written} {c : ℕ} {j : Party G} {t : Moulin.Engine.Task G} {d : Digest G}

def key (x : ℕ × Fin 4) : Maj.Com.Slot := (x.1, if x.2 = 1 then 0 else 1)
theorem key_eq {x : ℕ × Fin 4} : key x = (c, 0) ↔ x = (c, 1) := by
  obtain ⟨a, e⟩ := x
  simp only [key, Prod.mk.injEq]
  split_ifs with h <;> simp [h]
def reset (y : Fin 4 → Piece × Value) (b : Option (Piece × Bits)) : Fin 4 → Piece × Value :=
  fun e => (if e = 1 then b.elim (y e).1 (·.1) else (y e).1, (y e).2)
theorem reset_none (y : Fin 4 → Piece × Value) : reset y none = y := funext fun e => by simp [reset]
def put (u : Book G ι) (s l : Values) : Book G ι := { u with
  notes := { u.notes with kept := u.notes.kept.map fun y => (y.1, (l.lookup (key y.1)).getD y.2) }
  drawn := u.drawn.map fun y => (y.1, reset y.2 ((l ++ s).lookup (y.1, 0))) }
variable {s l : Values} {p : Chain.Waits}
theorem put_kept (x) : (put u s l).notes.kept.lookup x = (u.notes.kept.lookup x).map fun y => (l.lookup (key x)).getD y :=
  look_map _ (fun x y => (l.lookup (key x)).getD y) x
theorem put_drawn (c) : (put u s l).drawn.lookup c = (u.drawn.lookup c).map fun y => reset y ((l ++ s).lookup (c, 0)) :=
  look_map _ (fun c y => reset y ((l ++ s).lookup (c, 0))) c
theorem kept_filter (L : List ((ℕ × Fin 4) × Piece × Bits)) :
    (L.map fun y => (y.1, (l.lookup (key y.1)).getD y.2)).filter (·.1 ≠ (c, 1)) =
    (L.filter (·.1 ≠ (c, 1))).map fun y => (y.1, ((l.filter (·.1 ≠ (c, 0))).lookup (key y.1)).getD y.2) := by
  rw [List.filter_map]
  refine List.map_congr_left fun y hy => ?_
  rw [look_filter, if_neg (mt key_eq.1 (by simpa using (List.mem_filter.1 hy).2))]
theorem opened_other {e y m} : opened (put u s l) c j e d y m = put (opened u c j e d y m) s l := by
  simp only [opened, put, List.filter_map]; rfl
theorem opened_alike {y m b} : Alike (put (opened u c j .two d y m) (((c, 0), b) :: s) (l.filter (·.1 ≠ (c, 0))))
    (opened (put u s l) c j .two d y m) :=
  ⟨_, by simp only [opened, put, show number .two = 1 from rfl, kept_filter]; rfl,
    by simp only [opened, put, List.map_map, Function.comp_def, reset]⟩
theorem opened_take {y m b} (h : l.lookup (c, 0) = some b) :
    opened (put u s l) c j .two d y m = put (opened u c j .two d y m) (((c, 0), b) :: s) (l.filter (·.1 ≠ (c, 0))) := by
  have e (x : Maj.Com.Slot) : (l ++ s).lookup x = (l.filter (·.1 ≠ (c, 0)) ++ ((c, 0), b) :: s).lookup x := by
    rw [List.lookup_append, List.lookup_append, look_filter, look_cons]
    split_ifs with q
    · rw [q, h]; rfl
    · rfl
  simp only [opened, put, show number .two = 1 from rfl, kept_filter, e]
def started (u : Book G ι) (c : ℕ) (made : List (ℕ × List ℕ)) (o : Fin 4 → Pledge) (r : KeyStore.Ring G ι) (leads : ℕ) : Book G ι := { u with
  notes := { u.notes with made := made, kept := .ofFn (fun e => ((c, e), (o e).1, (o e).2.2)) ++ u.notes.kept }
  rings := (c, r) :: u.rings, drawn := (c, fun e => ((o e).1, (o e).2.1)) :: u.drawn, leads := leads }
theorem started_put {made o r m} (h : ∀ e, (l ++ s).lookup (c, e) = none) :
    started (put u s l) c made o r m = put (started u c made o r m) s l := by
  have h' (e) : l.lookup (c, e) = none := (Option.or_eq_none_iff.1 (List.lookup_append.symm.trans (h e))).1
  simp [started, put, h, h', key, reset_none]
theorem started_late {made r m v y} {o : Fin 4 → Pledge} (h : ∀ e, (l ++ s).lookup (c, e) = none)
    (h1 : ∀ e, u.notes.kept.lookup (c, e) = none) (h2 : u.drawn.lookup c = none) :
    started (put u s l) c made (Function.update o 1 (y.1, v, y.2)) r m =
      put (started u c made (Function.update o 1 (0, v, 0)) r m) s (((c, 0), y) :: l) := by
  have h' (e) : l.lookup (c, e) = none := (Option.or_eq_none_iff.1 (List.lookup_append.symm.trans (h e))).1
  have e1 : ∀ x ∈ u.notes.kept, key x.1 ≠ (c, 0) := fun x hx e => by
    simpa [key_eq.1 e] using List.lookup_eq_none_iff.1 (h1 1) x hx
  have e2 : ∀ x ∈ u.drawn, x.1 ≠ c := fun x hx e => by simpa [e] using List.lookup_eq_none_iff.1 h2 x hx
  have k1 : u.notes.kept.map (fun x => (x.1, (l.lookup (key x.1)).getD x.2)) =
      u.notes.kept.map fun x => (x.1, ((((c, 0), y) :: l).lookup (key x.1)).getD x.2) :=
    List.map_congr_left fun x hx => by rw [look_cons, if_neg (e1 x hx)]
  have k2 : u.drawn.map (fun x => (x.1, reset x.2 ((l ++ s).lookup (x.1, 0)))) =
      u.drawn.map fun x => (x.1, reset x.2 (((((c, 0), y) :: l) ++ s).lookup (x.1, 0))) :=
    List.map_congr_left fun x hx => by rw [List.cons_append, look_cons, if_neg fun e => e2 x hx (Prod.mk.inj e).1]
  simp only [started, put, List.map_append, List.map_cons, List.map_ofFn, k1, k2]
  congr 4
  · funext e
    fin_cases e <;> simp [key, h', look_cons]
  · funext e
    fin_cases e <;> simp [reset]

variable (ρ n k) in
structure Pend (u : Book G ι) (w : World G) (T : Written) (p : Chain.Waits) (s : Values) : Prop where
  inv : Inv ρ n k u w T
  before : u.moments.length ≤ n
  keys : ∀ x ∈ p.map (·.1) ++ s.map (·.1), x.2 = 0 ∧ Leader w x.1
  held : ∀ c, Leader w c → (u.notes.kept.lookup (c, 1)).isSome → ∃ j t r x, Head w c j t ∧ u.rings.lookup c = some r ∧
    u.drawn.lookup c = some x ∧ p.lookup (c, 0) = some (r.two j, (x 1).2)
theorem Pend.level (h : Pend ρ n k u w T p s) (hw : Tame ρ w') (e : Level w w') : Pend ρ n k u w' T p s :=
  ⟨h.inv.level hw e, h.before, by simpa only [e.leader] using h.keys, by simpa only [e.leader, e.head] using h.held⟩
theorem Pend.none (h : Pend ρ n k u w T p s) (hl : l.map (·.1) = p.map (·.1)) {x : Maj.Com.Slot} (hx : ¬ (x.2 = 0 ∧ Leader w x.1)) :
    (l ++ s).lookup x = Option.none := look_none fun m => hx (h.keys x (by rwa [List.map_append, hl] at m))
theorem Pend.none' (h : Pend ρ n k u w T p s) (hl : l.map (·.1) = p.map (·.1)) {x : Maj.Com.Slot} (hx : ¬ (x.2 = 0 ∧ Leader w x.1)) :
    l.lookup x = .none := look_none fun m => hx (h.keys x (List.mem_append_left _ (hl ▸ m)))
theorem not_leader (a : Head w c j t) (h : (honest t.old).head? ≠ some j) : ¬ Leader w c := fun ⟨_, _, b, e, _⟩ => by
  obtain ⟨rfl, rfl⟩ := a.unique b
  exact h e
theorem Pend.rest (h : Pend ρ n k u w T p s) (hl : l.map (·.1) = p.map (·.1)) (hs : (seenOf w)[c]? = some (j, d, some .two))
    (hj : (honest d.1.old).head? = some j) : (put u s l).rest (seenOf w) .two d j = others u d j := by
  have named := (h.inv.tame.two hs (mem_sdiff.1 (mem_of_head_honest hj)).1).2.2.2
  rw [rest_eq named]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨c', e, a⟩ := named i (mem_erase.1 hi).2
  rw [e, Option.bind_some, Option.bind_some, put_drawn, h.none hl fun q =>
    not_leader a (fun z => (mem_erase.1 hi).1 (Option.some.inj (z.symm.trans hj))) q.2]
  cases u.drawn.lookup c' <;> simp [reset_none]
theorem Pend.opened (h : Pend ρ n k u w T p s) {e d y} (i : Inv ρ n k (Chain.opened u c j e d y u.moments) w T) :
    Pend ρ n k (Chain.opened u c j e d y u.moments) w T p s :=
  ⟨i, h.before, h.keys, fun c' a q => h.held c' a <| by
    obtain ⟨z, q⟩ := Option.isSome_iff_exists.1 q
    rw [(kept_opened q).2]; rfl⟩
theorem Pend.lead (h : Pend ρ n k u w T p s) {y b} (i : Inv ρ n k (Chain.opened u c j .two d y (u.moments ++ [c])) w T')
    (hn : u.moments.length < n) (a : Leader w c) :
    Pend ρ n k (Chain.opened u c j .two d y (u.moments ++ [c])) w T' (p.filter (·.1 ≠ (c, 0))) (((c, 0), b) :: s) := by
  refine ⟨i, by simpa [Chain.opened] using hn, fun x hx => ?_, fun c' a q => ?_⟩
  · rcases List.mem_append.1 hx with m | m
    · exact h.keys x (List.mem_append_left _ (List.map_subset _ (List.filter_subset_self _) m))
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨rfl, a⟩, h.keys x (List.mem_append_right _ m)]
  · obtain ⟨z, q⟩ := Option.isSome_iff_exists.1 q
    rw [look_filter, if_neg fun z => (kept_opened q).1 (by rw [(Prod.mk.inj z).1]; rfl)]
    exact h.held c' a (by rw [(kept_opened q).2]; rfl)
theorem Pend.start (h : Pend ρ n k u w T p s) (b : Began w w' j t) {made o r m p'}
    (i : Inv ρ n k (started u w.runs.length made o r m) w' T)
    (hp : p' = ((w.runs.length, 0), r.two j, (o 1).2.1) :: p ∧ Leader w' w.runs.length ∨ p' = p ∧ ¬ Leader w' w.runs.length) :
    Pend ρ n k (started u w.runs.length made o r m) w' T p' s := by
  have old {c} : Leader w c → Leader w' c := fun ⟨j, t, a, e⟩ => ⟨j, t, (b.head ..).2 (.inl a), e⟩
  refine ⟨i, h.before, fun x hx => ?_, fun c a q => ?_⟩
  · rcases hp with ⟨rfl, a⟩ | ⟨rfl, -⟩
    · rcases List.mem_cons.1 hx with rfl | m
      exacts [⟨rfl, a⟩, (h.keys x m).imp_right old]
    · exact (h.keys x hx).imp_right old
  by_cases e : c = w.runs.length
  · subst e
    obtain ⟨rfl, -⟩ := hp.resolve_right fun z => z.2 a
    exact ⟨j, t, r, _, (b.head ..).2 (.inr ⟨rfl, rfl, rfl⟩), List.lookup_cons_self, List.lookup_cons_self, List.lookup_cons_self⟩
  obtain ⟨j', t', a, z⟩ := a
  obtain ⟨j', t', r', x, a, e1, e2, e3⟩ := h.held c ⟨j', t', ((b.head ..).1 a).resolve_right fun q => e q.1, z⟩
    (by simpa [started, look_cons, e] using q)
  refine ⟨j', t', r', x, (b.head ..).2 (.inl a), by simpa [started, look_cons, e] using e1,
    by simpa [started, look_cons, e] using e2, ?_⟩
  rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [by simpa [look_cons, e] using e3, e3]
end MoulinUnaided.Whole.CrsLayer.Chain
