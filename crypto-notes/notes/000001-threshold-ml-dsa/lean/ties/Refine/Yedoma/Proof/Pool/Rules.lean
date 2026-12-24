import Refine.Yedoma.Proof.Pool.Keeps
/-! # The calls on a pool as rules of the model, but for a pass -/
namespace Refine.Yedoma.Proof
open Refine.Yedoma Classical List Pool
open _root_.ExactSeeds (BatchReq RunReq)
open _root_.ExactSeeds.Protocol (Local Hold Item partsOf newOf)
variable {p : Profile} {P Q : Pool} {Γ : ExactSeeds.Profile} {ν : Naming} {b n : ℕ} {L : Local Γ.N}

theorem item_not_gate (k) : itemOf k ≠ .gate := by cases k <;> simp [itemOf]
theorem mem_those {g : Attempt → Prop} {y} : y ∈ ν.those P g ↔ ∃ a ∈ P.attempts, g a ∧ ν.attempt a.name = y := by
  simp [Naming.those, and_assoc]
theorem hold_is_bound {s : State} {m y} : ν.hold m s = .bound y ↔ ∃ a, s = .bound a ∧ ν.attempt a = y := by
  cases s <;> simp [Naming.hold]
theorem part_inj (s : P.Sound p) {x z : Held Part} (hx : x ∈ P.parts) (hz : z ∈ P.parts) (k : itemOf x.item.kind = itemOf z.item.kind)
    (e : ν.part x = ν.part z) : x = z := by
  simp only [Naming.part, k] at e
  exact same_of_name s.names.1 hx hz (ν.apart.1 _ e)
theorem bound_kept (s : P.Sound p) {x : Held Part} (hx : x ∈ P.parts) {y} (e : x.state = .bound y) : itemOf x.item.kind = .kept := by
  obtain ⟨a, ha, -, k⟩ := (s.parts x hx).2 y e
  rw [((s.attempts a ha).2.2.2.1 x hx k.symm).1]; rfl

section Close
variable {g : Attempt → Prop} {ys : List (ℕ × ℕ)} (carry : Γ.carry = true) (s : P.Sound p) (r : ν.Reads b n P L)
  (named : ∀ a ∈ P.attempts, g a ↔ ν.attempt a.name ∈ ys)
include carry s r named
theorem close_parts {x : Held Part} (hx : x ∈ P.parts) :
    (L.close Γ ys).hold (itemOf x.item.kind) (ν.part x) = ν.hold b (freed P g x).state := by
  simp only [Local.close, r.parts x hx]
  rcases freed_state (P := P) (g := g) x with ⟨e, no⟩ | ⟨e, a, ha, ga, ea⟩ <;> rw [e]
  · refine if_neg fun ⟨y, hy, t⟩ => ?_
    obtain ⟨a, u, rfl⟩ := hold_is_bound.1 t
    obtain ⟨c, hc, rfl, -⟩ := (s.parts x hx).2 a u
    exact no ⟨c, hc, (named c hc).2 hy, u⟩
  · rw [if_pos ⟨_, (named a ha).1 ga, by rw [ea]; rfl⟩, if_pos ⟨bound_kept s hx ea, carry⟩]; rfl
omit carry named in
theorem close_gates {x : Held Gate} (hx : x ∈ P.gates) : (L.close Γ ys).hold .gate (ν.item .gate x.name) = ν.hold n x.state := by
  simp only [Local.close, r.gates x hx]
  refine if_neg fun ⟨y, _, t⟩ => ?_
  obtain ⟨a, u, -⟩ := hold_is_bound.1 t
  exact (s.gates x hx).2 a u
omit carry s in
theorem close_others (k y) (h : (L.close Γ ys).hold k y ≠ .gone) : (∃ x ∈ P.parts, itemOf x.item.kind = k ∧ ν.part x = y) ∨
    (k = .gate ∧ ∃ x ∈ P.gates, ν.item k x.name = y) ∨
      k = .fresh ∧ ∃ a ∈ P.attempts, ¬ g a ∧ (L.close Γ ys).hold k y = .bound (ν.attempt a.name) := by
  have old : L.hold k y ≠ .gone := fun e => h (by simp [Local.close, e])
  refine (r.others k y old).imp_right (·.imp_right fun ⟨e, a, ha, t⟩ => ⟨e, a, ha, ?_⟩)
  have out : ν.attempt a.name ∉ ys := fun c => h (by
    simp only [Local.close]; rw [if_pos ⟨_, c, t⟩, if_neg (by simp [e])])
  refine ⟨mt (named a ha).1 out, (if_neg fun ⟨z, hz, u⟩ => out ?_).trans t⟩
  rwa [Hold.bound.inj (t.symm.trans u)]
omit carry s in
theorem close_ready (y) : (L.close Γ ys).ready y = true ↔ ∃ a ∈ P.attempts, ¬ g a ∧ a.started = false ∧ ν.attempt a.name = y := by
  simp only [Local.close]
  split
  · rename_i c
    exact ⟨nofun, fun ⟨a, ha, t, _, u⟩ => absurd ((named a ha).2 (u ▸ c)) t⟩
  · rename_i c
    rw [r.ready]
    exact exists_congr fun a => and_congr_right fun ha => ⟨fun t => ⟨fun u => c (t.2 ▸ (named a ha).1 u), t⟩, And.right⟩

theorem Cut.reads {h j} (c : Cut P Q g h j) {F : Item → ℕ × ℕ → Prop} (hF : ∀ k y, F k y ↔
    (∃ x ∈ P.parts, h x ∧ itemOf x.item.kind = k ∧ ν.part x = y) ∨ k = .gate ∧ ∃ x ∈ P.gates, j x ∧ ν.item k x.name = y) :
    ν.Reads b n Q (forget (L.close Γ ys) F) := by
  refine ⟨fun y hy => ?_, fun x hx => ?_, fun k y t => ?_, fun y => ?_⟩
  · obtain ⟨x, hx, nh, rfl⟩ := (c.parts y).1 hy
    refine (if_neg ?_).trans (close_parts carry s r named hx)
    rw [hF]
    rintro (⟨z, hz, u, v, w⟩ | ⟨u, -⟩)
    · exact nh (part_inj s hz hx v w ▸ u)
    · exact item_not_gate _ u
  · obtain ⟨hx, nj⟩ := (c.gates x).1 hx
    refine (if_neg ?_).trans (close_gates s r hx)
    rw [hF]
    rintro (⟨z, -, -, v, -⟩ | ⟨-, z, hz, u, v⟩)
    · exact item_not_gate _ v
    · exact nj (same_of_name s.names.2.1 hz hx (ν.apart.1 _ v) ▸ u)
  · have nf : ¬ F k y := fun u => t (if_pos u)
    simp only [forget, nf, if_false] at t ⊢
    rw [hF] at nf
    rcases close_others r named k y t with ⟨x, hx, u⟩ | ⟨u, x, hx, v⟩ | ⟨u, a, ha, v, w⟩
    · exact .inl ⟨_, (c.parts _).2 ⟨x, hx, fun v => nf (.inl ⟨x, hx, v, u⟩), rfl⟩, u⟩
    · exact .inr (.inl ⟨u, x, (c.gates x).2 ⟨hx, fun w => nf (.inr ⟨u, x, hx, w, v⟩)⟩, v⟩)
    · exact .inr (.inr ⟨u, a, (c.attempts a).2 ⟨ha, v⟩, w⟩)
  · refine (close_ready r named y).trans (exists_congr fun a => ?_)
    rw [c.attempts, and_assoc]
end Close

theorem those_named (s : P.Sound p) (g : Attempt → Prop) : ∀ a ∈ P.attempts, g a ↔ ν.attempt a.name ∈ ν.those P g := fun a ha =>
  ⟨fun t => mem_those.2 ⟨a, ha, t, rfl⟩, fun t => by
    obtain ⟨c, hc, u, v⟩ := mem_those.1 t
    exact same_of_name s.names.2.2 hc ha (ν.apart.2 v) ▸ u⟩

theorem closeRun_reads (carry : Γ.carry = true) (s : P.Sound p) (r : ν.Reads b n P L) (x : ExactSeeds.Protocol.Run Γ.N)
    (named : ∀ a ∈ P.attempts, a.started ↔ ν.attempt a.name ∈ x.req.attempts) (n') : ν.Reads b n' P.closeRun (L.closeRun Γ n x) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun k y t => ?_, fun y => ?_⟩
  · obtain ⟨z, hz, -, rfl⟩ := (cleared_parts s).1 hy
    exact (if_neg fun u => item_not_gate _ u.1).trans (close_parts carry s r named hz)
  · obtain ⟨z, hz, ns, rfl⟩ := closeRun_gates.1 hy
    simp only [Local.closeRun, close_gates s r hz]
    cases e : z.state with
    | spent => exact absurd e ns
    | bound a => exact absurd e ((s.gates z hz).2 a)
    | free => simp [Naming.hold]
    | locked => simp [Naming.hold]
  · have old : (L.close Γ x.req.attempts).hold k y ≠ .gone := fun e => t (by simp [Local.closeRun, e])
    rcases close_others r named k y old with ⟨z, hz, rfl, rfl⟩ | ⟨rfl, z, hz, rfl⟩ | ⟨rfl, a, ha, v, w⟩
    · refine .inl ⟨_, (cleared_parts s).2 ⟨z, hz, fun u => old ?_, rfl⟩, rfl, rfl⟩
      rw [close_parts carry s r named hz, freed_of_not_bound (by simp [u]), u]; rfl
    · refine .inr (.inl ⟨rfl, _, closeRun_gates.2 ⟨z, hz, fun u => old ?_, rfl⟩, rfl⟩)
      rw [close_gates s r hz, u]; rfl
    · exact .inr (.inr ⟨rfl, a, cleared_attempts.2 ⟨ha, v⟩, by simpa [Local.closeRun] using w⟩)
  · refine (close_ready r named y).trans (exists_congr fun a => ?_)
    rw [closeRun_eq, cleared_attempts, and_assoc]

theorem partsOf_old {o} {q : BatchReq Γ.N} (k : ν.Asks b P o q) (i y) :
    y ∈ partsOf q i ∧ y.1 ≠ b ↔ ∃ c ∈ o.carried, itemOf c.2 = i ∧ ν.item i c.1 = y := by
  have car : ∀ c, c ∈ o.carried ↔ ∃ a ∈ o.attempts, c.2 = .Kept ∧ a.1 = .carried c.1 ∨ c.2 = .Fresh ∧ a.2 = .carried c.1 := by
    rintro ⟨z, kind⟩
    simp only [Order.carried, Order.named, mem_filterMap, mem_flatMap, mem_cons, not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl | rfl⟩, e⟩
      · refine ⟨a, ha, .inl ?_⟩
        cases f : a.1 <;> simp [f] at e ⊢; simp [e]
      · refine ⟨a, ha, .inr ?_⟩
        cases f : a.2 <;> simp [f] at e ⊢; simp [e]
    · rintro ⟨a, ha, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩
      · exact ⟨_, ⟨a, ha, .inl rfl⟩, by simp [e]⟩
      · exact ⟨_, ⟨a, ha, .inr rfl⟩, by simp [e]⟩
  constructor
  · rintro ⟨hy, nb⟩
    cases i <;> simp only [partsOf, k.attempts, map_map, mem_map, Function.comp, not_mem_nil] at hy
    all_goals obtain ⟨a, ha, rfl⟩ := hy
    · cases f : a.1 with
      | new i => simp [f, Naming.named] at nb
      | carried z => exact ⟨(z, .Kept), (car _).2 ⟨a, ha, .inl ⟨rfl, f⟩⟩, rfl, rfl⟩
    · cases f : a.2 with
      | new i => simp [f, Naming.named] at nb
      | carried z => exact ⟨(z, .Fresh), (car _).2 ⟨a, ha, .inr ⟨rfl, f⟩⟩, rfl, rfl⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨?_, k.old.1 c hc⟩
    obtain ⟨a, ha, ⟨e, f⟩ | ⟨e, f⟩⟩ := (car c).1 hc <;> rw [e] <;>
      simp only [itemOf, partsOf, k.attempts, map_map, mem_map, Function.comp]
    · exact ⟨a, ha, by rw [f]; rfl⟩
    · exact ⟨a, ha, by rw [f]; rfl⟩

theorem join_reads (carry : Γ.carry = true) (s : P.Sound p) (r : ν.Reads b n P L) {o U places} {q : BatchReq Γ.N}
    (h : P.admits o U = .ok places) (k : ν.Asks b P o q) :
    let L' := L.close Γ (ν.those P fun a => ∃ c ∈ o.carried, c.1 = a.kept)
    (∀ k, ∀ y ∈ partsOf q k, y.1 ≠ b → L'.hold k y = .free ∧ ∃ x ∈ P.parts, itemOf x.item.kind = k ∧ ν.part x = y ∧
      x.item.origin.preparers = U ∧ x.item.origin.online = o.online) ∧
    ν.Reads b n (P.lock places) { L' with hold := fun k y => if y ∈ partsOf q k ∧ y.1 ≠ b then .locked b else L'.hold k y } := by
  intro L'
  obtain ⟨serve, -, hk⟩ := admits_ok s h
  have named := those_named (ν := ν) s fun a => ∃ c ∈ o.carried, c.1 = a.kept
  have held : ∀ i y, y ∈ partsOf q i ∧ y.1 ≠ b ↔ ∃ x ∈ P.parts, (∃ c ∈ o.carried, c.1 = x.name) ∧ itemOf x.item.kind = i ∧ ν.part x = y := by
    intro i y
    rw [partsOf_old k]
    constructor
    · rintro ⟨c, hc, rfl, rfl⟩
      obtain ⟨x, hx, e, sv⟩ := serve c hc
      exact ⟨x, hx, ⟨c, hc, e.symm⟩, by rw [sv.1], by rw [Naming.part, sv.1, e]⟩
    · rintro ⟨x, hx, ⟨c, hc, e⟩, rfl, rfl⟩
      obtain ⟨z, hz, f, sv⟩ := serve c hc
      obtain rfl := same_of_name s.names.1 hz hx (f.trans e)
      exact ⟨c, hc, by rw [sv.1], by rw [Naming.part, f]⟩
  refine ⟨fun i y hy nb => ?_, fun y hy => ?_, fun x hx => ?_, fun i y t => ?_, fun y => ?_⟩
  · obtain ⟨x, hx, ⟨c, hc, e⟩, rfl, rfl⟩ := (held i y).1 ⟨hy, nb⟩
    obtain ⟨z, hz, f, sv⟩ := serve c hc
    obtain rfl := same_of_name s.names.1 hz hx (f.trans e)
    refine ⟨(close_parts carry s r named hz).trans ?_, z, hz, rfl, rfl, sv.2.1, sv.2.2.1⟩
    rcases freed_state (P := P) (g := fun a => ∃ c ∈ o.carried, c.1 = a.kept) z with ⟨u, no⟩ | ⟨u, -⟩ <;> rw [u]
    · cases st : z.state with
      | free => rfl
      | locked => exact absurd st sv.2.2.2.1
      | spent => exact absurd st sv.2.2.2.2
      | bound w =>
        obtain ⟨a, ha, rfl, v⟩ := (s.parts z hz).2 w st
        exact absurd ⟨a, ha, ⟨c, hc, e.trans v.symm⟩, st⟩ no
    · rfl
  · obtain ⟨x, hx, rfl⟩ := mem_map.1 (hk.parts ▸ hy)
    by_cases c : ∃ c ∈ o.carried, c.1 = x.name
    · rw [locking, if_pos c]
      exact if_pos ((held _ _).2 ⟨x, hx, c, rfl, rfl⟩)
    · rw [locking, if_neg c]
      refine (if_neg fun t => ?_).trans ((close_parts carry s r named hx).trans ?_)
      · obtain ⟨z, hz, u, v, w⟩ := (held _ _).1 t
        exact c (part_inj s hz hx v w ▸ u)
      · rcases freed_state (P := P) (g := fun a => ∃ c ∈ o.carried, c.1 = a.kept) x with ⟨u, -⟩ | ⟨-, a, ha, ⟨d, hd, v⟩, u⟩
        · rw [u]
        · obtain ⟨a', ha', w, z⟩ := (s.parts x hx).2 _ u
          exact absurd ⟨d, hd, v.trans (same_of_name s.names.2.2 ha' ha w ▸ z)⟩ c
  · simp only [partsOf, not_mem_nil, false_and, if_false]
    exact close_gates s r (hk.gates ▸ hx)
  · by_cases c : y ∈ partsOf q i ∧ y.1 ≠ b
    · obtain ⟨x, hx, -, u⟩ := (held i y).1 c
      exact .inl ⟨_, hk.parts ▸ mem_map_of_mem hx, by simpa [Naming.part] using u⟩
    · simp only [c, if_false] at t ⊢
      rcases close_others r named i y t with ⟨x, hx, u⟩ | u | ⟨u, a, ha, v, w⟩
      · exact .inl ⟨_, hk.parts ▸ mem_map_of_mem hx, by simpa [Naming.part] using u⟩
      · exact .inr (.inl (hk.gates ▸ u))
      · exact .inr (.inr ⟨u, a, (hk.attempts a).2 ⟨ha, v⟩, w⟩)
  · refine (close_ready r named y).trans (exists_congr fun a => ?_)
    rw [hk.attempts, and_assoc]

theorem fail_reads (r : ν.Reads b n P L) {o} {q : BatchReq Γ.N} (k : ν.Asks b P o q) (b') : ν.Reads b' n P.fail (L.verdict b q false) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun i y t => ?_, fun y => (by simp [Local.verdict] : _ ↔ L.ready y = true).trans (r.ready y)⟩
  · obtain ⟨hx, nl⟩ := mem_left.1 hx
    simp only [Local.verdict, r.parts x hx, k.old.2.1 x hx, false_and, or_false]
    cases e : x.state <;> simp_all [Naming.hold]
  · simpa [Local.verdict, k.old.2.2.1 x hx] using r.gates x hx
  · simp only [Local.verdict] at t ⊢
    split at t
    · simp at t
    · rename_i c
      rw [if_neg c]
      refine (r.others i y t).imp_left fun ⟨x, hx, u, v⟩ => ⟨x, mem_left.2 ⟨hx, fun w => c (.inl ⟨u ▸ item_not_gate _, ?_⟩)⟩, u, v⟩
      rw [← u, ← v, r.parts x hx, w]; rfl

theorem claim_reads (s : P.Sound p) (r : ν.Reads b n P L) {places locks} {q : RunReq Γ.N}
    (ha : ∀ y, y ∈ q.attempts ↔ ∃ i ∈ places, ∃ a ∈ P.attempts[i]?, ν.attempt a.name = y)
    (hg : ∀ y, y ∈ q.gates ↔ ∃ i ∈ locks, ∃ x ∈ P.gates[i]?, ν.item .gate x.name = y) :
    ν.Reads b n (P.claim places locks) { L with
      ready := fun a => if a ∈ q.attempts then false else L.ready a
      hold := fun k x => if k = .gate ∧ x ∈ q.gates then .locked n else L.hold k x } := by
  have place {α : Type} {f : α → Name} {l : List α} (nd : (l.map f).Nodup) {i k : ℕ} {x z : α} (e : l[i]? = some x) (e' : l[k]? = some z)
      (t : f x = f z) : i = k := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 e'
    exact Fin.mk.inj ((List.nodup_iff_injective_getElem.1 nd) (a₁ := ⟨i, by simpa⟩) (a₂ := ⟨k, by simpa⟩) (by simpa using t))
  refine ⟨fun x hx => (if_neg fun t => item_not_gate _ t.1).trans (r.parts x hx), fun y hy => ?_, fun i y t => ?_, fun y => ?_⟩
  · obtain ⟨k, x, e, rfl⟩ := claim_gates.1 hy
    by_cases c : k ∈ locks <;> simp only [c, if_true, if_false]
    · exact if_pos ⟨trivial, (hg _).2 ⟨k, c, x, e, rfl⟩⟩
    · refine (if_neg fun t => ?_).trans (r.gates x (mem_of_getElem? e))
      obtain ⟨i, hi, z, e', u⟩ := (hg _).1 t.2
      exact c (place s.names.2.1 e' e (ν.apart.1 _ u) ▸ hi)
  · have gate : ∀ x ∈ P.gates, ∃ z ∈ (P.claim places locks).gates, z.name = x.name := fun x hx => by
      obtain ⟨k, e⟩ := mem_iff_getElem?.1 hx
      exact ⟨_, claim_gates.2 ⟨k, x, e, rfl⟩, by split <;> rfl⟩
    by_cases c : i = .gate ∧ y ∈ q.gates
    · obtain ⟨k, -, x, e, u⟩ := (hg y).1 c.2
      obtain ⟨z, hz, v⟩ := gate x (mem_of_getElem? e)
      exact .inr (.inl ⟨c.1, z, hz, by rw [v, c.1, u]⟩)
    · simp only [c, if_false] at t ⊢
      refine (r.others i y t).imp_right (·.imp (·.imp_right fun ⟨x, hx, u⟩ => ?_) (·.imp_right fun ⟨a, h, u⟩ => ?_))
      · obtain ⟨z, hz, v⟩ := gate x hx
        exact ⟨z, hz, v ▸ u⟩
      · obtain ⟨k, e⟩ := mem_iff_getElem?.1 h
        exact ⟨_, claim_attempts.2 ⟨k, a, e, rfl⟩, by split <;> exact u⟩
  · constructor
    · intro t
      by_cases c : y ∈ q.attempts <;> simp only [c, if_true, if_false] at t
      · cases t
      · obtain ⟨a, h, u, rfl⟩ := (r.ready y).1 t
        obtain ⟨k, e⟩ := mem_iff_getElem?.1 h
        exact ⟨a, claim_attempts.2 ⟨k, a, e, (if_neg fun v => c ((ha _).2 ⟨k, v, a, e, rfl⟩)).symm⟩, u, rfl⟩
    · rintro ⟨a', h, u, rfl⟩
      obtain ⟨k, a, e, rfl⟩ := claim_attempts.1 h
      by_cases c : k ∈ places <;> simp only [c, if_true, if_false] at u ⊢
      · cases u
      · refine (if_neg fun t => ?_).trans ((r.ready _).2 ⟨a, mem_of_getElem? e, u, rfl⟩)
        obtain ⟨i, hi, z, e', v⟩ := (ha _).1 t
        exact c (place s.names.2.2 e' e (ν.apart.2 v) ▸ hi)

theorem spendPart_reads (s : P.Sound p) (r : ν.Reads b n P L) {i} {x : Held Part} (e : P.parts[i]? = some x) :
    ν.Reads b n (P.spendPart i) (forget L fun k y => k = itemOf x.item.kind ∧ y = ν.part x) := by
  have mem {y} := mem_mark (y := y) s.names.1 e .spent
  refine ⟨fun y hy => ?_, fun y hy => (if_neg fun t => item_not_gate _ t.1.symm).trans (r.gates y hy), fun k y t => ?_, r.ready⟩
  · rcases mem.1 hy with rfl | ⟨hy, ne⟩
    · exact if_pos ⟨rfl, rfl⟩
    · refine (if_neg fun t => ne ?_).trans (r.parts y hy)
      rw [part_inj s hy (mem_of_getElem? e) t.1 t.2]
  · have c : ¬ (k = itemOf x.item.kind ∧ y = ν.part x) := fun u => t (if_pos u)
    simp only [forget, c, if_false] at t ⊢
    refine (r.others k y t).imp_left fun ⟨z, hz, u, v⟩ => ⟨z, mem.2 (.inr ⟨hz, fun w => c ?_⟩), u, v⟩
    rw [← u, ← v, same_of_name s.names.1 hz (mem_of_getElem? e) w]; exact ⟨rfl, rfl⟩

theorem spendGate_reads (s : P.Sound p) (r : ν.Reads b n P L) {i} {x : Held Gate} (e : P.gates[i]? = some x) :
    ν.Reads b n (P.spendGate i) (forget L fun k y => k = .gate ∧ y = ν.item .gate x.name) := by
  have mem {y} := mem_mark (y := y) s.names.2.1 e .spent
  refine ⟨fun y hy => (if_neg fun t => item_not_gate _ t.1).trans (r.parts y hy), fun y hy => ?_, fun k y t => ?_, r.ready⟩
  · rcases mem.1 hy with rfl | ⟨hy, ne⟩
    · exact if_pos ⟨rfl, rfl⟩
    · exact (if_neg fun t => ne (ν.apart.1 _ t.2)).trans (r.gates y hy)
  · have c : ¬ (k = .gate ∧ y = ν.item .gate x.name) := fun u => t (if_pos u)
    simp only [forget, c, if_false] at t ⊢
    refine (r.others k y t).imp_right (·.imp_left fun ⟨u, z, hz, v⟩ => ⟨u, z, mem.2 (.inr ⟨hz, fun w => c ⟨u, ?_⟩⟩), v⟩)
    rw [← v, w, u]
end Refine.Yedoma.Proof
