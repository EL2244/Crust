import MoulinUnaided.Proof.Box.BasePlus
open Common Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {D D' : Duo G} {a : Request G} {key : StoredShare} {K K' : Known} {L : Seen G}

theorem Duo.Waved.ended (w : D.Waved O a key K) {ts} (ht : a.attempts = .two ts) (picks y) :
    D.Waved O { a with seen := L, picks := picks, W := y, attempts := .done } key K :=
  have o3 := (w.two ts ht).1
  { w with
    out3 := fun v hv => by cases o3.symm.trans hv
    out4 := fun v hv => by cases (w.two ts ht).2.1.symm.trans hv
    two := nofun
    three := nofun
    four := nofun
    late := nofun
    shown := fun o i hi => by
      refine ⟨(w.shown o i hi).1, ?_, nofun⟩
      rintro (z | ⟨_, z, _⟩)
      · cases z
      · cases o3.symm.trans z }
theorem Duo.Waved.picked (w : D.Waved O a key K) {ts} (ht : a.attempts = .two ts) {y : Tn → Fin 256 → F} {picks}
    (hp : ∀ i, ∀ t ∈ ts i, picks i = (O.pick K.row a.A a.mu (wTilde K.row a.A t.rows.test.tie (y i))).map (·.c))
    (σ : Tn → Ready → F) (f : Tested → F) :
    let next (i : Tn) : Option Tested := (ts i).bind fun t => (picks i).map fun ch =>
      ⟨σ i t, testLine t.rows.test K.row ch a.d.v, t.rows.cell, t.rows.cover, t.y1⟩
    D.Waved O { a with seen := L, picks := picks, W := y, attempts := .three next, out3 := some (L, fun i => (next i).map f) }
      key K := by
  intro next
  have two := w.two ts ht
  have nx (i g) (hg : next i = some g) : ∃ t ch, ts i = some t ∧ picks i = some ch ∧
      g = ⟨σ i t, testLine t.rows.test K.row ch a.d.v, t.rows.cell, t.rows.cover, t.y1⟩ := by
    simp only [next, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hg
    obtain ⟨t, h1, ch, h2, rfl⟩ := hg
    exact ⟨t, ch, h1, h2, rfl⟩
  have late (i) (h : (next i).isSome) : i ∈ a.took ∧ (picks i).isSome ∧
      picks i = (O.pick K.row a.A a.mu (wTilde K.row a.A (K.note i).tie (y i))).map (·.c) := by
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t, ch, h1, h2, -⟩ := nx i g hg
    exact ⟨(two.2.2 i).1.1 (by rw [h1]; rfl), by rw [h2]; rfl, by rw [((two.2.2 i).2 t h1).1]; exact hp i t h1⟩
  exact { w with
    out3 := fun v hv i => by
      cases hv
      simp only [Option.isSome_map]
      exact ⟨fun h => ⟨(late i h).1, (late i h).2.1⟩, id⟩
    out4 := fun v hv => by cases two.2.1.symm.trans hv
    two := nofun
    three := fun x hx => by
      cases hx
      refine ⟨two.2.1, fun i g hg => ?_⟩
      obtain ⟨t, ch, h1, h2, rfl⟩ := nx i g hg
      refine ⟨((two.2.2 i).2 t h1).2, ?_⟩
      rw [((two.2.2 i).2 t h1).1]
      simp only [h2, Option.getD_some]
      rfl
    four := nofun
    late := fun i h => ⟨(late i h).1, nofun, (late i h).2⟩
    shown := fun o i hi => ⟨(w.shown o i hi).1, fun _ => (w.shown o i hi).2.1 (.inl (by rw [ht])), nofun⟩ }
theorem Duo.Waved.gated (w : D.Waved O a key K) {ts} (ht : a.attempts = .three ts) (y) (f : Tested → Covered)
    (f' : Tn → Tested → F) : D.Waved O { a with
      seen := L, testVal := y, attempts := .four fun i => (ts i).map f, out4 := some (L, fun i => (ts i).map (f' i)) } key K := by
  have late (i) (h : (Attempts.four fun i => (ts i).map f).Late i) : a.attempts.Late i := by
    rw [ht]; exact (Option.isSome_map ..).symm.trans h
  exact { w with
    out3 := fun v hv i => ⟨(w.out3 v hv i).1, fun h => (w.out3 v hv i).2 (late i h)⟩
    out4 := fun v hv i => by
      cases hv
      have e : ((ts i).map (f' i)).isSome ↔ (Attempts.four fun i => (ts i).map f).Late i := by
        simp only [Attempts.Late, Option.isSome_map]
      exact ⟨fun h => (w.late i (late i (e.1 h))).1, e.2⟩
    two := nofun
    three := nofun
    four := nofun
    late := fun i h => w.late i (late i h)
    shown := fun o i hi => ⟨(w.shown o i hi).1, fun z => (w.shown o i hi).2.1 (.inr (z.resolve_left nofun)),
      fun z h => (w.shown o i hi).2.2 z (late i h)⟩ }

variable (row : K'.row = K.row) (d : K'.t.d.v = K.t.d.v)
include row d
theorem Duo.Waved.covered (w : D.Waved O a key K) (same : ∀ i ∈ a.took, (K'.τ i).y = (K.τ i).y ∧ K'.note i = K.note i ∧
      ∀ x, D.At key.of a.run i x → ∃ x', D'.At key.of a.run i x' ∧ ((x matches .gated ..) ∨ x' = x)) :
    D'.Waved O { a with seen := L, attempts := .done } key K' :=
  have keep (i hi x) (n : ¬ (x matches .gated ..)) (h : D.At key.of a.run i x) : D'.At key.of a.run i x :=
    let ⟨_, y, z⟩ := (same i hi).2.2 x h; z.resolve_left n ▸ y
  { w with
    d := w.d.trans d.symm
    boxed := fun i hi => let ⟨x, y⟩ := w.boxed i hi; let ⟨x', y', _⟩ := (same i hi).2.2 x y; ⟨x', y'⟩
    out2 := fun v hv i => ⟨(w.out2 v hv i).1, fun hi => keep i hi _ nofun ((w.out2 v hv i).2 hi)⟩
    out3 := fun v hv i => ⟨(w.out3 v hv i).1, nofun⟩
    out4 := fun v hv i => ⟨(w.out4 v hv i).1, nofun⟩
    two := nofun
    three := nofun
    four := nofun
    late := nofun
    shown := fun o i hi => by
      have y := w.shown o i hi
      simp only [Known.packed, row, (same i hi).1, (same i hi).2.1] at y ⊢
      exact ⟨y.1, fun z => keep i hi _ nofun (y.2.1 (.inr (z.resolve_left nofun))), nofun⟩ }
omit d in
theorem Duo.Waved.ties (w : D.Waved O a key K) (tie : ∀ i ∈ a.took, (K'.note i).tie = (K.note i).tie) :
    (∀ x, a.attempts = .two x → ∀ i, ((x i).isSome ↔ i ∈ a.took) ∧
      ∀ t ∈ x i, (K'.note i).tie = t.rows.test.tie ∧ Untie t.rows.cover) ∧
    (∀ x, a.attempts = .three x → ∀ i, ∀ t ∈ x i, Untie t.cover ∧
      t.test.base = (testLine ⟨(K'.note i).tie, 0, 0, 0⟩ K'.row ((a.picks i).getD 0) a.d.v).base) ∧
    ∀ i, a.attempts.Late i → (a.picks i).isSome ∧
      a.picks i = (O.pick K'.row a.A a.mu (wTilde K'.row a.A (K'.note i).tie (a.W i))).map (·.c) := by
  refine ⟨fun x hx i => ⟨((w.two x hx).2.2 i).1, fun t ht => ?_⟩, fun x hx i t ht => ?_, fun i l => ?_⟩
  · rw [tie i (((w.two x hx).2.2 i).1.1 (by rw [ht]; rfl))]; exact ((w.two x hx).2.2 i).2 t ht
  · have l : a.attempts.Late i := by rw [hx]; show (x i).isSome; rw [ht]; rfl
    rw [tie i (w.late i l).1, row]; exact (w.three x hx).2 i t ht
  · rw [tie i (w.late i l).1, row]; exact (w.late i l).2.2
theorem Duo.Waved.digits (w : D.Waved O a key K) (o : a.out2.isSome) (same : ∀ i ∈ a.took, (K'.τ i).y = (K.τ i).y ∧
      K'.note i = { K.note i with W := a.dw i + (K.note i).mw + K.packed a.A i } ∧
      D'.At key.of a.run i (.opened a.mu (Common.image a.A (K.τ i).y)
        (O.pick K.row a.A a.mu (Proof.unpack (a.dw i + (K.note i).mw + K.packed a.A i) + Box.shown K.row a.A (K.note i).tie)))) :
    D'.Waved O { a with out2 := none } key K' :=
  have t := w.ties row fun i hi => by rw [(same i hi).2.1]
  { w with
    d := w.d.trans d.symm
    boxed := fun i hi => ⟨_, (same i hi).2.2⟩
    out2 := nofun
    two := fun x hx => ⟨(w.two x hx).1, (w.two x hx).2.1, t.1 x hx⟩
    three := fun x hx => ⟨(w.three x hx).1, t.2.1 x hx⟩
    late := fun i l => ⟨(w.late i l).1, fun _ => rfl, t.2.2 i l⟩
    shown := fun _ i hi => by
      have y := same i hi
      refine ⟨by simp only [y.2.1, Known.packed, y.1], fun _ => ?_, fun z l => ?_⟩
      · rw [y.1, row, y.2.1]; exact y.2.2
      · rw [(w.late i l).2.1 z] at o; cases o }
theorem Duo.Waved.values (w : D.Waved O a key K) (o : a.out2 = none) {v} (hv : a.out3 = some v)
    (same : ∀ i ∈ a.took, (K'.τ i).y = (K.τ i).y ∧ K'.gvOn i a = K.gvOn i a ∧ (∃ gv, K'.note i = { K.note i with gv := gv } ∧
      ((v.2 i).isSome → gv = K.gvOn i a)) ∧ (∃ x, D'.At key.of a.run i x) ∧ ∀ mu z p, (v.2 i).isSome →
        D.At key.of a.run i (.opened mu z p) → D'.At key.of a.run i (.gated mu z p ((a.picks i).getD 0) (K.gvOn i a))) :
    D'.Waved O { a with out3 := none } key K' :=
  have t := w.ties row fun i hi => by obtain ⟨_, e, -⟩ := (same i hi).2.2.1; rw [e]
  have n (x) (hx : a.attempts = .two x) : False := by cases (w.two x hx).1.symm.trans hv
  { w with
    d := w.d.trans d.symm
    boxed := fun i hi => (same i hi).2.2.2.1
    out2 := fun _ h => by cases o.symm.trans h
    out3 := nofun
    two := fun x hx => (n x hx).elim
    three := fun x hx => ⟨(w.three x hx).1, t.2.1 x hx⟩
    four := fun _ _ _ => rfl
    late := fun i l => ⟨(w.late i l).1, fun _ => o, t.2.2 i l⟩
    shown := fun _ i hi => by
      obtain ⟨y1, y2, ⟨gv, y3, y4⟩, -, y5⟩ := same i hi
      have y := w.shown o i hi
      refine ⟨by simpa only [y3, Known.packed, y1] using y.1, fun z => ?_, fun _ l => ?_⟩
      · rcases z with z | ⟨_, z, _⟩
        · split at z
          · next x hx => exact (n x hx).elim
          · cases z
        · cases z
      · have s := (w.out3 v hv i).2 l
        change _ = K'.gvOn i a ∧ D'.At _ _ _ (.gated _ _ _ _ (K'.gvOn i a))
        rw [y1, y2, y3, row]
        exact ⟨y4 s, y5 _ _ _ s (y.2.1 (.inr ⟨v, hv, s⟩))⟩ }
theorem Duo.Waved.sums (w : D.Waved O a key K) (o2 : a.out2 = none) (o3 : a.out3 = none)
    (s : K'.s = K.s) (τ : K'.τ = K.τ) (same : ∀ i ∈ a.took, ∃ sm, K'.note i = { K.note i with sm := sm })
    (box : ∀ i x, D.At key.of a.run i x → D'.At key.of a.run i x) : D'.Waved O { a with out4 := none } key K' :=
  have t := w.ties row fun i hi => by obtain ⟨_, e⟩ := same i hi; rw [e]
  { w with
    d := w.d.trans d.symm
    boxed := fun i hi => let ⟨x, y⟩ := w.boxed i hi; ⟨x, box i x y⟩
    out2 := fun _ h => by cases o2.symm.trans h
    out4 := nofun
    two := fun x hx => ⟨o3, rfl, t.1 x hx⟩
    three := fun x hx => ⟨rfl, t.2.1 x hx⟩
    four := fun _ _ _ => o3
    late := fun i l => ⟨(w.late i l).1, fun _ => o2, t.2.2 i l⟩
    shown := fun _ i hi => by
      obtain ⟨_, e⟩ := same i hi
      have y := w.shown o2 i hi
      simp only [e, Known.packed, Known.gvOn, Known.gv, row, s, τ] at y ⊢
      exact ⟨y.1, fun z => box _ _ (y.2.1 z), fun z l => ⟨(y.2.2 z l).1, box _ _ (y.2.2 z l).2⟩⟩ }
end MoulinUnaided.Box
