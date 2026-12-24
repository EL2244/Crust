import MoulinUnaided.Proof.Box.BasePlus
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D D' : Duo G} {r of : ℕ} {j h : Party G} {u : Run G}

namespace Keep
theorem lt_runs {s : State G} (e : s.runs[r]? = some u) : r < s.runs.length := (List.getElem?_eq_some_iff.1 e).1
theorem holder_eq {k : Moulin.Proof.Box.KeyState} (e : D.2[of]? = some k) : D.holder of = k := by simp [Duo.holder, List.getD, e]
theorem holder_mem (e : of < D.2.length) : D.holder of ∈ D.2 := List.mem_of_getElem? (Duo.holder_at e)
theorem block_inj {r' : ℕ} {i i' : Tn} (e : blockNo r i = blockNo r' i') (e' : i.2 = i'.2) : r = r' ∧ i = i' := by
  have := i.1.2; have := i'.1.2
  unfold blockNo at e
  exact ⟨by omega, Prod.ext (Fin.ext (by omega)) e'⟩
end Keep
open MoulinUnaided.Box.Keep

structure Duo.Grows (D D' : Duo G) : Prop where
  len : D.2.length ≤ D'.2.length
  key : ∀ of < D.2.length, (D'.holder of).cls = (D.holder of).cls ∧ (D'.holder of).s = (D.holder of).s ∧
    (D'.holder of).shown = (D.holder of).shown ∧ (D'.holder of).live = (D.holder of).live
  runs : ∀ r < D.1.s.runs.length, D'.1.s.runs[r]? = D.1.s.runs[r]?
  told : ∀ r < D.1.s.runs.length, D'.1.told r = D.1.told r
  tags : D.1.s.tags ⊆ D'.1.s.tags
  found : D.1.found ⊆ D'.1.found

theorem Duo.Grows.run (g : D.Grows D') (e : D.1.s.runs[r]? = some u) : D'.1.s.runs[r]? = some u :=
  (g.runs r (lt_runs e)).trans e
theorem Duo.Grows.leads (g : D.Grows D') (e : r < D.1.s.runs.length) : D'.1.s.Leads r j ↔ D.1.s.Leads r j := by
  unfold State.Leads; rw [g.runs r e]
theorem Duo.Grows.tagged (g : D.Grows D') {P L x} (t : D.1.s.Tagged P r L x) : D'.1.s.Tagged P r L x :=
  fun i hi => g.tags (t i hi)
theorem Duo.Grows.signs (g : D.Grows D') {a : Request G} (t : D.1.s.Signs a of) : D'.1.s.Signs a of :=
  let ⟨u, e, o, n, t⟩ := t; ⟨u, g.run e, o, n, g.tagged t⟩
theorem Duo.Has.grows {key : StoredShare} (x : D.Has O key) (g : D.Grows D') : D'.Has O key :=
  ⟨x.lt.trans_le g.len, (g.key _ x.lt).2.2.2.trans x.live, let ⟨u, e, y⟩ := x.run; ⟨u, g.run e, y⟩,
    (g.key _ x.lt).2.2.1 ▸ x.shown⟩
theorem Duo.Ran.grows (x : D.Ran O r u) (g : D.Grows D') (e : r < D.1.s.runs.length) : D'.Ran O r u where
  lt := x.lt.trans_le g.len
  cls := (g.key _ x.lt).1.trans x.cls
  lead := x.lead
  gen of ρ id hu := by
    have k := g.key _ x.lt
    subst hu
    have y := x.gen of ρ id rfl
    simp only [Run.of] at k
    dsimp only
    rw [g.told r e, k.2.1, k.2.2.1, k.2.2.2]
    exact y
  batch P key hu := (x.batch P key hu).grows g
  hand P key ρ id hu := ⟨(x.hand P key ρ id hu).1.grows g, (x.hand P key ρ id hu).2⟩

theorem Duo.Waved.congr {a : Request G} {key : StoredShare} {K K' : Known} (w : D.Waved O a key K) (row : K'.row = K.row)
    (s : K'.s = K.s) (d : K'.t.d.v = K.t.d.v) (same : ∀ i ∈ a.took, K'.τ i = K.τ i ∧ K'.note i = K.note i ∧
      ∀ x, D.At key.of a.run i x → D'.At key.of a.run i x) : D'.Waved O a key K' where
  start := w.start
  A := w.A
  d := w.d.trans d.symm
  mu := w.mu
  boxed i hi := let ⟨x, y⟩ := w.boxed i hi; ⟨x, (same i hi).2.2 x y⟩
  out2 v hv i := ⟨(w.out2 v hv i).1, fun hi => (same i hi).2.2 _ ((w.out2 v hv i).2 hi)⟩
  out3 := w.out3
  out4 := w.out4
  two x hx := ⟨(w.two x hx).1, (w.two x hx).2.1, fun i => ⟨((w.two x hx).2.2 i).1, fun t ht => by
    rw [(same i (((w.two x hx).2.2 i).1.1 (by rw [ht]; rfl))).2.1]; exact ((w.two x hx).2.2 i).2 t ht⟩⟩
  three x hx := ⟨(w.three x hx).1, fun i t ht => by
    have l : a.attempts.Late i := by rw [hx]; show (x i).isSome; rw [ht]; rfl
    rw [(same i (w.late i l).1).2.1, row]; exact (w.three x hx).2 i t ht⟩
  four := w.four
  late i l := by rw [(same i (w.late i l).1).2.1, row]; exact w.late i l
  shown o i hi := by
    have y := w.shown o i hi
    have e : K'.gvOn i a = K.gvOn i a := by simp only [Known.gvOn, Known.gv, row, s, (same i hi).1]
    simp only [Known.packed, e, row, (same i hi).1, (same i hi).2.1] at y ⊢
    exact ⟨y.1, fun z => (same i hi).2.2 _ (y.2.1 z), fun z z' => ⟨(y.2.2 z z').1, (same i hi).2.2 _ (y.2.2 z z').2⟩⟩
theorem Duo.Waved.grows {a : Request G} {P} {key : StoredShare} (w : D.Waved O a key (D.known O 0 a.run (.batch P key)))
    (g : D.Grows D') (e : a.run < D.1.s.runs.length) (lt : key.of < D.2.length)
    (same : ∀ i ∈ a.took, (D'.holder key.of).tries.get (blockNo a.run i) i.2 = (D.holder key.of).tries.get (blockNo a.run i) i.2 ∧
      D'.1.notes a.run i = D.1.notes a.run i) : D'.Waved O a key (D'.known O 0 a.run (.batch P key)) :=
  w.congr rfl (g.key _ lt).2.1 (by simp only [Duo.known, g.told _ e]) fun i hi =>
    ⟨by simp only [Duo.known, Duo.try, Run.of, (same i hi).1], (same i hi).2, fun x y => by
      unfold Duo.At at y ⊢; rw [(same i hi).1]; exact y⟩
theorem Duo.Pooled.congr {key : StoredShare} {p : Pool} (x : D.Pooled O r key p)
    (same : ∀ i, (p.attempts i).isSome → (D.At key.of r i .made → D'.At key.of r i .made) ∧ (D'.1.notes r i).tie = (D.1.notes r i).tie)
    (waves : ∀ a ∈ D'.1.s.requests, a.run = r → D'.1.s.Leads r a.party → (∀ i, (p.attempts i).isSome → i ∉ a.took) ∨
      ∃ b ∈ D.1.s.requests, b.run = r ∧ D.1.s.Leads r b.party ∧ a.took = b.took) : D'.Pooled O r key p where
  A := x.A
  tries i t ht := by
    have hs : (p.attempts i).isSome := by rw [ht]; rfl
    obtain ⟨y1, y2, y3, y4⟩ := x.tries i t ht
    refine ⟨(same i hs).1 y1, (same i hs).2.trans y2, y3, fun a ha e l => ?_⟩
    rcases waves a ha e l with z | ⟨b, hb, e', l', z⟩
    · exact z i hs
    · exact z ▸ y4 b hb e' l'

theorem Duo.Facts.wave_lt (F : D.Facts O) {a : Request G} (ha : a ∈ D.1.s.requests) : a.run < D.1.s.runs.length :=
  let ⟨_, _, e⟩ := F.started a ha; lt_runs e
theorem Duo.Facts.has (F : D.Facts O) {P key} (e : D.1.s.runs[r]? = some (.batch P key)) : D.Has O key :=
  (F.runs r _ e).batch P key rfl
theorem Duo.Facts.hidden (F : D.Facts O) (g : D.Grows D') (waves : D'.1.s.requests = D.1.s.requests) :
    D'.1.s.hidden = D.1.s.hidden := by
  unfold State.hidden
  rw [waves]
  exact congrArg List.sum (List.map_congr_left fun a ha => by rw [g.leads (F.wave_lt ha)])
theorem Duo.Facts.short (F : D.Facts O) {L x} (t : (j, r, L, x) ∈ D.1.s.tags) (p : ∀ ts m, .request ts m ∉ L) :
    L.length ≤ (D.1.s.place r j).seen.length :=
  (F.tags _ t).2.resolve_left fun ⟨ts, m, y⟩ => p ts m y
theorem Duo.Facts.holds_iff (F : D.Facts O) (g : D.Grows D') (e : D.1.s.runs[r]? = some u) {L} :
    (D'.known O 0 r u).Holds u L ↔ (D.known O 0 r u).Holds u L := by
  simp only [Known.Holds, Duo.known, g.told r (lt_runs e), (g.key _ (F.runs r u e).lt).2.1]
theorem Duo.Sound.grows {sig} (S : D.Sound O sig) (F : D.Facts O) (g : D.Grows D')
    (stage : ∀ r i y σ k, (D'.1.s.place r i).stage = .coms y σ k → ¬ D'.1.s.Leads r i → σ = sig i r (D'.1.s.place r i).seen)
    (new : ∀ x ∈ D'.1.s.tags, x ∈ D.1.s.tags ∨ x.2.2.2 = none) : D'.Sound O sig where
  stage := stage
  opened i r l L σ t n := by
    have t' := (new _ t).resolve_right nofun
    exact S.opened i r l L σ t' (by rwa [← g.leads (F.tags _ t').1])
  lead h r l L σ t u e l' := by
    have t' := (new _ t).resolve_right nofun
    have lt := (F.tags _ t').1
    have e' : D.1.s.runs[r]? = some u := by rw [← g.runs r lt]; exact e
    have y := S.lead h r l L σ t' u e' l'
    rw [F.holds_iff g e']
    exact ⟨g.tagged y.1, y.2⟩
end MoulinUnaided.Box
