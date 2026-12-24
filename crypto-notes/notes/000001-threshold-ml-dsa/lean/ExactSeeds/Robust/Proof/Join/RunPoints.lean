import ExactSeeds.Robust.Proof.Join.RunBooks
import ExactSeeds.Robust.Proof.Join.RunSight
/-! # The store of a party and its store in the ideal game agree on all that runs and audits read -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Shares (Rg Place Wire)

section Books
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {books : List J.Book}
theorem whole_passed {x} (h : Whole books x) : ∃ B, books[x.1]? = some B ∧ B.out ≠ none :=
  let ⟨B, e, _, o, _⟩ := h.1; ⟨B, e, by rw [show B.out = _ from o]; nofun⟩
theorem gate_passed {x} (h : HasGate books x) : ∃ B, books[x.1]? = some B ∧ B.out ≠ none := let ⟨B, e, o, _⟩ := h; ⟨B, e, o⟩
/-- The wires that a place touches gave output. -/
theorem sure_of {s : G.Seen} (gave : ∀ P, Gave books P (s.owner P)) :
    ∀ c (x : Place Γ.σ c) w, (c = .long → HasGate books s.gate) → Touches s c x w → Sure books c w := by
  intro c x w g r
  rcases c with _ | _ | _ <;> cases x
  case two.top => exact r ▸ gave .low
  case two.mark x =>
    rcases r with rfl | ⟨n, l, rfl⟩ | ⟨n, l, rfl⟩
    exacts [⟨gave _, x.2.2⟩, ⟨gave _, x.2.2, l⟩, ⟨gave _, x.2.2, l⟩]
  case short.fetch x _ =>
    obtain ⟨n, l, rfl⟩ := r
    exact ⟨gave _, x.2.2, l⟩
  case short.shift x =>
    rcases r with rfl | ⟨n, l, rfl⟩ | ⟨n, l, rfl⟩
    exacts [⟨gave _, x.2.2⟩, ⟨gave _, x.2.2, l⟩, ⟨gave _, x.2.2, l⟩]
  case long.low k =>
    rcases r with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
    exacts [gave .kept, gave .fresh, g rfl]
  case long.band => exact r ▸ g rfl
  case long.release i =>
    rcases r with ⟨_, rfl⟩ | ⟨_, rfl⟩
    exacts [gave .kept, gave .fresh]
/-- So did the wires that a request needs. -/
theorem needs_sure {r : Request Γ} (w : ∀ x ∈ r.attempts, Whole books x) (g : ∀ x ∈ r.gates, HasGate books x) {n : Notes (G := G)} {l d c y t}
    (k : Needs r ((mem (ρ := noRule) books n).first r l d) c y t) : Sure books c y := by
  obtain ⟨b, hb, x, k⟩ := k
  have hz := List.getElem?_eq_getElem hb
  obtain ⟨low, B, hB, q, hq, kept, fresh⟩ := w _ (List.getElem_mem hb)
  have gave (P : Part) : Gave books P ((((mem (ρ := noRule) books n).first r l d).seen b).owner P) := by
    cases P <;> simp only [Engine.Seen.owner, Engine.Mem.first, mem, hz, Option.bind_some, List.getElem?_map, Option.mem_def.1 hB,
      Option.map_some, Option.mem_def.1 hq, Option.getD_some]
    exacts [low, kept, fresh]
  rcases k with ⟨e, k⟩ | ⟨j, hj, -, -, k, -⟩
  · refine sure_of gave c x y (fun z => ?_) k
    subst z
    cases e
  · refine sure_of (fun P => by cases P <;> exact gave _) c x y (fun _ => ?_) k
    show HasGate books (r.gates.getD j default)
    rw [List.getD_eq_getElem _ _ hj]
    exact g _ (List.getElem_mem hj)
end Books

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {a : Rho × Mat} {s : Pair}
  {hid : G.Streams} {u : Left J h a} {v : Right J h a} (R : Rel H s u v) (i : G.H) (hP : PointsTrue) (F : (J a.2).Fits a.2) (F' : G.Fits)
include R hP F F'

section Request
variable {q : Request Γ} (w : ∀ x ∈ q.attempts, Whole (u.1.st.party i).books x) (g : ∀ x ∈ q.gates, HasGate (u.1.st.party i).books x)
include w g
theorem rel_shared (n : q.attempts ≠ []) (n' : q.gates ≠ []) {l : List G.Lay} (ok : Admits (u.1.st.party i).books q l) :
    Shared (v.1.number i) (mem (u.1.st.party i).books (u.1.st.party i).notes) (u.1.st.store a s (moved hid) i)
      (ideal a s i hid v.2.1.1 v.2.1.2.1) q l := by
  obtain ⟨t₁, t₂, t₃, t₄⟩ := hP Γ G J h H (fun _ => a.2) 0 a s hid F F' u v R i
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ n
  obtain ⟨B, e, -⟩ := whole_passed (w x hx)
  have t := t₃ (t₄ (List.ne_nil_of_mem (List.mem_of_getElem? e)))
  refine ⟨n', fun c y z k => (t₁ c y z (needs_sure w g k) fun b hb => ?_).symm, fun c y k => funext fun z => ?_, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨b', hb', k⟩ := ok c y z k
    obtain rfl : b' = b := Option.some.inj (hb'.symm.trans hb)
    exact k
  · have := t₁ c y z (by rcases c with _ | _ | _ <;> cases y <;> first | trivial | cases k) fun b hb => by rw [k] at hb; cases hb
    rw [show onWire (v.1.number i) c y = y by rcases c with _ | _ | _ <;> cases y <;> first | rfl | cases k] at this
    exact this.symm
  · obtain ⟨B, e, o⟩ := whole_passed (w x hx)
    obtain ⟨-, k, k'⟩ := t₂ x.1 B e o x.2
    refine ⟨funext₂ fun y z => ?_, fun e => ?_⟩
    · exact congrArg (fun f : _ → G.One => y.pts.point (y.slot z) (fun U => y.up (f U y)) i) k.symm
    · funext c n z
      exact congrArg (fun f : (c : Rg) → Option G.Sl → _ → G.K c => (G.ptsK c).point ((G.slotsK c).a z) (f c n) i) (k' e).symm
  · simp only [ideal, State.store, Engine.store, t.1]
  · simp only [ideal, State.store, Engine.store, t.2]
theorem rel_naming (l : List G.Lay) :
    v.2.1.1.naming (onRun (v.1.number i) q) l = (mem (ρ := noRule) (u.1.st.party i).books (u.1.st.party i).notes).naming q l := by
  have t := (hP Γ G J h H (fun _ => a.2) 0 a s (Classical.arbitrary _) F F' u v R i).2.1
  have one {x : Name} (e : ∃ B, (u.1.st.party i).books[x.1]? = some B ∧ B.out ≠ none) : v.2.1.1.tag (onName (v.1.number i) x) =
      (mem (ρ := noRule) (u.1.st.party i).books (u.1.st.party i).notes).tag x := let ⟨B, e, o⟩ := e; (t x.1 B e o x.2).1
  simp only [Engine.Mem.naming, onRun, List.map_map, comp_def]
  rw [List.map_congr_left fun x l => one (whole_passed (w x l)), List.map_congr_left fun x l => one (gate_passed (g x l))]
omit g in
theorem rel_first (l : List G.Lay) (d : G.Dg) : Sights (v.1.number i) (mem (u.1.st.party i).books (u.1.st.party i).notes)
    ((mem (ρ := noRule) (u.1.st.party i).books (u.1.st.party i).notes).first q l d) (v.2.1.1.first (onRun (v.1.number i) q) l d) := by
  have t := (hP Γ G J h H (fun _ => a.2) 0 a s (Classical.arbitrary _) F F' u v R i).2.1
  refine sights_first l d fun x hx => ?_
  obtain ⟨B, e, o⟩ := whole_passed (w x hx)
  obtain ⟨-, B', e', y, f, -⟩ := w x hx
  obtain rfl : B = B' := Option.some.inj (e.symm.trans e')
  obtain ⟨T, c, c'⟩ := ((R.party i).record x.1 B e).2.2.1
  replace f : B.req.attempts[x.2]? = some y := f
  refine ⟨(t x.1 B e o x.2).1, by simpa [mem, e] using o, y, by simp [mem, e, f], ?_⟩
  rw [R.desks.names.2.2.1, List.getElem?_map, show v.2.1.2.1.batches[_]? = _ from c]
  simp [c', onBatch, f]
end Request

/-- A run of the party is fed under each list of layouts that the party admits. -/
theorem rel_run {x} (hx : x ∈ (u.1.st.party i).mind.runs) {l : List G.Lay} (ok : Admits (u.1.st.party i).books x.req l) :
    Shared (v.1.number i) (mem (u.1.st.party i).books (u.1.st.party i).notes) (u.1.st.store a s (moved hid) i)
      (ideal a s i hid v.2.1.1 v.2.1.2.1) x.req l :=
  have U := (R.party i).usable
  rel_shared R i hP F F' (U.runs x hx).1 (U.runs x hx).2.1 (U.filled x hx) (U.gated x hx) ok
/-- An open task is fed. -/
theorem rel_fed (au) (n : ℕ) {y} (e : ((u.1.st.party i).notes.tasks au)[n]? = some (some y)) :
    Fed (v.1.number i) (mem (u.1.st.party i).books (u.1.st.party i).notes) (u.1.st.store a s (moved hid) i)
      (ideal a s i hid v.2.1.1 v.2.1.2.1) y := by
  have U := (R.party i).usable
  refine ⟨fun r l q => ?_, fun ys q b z k => ?_⟩
  · obtain ⟨⟨x, hx, rfl⟩, ok⟩ := (U.tasks.2 au n y e).2 r l q
    exact rel_run R i hP F F' (List.mem_of_getElem? hx) ok
  · obtain ⟨⟨x, hx, e'⟩, lt, l, ok, lay⟩ := U.audited au n y e ys q b z k
    exact ⟨lt, l, e' ▸ rel_run R i hP F F' hx (e' ▸ ok), lay⟩
/-- So is an entry that waits for an audit. -/
theorem rel_served : ∀ z ∈ (u.1.st.party i).notes.ended, Served (v.1.number i) (mem (u.1.st.party i).books (u.1.st.party i).notes)
    (u.1.st.store a s (moved hid) i) (ideal a s i hid v.2.1.1 v.2.1.2.1) z.1 z.2.2 := fun z hz => by
  obtain ⟨⟨x, hx, e'⟩, lt, l, ok, lay⟩ := (R.party i).usable.ended z hz
  exact ⟨lt, l, e' ▸ rel_run R i hP F F' hx (e' ▸ ok), lay⟩
/-- A request that the party admits and may start is fed, has one name on both sides, and has first views side by side. -/
theorem rel_start {q : Request Γ} {l : List G.Lay} (ok : Admits (u.1.st.party i).books q l)
    (may : MayStart (alone ((u.1.st.party i).books.map (·.req)) (u.1.st.party i).mind) i q) :
    Shared (v.1.number i) (mem (u.1.st.party i).books (u.1.st.party i).notes) (u.1.st.store a s (moved hid) i)
      (ideal a s i hid v.2.1.1 v.2.1.2.1) q l ∧
    v.2.1.1.naming (onRun (v.1.number i) q) l = (mem (ρ := noRule) (u.1.st.party i).books (u.1.st.party i).notes).naming q l ∧
    ∀ g, Sights (v.1.number i) (mem (u.1.st.party i).books (u.1.st.party i).notes)
      ((mem (ρ := noRule) (u.1.st.party i).books (u.1.st.party i).notes).first q l g) (v.2.1.1.first (onRun (v.1.number i) q) l g) := by
  have U := (R.party i).usable
  have w x (l : x ∈ q.attempts) := (U.items x).2.2.2 (may.2.2.2.2.2.2.1 x l)
  have g x (l : x ∈ q.gates) := (U.items x).2.2.1 fun e => nomatch (may.2.2.2.2.2.2.2.1 x l).symm.trans e
  exact ⟨rel_shared R i hP F F' w g may.2.2.1 may.2.2.2.2.2.1.1 ok, rel_naming R i hP F F' w g l, rel_first R i hP F F' w l⟩
end ExactSeeds.Robust.Join.Proof.Runs
