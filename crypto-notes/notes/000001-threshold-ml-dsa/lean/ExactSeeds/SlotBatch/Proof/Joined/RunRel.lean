import ExactSeeds.SlotBatch.Proof.Joined.RunActs
import ExactSeeds.SlotBatch.Proof.Joined.UsableGrows
import ExactSeeds.SlotBatch.Proof.Joined.PointsHeld
/-! What the relation gives for an act of a run, and how it stands after the act. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Wire)
open Protocol (Local Started)

section Books
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {books books' : List J.Book}
theorem own_congr (h : List.Forall₂ (fun B B' : J.Book => B'.out.map hollowOut = B.out.map hollowOut) books books') (r : G.Named) :
    own books' r = own books r := by
  have : byDigest books' = byDigest books := by
    funext g
    unfold byDigest
    induction h with
    | nil => rfl
    | @cons B B' _ _ e _ ih =>
      have : B'.out.map (J.digest ·.digest) = B.out.map (J.digest ·.digest) := by
        simpa only [Option.map_map, comp_def, hollowOut] using congrArg (Option.map (J.digest ·.digest)) e
      simp only [List.findIdx?_cons, this, ih]
  simp only [own, item, this]
theorem mem_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ y ∈ l', ∃ x, f x = some y
  | [], _, h => by cases h; simp
  | x :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, e, l', e', rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨⟨x, e⟩, mem_mapM e'⟩
theorem own_lt {r : G.Named} {q} (h : own books r = some q) : ∀ y ∈ q.attempts ++ q.gates, y.1 < books.length := by
  simp only [own, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨l, e, l', e', rfl⟩ := h
  intro y k
  obtain ⟨x, e⟩ := (List.mem_append.1 k).elim (mem_mapM e y) (mem_mapM e' y)
  obtain ⟨n, f, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (List.findIdx?_eq_some_iff_getElem.1 f).1
theorem Whole.passed {x} (h : Whole books x) : ∃ B, books[x.1]? = some B ∧ B.out ≠ none :=
  let ⟨B, e, _, o, _⟩ := h.1; ⟨B, e, by rw [show B.out = _ from o]; nofun⟩
theorem HasGate.passed {x} (h : HasGate books x) : ∃ B, books[x.1]? = some B ∧ B.out ≠ none := let ⟨B, e, o, _⟩ := h; ⟨B, e, o⟩
end Books

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {k : ℕ} {u : Left J h a} {v : Right J h a}

theorem Rel.ready (R : Rel H C s u v) (i : G.H) :
    RunReady H a s (v.1.number i) (u.1.party i).mem.reqs i (u.1.party i).mind v.2.1.2 := by
  have b := R.party i
  refine ⟨by simpa only [Party.mem, List.length_map] using b.minds, fun n r e => ?_,
    fun y l => ⟨(b.usable.runs y l).2.2.2.1, (b.usable.runs y l).2.2.2.2.1⟩, b.usable.unsent, closed_iff.1 (R.closed i)⟩
  simp only [Party.mem, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨B, e, rfl⟩ := e
  refine ⟨(b.record n B e).2.2.1, fun y l => ?_⟩
  have := (b.usable.carried n B e).2 y l
  exact ⟨(eq_or_ne _ n).elim le_of_eq fun k => (this.1 k).1.le, (eq_or_ne _ n).elim le_of_eq fun k => (this.2 k).1.le⟩
theorem Rel.views (R : Rel H C s u v) (i : G.H) : RunViews H a s (v.1.number i) i u.1 (u.1.party i).sights (v.2.1.1.runs i) :=
  ⟨(R.party i).sights, R.walked i⟩

section Points
variable (hP : PointsTrue) (S : Set J C a k) (R : Rel H C s u v) {i : G.H} {q : RunReq Γ.N}
  (w : ∀ x ∈ q.attempts, Whole (u.1.party i).books x) (g : ∀ x ∈ q.gates, HasGate (u.1.party i).books x)
include hP S R w g
theorem Rel.naming (l : G.Plan) : v.2.1.1.naming (onRun (v.1.number i) q) l = (u.1.party i).mem.naming q l := by
  have t := (hP Γ G J h H (fun _ => a.2) C 0 a s (Classical.arbitrary _) k S u v R i).2.1
  have one {x : Name} (e : ∃ B, (u.1.party i).books[x.1]? = some B ∧ B.out ≠ none) :
      v.2.1.1.tag (onName (v.1.number i) x) = (u.1.party i).mem.tag x := let ⟨B, e, o⟩ := e; (t x.1 B e o x.2).1
  simp only [Engine.Mem.naming, onRun, List.map_map, comp_def]
  rw [List.map_congr_left fun x l => one (w x l).passed, List.map_congr_left fun x l => one (g x l).passed]
theorem Rel.fed (n : q.attempts ≠ []) (n' : q.gates ≠ []) {z : G.Plan} (ok : Admits (u.1.party i).books q z) :
    Fed C a s (v.1.number i) i hid (moved C hid) u.1 v.2.1.1 v.2.1.2 q z := by
  obtain ⟨t₁, t₂, t₃, t₄⟩ := hP Γ G J h H (fun _ => a.2) C 0 a s hid k S u v R i
  obtain ⟨x, l⟩ := List.exists_mem_of_ne_nil _ n
  obtain ⟨B, e, -⟩ := (w x l).passed
  have t := t₃ (t₄ (List.ne_nil_of_mem (List.mem_of_getElem? e)))
  exact ⟨⟨rfl, w, ⟨n', g⟩, ok, t₁, fun x l => let ⟨B, e, o⟩ := (w x l).passed; (t₂ x.1 B e o x.2).2, t.1, t.2.1, t.2.2.2⟩, t.2.2.1⟩
theorem Rel.first (z : G.Plan) (d : G.Dg) : Sights (v.1.number i) (image a.2 s) (u.1.party i).mem ((u.1.party i).mem.first q z d)
    (v.2.1.1.first (onRun (v.1.number i) q) z d) := by
  have t := (hP Γ G J h H (fun _ => a.2) C 0 a s (Classical.arbitrary _) k S u v R i).2.1
  refine sights_first z d fun x l => ?_
  obtain ⟨B, e, o⟩ := (w x l).passed
  obtain ⟨-, B', e', y, f, -⟩ := w x l
  obtain rfl : B = B' := Option.some.inj (e.symm.trans e')
  obtain ⟨T, c, c'⟩ := ((R.party i).record x.1 B e).2.2.1
  replace f : B.req.attempts[x.2]? = some y := f
  refine ⟨(t x.1 B e o x.2).1, y, by simp [Party.mem, e, f], ?_⟩
  rw [R.desks.names.2.2.1, List.getElem?_map, show v.2.1.2.batches[_]? = _ from c]
  simp [c', onBatch, f]
end Points
theorem Rel.ran (hP : PointsTrue) (S : Set J C a k) (R : Rel H C s u v) {j : G.H} {r : RunReq Γ.N}
    (e : ∃ x ∈ (v.2.1.2.party j).runs, x.req = r) (z : G.Plan) : ∃ x, u.1.Ran j (v.2.1.1.naming r z) x := by
  obtain ⟨x, l, rfl⟩ := e
  rw [(R.party j).minds.runs] at l
  obtain ⟨y, l', rfl⟩ := List.mem_map.1 l
  have := (R.party j).usable.runs y l'
  exact ⟨y.req, ⟨y, l', rfl⟩, (R.naming hP S this.1 this.2.1 z).symm⟩

variable {i : G.H} {y : G.Answer noRule × G.Mem noRule × Local Γ.N}
  {y' : G.Answer (rule J h) × G.Mem (rule J h) × Protocol.State Γ.N (Held (rule J h))}
variable (u i y) in
/-- The state of the parties after the act. -/
abbrev after : (J a.2).State := u.1.put i { u.1.party i with mind := y.2.2, sights := y.2.1.runs i }
theorem Rel.base (R : Rel H C s u v) (D : Did H C a s (v.1.number i) i u.1 v.2.1.1 v.2.1.2 y y')
    (U : ∀ j, Usable ((after u i y).party j)) (T : Tape G) (z : Protocol.State Γ.N (Held (rule J h)))
    (e : z.party = y'.2.2.party ∧ z.values = y'.2.2.values ∧ z.count = y'.2.2.count ∧ z.batches = y'.2.2.batches)
    (sg : ∀ m ∈ z.signed, (after u i y).Signed C m) (gv : ∀ x ∈ z.given, (after u i y).Given H C a s x.1 x.2) :
    Rel H C s (after u i y, T, u.2.2) (v.1, (y'.2.1, z), T, ()) := by
  obtain ⟨o', m', x'⟩ := y'
  obtain ⟨l', rfl, vw⟩ : ∃ l', m' = { v.2.1.1 with runs := update v.2.1.1.runs i l' } ∧
    RunViews H a s (v.1.number i) i u.1 (y.2.1.runs i) l' := ⟨_, D.mem, D.views⟩
  have r := D.ruled
  obtain ⟨_, _, _, pt, _, _, _, _, _, _⟩ := z
  obtain ⟨rfl, rfl, rfl, rfl⟩ : pt = x'.party ∧ _ = v.2.1.2.values ∧ _ = v.2.1.2.count ∧ _ = v.2.1.2.batches :=
    ⟨e.1, e.2.1.trans r.rest.1, e.2.2.1.trans r.rest.2.1, e.2.2.2.trans r.rest.2.2⟩
  refine ⟨rfl, R.tidy, { R.desks with }, R.known, fun j => ?_, R.key, R.named, fun j => ?_, fun j => ?_, sg, gv⟩
  · have b := R.party j
    have U := U j
    by_cases c : j = i
    · subst c
      simp only [after, State.put, update_self] at U ⊢
      have jn : y.2.2.joined = _ := r.joined
      refine ⟨b.salts, by simpa only [jn] using b.waits, b.books, by simpa only [jn] using b.record, b.joined,
        by simpa only [Party.mem, List.length_map] using r.ready.minds, ?_, U⟩
      simp only [update_self]
      refine vw.pairs.imp ?_
      rintro (_ | o) (_ | o') t
      exacts [t, t, t, ⟨t.1, { t.2 with }⟩]
    · simp only [after, State.put, update_of_ne c] at U ⊢
      exact ⟨b.salts, b.waits, b.books, b.record, b.joined, r.others j c ▸ b.minds, by simpa only [update_of_ne c] using b.sights, U⟩
  · by_cases c : j = i
    · subst c
      simp only [after, State.put, update_self]
      exact closed_iff.2 r.ready.quiet
    · simpa only [after, State.put, update_of_ne c] using R.closed j
  · by_cases c : j = i
    · subst c
      simpa only [after, State.put, update_self] using vw.walked
    · simpa only [after, State.put, update_of_ne c] using R.walked j
theorem Rel.after (hP : PointsTrue) (hT : ResponseTrue) (hM : MarksStay) (S : Set J C a k) (R : Rel H C s u v)
    (D : Did H C a s (v.1.number i) i u.1 v.2.1.1 v.2.1.2 y y') (U : ∀ j, Usable ((after u i y).party j))
    (W : Grows u.1 (after u i y)) (T : Tape G) : Rel H C s (after u i y, T, u.2.2) (v.1, y'.2, T, ()) := by
  have R₀ := R.base D U T { y'.2.2 with signed := [], given := [] } ⟨rfl, rfl, rfl, rfl⟩ nofun nofun
  have M := (hM Γ G J h H (fun _ => a.2) C 0 a s (Classical.arbitrary _) k S _ _ W).2 fun j => ⟨(R.party j).usable, R.closed j,
    (hP Γ G J h H (fun _ => a.2) C 0 a s (Classical.arbitrary _) k S u v R j).2.2.2⟩
  refine R.base D U T y'.2.2 ⟨rfl, rfl, rfl, rfl⟩ (fun m l => ?_) fun x l => ?_
  · rcases D.ruled.signed m l with l | ⟨r, e, e₁, e₂, t, z⟩
    · exact M.1 m (R.signed m l)
    · refine ⟨y'.2.1.naming r ⟨[], []⟩, e, e₁, e₂, fun j l => R₀.ran hP S (t j (mem_sdiff.1 l).1 (mem_sdiff.1 l).2) _, fun g => ?_⟩
      obtain ⟨q, lq, sent, same⟩ := z g
      have l' : q ∈ ((Proof.after u i y).party i).mind.runs := by simpa only [Proof.after, State.put, update_self] using lq
      obtain ⟨w, lw⟩ := List.exists_mem_of_ne_nil _ ((U i).filled q l')
      obtain ⟨B, eB, -⟩ := (((U i).runs q l').1 w lw).passed
      exact ⟨i, ((R₀.party i).record _ B eB).1, q, l', sent, e ▸ same⟩
  · rcases D.ruled.given x l with l | ⟨q, lq, c, b, e₁, e₂, t, rfl⟩
    · exact M.2 _ _ (R.given x l)
    · have l' : q ∈ ((Proof.after u i y).party i).mind.runs := by simpa only [Proof.after, State.put, update_self] using lq
      have f := (U i).runs q l'
      obtain ⟨pl, ok⟩ := (U i).planned q l'
      obtain ⟨x, rn, vl⟩ := (hT Γ G J h H (fun _ => a.2) C 0 a s (Classical.arbitrary _) k S _ _ R₀).2 i pl b (c b).2 q l' ok
        (by simpa [onRun] using release_lt e₂) t
      obtain ⟨z, lz⟩ := List.exists_mem_of_ne_nil _ ((U i).filled q l')
      obtain ⟨B, eB, -⟩ := (f.1 z lz).passed
      refine ⟨i, ((R₀.party i).record _ B eB).1, q, l', c, b, x, pl, rfl, e₁, e₂, fun j l => ?_, ?_⟩
      · exact R₀.naming hP S f.1 f.2.1 pl ▸ rn j l
      · exact congrArg (assemble a.2 (image a.2 s) (Protocol.topsIn q.view b) (c b).1 (c b).2) (funext vl).symm
end ExactSeeds.SlotBatch.Joined.Proof
