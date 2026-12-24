import ExactSeeds.Joined.Proof.CarriesDefs
import ExactSeeds.Joined.Proof.SignsShape
/-! # The memories of the parties after the second batch, on all answers of the engine -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
namespace Shaped
open Classical Finset Function Common Setup Shape
open Shares (Engine)
open Protocol (Local partsOf newOf)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map joinAt dropAt)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {streams : J.State → G.H → G.Streams} {st : J.State} {i : G.H} {x : J.Session} {z : J.Second} {l : ℕ} {e : ℝ≥0∞}
  {rid g : J.E.Dg} {name name' : J.E.Name}

theorem only_roundsAt (b : ℕ) : ∀ left r g o, Only Late (x.roundsAt b left r g o)
  | 0, _, _, _ => only_map _ (only_toAll _ fun _ => trivial)
  | left + 1, _, _, _ => only_bind (only_call trivial) fun _ => only_bind (only_toAll _ fun _ => trivial) fun _ =>
      only_roundsAt b left ..
/-- Closes and drops leave the rounds of approval and the record of joins. -/
theorem sweeps_same (xs : List (Protocol.Ask Γ.N noRule)) (p : Local Γ.N) :
    (xs.foldl sweep p).tokens = p.tokens ∧ (xs.foldl sweep p).joined = p.joined := by
  induction xs generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons c xs ih =>
    have : (sweep p c).tokens = p.tokens ∧ (sweep p c).joined = p.joined := by
      unfold sweep
      split <;> first | exact ⟨rfl, rfl⟩ | (split_ifs <;> exact ⟨rfl, rfl⟩)
    exact ⟨(ih _).1.trans this.1, (ih _).2.trans this.2⟩
/-- A close changes nothing, or it closes one attempt. -/
theorem host_close (y : G.Dg × ℕ) : Leaves (fun r => r.2 = st ∨ ∃ w, r.2 = st.put i { st.party i with
    mind := (st.party i).mind.close Γ [w] }) (host H C a s streams (.inr (.closeAttempt i y)) st) := by
  simp only [host]
  cases item (st.party i).books y with
  | none => exact .inl rfl
  | some w =>
    have same : st.put i { st.party i with mind := (st.party i).mind, sights := (st.party i).mem.runs i } = st := by
      simp [State.put, Party.mem]
    simp only [Option.elim_some, acts, Engine.front, side, rules_close, map_pure]
    split_ifs
    exacts [.inr ⟨w, rfl⟩, .inl same]
theorem request_second (Z : z.Fits x l e) (ν) {B : J.Book} (hr : B.rid = rid) (out : B.out ≠ none) :
    J.order (z.name rid g ν) = some (z.y rid) ∧ J.request (z.name rid g ν) 1 (byName [B]) = some (secondOf x z) := by
  obtain ⟨w, parse, -, get, online, -⟩ := Z.parse rid g ν
  have order : J.order (z.name rid g ν) = some (z.y rid) := by simp [Setup.order, parse, get]
  obtain ⟨u, ne, att, -, src⟩ := Z.attempts
  obtain ⟨r, -, prep, -⟩ := Z.order rid
  refine ⟨order, ?_⟩
  simp [Setup.request, order, r, att, ne, src, byName, hr, out, prep, online, secondOf, List.findIdx?_cons]

variable (x) in
/-- What a party keeps of the first batch and the first run. -/
structure Calm (j : G.H) (p : J.Party) : Prop where
  first : j ∈ J.preparers x.y → p.mind.joined 0 ≠ some true
  runs : ∀ w ∈ p.mind.runs, w.req = x.request ∧ w.live = false ∧ w.view.length = 3
  online : j ∈ x.O → p.mind.runs.length = 1 ∧ p.sights.length = 1 ∧ (Γ.approval = true → (x.msg, x.O, x.S) ∈ p.mind.tokens)
  approves : j ∈ x.S → x.msg ∈ p.mind.approves
  gates : j ∈ J.preparers x.y → ∀ n < x.y.r.gates, p.mind.hold .gate (0, n) = .free
theorem Calm.of {j} {p p' : J.Party} (c : Calm x j p) (first : p'.mind.joined 0 = p.mind.joined 0) (runs : p'.mind.runs = p.mind.runs)
    (sights : p'.sights = p.sights) (tokens : p'.mind.tokens = p.mind.tokens) (approves : p'.mind.approves = p.mind.approves)
    (gates : ∀ n, p.mind.hold .gate (0, n) = .free → p'.mind.hold .gate (0, n) = .free) : Calm x j p' :=
  ⟨fun h => first ▸ c.first h, runs ▸ c.runs, fun h => by rw [runs, sights, tokens]; exact c.online h,
    fun h => approves ▸ c.approves h, fun h n hn => gates n (c.gates h n hn)⟩
variable (x z rid g name name') in
/-- The books of a party, with at most `n` of them after the first. -/
def Books (n : ℕ) (j : G.H) (p : J.Party) : Prop :=
  (j ∉ J.preparers x.y → p.books = []) ∧ (j ∈ J.preparers x.y → ∃ B l, p.books = B :: l ∧ l.length ≤ n ∧
    B.x = name ∧ B.rid = rid ∧ B.req = batchOf x ∧ (∃ o ∈ B.out, o.digest = g) ∧ ∀ B' ∈ l, B'.x = name' ∧ B'.req = secondOf x z ∧
      ∀ o ∈ B'.out, J.gives B'.x o.shown .low 0 → p.mind.ready (1, 0) = true)
theorem Books.zero {j} {p p' : J.Party} {n name''} (b : Books x z rid g name name' 0 j p) (e : p'.books = p.books) :
    Books x z rid g name name'' n j p' := by
  refine ⟨fun h => e ▸ b.1 h, fun h => ?_⟩
  obtain ⟨B, l, eb, len, h₁, h₂, h₃, h₄, -⟩ := b.2 h
  obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 len)
  exact ⟨B, [], e.trans eb, Nat.zero_le _, h₁, h₂, h₃, h₄, fun _ h => nomatch h⟩

theorem late_stays (F : x.Fits C 1) {c : J.Calls} (late : Late c)
    (h : ∀ j, Calm x j (st.party j) ∧ Books x z rid g name name' 1 j (st.party j)) :
    Leaves (fun r => ∀ j, Calm x j (r.2.party j) ∧ Books x z rid g name name' 1 j (r.2.party j)) (host H C a s streams c st) := by
  refine leaves_mono (host_late late).2 ?_
  rintro r (e | ⟨i, b, B', out, wait, hB, e⟩) <;> rw [e]
  · exact h
  refine put_all (P := fun j p => Calm x j p ∧ Books x z rid g name name' 1 j p) h ?_
  have hi : i ∈ J.preparers x.y := by_contra fun n => by simp [(h i).2.1 n] at hB
  obtain ⟨B, l, eb, len, h₁, h₂, h₃, h₄, more⟩ := (h i).2.2 hi
  obtain ⟨rfl, rfl⟩ : b = 1 ∧ l = [B'] := by
    rw [eb] at hB
    rcases b with _ | b
    · exact absurd wait ((h i).1.first hi)
    · rcases l with _ | ⟨B'', _ | _⟩
      · simp at hB
      · rcases b with _ | b
        · exact ⟨rfl, by rw [Option.some.inj hB]⟩
        · simp at hB
      · simp at len
  have hc : i ∉ C := Finset.disjoint_left.1 F.honest hi
  obtain ⟨ex, req, -⟩ := more B' List.mem_cons_self
  have all (y w : Name) (hy : ∀ o ∈ out, ∀ n, y = (1, n) → J.gives B'.x o.shown .low n) :
      let p := (st.party i).mind.verdict 1 B'.req out.isSome
      let p' := ended C i (st.party i).mind 1 B' out
      (p.ready y = true → p'.ready y = true) ∧ (p.hold .gate w = .free → p'.hold .gate w = .free) ∧
        p'.approves = p.approves ∧ p'.runs = p.runs := by
    simp only [ended, if_pos hc]
    cases out with
    | none => exact ⟨id, id, rfl, rfl⟩
    | some o => exact sweeps_keep (hy o rfl) _ (List.Subset.refl _) _
  have same := sweeps_same (out.elim [] fun o => unused i 1 B'.req (J.gives B'.x o.shown))
    ((st.party i).mind.verdict 1 B'.req out.isSome)
  have any (n) := all (0, 0) (0, n) fun _ _ _ d => by cases d
  refine ⟨(h i).1.of ?_ (any 0).2.2.2 rfl ?_ (any 0).2.2.1 fun n free => (any n).2.1 (by simp [Local.verdict, free]),
    fun n => absurd hi n, fun _ => ⟨B, [{ B' with out := out }], by simp [eb], le_rfl, h₁, h₂, h₃, h₄, fun B'' hB'' => ?_⟩⟩
  · simp only [ended, if_pos hc, same.2]; simp [Local.verdict]
  · simp only [ended, if_pos hc, same.1]; rfl
  · obtain rfl := List.mem_singleton.1 hB''
    refine ⟨ex, req, fun o ho gives => ?_⟩
    obtain rfl : out = some o := ho
    refine (all (1, 0) (0, 0) fun o' ho' m d => ?_).1 (by simp [Local.verdict, req, secondOf])
    cases ho'; cases d; exact gives

theorem again_shape (F : x.Fits C 1) (Z : z.Fits x l e) (one : One x rid g st) (closed : Closed x st) (frees : Frees x st) :
    Leaves (fun r => Two x z rid g r.2 ∧ Closed x r.2) ((x.again z rid g).serve (host H C a s streams) st) := by
  obtain ⟨⟨name, order, all⟩, passed, named⟩ := one
  let Blank (st : J.State) := ∀ j, Calm x j (st.party j) ∧ Books x z rid g name name 0 j (st.party j)
  have start : Blank st := fun j => ⟨⟨fun h => (frees j h).2.1, closed.runs j, closed.online j, closed.approves j, closed.gates j⟩,
    (all j).1, fun h => by
      obtain ⟨B, eb, o⟩ := passed j h
      have m : B ∈ (st.party j).books := by simp [eb]
      exact ⟨B, [], eb, le_rfl, ((all j).2 B m).1, named j B m, ((all j).2 B m).2, o, fun _ h => nomatch h⟩⟩
  have prep : J.preparers (x.later z rid g).y = J.preparers x.y := (Z.order rid).2.2.1
  simp only [Session.again, Session.batchAt, serve_seq, serve_map, serve_call, map_bind, prep]
  refine leaves_bind (only_leaves (ok := fun c => ∃ j y, c = .inr (.closeAttempt j y)) (I := Blank) ?_
    (only_toAll _ fun j => ⟨j, _, rfl⟩) start) fun r1 h1 => ?_
  · rintro _ st ⟨i, y, rfl⟩ hs
    refine leaves_mono (host_close y) ?_
    rintro r (e | ⟨w, e⟩) <;> rw [e]
    · exact hs
    · exact put_all (P := fun j p => Calm x j p ∧ Books x z rid g name name 0 j p) hs
        ⟨(hs i).1.of rfl rfl rfl rfl rfl fun n free => by simp [Local.close, free], (hs i).2.zero rfl⟩
  refine leaves_bind (only_leaves (ok := fun c => ∃ j, c = .inr (.draw j)) (I := Blank) ?_
    (only_toAll _ fun j => ⟨j, rfl⟩) h1) fun r2 h2 => ?_
  · rintro _ st ⟨i, rfl⟩ hs
    simp only [host]
    refine leaves_then fun o => ?_
    cases o
    · exact hs
    · exact put_all (P := fun j p => Calm x j p ∧ Books x z rid g name name 0 j p) hs
        ⟨(hs i).1.of rfl rfl rfl rfl rfl fun _ => id, (hs i).2.zero rfl⟩
  generalize (fun j => match r2.1 (J.holder.symm j) with | .salt g => g | _ => Classical.arbitrary _) = ν
  refine leaves_bind (P := fun r => r.2 = r2.2) (leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl)
    fun r3 h3 => ?_
  rw [h3]
  refine leaves_bind (leaves_each _ _ (fun D st => ∀ j, Calm x j (st.party j) ∧
      Books x z rid g name (z.name rid g ν) (if j.val < D then 1 else 0) j (st.party j)) _ (fun i st hs => ?_)
    fun j => ⟨(h2 j).1, (h2 j).2.zero rfl⟩) fun r4 h4 => ?_
  · have here : Books x z rid g name (z.name rid g ν) 0 i (st.party i) := by simpa using (hs i).2
    have keep : ∀ j, Calm x j (st.party j) ∧
        Books x z rid g name (z.name rid g ν) (if j.val < i.val + 1 then 1 else 0) j (st.party j) := fun j => by
      refine ⟨(hs j).1, ?_⟩
      by_cases c : j = i
      · rw [c]; exact here.zero rfl
      · have : j.val < i.val + 1 ↔ j.val < i.val := by have := Fin.val_ne_of_ne c; omega
        simpa only [this] using (hs j).2
    split_ifs with c
    swap
    · exact keep
    rw [serve_call]
    refine leaves_mono (host_start _).2 ?_
    rintro r (e | ⟨q, rid', hq, e⟩) <;> rw [e]
    · exact keep
    obtain ⟨B, l, eb, len, h₁, h₂, h₃, ⟨o, ho, h₄⟩, -⟩ := here.2 c
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 len)
    rw [eb] at hq
    cases hq.symm.trans (request_second (g := g) Z ν h₂ (by simp [Option.mem_def.1 ho])).2
    refine put_all (P := fun j p => Calm x j p ∧
      Books x z rid g name (z.name rid g ν) (if j.val < i.val + 1 then 1 else 0) j p) keep
      ⟨(hs i).1.of (by simp [joinAt, eb]) rfl rfl rfl rfl fun n free => by simp [joinAt, partsOf, free],
        fun n => absurd c n, fun _ => ⟨B, [_], by rw [eb]; rfl, by simp, h₁, h₂, h₃, ⟨o, ho, h₄⟩, fun B' hB' => ?_⟩⟩
    obtain rfl := List.mem_singleton.1 hB'
    exact ⟨rfl, rfl, fun _ h => by simp at h⟩
  have late {α : Type} {p : J.Caller α} (hp : Only Late p) {st : J.State} := only_leaves (k := host H C a s streams) (s := st)
    (I := fun st => ∀ j, Calm x j (st.party j) ∧ Books x z rid g name (z.name rid g ν) 1 j (st.party j))
    (fun c st l h => late_stays F l h) hp
  refine leaves_bind (late (only_toAll _ fun _ => by trivial) fun j => by simpa only [if_pos j.2] using h4 j) fun r5 h5 => ?_
  refine leaves_map (P := fun r => ∀ j, Calm x j (r.2.party j) ∧ Books x z rid g name (z.name rid g ν) 1 j (r.2.party j))
    (leaves_map (late (only_roundsAt 1 ..) h5) fun _ => id) fun r h => ?_
  obtain ⟨w, parse, -, get, -⟩ := Z.parse rid g ν
  exact ⟨⟨name, _, order, by simp [Setup.order, parse, get], fun j => (h j).2⟩, fun j => (h j).1.runs, fun j => (h j).1.online,
    fun j => (h j).1.approves, fun j => (h j).1.gates⟩
end Shaped

theorem shapes : Shapes := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F Z _ _ _ _ one closed frees =>
  Shaped.again_shape F Z one closed frees
end ExactSeeds.Joined.Proof.Carry
