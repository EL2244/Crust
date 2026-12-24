import ExactSeeds.SlotBatch.Proof.Joined.UsableGrows
import ExactSeeds.SlotBatch.Proof.Joined.UsableHost
import ExactSeeds.SlotRuns.Proof.SumsReads
/-! # Signed messages and given pairs stay so -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Wire)
open ExactSeeds.Proof (step_tail_release)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {st st' : (J a.2).State} {j : G.H}

/-- A passed batch keeps its request and result. -/
theorem Grows.passed (g : Grows st st') {n : ℕ} {B} (e : (st.party j).books[n]? = some B) (o : B.out ≠ none) :
    ∃ B', (st'.party j).books[n]? = some B' ∧ B'.req = B.req ∧ B'.out = B.out :=
  let ⟨B', e', _, r, k⟩ := g.books j n B e
  ⟨B', e', r, k o⟩
theorem Grows.out (g : Grows st st') {n : ℕ} (h : ∃ B ∈ (st.party j).books[n]?, B.out ≠ none) :
    (st'.party j).books[n]?.bind (·.out) = (st.party j).books[n]?.bind (·.out) := by
  obtain ⟨B, e, o⟩ := h
  obtain ⟨B', e', -, o'⟩ := g.passed e o
  rw [e', Option.mem_def.1 e]; exact o'
theorem Gave.passed {J : Setup Γ G} {books : List J.Book} {P x} (h : Gave books P x) : ∃ B ∈ books[x.1]?, B.out ≠ none :=
  let ⟨B, e, _, o, _⟩ := h
  ⟨B, e, by simp [Option.mem_def.1 o]⟩
theorem Grows.tag (g : Grows st st') {x : Name} (h : ∃ B ∈ (st.party j).books[x.1]?, B.out ≠ none) :
    (st'.party j).mem.tag x = (st.party j).mem.tag x := by
  obtain ⟨B, e, o⟩ := h
  obtain ⟨B', e', -, o'⟩ := g.passed e o
  simp [Engine.Mem.tag, Party.mem, e', Option.mem_def.1 e, o']
theorem Grows.naming (g : Grows st st') (u : Usable (st.party j)) {w} (hw : w ∈ (st.party j).mind.runs) (l) :
    (st'.party j).mem.naming w.req l = (st.party j).mem.naming w.req l := by
  obtain ⟨x, y, -⟩ := u.runs w hw
  unfold Engine.Mem.naming
  rw [List.map_congr_left fun z hz => g.tag (x z hz).1.passed,
    List.map_congr_left fun z hz => g.tag (let ⟨B, e, o, _⟩ := y z hz; ⟨B, e, o⟩)]
theorem Grows.ran (g : Grows st st') (u : Usable (st.party j)) {r x} (h : st.Ran j r x) : st'.Ran j r x := by
  obtain ⟨⟨w, hw, rfl⟩, e⟩ := h
  obtain ⟨w', hw', e', -⟩ := g.runs j w hw
  exact ⟨⟨w', hw', e'⟩, (g.naming u hw _).trans e⟩
theorem Grows.response (g : Grows st st') (k : st'.known = st.known) {x : RunReq Γ.N} {b : ℕ} {y} (e : x.attempts[b]? = some y)
    (w : Whole (st.party j).books y) (l c i n) : (st'.party j).response a.2 (st'.points a s j) x l b c i n =
      (st.party j).response a.2 (st.points a s j) x l b c i n := by
  obtain ⟨low, B, hB, p, hp, kept, fresh⟩ := w
  obtain ⟨B', hB', -, r, -⟩ := g.books j _ B hB
  have q : ((st.party j).mem.reqs[y.1]?).bind (·.attempts[y.2]?) = some p := by
    simp only [Party.mem, List.getElem?_map, Option.mem_def.1 hB, Option.map_some, Option.bind_some, Option.mem_def.1 hp]
  have q' : ((st'.party j).mem.reqs[y.1]?).bind (·.attempts[y.2]?) = some p := by
    simp only [Party.mem, List.getElem?_map, Option.mem_def.1 hB', Option.map_some, Option.bind_some, r, Option.mem_def.1 hp]
  have seen : ∀ g, ((st'.party j).mem.first x l g).seen b = ((st.party j).mem.first x l g).seen b := fun _ => by
    simp only [Engine.Mem.first, e, Option.bind_some, Option.map_some, q, q', g.tag low.passed]
  have names : (((st.party j).mem.first x l (Classical.arbitrary _)).seen b).kept = p.1 ∧
      (((st.party j).mem.first x l (Classical.arbitrary _)).seen b).fresh = p.2 := by
    simp only [Engine.Mem.first, e, Option.bind_some, q, Option.getD_some, and_self]
  rw [Party.response, Party.response, seen]
  generalize ((st.party j).mem.first x l _).seen b = o at names
  suffices k : SlotRuns.Proof.Setup.Congr.At { o with c := c } (fun n => ⟨(st'.points a s j · · n), 0⟩)
      (fun n => ⟨(st.points a s j · · n), 0⟩) .long (.release i) from k.part n
  refine ⟨fun _ => rfl, fun z t => ?_⟩
  rcases t with rfl | ⟨i', -, rfl⟩
  · unfold Engine.Seen.nonceWire
    split_ifs <;> simp only [names.1, names.2, State.points, points, Wire.batch, g.out kept.passed, g.out fresh.passed]
  · simp only [State.points, points, Wire.batch, k]

theorem marksStay : MarksStay := by
  intro Γ G J h H E C cap a s hid k S st st' g
  refine ⟨attempts_mono fun j _ hB => ?_, fun U => ⟨?_, ?_⟩⟩
  · obtain ⟨n, e⟩ := List.getElem?_of_mem hB
    obtain ⟨B', e', x, -⟩ := g.books j n _ e
    exact ⟨B', List.mem_of_getElem? e', x⟩
  · rintro m ⟨r, e, sub, card, all, tested⟩
    refine ⟨r, e, sub, card, fun j hj => (all j hj).imp fun _ => g.ran (U j).1, fun k => ?_⟩
    obtain ⟨j, hj, u, hu, sent, same⟩ := tested k
    obtain ⟨u', hu', req, -, keep⟩ := g.runs j u hu
    exact ⟨j, hj, u', hu', keep sent, req ▸ same⟩
  · rintro m σ ⟨i, hi, u, hu, c, b, x, l, msg, ch, rel, ran, rfl⟩
    obtain ⟨u', hu', -, same, -⟩ := g.runs i u hu
    obtain rfl := same (Bool.eq_false_iff.2 fun l => (U i).2.1 u hu l c b ch rel)
    obtain ⟨_, _, _, _, _, _, _, -, -, -, lt, -⟩ := step_tail_release rel
    have known : st'.known = st.known := g.known ((U i).2.2 fun e => by
      obtain ⟨B, hB, -⟩ := ((U i).1.runs u' hu).1 _ (List.getElem_mem lt) |>.1
      simp [e] at hB)
    refine ⟨i, hi, u', hu', c, b, x, l, msg, ch, rel, fun j hj => ⟨g.naming (U i).1 hu l ▸ g.ran (U j).1 (ran j hj).1,
      admits_mono (ran j hj).2 (g.books j)⟩, ?_⟩
    refine congrArg _ (funext fun n => sum_congr rfl fun _ _ => sum_congr rfl fun j hj => ?_)
    obtain ⟨⟨⟨w, hw, e⟩, nm⟩, -⟩ := ran j hj
    have len : b < (x j).attempts.length := by
      have := congrArg (·.attempts.length) nm
      simp only [Engine.Mem.naming, List.length_map] at this
      omega
    rw [g.response known (List.getElem?_eq_getElem len) (((U j).1.runs w hw).1 _ (by rw [e]; exact List.getElem_mem len))]
end ExactSeeds.SlotBatch.Joined.Proof
