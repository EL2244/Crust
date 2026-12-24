import ExactSeeds.Joined.Proof.UsableGrows
/-! # Signed messages and given pairs stay so -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Setup
open Shares (Engine Wire)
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
theorem Grows.ran (g : Grows st st') (u : Usable (st.party j)) {r x} (h : st.Ran j r x) : st'.Ran j r x := by
  obtain ⟨⟨w, hw, rfl⟩, rfl⟩ := h
  obtain ⟨w', hw', e, -⟩ := g.runs j w hw
  refine ⟨⟨w', hw', e⟩, ?_⟩
  obtain ⟨x, y, -⟩ := u.runs w hw
  unfold Engine.Mem.naming
  rw [List.map_congr_left fun z hz => g.tag (x z hz).1.passed,
    List.map_congr_left fun z hz => g.tag (let ⟨B, e, o, _⟩ := y z hz; ⟨B, e, o⟩)]
theorem Grows.response (g : Grows st st') (k : st'.known = st.known) {x : RunReq Γ.N} {b : ℕ} {y} (e : x.attempts[b]? = some y)
    (w : Whole (st.party j).books y) (c i) : st'.response a s j x b c i = st.response a s j x b c i := by
  obtain ⟨low, B, hB, p, hp, kept, fresh⟩ := w
  obtain ⟨B', hB', -, r, -⟩ := g.books j _ B hB
  simp only [State.response, Engine.Seen.line, Engine.Seen.nonce, Engine.Mem.first, e, Party.mem, Option.bind_some,
    List.getElem?_map, Option.mem_def.1 hB, Option.mem_def.1 hB', Option.map_some, r, Option.mem_def.1 hp, Option.getD_some,
    State.points, points, Wire.batch, g.out kept.passed, g.out fresh.passed, k]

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
  · rintro m σ ⟨i, hi, u, hu, c, b, x, msg, ch, rel, ran, rfl⟩
    obtain ⟨u', hu', -, same, -⟩ := g.runs i u hu
    obtain rfl := same (Bool.eq_false_iff.2 fun l => (U i).2.1 u hu l c b ch rel)
    obtain ⟨_, _, _, _, _, _, _, -, -, -, lt, -⟩ := step_tail_release rel
    have known : st'.known = st.known := g.known ((U i).2.2 fun e => by
      obtain ⟨B, hB, -⟩ := ((U i).1.runs u' hu).1 _ (List.getElem_mem lt) |>.1
      simp [e] at hB)
    have name := (g.ran (U i).1 ⟨⟨u', hu, rfl⟩, rfl⟩).2
    refine ⟨i, hi, u', hu', c, b, x, msg, ch, rel, fun j hj => name ▸ g.ran (U j).1 (ran j hj), ?_⟩
    refine congrArg _ (funext fun n => sum_congr rfl fun j hj => ?_)
    obtain ⟨⟨w, hw, e⟩, nm⟩ := ran j hj
    have len : b < (x j).attempts.length := by
      have := congrArg (·.attempts.length) nm
      simp only [Engine.Mem.naming, List.length_map] at this
      omega
    rw [g.response known (List.getElem?_eq_getElem len) (((U j).1.runs w hw).1 _ (by rw [e]; exact List.getElem_mem len))]
end ExactSeeds.Joined.Proof
