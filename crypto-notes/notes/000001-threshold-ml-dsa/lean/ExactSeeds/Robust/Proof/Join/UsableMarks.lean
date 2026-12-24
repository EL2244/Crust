import ExactSeeds.Robust.Proof.Join.RelRules
import ExactSeeds.Robust.Proof.RulesStep
/-! # Signed messages and given pairs stay so -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open Robust.Proof (step_tail_release)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {st st' : J.State}
/-- The count of attempts reads the inputs in the books only. -/
theorem attempts_mono (h : ∀ j, ∀ B ∈ (st.party j).books, ∃ B' ∈ (st'.party j).books, B'.x = B.x) : st.attempts ≤ st'.attempts := by
  unfold State.attempts
  refine (sum_le_sum fun x _ => ?_).trans (sum_le_sum_of_subset fun x hx => ?_)
  · cases J.order x with
    | none => exact le_rfl
    | some y =>
      simp only [Option.elim_some]
      split_ifs with c d
      · exact le_rfl
      · exact (d fun j hj => let ⟨B, hB, e⟩ := c j hj; let ⟨B', hB', e'⟩ := h j B hB; ⟨B', hB', e'.trans e⟩).elim
      all_goals exact Nat.zero_le _
  · simp only [mem_biUnion, mem_univ, true_and, List.mem_toFinset, List.mem_map] at hx ⊢
    obtain ⟨j, B, hB, e⟩ := hx
    obtain ⟨B', hB', e'⟩ := h j B hB
    exact ⟨j, B', hB', e'.trans e⟩
theorem Gave.passed {books : List J.Book} {P x} (h : Gave books P x) : ∃ B ∈ books[x.1]?, B.out ≠ none :=
  let ⟨B, e, _, o, _⟩ := h
  ⟨B, e, by simp [Option.mem_def.1 o]⟩
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair}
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
theorem Grows.tag (g : Grows st st') {x : Name} (h : ∃ B ∈ (st.party j).books[x.1]?, B.out ≠ none) :
    (mem (ρ := noRule) (st'.party j).books Notes.start).tag x = (mem (ρ := noRule) (st.party j).books Notes.start).tag x := by
  obtain ⟨B, e, o⟩ := h
  obtain ⟨B', e', -, o'⟩ := g.passed e o
  simp [Engine.Mem.tag, mem, e', Option.mem_def.1 e, o']
theorem Grows.naming (g : Grows st st') (u : Usable (st.party j)) {w} (hw : w ∈ (st.party j).mind.runs) (l) :
    (mem (ρ := noRule) (st'.party j).books Notes.start).naming w.req l =
      (mem (ρ := noRule) (st.party j).books Notes.start).naming w.req l := by
  obtain ⟨x, y, -⟩ := u.runs w hw
  unfold Engine.Mem.naming
  rw [List.map_congr_left fun z hz => g.tag (x z hz).1.passed,
    List.map_congr_left fun z hz => g.tag (let ⟨B, e, o, _⟩ := y z hz; ⟨B, e, o⟩)]
theorem Grows.ran (g : Grows st st') (u : Usable (st.party j)) {r x} (h : st.Ran j r x) : st'.Ran j r x := by
  obtain ⟨⟨w, hw, rfl⟩, e⟩ := h
  obtain ⟨w', hw', e', -⟩ := g.runs j w hw
  exact ⟨⟨w', hw', e'⟩, (g.naming u hw _).trans e⟩
theorem Grows.response (g : Grows st st') (k : st'.known = st.known) {x : Request Γ} {b : ℕ} {y} (e : x.attempts[b]? = some y)
    (w : Whole (st.party j).books y) (c i) :
    response (st'.party j).books a.2 (points (st'.party j).books (st'.key a s j)) x b c i =
      response (st.party j).books a.2 (points (st.party j).books (st.key a s j)) x b c i := by
  obtain ⟨low, B, hB, p, hp, kept, fresh⟩ := w
  obtain ⟨B', hB', -, r, -⟩ := g.books j _ B hB
  have q : ((mem (ρ := noRule) (st.party j).books Notes.start).reqs[y.1]?).bind (·.attempts[y.2]?) = some p := by
    simp only [mem, List.getElem?_map, Option.mem_def.1 hB, Option.map_some, Option.bind_some, Option.mem_def.1 hp]
  have q' : ((mem (ρ := noRule) (st'.party j).books Notes.start).reqs[y.1]?).bind (·.attempts[y.2]?) = some p := by
    simp only [mem, List.getElem?_map, Option.mem_def.1 hB', Option.map_some, Option.bind_some, r, Option.mem_def.1 hp]
  simp only [Setup.response, Engine.Seen.line, Engine.Seen.nonce, Engine.Mem.first, e, Option.bind_some, q, q', Option.getD_some, points,
    Shares.Wire.batch, g.out kept.passed, g.out fresh.passed, State.key, k]

theorem marks_stay : MarksStay := by
  intro Γ G J h H E cap a s hid S F st st' g
  refine ⟨attempts_mono fun j _ hB => ?_, fun U => ⟨?_, ?_⟩⟩
  · obtain ⟨n, e⟩ := List.getElem?_of_mem hB
    obtain ⟨B', e', x, -⟩ := g.books j n _ e
    exact ⟨B', List.mem_of_getElem? e', x⟩
  · rintro m ⟨r, e, card, j, hj, x, ran⟩
    refine ⟨r, e, card.trans (card_le_card fun j hj => ?_), j, hj, x, g.ran (U j).1 ran⟩
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.imp_right fun ⟨x, k⟩ => ⟨x, g.ran (U j).1 k⟩⟩
  · rintro m σ ⟨i, hi, u, hu, c, b, x, l, msg, ch, rel, ran, rfl⟩
    obtain ⟨u', hu', -, same⟩ := g.runs i u hu
    obtain rfl := same (Bool.eq_false_iff.2 fun l => (U i).2.1 u hu l c b ch rel)
    obtain ⟨_, _, _, _, _, _, _, -, -, lt, -⟩ := step_tail_release rel
    have known : st'.known = st.known := g.known ((U i).2.2 fun e => by
      obtain ⟨B, hB, -⟩ := ((U i).1.runs u' hu).1 _ (List.getElem_mem lt) |>.1
      simp [e] at hB)
    refine ⟨i, hi, u', hu', c, b, x, l, msg, ch, rel, fun j hj => g.naming (U i).1 hu l ▸ g.ran (U j).1 (ran j hj), ?_⟩
    refine congrArg _ (funext fun n => ?_)
    unfold SeedEngine.Slots.decode
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨⟨w, hw, e⟩, nm⟩ := ran j hj
    have len : b < (x j).attempts.length := by
      have := congrArg (·.attempts.length) nm
      simp only [Engine.Mem.naming, List.length_map] at this
      omega
    simp only [g.response known (List.getElem?_eq_getElem len) (((U j).1.runs w hw).1 _ (by rw [e]; exact List.getElem_mem len))]
end ExactSeeds.Robust.Join.Proof
