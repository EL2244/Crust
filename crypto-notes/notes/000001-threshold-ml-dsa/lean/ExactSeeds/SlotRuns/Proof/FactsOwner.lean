import ExactSeeds.Proof.Rules
/-! An attempt keeps its kept part while a run of an honest party can still send Shift or Mark on it. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Protocol ExactSeeds.Proof

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st : State Γ.N τ} {j : Fin Γ.N}

/-- A kept part that an honest party has spent on an attempt stays with this attempt. -/
theorem spent_owner (V : Γ.Valid) (hC : #C ≤ Γ.f) (h : Reach Γ C cap E T st) (hj : j ∉ C) {n : ℕ} {x a y}
    (hx : (st.party j).runs[n]? = some x) (s : SpentK x a) (pa : PartOf st .kept a y) : st.owner y = some a := by
  induction h generalizing x with
  | start => simp [State.start] at hx
  | @step st st' r nx _ ih =>
    obtain ⟨z, hz, k⟩ := (nx.move j).spentK hx s
    have ha : a ∈ z.req.attempts := k.elim (fun ⟨_, _, _, _, k, _⟩ => List.mem_of_getElem? k) fun k => k.2.2.1
    obtain ⟨ps, ia, d⟩ := ((r.runs j).static hz).attempt a ha
    have pa := nx.keeps.attempt_back ia pa
    have old : st.owner y = some a :=
      k.elim (fun k => ih hz k pa) fun k => (r.owners V hC).bound hj ((r.runs j).live hz k.1 k.2.1 ha pa)
    rcases nx.go_cases with ⟨ow, -⟩ | ⟨b, B, G⟩
    · rw [ow, old]
    · rw [G.owner]; simp only
      rw [if_neg, old]
      intro n
      have nb : Names st b .kept y := ⟨_, reqOf_eq G.may.1, n⟩
      rw [G.party] at hx
      exact (r.runs j).ahead hx s pa
        (G.may.joined.join V hC r.items nb hj (by simp [((r.items j).part d ps pa).1])) G.may.not_going nb
/-- An attempt has a kept and a fresh part. -/
theorem part_of {a : Name} {r} (hr : reqOf st a.1 = some r) (l : a.2 < r.attempts.length) :
    PartOf st .kept a (r.attempts.getD a.2 default).1 ∧ PartOf st .fresh a (r.attempts.getD a.2 default).2 :=
  ⟨⟨r, hr, by simp [partsOf, l]⟩, r, hr, by simp [partsOf, l]⟩
/-- An attempt of a live run of an honest party owns its kept part up to Mark on the low part, and further if it has no mark there. -/
theorem live_owner (V : Γ.Valid) (hC : #C ≤ Γ.f) (h : Reach Γ C cap E T st) (hj : j ∉ C) {n i : ℕ} {r : RunReq Γ.N} {s v}
    (hx : (st.party j).runs[n]? = some ⟨r, s, v, true⟩) (l : i < r.attempts.length)
    (c : v.length < 3 ∨ ∃ w s φ, [.tops w, .shifts s, .marks φ] <+: v ∧ φ i = 0) : ∃ y, st.owner y = r.attempts[i]? := by
  have hi := List.getElem?_eq_getElem l
  have ha := List.getElem_mem l
  obtain ⟨-, ⟨q, hq, lq⟩, -⟩ := ((h.runs j).static hx).attempt _ ha
  have pa := (part_of hq lq).1
  rcases c with c | ⟨w, s, φ, p, z⟩
  · exact ⟨_, ((h.owners V hC).bound hj ((h.runs j).live hx rfl c ha pa)).trans hi.symm⟩
  · exact ⟨_, (spent_owner V hC h hj hx ⟨i, w, s, φ, hi, p, z⟩ pa).trans hi.symm⟩
end ExactSeeds.SlotRuns.Proof
