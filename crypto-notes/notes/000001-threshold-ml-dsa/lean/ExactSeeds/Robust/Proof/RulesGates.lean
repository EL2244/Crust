import ExactSeeds.Robust.Proof.RulesRuns
/-! # A party spends a gate in one run -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open ExactSeeds.Proof (getElem?_set_cases)

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ τ} {j : Fin Γ.N}

variable (E) in
/-- The run has marked the gate `y` as spent. -/
def SpentG (x : Run Γ) (y : Name) : Prop :=
  ∃ u g, u <+: x.view ∧ Spends (stepAt E x.req u) g ∧ x.req.gates[g]? = some y
theorem SpentG.mono {x x' : Run Γ} {y} (s : SpentG E x y) (e : Extends x x') : SpentG E x' y :=
  let ⟨u, g, a, b, c⟩ := s; ⟨u, g, a.trans e.2.1, e.1 ▸ b, e.1 ▸ c⟩
theorem Spends.unique {s g g'} (h : Spends s g) (h' : Spends s g') : g = g' := by
  simp only [Spends] at h h'; grind
theorem Move.spentG {p y} {m : ℕ} {x'} (h : Move C E T st st' j p) (hx : p.runs[m]? = some x') (s : SpentG E x' y) :
    ∃ x, (st.party j).runs[m]? = some x ∧ (SpentG E x y ∨ (x.live = true ∧ y ∈ x.req.gates ∧ p.hold .gate y = .gone)) := by
  obtain ⟨u, g, pre, sp, hy⟩ := s
  rcases h.runs_back hx with ⟨x, e, a, b, -⟩ | ⟨r, v, x, e, -, a, b, rfl⟩ | ⟨r, -, -, -, rfl⟩
  · exact ⟨x, e, .inl ⟨u, g, b ▸ pre, a ▸ sp, a ▸ hy⟩⟩
  · refine ⟨_, e, ?_⟩
    rw [a] at hy sp; rw [b, List.prefix_concat_iff] at pre
    rcases pre with rfl | pre
    · refine .inr ⟨rfl, List.mem_of_getElem? hy, ?_⟩
      rw [replyAt_hold]
      unfold stepAt at sp
      rcases act_cases (st.party j) m ⟨r, v ++ [x], true⟩ (r.step (E r (v ++ [x]).head?) (v ++ [x])) with
        ⟨_, _, _, k, -⟩ | ⟨g', s', k⟩ | ⟨k, -⟩ | ⟨-, k, -⟩
      · rw [k] at sp; simp [Spends] at sp
      · obtain rfl := sp.unique s'
        rw [k]; simp [spendGate, hy]
      · rcases k with k | ⟨_, k⟩ <;> rw [k] at sp <;> simp [Spends] at sp
      · exact (k g sp).elim
    · exact .inl ⟨u, g, pre, sp, hy⟩
  · obtain rfl := List.prefix_nil.1 pre
    simp [Spends, stepAt, Request.step] at sp
/-- A gate stays locked to a run until the run closes or some run spends it. -/
theorem Move.lock {p y n} (h : Move C E T st st' j p) (I : Items st j) (e : (st.party j).hold .gate y = .locked n) :
    p.hold .gate y = .locked n ∨ (∀ x', p.runs[n]? = some x' → x'.live = false) ∨
    ∃ (m : ℕ) (x : Run Γ), (st.party j).runs[m]? = some x ∧ x.live = true ∧ y ∈ x.req.gates ∧
      ∀ x', p.runs[m]? = some x' → SpentG E x' y := by
  have shut {p : Local Γ} {m x} (e : p.hold .gate y = .locked n) : (p.closeRun m x).hold .gate y = .locked n ∨
      ∀ x', (p.closeRun m x).runs[n]? = some x' → x'.live = false := by
    by_cases k : n = m
    · refine .inr fun z hz => ?_
      rcases getElem?_set_cases hz with ⟨k', -⟩ | ⟨-, rfl⟩
      exacts [(k' k).elim, rfl]
    · exact .inl (by simp [Local.closeRun, Local.close, e, k])
  cases h with
  | join b r => exact .inl (by simpa [joinAt, partsOf] using e)
  | verdict b r pass _ m => have := (I.held (k := .gate) (x := y) (by simp [e])).1; exact .inl (by simp only [Local.verdict]; grind)
  | start r _ m => have := MayStart.free m y; exact .inl (by simp only [startAt]; grind)
  | act m r v x h =>
    rcases replyAt_cases (st.party j) m r (E r (v ++ [x]).head?) v x with
      ⟨_, k, ⟨_, _, φ, -, -, rfl⟩ | ⟨g, s, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩⟩ <;> rw [k]
    · exact .inl (by simp [Local.close, spendKept, setRun, e])
    · by_cases hy : r.gates[g]? = some y
      · refine .inr (.inr ⟨m, _, h, rfl, List.mem_of_getElem? hy, fun z hz => ?_⟩)
        rcases getElem?_set_cases hz with ⟨k, -⟩ | ⟨-, rfl⟩
        exacts [(k rfl).elim, ⟨_, g, List.prefix_rfl, s, hy⟩]
      · exact .inl (by simp [spendGate, setRun, e, hy])
    · exact (shut (p := setRun _ m _) e).imp_right .inl
    · exact .inl e
  | closeRun m x => exact (shut e).imp_right .inl
  | closeAttempt b h => exact .inl (by simp [Local.close, e])
  | drop k x h => exact .inl (by rw [dropAt_hold]; grind)
  | restart => exact .inr (.inl fun z hz => by simp only [restartAt, List.getElem?_map] at hz; grind)
  | _ => exact .inl e
variable (E) in
/-- The gates of the runs of party `j`. -/
structure Gates (st : State Γ τ) (j : Fin Γ.N) : Prop where
  live : ∀ {n : ℕ} {x y}, (st.party j).runs[n]? = some x → x.live = true → y ∈ x.req.gates →
    (st.party j).hold .gate y = .locked n ∨ SpentG E x y
  spent : ∀ {n : ℕ} {x y}, (st.party j).runs[n]? = some x → SpentG E x y → (st.party j).hold .gate y = .gone
  once : ∀ {n n' : ℕ} {x x' y}, (st.party j).runs[n]? = some x → (st.party j).runs[n']? = some x' → SpentG E x y →
    SpentG E x' y → n = n'
theorem Gates.step (G : Gates E st j) (I : Items st j) (R : Runs st j) (h : Next C cap E T st st') : Gates E st' j := by
  have mv := h.move j
  refine ⟨fun {n x y} hx l hy => ?_, fun {n x y} hx s => ?_, fun {n n' x x' y} hx hx' s s' => ?_⟩
  · rcases mv.req_back hx with ⟨z, hz, e⟩ | ⟨r, m, e, rfl, rfl⟩
    · rcases G.live hz (e.2.2 l) (e.1 ▸ hy) with k | k
      · rcases mv.lock I k with k' | k' | ⟨m, w, hw, lw, yw, k'⟩
        · exact .inl k'
        · simp [k' x hx] at l
        · rcases G.live hw lw yw with o | o
          · obtain rfl : n = m := by simpa [k] using o
            exact .inr (k' x hx)
          · simp [G.spent hw o] at k
      · exact .inr (k.mono e)
    · exact .inl (by simpa [e, startAt] using fun k => (k hy).elim)
  · obtain ⟨z, hz, k | ⟨-, -, k⟩⟩ := mv.spentG hx s
    · exact mv.gone I (G.spent hz k) ((R.static hz).gate y (let ⟨_, _, _, _, k⟩ := k; List.mem_of_getElem? k)).1
    · exact k
  · obtain ⟨z, hz, k⟩ := mv.spentG hx s
    obtain ⟨z', hz', k'⟩ := mv.spentG hx' s'
    have a : (st.party j).hold .gate y = .locked n ∨ SpentG E z y := k.elim .inr fun k => G.live hz k.1 k.2.1
    have a' : (st.party j).hold .gate y = .locked n' ∨ SpentG E z' y := k'.elim .inr fun k => G.live hz' k.1 k.2.1
    rcases a with a | a <;> rcases a' with a' | a'
    · simpa [a] using a'
    · simp [G.spent hz' a'] at a
    · simp [G.spent hz a] at a'
    · exact G.once hz hz' a a'
theorem Reach.gates (h : Reach C cap E T st) (j : Fin Γ.N) : Gates E st j := by
  induction h with
  | start x => constructor <;> simp [State.start]
  | step r n _ ih => exact ih.step (r.items j) (r.runs j) n
end ExactSeeds.Robust.Proof
