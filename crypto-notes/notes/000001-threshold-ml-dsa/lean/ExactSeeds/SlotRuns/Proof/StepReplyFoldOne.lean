import ExactSeeds.SlotRuns.Proof.StepReplyDefs
/-! One reply to the rules, as a function of the state. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}
open ExactSeeds.Proof (put Allowed Next challenges_eq step_snoc act_tokens)
open Protocol (topsIn)
variable {r : RunReq X.Γ.N} {w : List Reply} {z : Reply}

/-- The step of the ideal engine at a view. -/
abbrev stepOf (X : Setup) (r : RunReq X.Γ.N) (w : List Reply) : ExactSeeds.Step := stepAt X.Γ (hintOf X.Γ X.H X.pk) r w
/-- A run goes on after the step. -/
def OnAfter (s : ExactSeeds.Step) : Prop := s ≠ .stop ∧ ∀ a, s ≠ .release a
/-- The values of Band and Release in the ideal engine. -/
def bandOf (h : Held X.ρ) (r : RunReq X.Γ.N) (g : ℕ) (D : Finset (Fin (6 * 256))) : Vec 6 Fq :=
  fun k => if k ∈ D then ((h.gate (r.gates.getD g default) k : ℤ) : Fq) else 0
def releaseOf (h : Held X.ρ) (r : RunReq X.Γ.N) (w : List Reply) (a : ℕ) : Vec 5 Fq :=
  modq (h.nonce (r.attempts.getD a default)) + scale (chalOf X.Γ X.H X.pk r w.head? a).2 (modq X.s.1)
/-- The state in which party `i` holds the view `w` in its run `n`. -/
def moveTo (st : X.St) (i : X.G.H) (n : ℕ) (r : RunReq X.Γ.N) (w : List Reply) : X.St :=
  put st i ((st.party i).act X.Γ n ⟨r, true, w, true⟩ (X.stepOf r w))
/-- The released pairs after the reply `z` at the view `w`. -/
def givenAt (st : X.St) (r : RunReq X.Γ.N) (w : List Reply) (z : Reply) : List (Bytes × Sig) :=
  match X.stepOf r (w ++ [z]) with
  | .release a => (r.msg, assemble X.A X.t (topsIn w a) (chalOf X.Γ X.H X.pk r (w ++ [z]).head? a).1
      (chalOf X.Γ X.H X.pk r (w ++ [z]).head? a).2 (releaseOf st.values r (w ++ [z]) a)) :: st.given
  | _ => st.given
/-- What the step at the view `w` adds to the shown values. -/
def seenAt (st : X.St) (r : RunReq X.Γ.N) (w : List Reply) : List (RunReq X.Γ.N × List Reply × ℕ × Protocol.Val) :=
  match X.stepOf r w with
  | .low a g => if ∀ k, Shows X.Γ X.C st r w k then [(r, w, a, .residues (lowOf st.values r w a g))] else []
  | .band a g D => [(r, w, a, .residues (bandOf st.values r g D))]
  | _ => []
/-- The answer of the ideal engine at the view `w`. -/
def answerAt (st : X.St) (r : RunReq X.Γ.N) (w : List Reply) : Protocol.Answer X.ρ :=
  match X.stepOf r w with
  | .low a g => .value (.residues fun k => if Shows X.Γ X.C st r w k then lowOf st.values r w a g k else 0)
  | .band _ g D => .value (.residues (bandOf st.values r g D))
  | .release a => .response (releaseOf st.values r w a)
  | _ => .done

theorem step_eq (r : RunReq X.Γ.N) (w : List Reply) :
    step X.Γ r (fun a => scale (chalOf X.Γ X.H X.pk r w.head? a).2 (low X.t)) w = X.stepOf r w := rfl
theorem left_reply' (run : (st.party i).runs[n]? = some ⟨r, true, w, true⟩) :
    (X.boxed μ).rules (.reply i n z) st = pure (.done, { moveTo st i n r (w ++ [z]) with
      given := if Protocol.Started X.Γ X.C (moveTo st i n r (w ++ [z])) r.O r then givenAt st r w z else st.given }) := by
  simp only [boxed, memory, run, challenges_eq X.Γ _ (H := X.H) (fun _ => rfl), pure_bind]
  split
  · rename_i a h
    have h : X.stepOf r (w ++ [z]) = .release a := h
    simp only [givenAt, h]; rfl
  · rename_i h1
    have : givenAt st r w z = st.given := by
      unfold givenAt
      cases h : X.stepOf r (w ++ [z]) <;> first | rfl | exact (h1 _ h).elim
    rw [this, ite_self]; rfl
/-- All honest online parties have started a run that reaches Release. -/
theorem started_release (run : (st.party i).runs[n]? = some ⟨r, true, w, true⟩)
    (ok : Allowed X.Γ X.C (hintOf X.Γ X.H X.pk) X.topOf st r w z) (q : X.stepOf r (w ++ [z]) = .release a) :
    Protocol.Started X.Γ X.C (moveTo st i n r (w ++ [z])) r.O r := by
  have sent : Sent X.Γ X.C st r w := by
    obtain ⟨u, V, w1, g, -, two, -, -, ⟨e, -⟩ | ⟨m, e, -, -, three, -⟩⟩ := ExactSeeds.Proof.step_release q
    all_goals obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
    all_goals obtain rfl : z = .pass := by simpa using e'
    · have := ok _ _ _ ((step_snoc X.Γ _ r _ .pass).symm.trans two) rfl
      unfold MayPass at this
      split at this
      exacts [this.1, this.elim]
    · have := ok _ _ _ ((step_snoc X.Γ _ r _ .pass).symm.trans three) rfl
      unfold MayPass at this
      split at this
      exacts [this.1, this.elim]
  intro j hj hc
  by_cases e : j = i
  · subst e
    obtain ⟨b, -, ru⟩ := ExactSeeds.Proof.act_runs X.Γ (st.party j) n ⟨r, true, w ++ [z], true⟩ (X.stepOf r (w ++ [z]))
    refine ⟨⟨r, true, w ++ [z], b⟩, ?_, rfl⟩
    simp only [moveTo, put, update_self, ru]
    exact List.mem_set (List.getElem?_eq_some_iff.1 run).1 _
  · obtain ⟨y, hy, k, -⟩ := sent j hj hc
    exact ⟨y, by simpa only [moveTo, put, update_of_ne e] using hy, k⟩
theorem left_reply (run : (st.party i).runs[n]? = some ⟨r, true, w, true⟩)
    (all : ∀ a, X.stepOf r (w ++ [z]) = .release a → Protocol.Started X.Γ X.C (moveTo st i n r (w ++ [z])) r.O r) :
    (X.boxed μ).rules (.reply i n z) st = pure (.done, { moveTo st i n r (w ++ [z]) with given := givenAt st r w z }) := by
  rw [left_reply' run]
  split_ifs with k
  · rfl
  · have : givenAt st r w z = st.given := by
      unfold givenAt
      cases h : X.stepOf r (w ++ [z]) <;> first | rfl | exact (k (all _ h)).elim
    rw [this]
theorem tops_snoc (q : X.stepOf r (w ++ [z]) = .low a g) : topsIn (w ++ [z]) a = topsIn w a := by
  cases w with
  | nil => cases z <;> simp [stepOf, stepAt, step] at q
  | cons b w => cases b <;> rfl
theorem engine_reply (run : (st.party i).runs[n]? = some ⟨r, true, w, true⟩) (hi : i ∉ X.C)
    (ok : Allowed X.Γ X.C (hintOf X.Γ X.H X.pk) X.topOf st r w z) :
    X.engine (.reply i n z) st = .pure (answerAt (moveTo st i n r (w ++ [z])) r (w ++ [z]), { moveTo st i n r (w ++ [z]) with
      seen := seenAt (moveTo st i n r (w ++ [z])) r (w ++ [z]) ++ st.seen, given := givenAt st r w z }) := by
  rw [← Env.law_pure Env.closed]
  refine congrArg LowerBounds.Exact.law ?_
  simp only [Protocol.host, run, challenges_eq X.Γ _ (H := X.H) (fun _ => rfl), pure_bind, if_neg hi]
  refine (if_pos ?_).trans ?_
  · split
    · rename_i k a g h
      exact ok k a g ((step_snoc X.Γ _ r w z).symm.trans h)
    · trivial
  split
  · rename_i a g h
    have h : X.stepOf r (w ++ [z]) = .low a g := h
    simp only [givenAt, seenAt, answerAt, h]
    unfold lowOf
    simp only [tops_snoc h]
    rfl
  · rename_i a g D h
    have h : X.stepOf r (w ++ [z]) = .band a g D := h
    simp only [givenAt, seenAt, answerAt, h]; rfl
  · rename_i a h
    have h : X.stepOf r (w ++ [z]) = .release a := h
    simp only [givenAt, seenAt, answerAt, h]; rfl
  · rename_i h1 h2 h3
    unfold givenAt seenAt answerAt
    cases h : X.stepOf r (w ++ [z]) <;> first | rfl | exact (h1 _ _ h).elim | exact (h2 _ _ _ h).elim | exact (h3 _ h).elim
end ExactSeeds.SlotRuns.Proof.Setup
