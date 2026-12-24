import ExactSeeds.Robust.Proof.StepReplyDefs
/-! One reply to the rules, as a function of the state. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Taking
open Classical Finset Function Common Engine Relation
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {s : X.Party} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {r : Request X.Γ} {au : Bool}
open Protocol (topsIn)
variable {w : List Reply} {z : Reply}

/-- The step of the ideal engine at a view. -/
abbrev stepOf (r : Request X.Γ) (w : List Reply) : Step := stepAt (hintOf X.H X.pk) r w
/-- A run goes on after the step. -/
def OnAfter (s : Step) : Prop := s ≠ .stop ∧ ∀ a, s ≠ .release a
/-- The values of Band and Release in the ideal engine. -/
def bandOf (h : Held X.ρ) (r : Request X.Γ) (g : ℕ) (D : Finset (Fin (6 * 256))) : Vec 6 Fq :=
  fun k => if k ∈ D then ((h.gate (r.gates.getD g default) k : ℤ) : Fq) else 0
def releaseOf (h : Held X.ρ) (r : Request X.Γ) (w : List Reply) (a : ℕ) : Vec 5 Fq :=
  modq (h.nonce (r.name a)) + scale (chalOf X.H X.pk r w.head? a).2 (modq X.s.1)
/-- The state in which party `i` has taken the reply `z` at the view `w` in its run `n`. -/
def moveTo (st : X.St) (i : X.G.H) (n : ℕ) (r : Request X.Γ) (w : List Reply) (z : Reply) : X.St :=
  put st i (replyAt (st.party i) n r (hintOf X.H X.pk r (w ++ [z]).head?) w z)
/-- The released pairs after the reply `z` at the view `w`. -/
def givenAt (st : X.St) (r : Request X.Γ) (w : List Reply) (z : Reply) : List (Bytes × Sig) :=
  match stepOf r (w ++ [z]) with
  | .release a => (r.msg, assemble X.A X.t (topsIn w a) (chalOf X.H X.pk r (w ++ [z]).head? a).1
      (chalOf X.H X.pk r (w ++ [z]).head? a).2 (releaseOf st.values r (w ++ [z]) a)) :: st.given
  | _ => st.given
/-- What the step at the view `w` adds to the shown values. -/
def seenAt (h : Held X.ρ) (r : Request X.Γ) (w : List Reply) : List (Request X.Γ × List Reply × ℕ × Protocol.Val) :=
  match stepOf r w with
  | .low a g => [(r, w, a, .residues (lowOf h r w a g))]
  | .band a g D => [(r, w, a, .residues (bandOf h r g D))]
  | _ => []
/-- The answer of the ideal engine at the view `w`. -/
def answerAt (h : Held X.ρ) (r : Request X.Γ) (w : List Reply) : Robust.Answer X.ρ :=
  match stepOf r w with
  | .low a g => .value (.residues (lowOf h r w a g))
  | .band _ g D => .value (.residues (bandOf h r g D))
  | .release a => .response (releaseOf h r w a)
  | _ => .done
/-- The rules in the memory of the parties. -/
def memo (q : Robust.Ask X.Γ X.ρ) (st : X.St) : Prog X.Left (Left.Ans X) (Robust.Answer X.ρ × X.St) :=
  memory (G := X.G) X.ρ X.cap (fun y => pure (X.H y)) X.a X.s q st

theorem left_rule {q b} (h : memo q s.1.1 = pure (b, st₁)) : (X.boxed μ).rules q s = pure (b, withSt s st₁) := by
  change (fun r => (r.1, r.2, s.2)) <$> ((fun r => (r.1, r.2, s.1.2)) <$> memo q s.1.1) = _
  rw [h, map_pure, map_pure]
theorem memo_reply' (run : (st.party i).runs[n]? = some ⟨r, w, true⟩) :
    memo (.reply i n z) st = pure (.done, { moveTo st i n r w z with
      given := if Sent X.C (moveTo st i n r w z) r [] then givenAt st r w z else st.given }) := by
  simp only [memo, memory, run, challenges_eq _ (H := X.H) (fun _ => rfl), pure_bind]
  split
  · rename_i a h
    have h : stepOf r (w ++ [z]) = .release a := h
    simp only [givenAt, h]; rfl
  · rename_i h1
    have : givenAt st r w z = st.given := by
      unfold givenAt
      cases h : stepOf r (w ++ [z]) <;> first | rfl | exact (h1 _ h).elim
    rw [this, ite_self]; rfl
/-- All honest online parties have started a run that reaches Release. -/
theorem started_release (run : (st.party i).runs[n]? = some ⟨r, w, true⟩)
    (ok : Allowed X.C (hintOf X.H X.pk) X.topOf st r w z) (q : stepOf r (w ++ [z]) = .release a) :
    Sent X.C (moveTo st i n r w z) r [] := by
  have sent : Sent X.C st r w := by
    obtain ⟨u, V, w1, g, -, -, two, -, -, ⟨e, -⟩ | ⟨m, e, -, -, -, three, -⟩⟩ := step_release q
    · obtain ⟨rfl, e'⟩ := List.append_inj' (s₂ := u ++ [.low V, .tick]) (t₂ := [.pass]) (e.trans (by simp)) rfl
      obtain rfl : z = .pass := by simpa using e'
      exact (ok _ _ _ ((step_snoc _ r _ .pass).symm.trans two) rfl).1
    · obtain ⟨rfl, e'⟩ := List.append_inj' (s₂ := u ++ [.low V, .tick, .pass, .band m, .tick]) (t₂ := [.pass]) (e.trans (by simp)) rfl
      obtain rfl : z = .pass := by simpa using e'
      exact (ok _ _ _ ((step_snoc _ r _ .pass).symm.trans three) rfl).1
  intro j hj hc
  by_cases e : j = i
  · subst e
    obtain ⟨b, ru⟩ := replyAt_runs (st.party j) n r (hintOf X.H X.pk r (w ++ [z]).head?) w z
    refine ⟨⟨r, w ++ [z], b⟩, ?_, rfl, List.nil_prefix⟩
    simp only [moveTo, put, update_self, ru]
    exact List.mem_set (List.getElem?_eq_some_iff.1 run).1 _
  · obtain ⟨y, hy, k, -⟩ := sent j hj hc
    exact ⟨y, by simpa only [moveTo, put, update_of_ne e] using hy, k, List.nil_prefix⟩
theorem memo_reply (run : (st.party i).runs[n]? = some ⟨r, w, true⟩)
    (all : ∀ a, stepOf r (w ++ [z]) = .release a → Sent X.C (moveTo st i n r w z) r []) :
    memo (.reply i n z) st = pure (.done, { moveTo st i n r w z with given := givenAt st r w z }) := by
  rw [memo_reply' run]
  split_ifs with k
  · rfl
  · have : givenAt st r w z = st.given := by
      unfold givenAt
      cases h : stepOf r (w ++ [z]) <;> first | rfl | exact (k (all _ h)).elim
    rw [this]
theorem tops_snoc (q : stepOf r (w ++ [z]) = .low a g) : topsIn (w ++ [z]) a = topsIn w a := by
  cases w with
  | nil => simpa using (shape_of q rfl).length
  | cons b w => cases b <;> rfl
theorem engine_reply (run : (st.party i).runs[n]? = some ⟨r, w, true⟩) (hi : i ∉ X.C)
    (ok : Allowed X.C (hintOf X.H X.pk) X.topOf st r w z) :
    X.engine (.reply i n z) st = .pure (answerAt st.values r (w ++ [z]), { moveTo st i n r w z with
      seen := seenAt st.values r (w ++ [z]) ++ st.seen, given := givenAt st r w z }) := by
  rw [← Env.law_pure Env.closed]
  refine congrArg LowerBounds.Exact.law ?_
  simp only [host, run, challenges_eq _ (H := X.H) (fun _ => rfl), pure_bind, if_neg hi]
  refine (if_pos ?_).trans ?_
  · split
    · rename_i k a g h
      exact ok k a g ((step_snoc _ r w z).symm.trans h)
    · trivial
  split
  · rename_i a g h
    have h : stepOf r (w ++ [z]) = .low a g := h
    simp only [givenAt, seenAt, answerAt, h]
    unfold lowOf
    simp only [tops_snoc h]
    rfl
  · rename_i a g D h
    have h : stepOf r (w ++ [z]) = .band a g D := h
    simp only [givenAt, seenAt, answerAt, h]; rfl
  · rename_i a h
    have h : stepOf r (w ++ [z]) = .release a := h
    simp only [givenAt, seenAt, answerAt, h]; rfl
  · rename_i h1 h2 h3
    unfold givenAt seenAt answerAt
    cases h : stepOf r (w ++ [z]) <;> first | rfl | exact (h1 _ _ h).elim | exact (h2 _ _ _ h).elim | exact (h3 _ h).elim
end ExactSeeds.Robust.Proof.Setup.Taking
