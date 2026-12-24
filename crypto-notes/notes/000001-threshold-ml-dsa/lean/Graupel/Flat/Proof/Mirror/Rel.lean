import Graupel.Flat.Proof.Mirror.Acts
/-! # Flat Graupel: the relation between a party's state in the ideal game and above the layer -/
noncomputable section
namespace Graupel.Flat.Mirror
open Classical Finset Function Common Common.Threshold
open Graupel.Proof
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}

/-! ## States with no secret -/
def bareRun : Run E → Run E
  | .coinCommitted t string tid _ c => .coinCommitted t string tid 0 c
  | .opened rid I μ view kept => .opened rid I μ view fun a => (kept a).map fun v => (bareKept v.1, v.2)
  | .told rid I μ view live => .told rid I μ view fun a => (live a).map fun v => (bareKept v.1, v.2)
  | x => x
def bareBatch : Batch E → Batch E
  | .sent t kept => .sent t fun a => (kept a).map bareKept
  | .ready t view kept => .ready t view fun a => (kept a).map fun v => (bareKept v.1, v.2)
  | .dropped => .dropped
def bare (z : RQ) (s : State E) : State E :=
  ⟨{ s.secrets with share := z }, fun r => bareRun (s.run r), fun rid => (s.batch rid).map bareBatch⟩
section
variable (z : RQ) (s : State E)
theorem bare_put (r x) : bare z (s.put r x) = (bare z s).put r (bareRun x) :=
  congrArg (State.mk _ · _) (comp_update bareRun s.run r x)
theorem bare_store (rid x) : bare z (s.store rid x) = (bare z s).store rid (bareBatch x) :=
  congrArg (State.mk _ _) (comp_update (Option.map bareBatch) s.batch rid (some x))
theorem store_same (rid x) : (s.store rid x).batch rid = some x := by simp only [State.store, update_self]
theorem store_ne {rid rid'} (e : rid' ≠ rid) (x) : (s.store rid x).batch rid' = s.batch rid' := by
  simp only [State.store, update_of_ne e]
theorem bare_alive (rid) : (bare z s).Alive rid ↔ s.Alive rid := by
  show (∃ t view kept, (s.batch rid).map bareBatch = _) ↔ ∃ t view kept, s.batch rid = _
  rcases s.batch rid with _ | _ | _ | _ <;> simp [bareBatch]
end
/-- The blocks that an input starts. -/
def blocksOf : Input → ℕ | .start t => t.extra + 1 | _ => 0
/-- The number under which the run sends its requests. -/
def numberOf (x : Input) (next old : ℕ) : ℕ := if x matches .start _ then next else old

abbrev Events (F : Primitives E) (T N : ℕ) := List (Event (scheme F T N))
/-- The party and the run that hold each handle. -/
abbrev Owners := Commit.Handle seals → Party × ℕ
variable (T N) in
def Takes (i : Party) (S : Finset Party) : Prop := i ∈ S ∧ T ≤ #S ∧ ∀ j ∈ S, j.val < N
/-- The sealed commitments of other runs are unchanged. -/
def Frame (u : Lots) (o : Owners) (u' : Lots) (o' : Owners) (who : Party × ℕ) : Prop :=
  ∀ h x, u h = .sealed x → o h ≠ who → u' h = .sealed x ∧ o' h = o h
namespace Ground
variable (G : Ground F T N C) (ev : Events F T N) (u : Lots) (o : Owners) (i : Party)
/-- Run r of party i took step R1 on a request for the signers S. -/
def Signs (r : ℕ) (rid : Digest) (I : Finset Attempt) (μ : Bytes) (S : Finset Party) : Prop :=
  Takes T N i S ∧ ∃ msg y, Event.step (S := scheme F T N) i r
    (.inl (.sign ⟨⟨G.d.table.pk, committee T N⟩, S, msg, .inr (rid, I)⟩)) (Output.keyShares y) [] ∈ ev ∧ μ = G.mu msg
/-- A last message below stands for steps R1 and R3 of one run in the log. -/
def Entered (e : Party × Finset Party × Mark) : Prop := ∃ r, G.Signs ev e.1 r e.2.2.rid e.2.2.attempts e.2.2.μ e.2.1 ∧
  ∃ x y n, Event.step (S := scheme F T N) e.1 r x y n ∈ ev ∧ .release e.2.2 ∈ n
def Sound (S : Finset Party) (k : Kept E) : Prop := k.1.signers = S ∧ k.2 = G.y i k.1
def TieBatch : Batch E → Prop
  | .sent t kept => Takes T N i t.signers ∧ ∀ a, ∀ k ∈ kept a, G.Sound i t.signers k
  | .ready t _ kept => Takes T N i t.signers ∧ ∀ a, ∀ k ∈ kept a, G.Sound i t.signers k.1
  | .dropped => True
def TieRun (r n : ℕ) : Run E → Prop
  | .coinCommitted t _ _ x _ => Takes T N i t.signers ∧ (∃ c y m, Event.step (S := scheme F T N) i r (.inl c) y m ∈ ev) ∧
      ∃ h, handle n = some h ∧ u h = .sealed x ∧ o h = (i, r)
  | .coinOpened t .. => Takes T N i t.signers
  | .opened rid I μ _ kept => ∃ S, G.Signs ev i r rid I μ S ∧ ∀ a, ∀ k ∈ kept a, G.Sound i S k.1
  | .told rid I μ _ live => ∃ S, G.Signs ev i r rid I μ S ∧ ∀ a, ∀ k ∈ live a, G.Sound i S k.1
  | _ => True
/-- The honest party i has the state s in the ideal game, and its runs have the numbers num above the layer. -/
structure Member (s : State E) (num : ℕ → ℕ) : Prop where
  secrets : s.secrets = G.secrets i
  runs : ∀ r, G.TieRun ev u o i r (num r) (s.run r)
  batches : ∀ rid, ∀ b ∈ s.batch rid, G.TieBatch i b
/-- What holds after a step of run r on the command or message c, under the number n. No handle from cap on is used. -/
def Post (r : ℕ) (c : Command types ⊕ Input) (num : ℕ → ℕ) (n cap : ℕ) (y y' : Output × State E) (l : Seen E)
    (w : G.Under) : Prop :=
  let ev' := Event.step (S := scheme F T N) i r c y.1 (notes y.1) :: ev
  y' = (y.1, bare (G.d.z i) y.2) ∧ (∀ m ∈ notes y.1, ∃ rid I μ S, G.Signs ev i r rid I μ S) ∧
    ∃ u' o', G.At (fun cl => ∀ e ∈ cl, G.Entered ev' e) u' l w ∧ G.Member ev' u' o' i y.2 (update num r n) ∧
      Frame u o u' o' (i, r) ∧ ∀ h, cap ≤ h.2.val → u' h = .new
variable {G ev u o i} {ev' : Events F T N} {u' : Lots} {o' : Owners} {s s' : State E} {num : ℕ → ℕ} {r n cap : ℕ}
theorem Signs.mono {rid I μ S} (h : G.Signs ev i r rid I μ S) (sub : ev ⊆ ev') : G.Signs ev' i r rid I μ S :=
  let ⟨a, msg, y, m, e⟩ := h; ⟨a, msg, y, sub m, e⟩
theorem Entered.mono {e} (h : G.Entered ev e) (sub : ev ⊆ ev') : G.Entered ev' e :=
  let ⟨r, a, x, y, n, m, e⟩ := h; ⟨r, a.mono sub, x, y, n, sub m, e⟩
theorem TieRun.mono {x who} (h : G.TieRun ev u o i r n x) (sub : ev ⊆ ev') (f : Frame u o u' o' who) (ne : (i, r) ≠ who) :
    G.TieRun ev' u' o' i r n x := by
  cases x
  case coinCommitted =>
    obtain ⟨a, ⟨c, y, m, b⟩, k, e, v, w⟩ := h
    have := f k _ v (w ▸ ne)
    exact ⟨a, ⟨c, y, m, sub b⟩, k, e, this.1, this.2.trans w⟩
  case opened => exact h.imp fun _ v => ⟨v.1.mono sub, v.2⟩
  case told => exact h.imp fun _ v => ⟨v.1.mono sub, v.2⟩
  all_goals exact h
theorem Member.frame {who : Party × ℕ} (h : G.Member ev u o i s num) (sub : ev ⊆ ev') (f : Frame u o u' o' who)
    (ne : i ≠ who.1) : G.Member ev' u' o' i s num :=
  ⟨h.secrets, fun r => (h.runs r).mono sub f fun e => ne (congrArg Prod.fst e), h.batches⟩
theorem Member.next (h : G.Member ev u o i s num) (sub : ev ⊆ ev') (f : Frame u o u' o' (i, r)) (secrets : s'.secrets = s.secrets)
    (others : ∀ r', r' ≠ r → s'.run r' = s.run r') (run : G.TieRun ev' u' o' i r n (s'.run r))
    (batches : ∀ rid, ∀ b ∈ s'.batch rid, G.TieBatch i b) : G.Member ev' u' o' i s' (update num r n) := by
  refine ⟨secrets.trans h.secrets, fun r' => ?_, batches⟩
  by_cases e : r' = r
  · rw [e, update_self]; exact run
  · rw [update_of_ne e, others r' e]; exact (h.runs r').mono sub f fun a => e (congrArg Prod.snd a)
theorem Member.put (h : G.Member ev u o i s num) (sub : ev ⊆ ev') (f : Frame u o u' o' (i, r)) {x}
    (run : G.TieRun ev' u' o' i r n x) : G.Member ev' u' o' i (s.put r x) (update num r n) :=
  h.next sub f rfl (fun _ e => update_of_ne e ..) (by rw [show (s.put r x).run r = x from update_self ..]; exact run) h.batches
theorem Member.store (h : G.Member ev u o i s num) {rid b} (tie : G.TieBatch i b) : G.Member ev u o i (s.store rid b) num := by
  refine ⟨h.secrets, h.runs, fun rid' b' m => ?_⟩
  by_cases e : rid' = rid
  · subst e; cases (store_same s rid' b).symm.trans m; exact tie
  · exact h.batches rid' b' ((store_ne s e b).symm.trans m)
theorem At.mono {Cl Cl' : Closed → Prop} {l w} (h : G.At Cl u l w) (e : ∀ cl, Cl cl → Cl' cl) : G.At Cl' u l w :=
  h.imp fun cl v => ⟨e cl v.1, v.2⟩
/-- A step that leaves the commitments and the last messages as they are. -/
theorem Post.quiet {c l w} {y y' : Output × State E} (fresh : ∀ h, cap ≤ h.2.val → u h = .new)
    (h : G.At (fun cl => ∀ e ∈ cl, G.Entered ev e) u l w) (same : y' = (y.1, bare (G.d.z i) y.2)) (none : notes y.1 = [])
    (m : G.Member (.step i r c y.1 (notes y.1) :: ev) u o i y.2 (update num r n)) : G.Post ev u o i r c num n cap y y' l w :=
  ⟨same, fun _ a => by simp [none] at a, u, o, h.mono fun _ a e b => (a e b).mono (List.subset_cons_self ..), m,
    fun _ _ a _ => ⟨a, rfl⟩, fresh⟩
end Ground
end Graupel.Flat.Mirror
