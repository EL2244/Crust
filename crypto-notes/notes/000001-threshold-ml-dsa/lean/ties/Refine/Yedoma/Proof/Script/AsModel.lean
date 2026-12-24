import Refine.Yedoma.Proof.Script.Model
/-! The claim on the schedule. -/
noncomputable section
namespace Refine.Yedoma.Sign.Model
open Aeneas Aeneas.Std Rust yedoma Classical Script
variable {t : List ℕ} [X : Engine]

theorem openTop_core {ap x s a s'} (h : openTop ap x s = some (a, s')) :
    s'.core = { s.core with minds := s.core.minds ++ [⟨true, .replicate 256 0, .replicate 1536 0, .replicate 64 0⟩] } := by
  simp only [openTop, run_bind, run_get, run_modify] at h
  obtain ⟨_, _, e, _, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, e'⟩ := h
  cases e; cases e'
  have k3 : s3.core = s2.core := by
    refine Keeps.mapM (fun i => ?_) _ _ _ h3
    exact (Keeps.on _).bind fun _ => Keeps.bind (keeps_want _ _ _) fun _ => Keeps.on _
  have : s5.core = s.core := by rw [keeps_tagged _ _ _ _ h5, Keeps.on _ _ _ _ h4, k3, Keeps.on _ _ _ _ h2, Keeps.on _ _ _ _ h1]
  rw [← this]
  simp only [Script.core, List.map_append]; rfl

theorem seen_of_viewed {approvers facts s v} (h : Viewed t approvers facts s v) : s.core.Seen t s.Due v := by
  induction h with
  | next _ hy run ih => exact ((round ih hy run).2 _ rfl).1
  | @new p terms online mu gates limits s P hp hl hg h =>
    simp only [Script.new, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨c, _, ⟨plan, s2⟩, h1, e⟩ := h
    obtain rfl : s2 = s := by cases plan <;> cases e; rfl
    obtain ⟨_, s0, h0, h1⟩ := run_bind.1 h1
    have k0 := (Keeps.get.bind fun _ => Keeps.ite (.on _) (.pure _) : Keeps guarded) _ _ _ h0
    obtain ⟨_, s1, h1, h2⟩ := run_bind.1 h1
    have key : ∀ (l : List Facts) u u', l.forM (openTop approvers) u = some (⟨⟩, u') → ∃ n, u'.core =
        { u.core with minds := u.core.minds ++ .replicate n ⟨true, .replicate 256 0, .replicate 1536 0, .replicate 64 0⟩ } := by
      intro l
      induction l with
      | nil => intro u u' e; cases e; exact ⟨0, by rw [List.replicate_zero, List.append_nil]⟩
      | cons x l ih =>
        intro u u' e
        obtain ⟨_, u1, e1, e2⟩ := run_bind.1 e
        obtain ⟨n, hn⟩ := ih _ _ e2
        exact ⟨n + 1, by rw [hn, openTop_core e1, List.replicate_succ]; simp only [List.append_assoc]; rfl⟩
    obtain ⟨n, hn⟩ := key _ _ _ h1
    rw [Keeps.on _ _ _ _ h2, hn, k0]
    refine ⟨hp, hl, hg, fun x hx => ?_, fun c => (c rfl).elim, rfl, rfl, ?_⟩
    · rw [List.eq_of_mem_replicate hx]; exact List.length_replicate
    · refine List.filter_congr fun a ha => ?_
      have : ∀ m : Mind, m.alive → a ∈ List.range (([] : List Mind) ++ List.replicate n m).length →
          (([] : List Mind) ++ List.replicate n m)[a]!.alive = decide (∀ x ∈ ([] : List (ℕ → ExactSeeds.PerSlot (ZMod 2))), x a = 0) :=
        fun m hm ha => by simp at ha; simp [ha, hm]
      exact this _ rfl ha

omit X in
theorem asModel : ScriptAsModel := by
  intro X t _ _ s v hv r h1 h2
  have h := seen_of_viewed hv
  refine ⟨step_eq h.valid h r h1 h2, fun E m B ⟨n, ⟨_, _, sees⟩, sound, _⟩ few a g c => sound.spent ?_, fun y o s' hy run => ?_⟩
  · have due : s.Due → ∃ c ∈ s.check, n.check c = some (s.done + 1) := fun ⟨c, hc, d⟩ => by
      obtain ⟨k, hk, le⟩ := sound.net.2.2.2.2 c hc
      obtain ⟨x, hx, rfl⟩ := B.verdict _ _ _ _ _ sees hk (by unfold late; omega)
      rw [hx] at d
      exact ⟨c, hc, (Option.some.inj d) ▸ hk⟩
    have late : s.p.model.late = false → ¬ (s.p.flat ∧ s.p.fixed) := by simp [Profile.model]
    unfold stepOf at c
    rcases e : s.stage with _ | k | k | k | (_ | _ | _ | k) | _ | _ | _ <;> simp only [e] at c <;> try (simp at c; done)
    · simp only [reduceCtorEq, false_and, false_or, ExactSeeds.Step.mark.injEq, decide_eq_true_eq] at c
      exact .inr ⟨.inl (by rw [c.1]), late c.2.1, due c.2.2⟩
    · split_ifs at c with c1 c2 <;> simp at c
      exact .inr ⟨.inr rfl, late c.2.2, due c2⟩
    · exact .inl rfl
  · obtain ⟨a1, a2⟩ := round h hy run
    refine ⟨fun c => (a1 c).imp (fun x => x r h1 h2) id, fun st x hx => ?_, fun P c => ?_⟩
    · rcases next_cases run with ⟨e, _⟩ | ⟨b, s1, k1, e, _⟩
      · rw [st] at e; cases e
      · obtain ⟨e1, e2⟩ := (round_top h st k1 e).2.2 x hx
        exact ⟨e1, fun w => by rw [e2, ← e1]; exact chal_ball w⟩
    · obtain ⟨_, b2, b3⟩ := a2 P c
      refine ⟨b2, b3.trans ?_⟩
      rw [← unmarked_eq (k := s.core) (r := r) (by simpa [Script.core] using h1)]
      rcases e : s.stage with _ | k | k | (_ | k) | k | _ | _ | _ <;> simp [heard, e, marksOn]

end Refine.Yedoma.Sign.Model
