import Sylvanite.Proof.Math.Leak.ExtraServers
/-! The password game against parties that leak more. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Tell Extra
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type} {M : Model Q R} {H : ∀ q, R q}
  {E : View → Comp Q R (Leak → Leak')} {e : View → Leak → Leak'} {S : Scheme Q R Leak}

structure PwRel (s' : (S.addLeak E).Victim × (S.addLeak E).Servers) (τ : Option ℕ × Srvs × Marks)
    (s : S.Victim × S.Servers) : Prop where
  pw : s'.1.pw = s.1.pw
  book : s'.1.book = s.1.book
  stolen : s'.1.stolen = s.1.stolen
  cli : Cl s'.1.clients τ.2.2 s.1.clients
  srv : SrvRel s'.2 τ.2.1 s.2
  len : τ.1 = s.1.pw.map (·.1.length)

/-- The passwords of the enrolled law differ in length. -/
def Uneven {CK St} (v : Victim CK St) : Prop :=
  ∃ x D, v.pw = some (x, D) ∧ ¬ ∃ n, ∀ y ∈ D.support, y.length = n

theorem victim_keeps {σ} (g : ∀ q, σ → M.Prog (Srv.Ans Leak q × σ)) (q) (s : S.Victim × σ) (t) (h : Uneven s.1) :
    ∀ o ∈ ((through S.victim g q s).run M.step t).support, Uneven o.1.2.1 := by
  obtain ⟨⟨pw, b, st, cl⟩, s⟩ := s
  obtain ⟨x, D, rfl, hD⟩ : ∃ x D, pw = some (x, D) ∧ _ := h
  intro o ho
  cases q with
  | enrol D' =>
    obtain rfl : o = (((), ⟨some (x, D), b, st, cl⟩, s), t) := by simpa [through, victim] using ho
    exact ⟨x, D, rfl, hD⟩
  | _ =>
    simp only [through, victim, Option.elim, drive_map, run_map, PMF.map_comp, PMF.mem_support_map_iff] at ho
    obtain ⟨_, -, rfl⟩ := ho
    exact ⟨x, D, rfl, hD⟩

variable (hM : M.Fixed H) (hE : ∀ v, Gives H (E v) (e v))
include hM hE

theorem victim_step (q) {s' τ s} (h : PwRel (S := S) (E := E) s' τ s) (t) :
    Lift (fun o' o => Uneven o'.1.2.1 ∨ o'.1.1 = (Tell.pw S.nOut).attach q (((Tell.pw S.nOut).views q o.1.1 τ).map e) o.1.1 ∧
        PwRel o'.1.2 ((Tell.pw S.nOut).next q o.1.1 τ) o.1.2 ∧ o'.2 = o.2) 0
      ((through (S.addLeak E).victim (fun q s => hon ((S.addLeak E).servers q s)) q s').run M.step t)
      ((through S.victim (fun q s => hon (S.servers q s)) q s).run M.step t) := by
  obtain ⟨⟨pw, b, st, cl'⟩, s'⟩ := s'
  obtain ⟨⟨_, _, _, cl⟩, s⟩ := s
  obtain ⟨n, τ, ms⟩ := τ
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, hc, hs, ⟨⟩⟩ := h
  cases q with
  | srv q =>
    simp only [through, victim, drive_map, run_map, PMF.map_comp]
    exact Lift.map_iff ((noted_run hM hE q b hs t).mono
      (fun _ _ x => .inr ⟨x.1, ⟨rfl, x.2.1, rfl, hc, x.2.2.2.1, rfl⟩, x.2.2.2.2⟩) le_rfl)
  | enrol D =>
    rcases pw with _ | x
    · simp only [through, victim, Option.isSome, Bool.false_eq_true, if_false, drive_map, drive_coin, run_map,
        PMF.map_comp, run_coin]
      refine Lift.of_map _ _ _ fun x hx => ?_
      by_cases c : ∃ n, ∀ y ∈ D.support, y.length = n
      · refine .inr ⟨?_, ⟨rfl, rfl, rfl, hc, hs, congrArg some (Classical.epsilon_spec c x hx).symm⟩, rfl⟩
        trivial
      · exact .inl ⟨x, D, rfl, c⟩
    · exact Lift.pure (.inr ⟨rfl, ⟨rfl, rfl, rfl, hc, hs, rfl⟩, rfl⟩)
  | steal i tg =>
    rcases pw with _ | x
    · exact Lift.pure (.inr ⟨rfl, ⟨rfl, rfl, rfl, hc, hs, rfl⟩, rfl⟩)
    · simp only [through, victim, Option.elim, drive_map, drive_call, run_map, PMF.map_comp]
      exact Lift.map_iff ((srv_run hM hE (.value i tg x.1) hs t).mono
        (fun _ _ x => .inr ⟨x.1, ⟨rfl, rfl, rfl, hc, x.2.1, rfl⟩, x.2.2⟩) le_rfl)
  | watch i tg =>
    rcases pw with _ | x
    · exact Lift.pure (.inr ⟨rfl, ⟨rfl, rfl, rfl, hc, hs, rfl⟩, rfl⟩)
    · simp only [through, victim, Option.elim, drive_map, run_map, PMF.map_comp]
      refine Lift.map_iff ((noted_run hM hE (.session i tg (List.replicate S.nOut x.1) false) b hs t).mono
        (fun _ _ y => .inr ⟨y.1.trans ?_, ⟨rfl, y.2.1, rfl, hc, y.2.2.2.1, rfl⟩, y.2.2.2.2⟩) le_rfl)
      simp only [srv, List.map_replicate]; rfl
  | start i tg =>
    rcases pw with _ | x
    · exact Lift.pure (.inr ⟨rfl, ⟨rfl, rfl, rfl, hc, hs, rfl⟩, rfl⟩)
    · simp only [through, victim, Option.elim, drive_map, run_map, PMF.map_comp]
      refine Lift.map_iff ((noted_run hM hE (.start i tg (List.replicate S.nOut x.1)) b hs t).mono
        (fun _ _ y => .inr ⟨y.1.trans ?_, ⟨rfl, y.2.1, rfl, hc, ?_, rfl⟩, y.2.2.2.2⟩) le_rfl)
      · simp only [srv, List.map_replicate]; rfl
      · have := y.2.2.2.1
        simp only [srv, List.map_replicate] at this
        exact this
  | cli q =>
    have l : (pw.elim [] Prod.fst).length = (pw.map (·.1.length)).getD 0 := by cases pw <;> rfl
    simp only [through, victim, drive_map, drive_alone, run_map, PMF.map_comp]
    refine Lift.map_iff ?_
    rcases q with a | ⟨k, tg, _⟩ | ⟨j, r⟩
    · exact (hon_step hM hE ⊤ (.load a) hc t).mono
        (fun _ _ y => .inr ⟨y.1, ⟨rfl, rfl, rfl, y.2.1, hs, rfl⟩, y.2.2⟩) le_rfl
    · refine (hon_step hM hE ⊤ (.start k tg (List.replicate S.nOut (pw.elim [] Prod.fst))) hc t).mono
        (fun _ _ y => .inr ⟨y.1.trans ?_, ⟨rfl, rfl, rfl, ?_, hs, rfl⟩, y.2.2⟩) le_rfl
      · simp only [env, cli, List.map_replicate, l]; rfl
      · have := y.2.1
        simp only [env, cli, List.map_replicate, l] at this
        exact this
    · simp only [pwClient, hon_map, run_map]
      refine Lift.map_iff ((hon_step hM hE ⊤ (.finish j r) hc t).mono
        (fun _ _ y => .inr ⟨?_, ⟨rfl, rfl, rfl, y.2.1, hs, rfl⟩, y.2.2⟩) le_rfl)
      simp only [y.1]; rfl

theorem pw_told_fixed (g p) (A : M.Adv Pw (Pw.Ans Leak') Bytes) :
    Pr ((S.addLeak E).real ((S.addLeak E).pw g p A)) (· = true) ≤
      Pr (S.real (S.pw g p ((Tell.pw S.nOut).told E A))) (· = true) := by
  have key := fun t => drive_until_bad (M := M)
    (g := through (S.addLeak E).victim fun q s => hon ((S.addLeak E).servers q s))
    (g' := through ((Tell.pw S.nOut).tell E M) (through S.victim fun q s => hon (S.servers q s)))
    (fun s' s => PwRel s' s.1 s.2) (fun s => Uneven s.1) (fun _ => False)
    (fun q s t h => victim_keeps _ q s t h) (fun _ _ _ h => h.elim)
    (fun q s' s t h _ _ => by
      rw [Teller.run_through _ hM hE]
      exact Lift.map_right ((victim_step hM hE q h t).mono (fun _ _ x => x.imp id .inr) le_rfl))
    A (s := ({}, {})) (s' := ((Tell.pw S.nOut).init, {}, {})) ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, SrvRel.init, rfl⟩ t
  refine (Lift.pr_le (ε := 0) (Φ := fun a b => a = true → b = true) ?_ fun _ _ h => h).trans_eq (add_zero _)
  simp only [real, serve_eq_drive, run_map']
  refine Lift.map_iff (run_lift_of fun t => ?_)
  simp only [Scheme.pw, drive_bind, drive_wrap, Teller.told_eq, drive_map, run_bind, run_map, PMF.bind_map]
  refine Lift.bind0 (key t) ?_
  rintro ⟨⟨x, v', s'⟩, m⟩ - ⟨⟨y, τ, v, s⟩, m'⟩ h
  refine Lift.pure fun w => ?_
  simp only [decide_eq_true_eq] at w ⊢
  rcases h with ⟨x', D', h1, h2⟩ | h | ⟨⟨⟩, h, -⟩
  · obtain ⟨⟨D, a, b⟩, -⟩ := w
    cases a.symm.trans h1
    exact (h2 b.1).elim
  · exact h.elim
  · have a := h.pw; have b := h.book; have c := h.stolen
    dsimp only at a b c
    rw [← a, ← b, ← c]; exact w

omit hM hE in
theorem told_pw {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok)
    (hE : ∀ H, ok H → ∃ e : View → Leak → Leak', ∀ v, Gives H (E v) (e v)) (good g p A) :
    ((S.addLeak E).play good M).pw g p A ≤ (S.play good M).pw g p ((Tell.pw S.nOut).told E A) := by
  have pr : ∀ μ : PMF Bool, μ true = Pr μ (· = true) := fun μ => by
    simp only [Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton]
  have at' {L} (S : Scheme Q R L) (A) (H) {τ} (x : ∀ y : M.E, τ → PMF (M.RE y × τ)) (t) :
      S.pw (M := M) g p A = S.pw (M := M.at H x t) g p A := by
    have : S.victim (M := M) = S.victim (M := M.at H x t) := by funext q u; cases q <;> rfl
    unfold Scheme.pw; rw [at_wrap (H := H) x t, this]
  show (S.addLeak E).real _ true ≤ S.real _ true
  rw [pr, pr]
  refine (hM.pr_le (ε := 0) fun H h _ x t => (hE H h).elim fun _ hE => ?_).trans_eq (add_zero _)
  have := pw_told_fixed (S := S) (M := M.at H x t) (.at x t) hE g p A
  unfold real at this
  rw [at_serve (H := H) x t, at_serve (H := H) x t, at' _ _ H x t, at' _ _ H x t, at_told (H := H) x t, add_zero]
  exact this

end Sylvanite.Final
