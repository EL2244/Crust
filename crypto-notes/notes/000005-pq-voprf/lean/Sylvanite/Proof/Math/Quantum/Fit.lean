import Sylvanite.Proof.Math.Quantum.ClientTrack
import Sylvanite.Proof.Math.Final.Popriv1
/-! Client simulation for environments that load no bad key, such as honest servers. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Sylvanite.Comp hiding pure
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) (X : S.ClientSim)
  (M : Model Q R) (bad : Bytes → Comp Q R Bool) {α : Type}

/-- The key of a claim is bad. -/
def badClaim (c : Option Raw) : Comp Q R Bool := c.elim (.pure false) fun c => bad c.1

variable {M} in
/-- Whatever the sessions do and whichever starts `test` picks, the start that `claimant` names is not under a
bad key. -/
def Fits (A : Env M Leak α) : Prop :=
  ∀ (St : Type) b f test, Pr (M.run ((S.sessions (St := St) b f).claimant test A >>= fun c =>
    hon (badClaim bad c))) (· = true) = 0

/-- `SimCore` for such environments. -/
def FitCore (ε : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (A : Env M Leak α) qH qL qS qF, EnvBound A qH qL qS qF → Calls A Cli.wShort 0 →
    S.Fits bad A → Close (ε qH qL qS qF) (S.withClients ⊤ A) ((S.simulated X false).withClients ⊤ A)

variable {S X M bad} {ok : (∀ q, R q) → Prop}

theorem FitCore.weaken {ε ε'} (h : S.FitCore X M bad ε) (e : ∀ a b c d, ε a b c d ≤ ε' a b c d) :
    S.FitCore X M bad ε' := fun A _ _ _ _ a b c => (h A _ _ _ _ a b c).mono (e ..)

section fixed
variable {H : ∀ q, R q} (P : Bytes → Prop) {St : Type} {b f} {test}

/-- All keys that were loaded, and the one claimed, are in `P`. -/
def Listed (s : Final.Clients S.CK St × List Bytes × Option Raw) : Prop :=
  s.2.1.length = s.1.keys.length ∧ (∀ pk ∈ s.2.1, P pk) ∧ ∀ c, s.2.2 = some c → P c.1

theorem listed_step (q : Cli (List Bytes)) (hq : ∀ l, q = .load l → ∃ pk r, l = .full pk r ∧ P pk)
    (s) (hs : Listed (S := S) P s) :
    ∀ o ∈ (((S.sessions (St := St) b f).track test q s).eval H).support, Listed (S := S) P o.2 := by
  obtain ⟨s, pks, cl⟩ := s
  obtain ⟨h1, h2, h3⟩ := hs
  rcases q with l | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> intro o <;>
    simp only [track, eval_map, eval_bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨pk, r, rfl, hp⟩ := hq l rfl
    obtain ⟨l, k, -, hk⟩ := (S.sessions b f).fullOnly_keys _ _ o ho
    refine ⟨by simpa [hk] using h1, fun x hx => ?_, h3⟩
    rcases List.mem_append.1 hx with hx | hx
    exacts [h2 x hx, List.mem_singleton.1 hx ▸ hp]
  · rintro ⟨v, hv, o, ho, rfl⟩
    have hk : o.2.keys = s.keys := (S.sessions b f).fullOnly_keys _ _ o ho
    refine ⟨hk ▸ h1, h2, ?_⟩
    cases v
    · exact h3
    rcases e : s.keys[k]? with _ | _ | ck <;> simp [e] at hv
    have : k < pks.length := h1 ▸ (List.getElem?_eq_some_iff.1 e).1
    rintro _ ⟨rfl⟩
    exact h2 _ (by rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem _)
  · rintro ⟨o, ho, rfl⟩
    have hk : o.2.keys = s.keys := (S.sessions b f).fullOnly_keys _ _ o ho
    exact ⟨hk ▸ h1, h2, h3⟩

end fixed

theorem drive_inv' {G σ τ : Type} {RG : G → Type} {g : ∀ q, σ → M.Prog (RG q × σ)}
    (st : ∀ q, τ → PMF (SumR M.RE R q × τ)) (I : σ → Prop)
    (hI : ∀ q s t, I s → ∀ o ∈ ((g q s).run st t).support, I o.1.2) (A : M.Adv G RG α) {s}
    (hs : I s) (t : τ) : ∀ o ∈ ((drive g A s).run st t).support, I o.1.2 := by
  induction A generalizing s t with
  | pure a => intro o ho; cases (PMF.mem_support_pure_iff _ _).1 ho; exact hs
  | sample p k ih =>
    intro o ho
    obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih b hs t o ho
  | query q k ih =>
    intro o ho
    rcases q with q | q
    · obtain ⟨b, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
      exact ih _ hs _ o ho
    · have : (drive g (.query (.inr q) k) s) = g q s >>= fun o => drive g (k o.1) o.2 := rfl
      rw [this, run_bind] at ho
      obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
      exact ih _ (hI _ _ _ hs b hb) _ o ho

/-- Honest servers hand out generated keys only. `S'` has the clients and `S` the servers. -/
theorem fits_asEnv {S' : Scheme Q R Leak} (hM : M.Pointwise ok) (hd : ∀ H, ok H → S.Derives H)
    (hb : ∀ H, ok H → ∀ k, S.Generated H k → Gives H (bad k.2) false)
    (A : M.Adv Srv (Srv.Ans Leak) α) : S'.Fits bad (S.asEnv A) := fun St b f test => by
  refine le_antisymm (hM.pr_le_const fun H hH τ e t => ?_) zero_le
  set P : Bytes → Prop := fun pk => Gives H (bad pk) false
  have inv := drive_inv' (M := M) (τ := τ) (M.at H e t).step
    (g := through S.carry fun q s => hon ((S'.sessions (St := St) b f).track test q s))
    (fun s => S.AllGenerated H s.1.1 ∧ Listed (S := S') P s.2) ?_ A
    (s := (({}, [], 0), ({}, [], none))) ⟨(fun _ h => by cases h), by simp [Listed]⟩ t
  · rw [at_run_bind_hon, claimant, asEnv]
    erw [serve_map (M := M), serve_wrap (M := M), run_map' (M := M.at H e t),
      run_map' (M := M.at H e t), run_map' (M := M.at H e t), at_run]
    simp only [PMF.bind_map, pr_bind_ex]
    refine ex_le_of_le _ fun o ho => (pr_eq_zero ?_).le
    have := (inv o ho).2.2.2
    rcases hc : o.1.2.2.2.2 with _ | c
    · simp [badClaim, hc]
    · simp [badClaim, hc, show (bad c.1).eval H = _ from this c hc]
  rintro q ⟨⟨s, m, n⟩, c⟩ t' ⟨g, l⟩ o
  have load : ∀ {i} {k : S.SK × Bytes}, s.keys[i]? = some (some k) → ∀ c, Listed (S := S') P c →
      ∀ o ∈ (((S'.sessions (St := St) b f).track test (.load (.full k.2 (some (S.ref k.1)))) c).eval H).support,
      Listed (S := S') P o.2 := fun hk c => listed_step P _ (by
    rintro _ ⟨rfl⟩; exact ⟨_, _, rfl, hb H hH _ (g _ (List.mem_of_getElem? hk))⟩) c
  have start := fun k t xs => listed_step (S := S') (b := b) (f := f) (test := test) (H := H) P
    (.start k t xs) (by simp)
  have fin := fun j r => listed_step (S := S') (b := b) (f := f) (test := test) (H := H) P
    (.finish j r) (by simp)
  have hh : ∀ {β} (c : Comp Q R β) t', ∀ o ∈ (Comp.run (σ := τ) (M.at H e t).step (hon (M := M) c) t').support,
      o.1 ∈ (c.eval H).support := fun c t' o ho => by
    rw [at_hon] at ho
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact ha
  rw [through_serve]
  generalize (M.at H e t).step = st at hh ⊢
  cases q <;> simp only [carry]
  case session i t xs shown =>
    split
    swap; · simp; rintro rfl; exact ⟨g, l⟩
    rename_i k hk
    simp only [loadStart, serve_bind, serve_call, bind_assoc', map_def, run_bind,
      PMF.mem_support_bind_iff]
    rintro ⟨a, ha, a', ha', h⟩
    have l' := start _ _ _ _ (load hk _ l _ (hh _ _ a ha)) _ (hh _ _ a' ha')
    obtain ⟨⟨⟨l₁, _ | req⟩, c'⟩, t₁⟩ := a' <;> simp [-Prod.exists] at h
    · subst h; exact ⟨g, l'⟩
    obtain ⟨z, ⟨l₂, _ | resp, t₂, -, h⟩, rfl⟩ := h <;> simp [-Prod.exists] at h
    · subst h; exact ⟨g, l'⟩
    obtain ⟨_, _, _, _, _, _, rfl, hf⟩ := h
    exact ⟨g, fin _ _ _ l' _ (hh _ _ _ hf)⟩
  case start i t xs =>
    split
    swap; · simp; rintro rfl; exact ⟨g, l⟩
    rename_i k hk
    simp only [loadStart, serve_bind, serve_call, bind_assoc', map_def, run_bind,
      PMF.mem_support_bind_iff]
    rintro ⟨a, ha, a', ha', h⟩
    simp at h; subst h
    exact ⟨g, start _ _ _ _ (load hk _ l _ (hh _ _ a ha)) _ (hh _ _ a' ha')⟩
  case finish j r =>
    split
    swap; · simp; rintro rfl; exact ⟨g, l⟩
    simp only [serve_map, serve_call, run_map, PMF.mem_support_map_iff]
    rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨g, fin _ _ _ l _ (hh _ _ a ha)⟩
  all_goals
    simp only [serve_map, serve_alone, run_map, PMF.mem_support_map_iff]
    rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    exact ⟨allGenerated_step (hd H hH) _ _ g _ (hh _ _ a ha), l⟩

/-- Real and simulated clients in the servers' world. -/
theorem real_fit {ε cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN}
    (hM : M.Pointwise ok) (hd : ∀ H, ok H → S.Derives H)
    (hb : ∀ H, ok H → ∀ k, S.Generated H k → Gives H (bad k.2) false) (hs : S.FitCore X M bad ε)
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) {A : M.Adv Srv (Srv.Ans Leak) α}
    (h : SrvBound A qH qK qU qE qF qV qS qN) :
    Close (ε (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV))) qS qS
      (qS + qN)) (S.real A) ((S.simulated X false).real A) := by
  rw [real_asEnv, simulated_asEnv]
  exact hs _ _ _ _ _ (asEnv_bound hC h) (asEnv_short A) (fits_asEnv hM hd hb A)

/-- **POPRIV1** without a term for key soundness. -/
theorem popriv1_fit {ε reply again cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN}
    (hM : M.Pointwise ok) (hd : ∀ H, ok H → S.Derives H)
    (h : ∀ H, ok H → S.HonestLaws X reply again H)
    (hb : ∀ H, ok H → ∀ k, S.Generated H k → Gives H (bad k.2) false) (hs : S.FitCore X M bad ε)
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) {A : M.Adv Pop1 (Pop1.Ans Leak) Bool}
    (hA : Pop1Bound A qH qK qU qE qF qV qS qN) :
    S.popriv1Adv A ≤ 2 * ε
      (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV))) qS qS (qS + qN) := by
  have a := real_fit hM hd hb hs hC (hA.srv false)
  rw [popriv1_simulated hM hd fun H hH => (h H hH).outLaw.imp fun _ a => a.1] at a
  exact (adv_le_of_close (a.trans (real_fit hM hd hb hs hC (hA.srv true)).symm)).trans_eq
    (two_mul _).symm

end Sylvanite.Final.Scheme
