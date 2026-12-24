import QuorumLock.Proof.Hiding.StepVote
/-! # The coupling of the two games -/
open Finset
open scoped BigOperators ENNReal
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params} {c : Coins P} {seed : P.Honest → P.Seed} {ts : TreeState P} {ist : IdealState P}
  {D : P.Input → Option (P.Salt × P.Payload)} {U : P.Label → Bool} {log : List P.LockInput}

theorem read_pos (h : Coupled c seed ts ist D U log) {s i g p sa u ψ} (k : P.Kind) (hψ : ts.ψ s = some ψ)
    (hv : ts.voted s i = some (g, p, sa, u)) (hm : ts.mz s i k = false) :
    ∃ D' U', Coupled c seed (ts.mark s i k) ist D' U' log ∧ ∀ K : P.Salt × P.Payload → TableTree P,
      stopped c.T (fun l _ π => π (c.e l)) (.ask (rdK (cellOf c.φ c.H ψ s g sa i k) (s, i, some k) (permK p k) (u k)) K) D U =
        stopped c.T (fun l _ π => π (c.e l))
          (K (if u k then permK p k (c.e (s, i, some k)) else c.T (.inr (cellOf c.φ c.H ψ s g sa i k)))) D' U' := by
  by_cases hu : u k = true
  · have h1 := h.mzF s i g p sa u ψ _ hψ hv hu hm
    refine ⟨_, _, h.plant hψ hv hu log fun _ hq => hq, fun K => ?_⟩
    simp only [hu, rdK, if_true, stopped, if_pos h1]
  · have hn : ∀ s' i' g' p' sa' u' ψ' k', ts.ψ s' = some ψ' → ts.voted s' i' = some (g', p', sa', u') → u' k' = true →
        cellOf c.φ c.H ψ' s' g' sa' i' k' ≠ cellOf c.φ c.H ψ s g sa i k := by
      intro s' i' g' p' sa' u' ψ' k' _ h2 h3 e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_vote hv h2 e
      exact hu h3
    refine ⟨_, U, (h.plain (cellOf c.φ c.H ψ s g sa i k) log (fun _ hq => hq)
        (Or.inr ⟨i.2, by show ts.voted s i ≠ none; rw [hv]; simp⟩)
        fun s' i' g' p' sa' u' ψ' k' h1 h2 h3 _ => hn s' i' g' p' sa' u' ψ' k' h1 h2 h3).mark hv
        fun h' => absurd h' hu, fun K => ?_⟩
    have hu' : u k = false := by simpa using hu
    simp only [hu', rdK, Bool.false_eq_true, if_false, stopped, h.getT _ hn]

theorem ideal_lock (st : IdealState P) {s i ψ} (g : P.Msg) (p : P.Payload) (hψ : st.2.ψ s = some ψ) (hv : st.2.voted s i = none) :
    idealStep c st (.lock s i g p) =
      ({ vote := some ⟨(c.e (s, i, none)).1, fun b => P.combined ψ (c.φ s) (c.H (s, g)) (P.x i.1) b,
          if drawn c.H (st.2.votes s) s i g (.inr (.inl ())) then (c.e (s, i, some (.inr (.inl ())))).2
          else (c.T (.inr (cellOf c.φ c.H ψ s g (c.e (s, i, none)).1 i (.inr (.inl ()))))).2,
          if drawn c.H (st.2.votes s) s i g (.inr (.inr ())) then (c.e (s, i, some (.inr (.inr ())))).2
          else (leakOf (Function.update (st.1 s) i (some (g, p))) g i).getD 0 +
            (c.T (.inr (cellOf c.φ c.H ψ s g (c.e (s, i, none)).1 i (.inr (.inr ()))))).2⟩ },
        istVote c st s i g p) := by
  have hok : st.2.Accepts s i := ⟨by rw [hψ]; simp, hv⟩
  simp only [idealStep, if_pos hok, Coins.step, hψ, hv]
  rfl

theorem ideal_lock_no (st : IdealState P) {s i} (g : P.Msg) (p : P.Payload) (h : ¬ st.2.Accepts s i) :
    idealStep c st (.lock s i g p) = ({}, st) := by
  simp only [idealStep, if_neg h]

theorem step_lock (h : Coupled c seed ts ist D U log) (s : P.Slot) (i : P.Honest) (g : P.Msg) (p : P.Payload)
    (hP : ¬ EarlyHit c ist log (.lock s i g p)) (hS : ¬ SpanHit c ist log (.lock s i g p))
    (k : Answer P → Alg (Query P) (Answer P) Bool) :
    ∃ ts' D' U', stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed (.ask (.lock s i g p) k) ts) D U =
      stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed (k (idealStep c ist (.lock s i g p)).1) ts') D' U' ∧
      Coupled c seed ts' (idealStep c ist (.lock s i g p)).2 D' U' (logAdd (.lock s i g p) log) := by
  cases hp : ts.ψ s with
  | none =>
    rw [ideal_lock_no ist g p fun ho => ho.1 (h.ψ ▸ hp)]
    exact ⟨ts, D, U, by simp only [realTree, hp], h⟩
  | some ψ =>
    cases ht : ts.voted s i with
    | some x =>
      rw [ideal_lock_no ist g p fun ho => by have := h.voted s i; rw [ht, ho.2] at this; cases this]
      exact ⟨ts, D, U, by simp only [realTree, hp, ht], h⟩
    | none =>
      have hv2 : ist.2.voted s i = none := by rw [← h.voted s i, ht]; rfl
      rw [ideal_lock ist g p (h.ψ ▸ hp) hv2]
      have h0 : D (.inl (s, seed i, i.1, g, p)) = none ∧ U (s, i, none) = false := by
        refine ⟨?_, h.unused _ _ _ ht⟩
        by_contra hD
        obtain ⟨sa, u, hx⟩ := h.sSeed s i g p hD
        rw [ht] at hx; cases hx
      have h1 := h.vote hp ht hP hS
      have hv1 : (tsVote c ts s i g p).voted s i = some (g, p, (c.e (s, i, none)).1, drawn c.H (ts.votes s) s i g) := by
        rw [tsVote_vt, if_pos ⟨rfl, rfl⟩]
      obtain ⟨D2, U2, h2, e2⟩ := read_pos h1 (.inr (.inl ())) hp hv1 (by simp [tsVote])
      obtain ⟨D3, U3, h3, e3⟩ := read_pos h2 (.inr (.inr ())) hp hv1 (by simp [mark_mz, tsVote])
      have ets : ((tsVote c ts s i g p).mark s i (.inr (.inl ()))).mark s i (.inr (.inr ())) =
          { ts with voted := Function.update ts.voted s (Function.update (ts.voted s) i
                      (some (g, p, (c.e (s, i, none)).1, drawn c.H (ts.votes s) s i g))),
                    mz := Function.update ts.mz s (Function.update (ts.mz s) i mzVote) } := by
        simp only [TreeState.mark, tsVote, Function.update_self, Function.update_idem]
        congr 3
        funext kk
        rcases kk with j | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [mzVote]
      refine ⟨_, D3, U3, ?_, ets ▸ h3⟩
      simp only [realTree, hp, ht, stopped, if_pos h0]
      refine (e2 _).trans ((e3 _).trans ?_)
      rw [← h.votes s]
      congr 6
      · split_ifs <;> rfl
      · split_ifs with hd
        · simp [permK, shiftP]
        · have hdet : Determined c.H (Function.update (ts.votes s) i (some g)) s g (.inr (.inr ())) := by
            simpa [drawn] using hd
          have hf := h1.full s g ⟨i, by simp [TreeState.votes, hv1]⟩ (by
            rw [tsVote_vs]
            rcases hdet with ⟨j, -, e⟩ | hdet
            · cases e
            · exact hdet)
          have hF : Full (Function.update (ist.1 s) i (some (g, p))) g := by
            have := (h1.full_of_key s g).2 hf
            simpa [istVote] using this
          simp [leakOf, hF]

theorem couple_run (c : Coins P) (seed : P.Honest → P.Seed) :
    ∀ (B : Alg (Query P) (Answer P) Bool) (ts : TreeState P) (ist : IdealState P) (D : P.Input → Option (P.Salt × P.Payload))
      (U : P.Label → Bool) (log : List P.LockInput), Coupled c seed ts ist D U log → ¬ occurs c (AnyHit c seed) B ist log →
      stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed B ts) D U = .inl (runWith (idealStep c) B ist)
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .ask q k, ts, ist, D, U, log, h, hb => by
    simp only [occurs, AnyHit, not_or] at hb
    obtain ⟨⟨h1, h2, h3, h4⟩, hb⟩ := hb
    have key : ∃ ts' D' U', stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed (.ask q k) ts) D U =
        stopped c.T (fun l _ π => π (c.e l)) (realTree c.φ c.H seed (k (idealStep c ist q).1) ts') D' U' ∧
        Coupled c seed ts' (idealStep c ist q).2 D' U' (logAdd q log) := by
      cases q with
      | saltHash q => exact ⟨_, _, _, step_hs h q h1 k⟩
      | lockHash q => exact step_hl h q h2 k
      | multHash s g => exact ⟨ts, D, U, by rw [(step_he h s g k).1], (step_he h s g k).2⟩
      | deal s ψ => obtain ⟨ts', e, h'⟩ := step_mat h s ψ k; exact ⟨ts', D, U, by rw [e], h'⟩
      | lock s i g p => exact step_lock h s i g p h3 h4 k
      | tag s i j => exact step_tag h s i j k
    obtain ⟨ts', D', U', e, h'⟩ := key
    rw [e]
    exact couple_run c seed _ ts' _ D' U' _ h' hb

theorem couple : Couple := by
  intro P B φ H seed
  have real : ∀ T : P.Input → P.Salt × P.Payload, (realTree φ H seed B {}).run (fun q => T (readAt q)) =
      runWith (World.step ⟨φ, H, T, seed⟩) B {} := fun T =>
    realTree_run φ H seed T B {} {} ⟨rfl, fun _ _ => ⟨rfl, fun _ _ _ _ h => by cases h⟩⟩
  have cp : ∀ T e, ¬ occurs ⟨φ, H, T, e⟩ (AnyHit ⟨φ, H, T, e⟩ seed) B IdealState.init [] →
      stopped T (fun l _ π => π (e l)) (realTree φ H seed B {}) (fun _ => none) (fun _ => false) =
        .inl (runWith (idealStep ⟨φ, H, T, e⟩) B IdealState.init) := fun T e hb =>
    couple_run ⟨φ, H, T, e⟩ seed B {} _ _ _ [] (Coupled.init _ _) hb
  constructor
  · refine le_trans (Ex_mono _ fun T => ?_) ((stopped_planted (realTree φ H seed B {}) (fun _ => none) (fun _ => false)
      (fun r => ind (r ≠ .inl false))).trans_le (Ex_mono _ fun T => Ex_mono _ fun e => ?_))
    · refine ind_mono fun hr hab => ?_
      rw [← real T, stopped_real T _ _ _ _ (fun _ _ h => by cases h) hab] at hr
      cases hr
    · refine ind_le_add fun hr => ?_
      by_cases hb : occurs ⟨φ, H, T, e⟩ (AnyHit ⟨φ, H, T, e⟩ seed) B IdealState.init []
      · exact Or.inr hb
      · rw [cp T e hb] at hr
        exact Or.inl (by simpa using hr)
  · have e1 := stopped_planted (realTree φ H seed B {}) (fun _ => none) (fun _ => false) (fun r => ind (r = .inl true))
    calc _ ≤ Ex (unif (P.Input → P.Salt × P.Payload)) fun T => Ex (unif (P.Label → P.Salt × P.Payload)) fun e =>
          ind (stopped T (fun l _ π => π (e l)) (realTree φ H seed B {}) (fun _ => none) (fun _ => false) = .inl true) +
            ind (occurs ⟨φ, H, T, e⟩ (AnyHit ⟨φ, H, T, e⟩ seed) B IdealState.init []) := by
          refine Ex_mono _ fun T => Ex_mono _ fun e => ind_le_add fun hr => ?_
          by_cases hb : occurs ⟨φ, H, T, e⟩ (AnyHit ⟨φ, H, T, e⟩ seed) B IdealState.init []
          · exact Or.inr hb
          · exact Or.inl (by rw [cp T e hb, hr])
      _ ≤ _ := by
          simp only [Ex_add]
          refine add_le_add (e1.symm.trans_le (Ex_mono _ fun T => ind_mono fun hab => ?_)) le_rfl
          rw [← real T]
          exact stopped_real T _ _ _ _ (fun _ _ h => by cases h) hab

end QuorumLock
