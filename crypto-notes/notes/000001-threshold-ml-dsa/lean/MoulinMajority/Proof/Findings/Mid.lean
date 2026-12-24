import MoulinMajority.Proof.Findings.DrawsHit
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {t : Task G}

theorem move_len {ρ : Task G → Plan} {w : World G} {x : Move G} {y : x.Reply × World G} (h : Moves ρ w x y)
    (hx : ∀ j t', x ≠ .start j t') : y.2.runs.length = w.runs.length := by
  cases x with
  | look => obtain ⟨μ, rfl⟩ := h; rfl
  | online x => obtain ⟨μ, rfl⟩ := h; rfl
  | start j t' => exact absurd rfl (hx j t')
  | abort c' =>
    obtain ⟨μ, rfl⟩ := h
    rw [answer_stop]
    rcases e : w.runs[c']? with _ | a
    · rfl
    · exact List.length_set ..
  | reply c' r p =>
    rcases e : w.hears c' r p with _ | x | q
    · obtain ⟨μ, rfl⟩ := h; exact congrArg (fun y => y.2.runs.length) (answer_reply_none ρ μ w e)
    · obtain ⟨a, ha⟩ := hears_inl e
      obtain ⟨μ, rfl⟩ := h
      rw [answer_reply_word ρ μ w ha e]
      exact List.length_set ..
    · obtain ⟨a, ha, -⟩ := hears_inr.1 e
      obtain ⟨μ, w₁, v, h1, -, -, -, -, rfl⟩ := reply_goes h ha e
      obtain ⟨b, hb⟩ := settle_runs (w := w₁) μ c' (heard a r p v) q
      rw [hb, List.length_set, h1]

theorem start_len {ρ : Task G → Plan} {w : World G} {j : Party G} {t' : Task G} {y : Response G × World G}
    (h : Moves ρ w (.start j t') y) (ht : ¬ t'.Ok) : y.2.runs.length = w.runs.length := by
  rcases start_cases h with ⟨hs, -⟩ | rfl
  · exact absurd hs.1 ht
  · rfl

theorem gather_keeps (v : View G) (opens : Bool) (x : Party G → Coordinator G (Response G)) (m : CoordRuns G) (z : St U)
    (hx : ∀ j ∈ t.parties \ G.corrupt, ∀ m₁ z₁, Gives μ (x j) m₁ z₁ fun _ m₂ z₂ => m₂ = m₁ ∧ z₂.1.runs.length = z₁.1.runs.length) :
    Gives μ (gather t v opens x) m z fun _ m' _ => ∀ c ∈ m'.prep, c ∈ m.prep := by
  unfold gather
  refine Gives.bind ((Gives.each (f := fun j => if j ∈ t.parties \ G.corrupt then visit (x j) else Pure.pure (.quiet, 0))
    (fun m' _ => ∀ c ∈ m'.prep, c ∈ m.prep) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun j m₁ z₁ hI _ => ?_) (fun c h => h) (fun _ => trivial)).mono fun y m₁ z₁ h₁ =>
      Gives.bind (Gives.hear fun a z₂ _ => Gives.bind (Gives.modify (Gives.pure fun c hc => h₁.1 c hc))))
  split_ifs with hj
  · refine Gives.visit fun z₂ n e₂ => (hx j hj m₁ z₂).mono fun w m₂ z₃ ⟨hm, hl⟩ z₄ n' e₄ => ⟨?_, trivial, fun _ _ =>
      ⟨fun _ => trivial, fun _ _ => trivial⟩⟩
    intro c hc
    simp only [List.mem_append, List.Ico.mem] at hc
    rcases hc with hc | ⟨h1, h2⟩
    · rw [hm] at hc; exact hI c hc
    · rw [hl, e₂] at h2; omega
  · exact Gives.pure ⟨hI, trivial, fun _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩⟩

theorem start_run {ρ : Task G → Plan} {w : World G} {j : Party G} {t' : Task G} {y : Response G × World G}
    (h : Moves ρ w (.start j t') y) : y.2 = w ∨ ∃ a : PrepRun G, y.2.runs = w.runs ++ [a] ∧ a.party = j := by
  rcases start_cases h with ⟨-, rfl⟩ | rfl
  · exact .inr ⟨_, rfl, rfl⟩
  · exact .inl rfl

section keeps
variable (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
include hG hρ

theorem move_keeps {x : Move G} (hx : ∀ j t', x ≠ .start j t') (m : CoordRuns G) (z : St U) :
    Gives μ (move x) m z fun _ m' z' => m' = m ∧ z'.1.runs.length = z.1.runs.length :=
  Gives.move fun _ hr => ⟨rfl, move_len (moves_of hG hρ hr) hx⟩

theorem hand_keeps (ht : ¬ t.Ok) (h : RoundLog G) (v : View G) (c : Party G → ℕ) (j : Party G) (m : CoordRuns G) (z : St U) :
    Gives μ (h.hand t v c j) m z fun _ m' z' => m' = m ∧ z'.1.runs.length = z.1.runs.length := by
  unfold RoundLog.hand
  split_ifs
  · exact Gives.move fun _ hr => ⟨rfl, start_len (moves_of hG hρ hr) ht⟩
  · exact move_keeps hG hρ (fun _ _ e => by cases e) m z

theorem ending_keeps (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G) (z : St U) :
    Gives μ (h.discloseAndReplay t c) m z fun _ m' _ => ∀ c' ∈ m'.prep, c' ∈ m.prep := by
  unfold RoundLog.discloseAndReplay
  refine Gives.bind ((gather_keeps _ _ _ m z fun j _ m₁ z₁ => move_keeps hG hρ (fun _ _ e => by cases e) m₁ z₁).mono fun y m₁ z₁ h₁ => ?_)
  obtain ⟨_, w, _⟩ := y
  dsimp only
  split_ifs <;> exact Gives.pure h₁

theorem early_keeps (ht : ¬ t.Ok) (key : KeyInfo) : ∀ (p : PreCommit G (PrepResult G)) (h : RoundLog G) (v : View G) (c : Party G → ℕ)
    (m : CoordRuns G) (z : St U), Gives μ (coordBeforeCommit t key p h v c) m z fun _ m' _ => ∀ c' ∈ m'.prep, c' ∈ m.prep := by
  intro p
  induction p with
  | ask x k => exact x.elim
  | done κ => intro h v c m z; exact Gives.pure fun c' hc => hc
  | fail => intro h v c m z; exact Gives.map (ending_keeps hG hρ h c m z)
  | send s k ih =>
    intro h v c m z
    rw [early_fly_eq]
    refine Gives.bind ((gather_keeps _ _ _ m z fun j _ m₁ z₁ => hand_keeps hG hρ ht h v c j m₁ z₁).mono
      fun y m₁ z₁ h₁ => ?_)
    dsimp only
    generalize (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) = c'
    by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
    · rw [if_pos hs]; exact Gives.pure h₁
    · rw [if_neg hs]
      refine Gives.bind (bound_rule fun h₂ _ => Gives.bind (further_rule fun r z₂ _ _ _ => ?_))
      split_ifs
      · exact Gives.pure h₁
      · exact Gives.map ((ending_keeps hG hρ _ _ m₁ z₂).mono fun _ m₃ _ h₃ c'' hc => h₁ c'' (h₃ c'' hc))
      · exact (ih _ _ _ _ _ m₁ z₂).mono fun _ m₃ _ h₃ c'' hc => h₁ c'' (h₃ c'' hc)

theorem gather_starts (m : CoordRuns G) (z : St U) (hz : z.1.Sane Task.plan) :
    Gives μ (gather t {} true fun j => move (.start j t)) m z fun y m' _ =>
      ∀ c' ∈ m'.prep, c' ∈ m.prep ∨ ∃ j ∈ t.parties \ G.corrupt, c' = (y.2.2 j).1 := by
  unfold gather
  let I : CoordRuns G → St U → Prop := fun m' z' => z'.1.Sane Task.plan ∧
    ∀ c' ∈ m'.prep, c' ∈ m.prep ∨ ∃ a, z'.1.runs[c']? = some a ∧ a.party ∈ t.parties \ G.corrupt
  let Pre : Fin G.n → CoordRuns G → St U → Prop := fun j m' z' =>
    ∀ c' ∈ m'.prep, c' ∉ m.prep → ∀ a, z'.1.runs[c']? = some a → a.party ≠ j
  let Post : Fin G.n → Response G × ℕ × ℕ → CoordRuns G → St U → Prop := fun j y m' z' => j ∈ t.parties \ G.corrupt →
    ∀ c' ∈ m'.prep, c' ∉ m.prep → ∀ a, z'.1.runs[c']? = some a → a.party = j → c' = y.2.1
  refine Gives.bind ((Gives.each (f := fun j => if j ∈ t.parties \ G.corrupt then visit (move (.start j t)) else Pure.pure (.quiet, 0))
    I Pre Post (fun j m₁ z₁ hI hP => ?_) ⟨hz, fun c h => .inl h⟩ (fun j c h hn => absurd h (by
      intro h'; exact hn h'))).mono fun y m₁ z₁ h₁ =>
      Gives.bind (Gives.hear fun a z₂ hf => Gives.bind (Gives.modify (Gives.pure ?_))))
  · split_ifs with hj
    · refine Gives.visit fun z₂ n e₂ => Gives.move fun r hr z₄ n' e₄ => ?_
      have hmv := moves_of hG hρ hr
      have hz₂ : z₂.1.Sane Task.plan := e₂ ▸ hI.1
      have hz₄ : z₄.1.Sane Task.plan := e₄ ▸ sane_steady hG hρ _ z₂ hz₂ r hr
      have old : ∀ c' < z₁.1.runs.length, z₄.1.runs[c']? = z₁.1.runs[c']? := by
        intro c' hc'
        rw [e₄, ← e₂]
        rcases start_run hmv with e | ⟨a, e, -⟩
        · dsimp only at e; rw [e]
        · dsimp only at e; rw [e, List.getElem?_append_left (by rw [e₂]; exact hc')]
      have new : ∀ c' ∈ List.Ico z₁.1.runs.length r.2.1.runs.length, c' = z₁.1.runs.length ∧
          ∃ a, z₄.1.runs[c']? = some a ∧ a.party = j := by
        intro c' hc'
        rw [List.Ico.mem] at hc'
        rcases start_run hmv with e | ⟨a, e, ha⟩
        · dsimp only at e; rw [e, e₂] at hc'; omega
        · dsimp only at e
          have hl : r.2.1.runs.length = z₁.1.runs.length + 1 := by rw [e, List.length_append, e₂]; rfl
          have hc : c' = z₁.1.runs.length := by omega
          refine ⟨hc, a, ?_, ha⟩
          rw [e₄, e, hc, ← e₂, List.getElem?_append_right le_rfl]
          simp
      have was : ∀ c' ∈ m₁.prep, c' ∉ m.prep → ∃ a', z₁.1.runs[c']? = some a' ∧ a'.party ∈ t.parties \ G.corrupt ∧
          z₄.1.runs[c']? = some a' := by
        intro c' hc hn
        obtain ⟨a', ha', hs⟩ := (hI.2 c' hc).resolve_left hn
        exact ⟨a', ha', hs, by rw [old c' (List.getElem?_eq_some_iff.1 ha').1, ha']⟩
      refine ⟨⟨hz₄, fun c' hc => ?_⟩, fun _ c' hc hn a ha hs => ?_, fun j' hj' => ⟨fun hP' c' hc hn a ha => ?_,
        fun y' hQ hj'' c' hc hn a ha hs => ?_⟩⟩
      · rcases List.mem_append.1 hc with hc | hc
        · by_cases hn : c' ∈ m.prep
          · exact .inl hn
          · obtain ⟨a', -, hs, h4⟩ := was c' hc hn
            exact .inr ⟨a', h4, hs⟩
        · obtain ⟨-, a', h4, hs⟩ := new c' hc
          exact .inr ⟨a', h4, hs ▸ hj⟩
      · rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨a', h1, -, h4⟩ := was c' hc hn
          rw [h4] at ha; have e5 := Option.some_injective _ ha; subst e5
          exact absurd hs (hP c' hc hn a' h1)
        · exact (new c' hc).1
      · rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨a', h1, -, h4⟩ := was c' hc hn
          rw [h4] at ha; have e5 := Option.some_injective _ ha; subst e5
          exact hP' c' hc hn a' h1
        · obtain ⟨-, a', h4, hs⟩ := new c' hc
          rw [h4] at ha; have e5 := Option.some_injective _ ha; subst e5
          rw [hs]; exact fun e => hj' e.symm
      · rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨a', h1, -, h4⟩ := was c' hc hn
          rw [h4] at ha; have e5 := Option.some_injective _ ha; subst e5
          exact hQ hj'' c' hc hn a' h1 hs
        · obtain ⟨-, a', h4, hs'⟩ := new c' hc
          rw [h4] at ha; have e5 := Option.some_injective _ ha; subst e5
          exact absurd (hs'.symm.trans hs) (fun e => hj' e.symm)
    · exact Gives.pure ⟨hI, fun h => absurd h hj, fun j' _ => ⟨id, fun _ => id⟩⟩
  · intro c' hc
    by_cases hn : c' ∈ m.prep
    · exact .inl hn
    · obtain ⟨a, ha, hs⟩ := (h₁.1.2 c' hc).resolve_left hn
      exact .inr ⟨a.party, hs, h₁.2 a.party hs c' hc hn a ha rfl⟩

theorem hand_numbers (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G) (z : St U) (hz : z.1.Sane Task.plan) :
    Gives μ (gather t h.last (h.rounds.length = 0) (h.hand t h.last c)) m z fun y m' _ =>
      ∀ c' ∈ m'.prep, c' ∈ m.prep ∨ (h.rounds.length = 0 ∧ ∃ j ∈ t.parties \ G.corrupt, c' = (y.2.2 j).1) := by
  by_cases h0 : h.rounds.length = 0
  · have hh : h.hand t h.last c = fun j => move (.start j t) := by funext j; simp [RoundLog.hand, h0]
    have hv : h.last = {} := by simp [RoundLog.last, List.length_eq_zero_iff.1 h0]
    rw [hh, hv, show decide (h.rounds.length = 0) = true by simp [h0]]
    exact (gather_starts hG hρ m z hz).mono fun y m' _ hy c' hc => (hy c' hc).imp_right fun e => ⟨h0, e⟩
  · have hh : h.hand t h.last c = fun j => move (.reply (c j) h.last.broadcast (h.last.priv j)) := by funext j; simp [RoundLog.hand, h0]
    rw [hh]
    exact (gather_keeps _ _ _ m z fun j _ m₁ z₁ => move_keeps hG hρ (fun _ _ e => by cases e) m₁ z₁).mono
      fun y m' _ hy c' hc => .inl (hy c' hc)
end keeps

theorem quietHit_of' (planned : Planned) : ∀ (G : Setup) (U : Above G) (μ : Mode G (Laws U)) (t : Task G) (m : CoordRuns G)
    (z : St U), G.Ok → z.1.Sane Task.plan → ¬ t.Ok → (∀ c ∈ m.prep, c < z.1.runs.length) → ∀ (key : KeyInfo) (i : Party G),
    Gives μ (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z fun _ m' z' => ¬ OwnHit z.1.runs.length m' z'.1 := by
  intro G U μ t m z hG _ ht hm key i
  refine (early_keeps hG (planned G hG) ht key _ _ _ _ m z).mono fun _ m' z' h hown => ?_
  obtain ⟨c, hc, hn, -⟩ := hown
  exact absurd (hm c (h c hc)) (by omega)

abbrev Rid0 (h : RoundLog G) : Prop := h.rounds[0]?.elim True (fun y => y.2.broadcast.sid = ({} : Broadcast G).sid)

theorem further_rid {h : RoundLog G} {key : KeyInfo} {v : View G} {c : Party G → ℕ} {b : Party G → Message G} {n : ℕ} {m : CoordRuns G} {z : St U}
    {Q : Broadcast G → CoordRuns G → St U → Prop}
    (hQ : ∀ r z', z'.1 = z.1 → (n = 0 → r.nonces = (fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0) ∧
      r.sid = ({} : Broadcast G).sid) → Q r m z') :
    Gives μ (h.further t key v c b n) m z Q := by
  rcases n with _ | n
  · unfold RoundLog.further
    rw [if_neg (by omega), if_neg (by omega)]
    exact hQ _ z rfl fun _ => ⟨rfl, rfl⟩
  · exact further_rule fun r z' e _ _ => hQ r z' e nofun

theorem mid_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hb : t.Batch) (key : KeyInfo) (i : Party G) (n₀ : ℕ)
    (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G) (z : St U), z.1.Sane Task.plan →
    h.rounds.length ≤ 2 → p = (t.plan.party t i).after h.gots →
    (h.rounds = [] ∧ (∀ c' ∈ m.prep, c' < n₀) ∨ Tied t h c m z.1 ∧ Rid0 h ∧ OwnAll t n₀ c m) →
    Gives μ (earlyTo t key 2 p h h.last c) m z fun y m' z' => (∀ f, y = .inl f → f.Nonempty) ∧
      ∀ p' h' v' c', y = .inr (p', h', v', c') → Tied t h' c' m' z'.1 ∧ h'.rounds.length = 2 ∧ v' = h'.last ∧
        p' = (t.plan.party t i).after h'.gots ∧ Rid0 h' ∧ OwnAll t n₀ c' m' := by
  have short (h : RoundLog G) (hl : h.rounds.length ≤ 2) : ∃ s k, (t.plan.party t i).after h.gots = .send s k := by
    obtain ⟨s, k, e, -⟩ := member_short (P := t.plan) (t := t) (i := i) (γ := h.gots) (by simpa [RoundLog.gots] using hl)
    exact ⟨s, k, e⟩
  induction p with
  | ask x k => exact x.elim
  | done κ =>
    intro h c m z _ hl e _
    obtain ⟨s, k, hσ⟩ := short h hl
    cases e.trans hσ
  | fail =>
    intro h c m z _ hl e _
    obtain ⟨s, k, hσ⟩ := short h hl
    cases e.trans hσ
  | send s k ih =>
    intro h c m z hz hl e inv
    by_cases h2 : h.rounds.length = 2
    · unfold earlyTo; rw [if_pos h2]
      refine Gives.pure ⟨fun f hf => (by cases hf), fun p' h' v' c' hy => ?_⟩
      cases hy
      obtain ⟨tied, r0, own⟩ := inv.resolve_left fun hc => by simp [hc.1] at h2
      exact ⟨tied, h2, rfl, e, r0, own⟩
    unfold earlyTo; rw [if_neg h2]
    have tied0 : h.rounds = [] ∨ Tied t h c m z.1 := inv.imp (·.1) (·.1)
    refine Gives.bind (((hand_rule hG hρ hb hz tied0 ⟨s, k, e.symm⟩).and (hand_numbers hG hρ h c m z hz)).both
      (sane_steady hG hρ) hz fun y m₁ z₁ hz₁ hh => ?_)
    obtain ⟨⟨le, h1, h2'⟩, hnum⟩ := hh
    have hown : OwnAll t n₀ (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) m₁ := by
      intro c'' hc hn
      rcases hnum c'' hc with hm | ⟨h0, j, hj, ej⟩
      · rcases inv with ⟨e0, hlt⟩ | ⟨tied, _, own⟩
        · exact absurd (hlt c'' hm) (by omega)
        · obtain ⟨j, hj, ej⟩ := own c'' hm hn
          have h0 : ¬ h.rounds.length = 0 := fun h0 => tied.some (List.length_eq_zero_iff.1 h0)
          exact ⟨j, hj, by rw [if_neg h0]; exact ej⟩
      · exact ⟨j, hj, by rw [if_pos h0]; exact ej⟩
    have r0h : h.rounds ≠ [] → Rid0 h := fun hne => (inv.resolve_left fun hc => hne hc.1).2.1
    dsimp only at h2' ⊢
    generalize (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) = c' at h2' hown ⊢
    by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
    · rw [if_pos hs]; exact Gives.pure ⟨fun f hf => (by cases hf; exact hs), fun _ _ _ _ hy => (by cases hy)⟩
    rw [if_neg hs]
    refine Gives.bind (bound_rule fun h₁ e₁ => Gives.bind (further_rid fun r z₂ e₂ nn => ?_))
    have ef : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).rounds =
        h.rounds ++ [(bodies y.2.1, h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)] := by rw [RoundLog.push, e₁]
    have tied' := h2' hs _ _ ef (reply_formed e₁ _ _ _ (by omega)) fun h0 => by rw [reply_r]; exact (nn h0).1
    obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
    have g5 : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).gots.dropLast = h.gots := by simp [RoundLog.gots, ef]
    have hz₂ : z₂.1.Sane Task.plan := by rw [e₂]; exact hz₁
    rw [← e₂] at tied'
    have r0' : Rid0 (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)) := by
      unfold Rid0
      rw [ef]
      by_cases h0 : h.rounds = []
      · have := (nn (by simp [h0])).2
        simp only [h0, List.nil_append, List.getElem?_cons_zero, Option.elim, reply_r]
        exact this
      · obtain ⟨y0, hy0⟩ : ∃ y0, h.rounds[0]? = some y0 := ⟨_, List.getElem?_eq_getElem (List.length_pos_of_ne_nil h0)⟩
        have := r0h h0
        unfold Rid0 at this
        rw [List.getElem?_append_left (List.length_pos_of_ne_nil h0), hy0] at *
        exact this
    rw [if_neg (by omega), if_neg (by omega)]
    have := ih _ _ _ c' m₁ z₂ hz₂ (by rw [ef, List.length_append]; simp; omega)
      (by rw [g3, g1, g5, PartySteps.after_append, ← e]; exact (PartySteps.after_nil _).symm) (.inr ⟨tied', r0', hown⟩)
    rw [g4] at this
    exact this

theorem midTied_of : ∀ (G : Setup) (U : Above G) (μ : Mode G (Laws U)) (t : Task G) (m : CoordRuns G)
    (z : St U), G.Ok → Fitting (G := G) Task.plan → t.Batch → z.1.Sane Task.plan → (∀ c ∈ m.prep, c < z.1.runs.length) →
    ∀ (key : KeyInfo) (i : Party G),
    Gives μ (earlyTo t key 2 (t.plan.party t i) {} {} 0) m z fun y m' z' =>
      (∀ f, y = .inl f → f.Nonempty) ∧
      ∀ p h v c, y = .inr (p, h, v, c) → Tied t h c m' z'.1 ∧ h.rounds.length = 2 ∧ v = h.last ∧
        p = (t.plan.party t i).after h.gots ∧ h.rounds[0]?.elim True (fun y => y.2.broadcast.sid = ({} : Broadcast G).sid) ∧
        OwnAll t z.1.runs.length c m' := by
  intro G U μ t m z hG hρ hb hz hm key i
  exact mid_rule hG hρ hb key i z.1.runs.length _ {} 0 m z hz (by simp) (PartySteps.after_nil _).symm (.inl ⟨rfl, hm⟩)

theorem midTied : MidTied := midTied_of

theorem quietHit (planned : Planned) : QuietHit := quietHit_of' planned

end MoulinMajority.Find
