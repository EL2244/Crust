import SeedEngine.Proof.Game.MidPlain
import SeedEngine.Proof.Game.MidTestRare
/-! The test of Verdict. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

/-- The test of the simulator. -/
def Lets (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (i : G.H) (h : Past G) (T : G.Track) (y : G.Ver) : Prop :=
  h.v.len = h.P.last ∧ (∀ p, h.P.target p = some i → (h.L.got p).isSome) ∧ Others h.P.preparers i (m.1.told h.v.now) ∧
    T.Sound (M h.P) h.P (m.1.table h.P) h.v (m.1.sums h.P T h.v) ∧
    ∀ c ∈ X.rings h.P, y c + h.P.offsetTo T (m.1.table h.P) (pointsF m.2.1.F) h.v i c - m.1.toward h.P h.v i i c = 0

/-- The test of the party. -/
def Takes (X : G.Profile) (m : Mid G) (i : G.H) (h : Past G) (y : G.Ver) (u : G.Table) : Prop :=
  h.v.len = h.P.last ∧ (∀ p, h.P.target p = some i → (h.L.got p).isSome) ∧
    ∀ c ∈ X.rings h.P, y c + h.L.toward X (tbl m u h.P) i i c = 0

/-- The state after a failure. -/
def failMid (m : Mid G) (i : G.H) (n : ℕ) : Mid G :=
  ({ m.1 with runs := put m.1.runs i n .over }, { m.2.1 with F := { m.2.1.F with stand := put m.2.1.F.stand i n .over } }, m.2.2)

/-- The state of a run that has ended. -/
def endedRun (rid : G.Dg) : G.Stand → G.Run
  | .passed out => .passed rid out
  | _ => .stopped

/-- A run is live with its history, or the call does nothing. -/
theorem live_or (hs : Inv X M m Γ none) (i : G.H) (n : ℕ) :
    (∃ h B T, Γ.hist i n = some h ∧ m.1.runs i n = .live (copy h.L) ∧ m.2.1.F.records h.rid = some B ∧
      m.1.tracks h.rid = some T) ∨ ∀ c, m.1.runs i n ≠ .live c := by
  cases e : m.1.runs i n with
  | live c =>
    cases hh : Γ.hist i n with
    | none => rw [(hs.idle i n hh).1] at e; cases e
    | some h =>
      obtain ⟨B, T, hB, hT, r⟩ := hs.run i n h hh
      have := r.state
      rw [e] at this
      exact .inl ⟨h, B, T, rfl, by rw [this.1], hB, hT⟩
  | _ => exact .inr fun _ => by simp

theorem right_idle (hn : ∀ c, m.1.runs i n ≠ .live c) (y : G.Ver) : mid X M true (.verdict i n y) m = .pure ((), m) := by
  rw [mid_verdict]
  have : simulator X M (.verdict i n y) m.1 = pure ((), m.1) := by
    cases e : m.1.runs i n with
    | live c => exact absurd e (hn c)
    | _ => simp only [simulator, e]
  rw [this, plain_pure, onInner_pure]

theorem left_idle (hn : ∀ c, m.1.runs i n ≠ .live c) (y : G.Ver) (u : G.Table) :
    realHost X (.verdict i n y) (realOf m Γ u) = .pure ((), realOf m Γ u) := by
  rw [real_eq (c := .verdict i n y) (fun _ e => nomatch e) fun _ e => nomatch e]
  have : engine X (.verdict i n y) (realOf m Γ u).1 = pure ((), (realOf m Γ u).1) := by
    have : ∀ L, realRun m Γ i n ≠ .live L := fun L e => by
      unfold realRun at e
      split at e
      · cases e
      · exact hn _ ‹_›
      · split at e <;> cases e
      · cases e
    cases e : (realOf m Γ u).1.runs i n with
    | live L => exact absurd e (this L)
    | _ => simp only [engine, e]
  rw [this, onTape_pure]

section Live
variable (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hl : m.1.runs i n = .live (copy h.L))
  (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) (y : G.Ver)
include hs hh hl hB hT

omit hB in
theorem right_fail (hn : ¬ Lets X M m i h T y) : mid X M true (.verdict i n y) m = .pure ((), failMid m i n) := by
  rw [mid_verdict]
  unfold simulator
  simp only [hl, show (copy h.L).view.rid = h.rid from rfl, hT]
  rw [plain_bind, plain_call, onInner_congr (seq_points _), if_neg (by exact hn), plain_map, onInner_map,
    (hs.fails hh (by rw [hl]; simp)).1, PMF.pure_map]
  rfl

theorem right_pass (ok : G.Ok) (hX : X.Ok M) (hp : Lets X M m i h T y) :
    mid X M true (.verdict i n y) m = .pure ((), passMid m i n h B T) := by
  have k : Ripe X M m Γ i n h B T := ⟨hs, hh, hl, ⟨hp.1, hp.2.2.1⟩, hB, hT⟩
  have so := hp.2.2.2.1
  rw [mid_verdict]
  have : onInner X M (plain (simulator X M (.verdict i n y) m.1)) m.2 = onInner X M (plain (call (Adv.judge i n
      (some (h.v.now, h.P.replies h.v.seen, h.L.got, namedPts m h T))) >>= fun _ => pure ((), passSim m i n h T))) m.2 := by
    unfold simulator
    simp only [hl, show (copy h.L).view.rid = h.rid from rfl, hT]
    rw [plain_bind, plain_call, onInner_congr (seq_points _), if_pos (by exact hp)]
    rfl
  have st := k.run.state
  rw [hl] at st
  rw [this, plain_bind, plain_call, onInner, seq_judge (k.fair ok hX so _ _),
    judgeF_pass st.2.2 hB k.run.record.2.2.1 (k.allows ok hX so) (k.first_ok ok hX so), plain_pure, lawWith_pure, PMF.pure_map]
  rfl

omit hs hB hT in
theorem left_live (u : G.Table) : realHost X (.verdict i n y) (realOf m Γ u) = .pure ((),
    if Takes X m i h y u then
      ({ (realOf m Γ u).1 with
        runs := put (realRun m Γ) i n (.passed h.rid (h.L.result (tbl m u h.P) i))
        memory := update Γ.mem i (update (Γ.mem i) h.v.now (h.L.result (tbl m u h.P) i).held) }, m.2.2)
    else ({ (realOf m Γ u).1 with runs := put (realRun m Γ) i n .stopped }, m.2.2)) := by
  rw [real_eq (c := .verdict i n y) (fun _ e => nomatch e) fun _ e => nomatch e]
  have e : (realOf m Γ u).1.runs i n = .live h.L := by simp only [realOf, realRun, hl, hh]
  unfold engine
  simp only [e]
  by_cases c : Takes X m i h y u
  · rw [if_pos c, if_pos (by exact c), onTape_pure]; rfl
  · rw [if_neg c, if_neg (by exact c), onTape_pure]; rfl

omit hs hl hB hT y in
theorem runs_over (s : G.Sim) (V : Vault G) (Γ' : Ghost G) (st : G.Stand) (e₁ : s.runs = put m.1.runs i n .over)
    (e₂ : V.F.stand = put m.2.1.F.stand i n st) (e₃ : Γ'.hist = Γ.hist) :
    realRun (s, V, m.2.2) Γ' = put (realRun m Γ) i n (endedRun h.rid st) := by
  funext j n'
  by_cases c : j = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := c
    simp only [realRun, e₁, e₂, e₃, Plain.put_self, hh]
    cases st <;> rfl
  · simp only [realRun, e₁, e₂, e₃, Plain.put_ne _ _ c]
end Live

theorem keeps_test (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ none) (y : G.Ver) :
    Keeps X M (mid X M true (.verdict i n y) m) := by
  rcases live_or hs i n with ⟨h, B, T, hh, hl, hB, hT⟩ | hn
  · by_cases hp : Lets X M m i h T y
    · rw [right_pass hs hh hl hB hT y ok hX hp]
      exact Keeps.pure fun _ => ⟨_, Ripe.inv_pass ⟨hs, hh, hl, ⟨hp.1, hp.2.2.1⟩, hB, hT⟩ ok hX hp.2.2.2.1⟩
    · rw [right_fail hs hh hl hT y hp]
      exact Keeps.pure fun _ => ⟨_, (hs.fails hh (by rw [hl]; simp)).2⟩
  · rw [right_idle hn]
    exact Keeps.pure fun _ => ⟨_, hs⟩

theorem links_test (ok : G.Ok) (hX : X.Ok M) {k : ℕ} (_hk : 1 ≤ k) (hk' : ∀ c ∈ X.used, k ≤ residues (G.ring c).Λ)
    (hs : Backed X M m Γ none) (hb : ¬ Bad X m.2) (y : G.Ver) :
    Linked X M m Γ (fun u => realHost X (.verdict i n y) (realOf m Γ u)) (mid X M true (.verdict i n y) m) (1 / k) := by
  obtain ⟨hs, hm⟩ := hs
  rcases live_or hs i n with ⟨h, B, T, hh, hl, hB, hT⟩ | hn
  · have zero : ∀ (r : Ripe X M m Γ i n h B T), T.Sound (M h.P) h.P (m.1.table h.P) h.v (m.1.sums h.P T h.v) →
        ∀ u, Matches X m Γ u → ∀ c ∈ X.rings h.P, y c + h.L.toward X (tbl m u h.P) i i c =
          y c + h.P.offsetTo T (m.1.table h.P) (pointsF m.2.1.F) h.v i c - m.1.toward h.P h.v i i c := fun r so u hu c hc => by
      have := r.own_value ok hX hu hc
      simp only [tested_zero ok (r.good hX) (hs.whole ok hX hh r.full hB hT) so c, mul_zero, sum_const_zero, zero_add] at this
      linear_combination this
    by_cases hp : Lets X M m i h T y
    · have r : Ripe X M m Γ i n h B T := ⟨hs, hh, hl, ⟨hp.1, hp.2.2.1⟩, hB, hT⟩
      rw [right_pass hs hh hl hB hT y ok hX hp]
      refine Linked.pure hm (r.inv_pass ok hX hp.2.2.2.1) (matches_congr rfl rfl rfl (fun _ => rfl) (fun rid => ?_) rfl rfl rfl)
        fun u hu => ?_
      · by_cases e : rid = h.rid
        · rw [e, pass_record, hB]; rfl
        · exact congrArg _ (update_of_ne e _ _)
      · rw [left_live hh hl y u, if_pos ⟨hp.1, hp.2.1, fun c hc => (zero r hp.2.2.2.1 u hu c hc).trans (hp.2.2.2.2 c hc)⟩,
          r.result_eq ok hX hp.2.2.2.1 u]
        have := runs_over hh (passSim m i n h T) (passMid m i n h B T).2.1 (passGhost m Γ i h B T) (.passed _) rfl rfl rfl
        simp only [endedRun] at this
        rw [← this]
        rfl
    · rw [right_fail hs hh hl hT y hp, ← zero_add (1 / k : ℝ≥0∞)]
      refine Linked.test (E := Takes X m i h y) (left' := fun u => .pure ((), realOf (failMid m i n) Γ u)) ?_
        (Linked.pure hm (hs.fails hh (by rw [hl]; simp)).2 (fun _ => Iff.rfl) fun _ _ => rfl) fun u _ hn => ?_
      · have sh := (hs.goodHere hX hh).shape
        have one : ∀ c ∈ X.rings h.P, mean (post X m Γ) (fun u => ind (y c + h.L.toward X (tbl m u h.P) i i c = 0)) ≤
            1 / residues (G.ring c).Λ → mean (post X m Γ) (fun u => ind (Takes X m i h y u)) ≤ 1 / k := fun c hc e =>
          (mean_mono _ fun u _ => ind_mono fun t => t.2.2 c hc).trans (e.trans (inv_residues (hk' c (sh.rings_sub hc))))
        have none' : (∀ u, Matches X m Γ u → ¬ Takes X m i h y u) →
            mean (post X m Γ) (fun u => ind (Takes X m i h y u)) ≤ 1 / k := fun e =>
          mean_le _ fun u hu => by rw [ind, if_neg (e u (post_matches hm hu))]; exact zero_le
        by_cases c1 : h.v.len = h.P.last ∧ ∀ p, h.P.target p = some i → (h.L.got p).isSome
        swap
        · exact none' fun u _ t => c1 ⟨t.1, t.2.1⟩
        by_cases c2 : Others h.P.preparers i (m.1.told h.v.now)
        swap
        · obtain ⟨c, hc⟩ := sh.rings_nonempty hX.used
          exact one c hc (rare_early hs hm hh c2 hc _)
        have r : Ripe X M m Γ i n h B T := ⟨hs, hh, hl, ⟨c1.1, c2⟩, hB, hT⟩
        by_cases c3 : T.Sound (M h.P) h.P (m.1.table h.P) h.v (m.1.sums h.P T h.v)
        · exact none' fun u hu t => hp ⟨c1.1, c1.2, c2, c3, fun c hc => (zero r c3 u hu c hc).symm.trans (t.2.2 c hc)⟩
        · obtain ⟨c, hc, hz⟩ := hs.caught ok hX hb hh r.full hB hT c3
          exact one c hc (r.rare_late ok hX hm hc hz _)
      · have := runs_over hh (failMid m i n).1 (failMid m i n).2.1 Γ .over rfl rfl rfl
        simp only [endedRun] at this
        rw [left_live hh hl y u, if_neg hn, ← this]
        rfl
  · rw [right_idle hn]
    exact Linked.pure hm hs (fun _ => Iff.rfl) fun u _ => left_idle hn y u

end SeedEngine.Proof.Game
