import RimeCapped.Levers.Proof.Any.Front.Calls
/-! # Any T of N: rules for whole steps -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
open Levers.Mid (Hidden)
variable {G : Sharing} {D : Draws G} {α β : Type} {a : Rho × Mat} {key : Key G} {b b' h N Q : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' : Table D}
  {g : Dig} {e : ℝ≥0∞} {u : Rec G}

/-- The relation at the end of a step, at the secrets ω. -/
def After (a : Rho × Mat) (b : ℕ) (ω : Hidden G.ρ) (r : (α × State G) × Table D) (r' : α × St G × Table D) : Prop :=
  r.1.1 = r'.1 ∧ r.1.2 = r'.2.1.real ω ∧ Tabs a b r'.2.1 ω r.2 r'.2.2
theorem worst_agree {F : State G → Table D → ℝ≥0∞} {ω' : Hidden G.ρ} (h : Agree t ω ω') : worst a b t T' F ω = worst a b t T' F ω' := by
  have le {ω ω' : Hidden G.ρ} (h : Agree t ω ω') : worst a b t T' F ω ≤ worst a b t T' F ω' :=
    iSup₂_le fun T c => (c.agree h).2 ▸ le_iSup₂ (f := fun T (_ : Tabs a b t ω' T T') => F (t.real ω') T) T (c.agree h).1
  exact le_antisymm (le h) (le fun k hk => (h k hk).symm)
/-- A step may use that the relation holds for some secrets and some table. -/
theorem matches_some {d : State G → Code D (α × State G)} {q : PMF (α × St G × Table D)}
    (h : (∃ ω T, Tabs a b t ω T T') → Matches a b b' t T' e d q) : Matches a b b' t T' e d q := by
  by_cases c : ∃ ω T, Tabs a b t ω T T'
  · exact h c
  · exact fun _ _ _ => (mean_le _ fun ω _ => iSup₂_le fun T p => (c ⟨ω, T, p⟩).elim).trans zero_le
/-- The general rule. The law eager may read the secrets and change them. -/
theorem matches_of {d : State G → Code D (α × State G)} {q : PMF (α × St G × Table D)}
    (eager : Hidden G.ρ → PMF ((α × St G × Table D) × Hidden G.ρ)) (err : Hidden G.ρ → ℝ≥0∞)
    (hE : ∀ ω T, Tabs a b t ω T T' → Below (fun r r' => After a b' r'.2 r r'.1) (err ω) (d (t.real ω)) T (eager ω))
    (hR : ∀ Φ : α × St G × Table D → Hidden G.ρ → ℝ≥0∞, (∀ r ω ω', Agree r.2.1 ω ω' → Φ r ω = Φ r ω') →
      mean (hidden D.toDraws a.2 t.count) (fun ω => mean (eager ω) fun r => Φ r.1 r.2) ≤
        mean q fun r => mean (hidden D.toDraws a.2 r.2.1.count) (Φ r))
    (he : mean (hidden D.toDraws a.2 t.count) err ≤ e) : Matches a b b' t T' e d q := by
  intro F h1 hn
  let Φ (r : α × St G × Table D) := worst a b' r.2.1 r.2.2 fun s T => F ((r.1, s), T)
  calc _ ≤ mean (hidden D.toDraws a.2 t.count) fun ω => mean (eager ω) (fun r => Φ r.1 r.2) + err ω :=
        mean_mono _ fun ω _ => iSup₂_le fun T c => hE ω T c F _ h1 hn fun r r' ⟨e1, e2, e3⟩ => by
          obtain ⟨⟨v, s⟩, S⟩ := r
          obtain rfl : v = r'.1.1 := e1
          obtain rfl : s = _ := e2
          exact le_iSup₂ (f := fun T (_ : Tabs a b' r'.1.2.1 r'.2 T r'.1.2.2) => F ((r'.1.1, r'.1.2.1.real r'.2), T)) S e3
    _ ≤ _ := by rw [mean_add]; exact add_le_add (hR Φ fun r _ _ c => worst_agree c) he
/-- A step that reads no secret anew. -/
theorem matches_plain {d : State G → Code D (α × State G)} {q : PMF (α × St G × Table D)} (err : Hidden G.ρ → ℝ≥0∞)
    (hE : ∀ ω T, Tabs a b t ω T T' → Below (After a b' ω) (err ω) (d (t.real ω)) T q) (hc : ∀ r ∈ q.support, r.2.1.count = t.count)
    (he : mean (hidden D.toDraws a.2 t.count) err ≤ e) : Matches a b b' t T' e d q :=
  matches_of (fun ω => q.map (·, ω)) err (fun ω T c F Φ h1 hn hr => by rw [mean_map]; exact hE ω T c F _ h1 hn fun r r' => hr r (r', ω))
    (fun Φ _ => by simp only [mean_map]; rw [mean_comm]; exact mean_mono _ fun r hr => by rw [hc r hr]) he
/-- A step that fails at once on both sides. -/
theorem below_fail (k : Tabs a b t ω T T') (hu : t.sessions[h]? = some u) (hb : b ≤ b') :
    Below (Ends (β := β) a b' t h u ω) 0 (pure none) T (pure (none, T')) := Below.pure (v := none) ⟨rfl, (k.lose hu).mono hb⟩
/-- What a step on the session h must meet: a law eager that reads the secrets, lies above the code d and gives the law q once they are drawn anew. -/
def Meets (a : Rho × Mat) (b b' : ℕ) (t : St G) (T' : Table D) (h : ℕ) (u : Rec G) (e : ℝ≥0∞) (d : Hidden G.ρ → Code D (Option (β × State G)))
    (q : PMF (Done D β)) : Prop := (∀ r ∈ q.support, ∀ v, r.1 = some v → v.2.count = t.count) ∧
  ∃ (eager : Hidden G.ρ → PMF (Done D β)) (err : Hidden G.ρ → ℝ≥0∞),
    (∀ ω T, Tabs a b t ω T T' → Below (Ends a b' t h u ω) (err ω) (d ω) T (eager ω)) ∧
    (∀ Φ : Done D β → Hidden G.ρ → ℝ≥0∞, Stable Φ → mean (hidden D.toDraws a.2 t.count) (fun ω => mean (eager ω) (Φ · ω)) ≤
      mean q fun r => mean (hidden D.toDraws a.2 t.count) (Φ r)) ∧ mean (hidden D.toDraws a.2 t.count) err ≤ e
theorem meets_fail (hu : t.sessions[h]? = some u) (hb : b ≤ b') {d : Hidden G.ρ → Code D (Option (β × State G))} {q : PMF (Done D β)}
    (hd : ∀ ω, d ω = pure none) (hq : q = pure (none, T')) : Meets a b b' t T' h u e d q :=
  ⟨fun r hr => by rw [hq] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; nofun, fun _ => pure (none, T'), fun _ => 0,
    fun ω T k => hd ω ▸ below_fail k hu hb, fun Φ _ => by simp [hq], by simp⟩
/-- A step whose law reads no secret. -/
theorem meets_plain {d : Hidden G.ρ → Code D (Option (β × State G))} {q : PMF (Done D β)} (err : Hidden G.ρ → ℝ≥0∞)
    (hc : ∀ r ∈ q.support, ∀ v, r.1 = some v → v.2.count = t.count) (hE : ∀ ω T, Tabs a b t ω T T' → Below (Ends a b' t h u ω) (err ω) (d ω) T q)
    (he : mean (hidden D.toDraws a.2 t.count) err ≤ e) : Meets a b b' t T' h u e d q :=
  ⟨hc, fun _ => q, err, hE, fun _ _ => (mean_comm _ _ _).le, he⟩
/-- A step on a session. -/
theorem matches_take (s : t.Sane) (h n : ℕ) (step : State G → Party G → Session G → Step D (β × State G)) (step' : Rec G → Dig → PMF (Done D β))
    (hb : b ≤ b') (h0 : ∀ s i v, number v ≠ n ∨ n = 0 → step s i v = failure)
    (H : ∀ u g, t.sessions[h]? = some u → u.stage = n → n ≠ 0 → t.gid = some g →
      Meets a b b' t T' h u e (fun ω => (step (t.real ω) u.i (u.fill (ω u.run))).run) (step' u g)) :
    Matches a b b' t T' e (fun s => Direct.take D s h (step s)) (take t T' h n step') := by
  rcases hk : t.sessions[h]? with _ | u
  · refine matches_plain (fun _ => 0) (fun ω T c => ?_) (fun r hr => ?_) (by simp)
    · simp only [Direct.take, take, real_get, hk, Option.map_none, Option.elim_none]
      exact Below.pure (v := (none, _)) ⟨rfl, rfl, c.mono hb⟩
    · simp only [take, hk, Option.elim_none] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
  have m := List.mem_of_getElem? hk
  obtain ⟨g, hg⟩ := s.shape.named (St.mem_all m)
  obtain ⟨q, hq, hc, eager, err, hE, hR, he⟩ : ∃ q, (if u.stage = n ∧ n ≠ 0 then t.gid.elim (pure (none, T')) (step' u) else pure (none, T')) = q ∧
      Meets a b b' t T' h u e (fun ω => (step (t.real ω) u.i (u.fill (ω u.run))).run) q := by
    refine ⟨_, rfl, ?_⟩
    split_ifs with c
    · rw [hg]; exact H u g hk c.1 c.2 hg
    · refine meets_fail hk hb (fun ω => ?_) rfl
      rw [h0 _ _ _ (by have := number_fill u (ω u.run); omega)]; rfl
  let F (r : Done D β) : Option β × St G × Table D := r.1.elim (none, t.lose h u, r.2) fun v => (some v.1, v.2, r.2)
  have hF : take t T' h n step' = F <$> q := by simp only [take, hk, Option.elim_some, hq]; rfl
  refine matches_of (fun ω => (fun r => (F r, ω)) <$> eager ω) err (fun ω T c => ?_) (fun Φ hΦ => ?_) he
  · simp only [Direct.take, real_get, hk, Option.map_some, Option.elim_some]
    refine (hE ω T c).map fun r r' c => ?_
    obtain ⟨_ | v, S'⟩ := r'
    · obtain ⟨r, S⟩ := r
      obtain rfl : r = none := c.1
      refine ⟨rfl, ?_, c.2⟩
      have := real_put (t := t) (h := h) (ω := ω) { u with stage := 0 } ((t.books u.i).closed u.slots)
      rw [fill_zero rfl] at this
      simp only [Option.elim_none, slots_fill (s.well u m)]
      exact this
    · obtain ⟨r, S⟩ := r
      obtain rfl : r = _ := c.1
      exact ⟨rfl, rfl, c.2⟩
  · rw [hF]
    simp only [mean_map']
    refine (hR (fun r => Φ (F r)) fun v T ω ω' c => hΦ _ ω ω' c).trans (mean_mono _ fun r hr => ?_)
    obtain ⟨_ | v, S⟩ := r
    · rfl
    · rw [← hc _ hr v rfl]; rfl
/-- P holds of each value that p can give. -/
def All (P : α → Prop) (p : PMF α) : Prop := ∀ r ∈ p.support, P r
theorem All.pure {P : α → Prop} {v : α} (h : P v) : All P (pure v) := fun _ hr => by rwa [(PMF.mem_support_pure_iff _ _).1 hr]
theorem All.bind {P : α → Prop} {p : PMF β} {f : β → PMF α} (h : ∀ v, All P (f v)) : All P (p >>= f) := fun r hr =>
  let ⟨v, _, c⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; h v r c
theorem All.map {P : α → Prop} {p : PMF β} {f : β → α} (h : All (fun v => P (f v)) p) : All P (f <$> p) := fun _ hr =>
  let ⟨v, c, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; e ▸ h v c
theorem All.elim {γ : Type} {P : α → Prop} {o : Option γ} {p : PMF α} {f : γ → PMF α} (h : All P p) (h' : ∀ v, All P (f v)) :
    All P (o.elim p f) := by cases o; exacts [h, h' _]
theorem All.ite {P : α → Prop} {c : Prop} {_ : Decidable c} {p p' : PMF α} (h : All P p) (h' : All P p') : All P (if c then p else p') := by
  split <;> assumption
/-- The error of a step with x guesses and y new cells lies under that of its move. -/
theorem errors_mono {x y c : ℕ} (hx : x ≤ c) (hy : y ≤ c) : x * guess N + y * clash Q N ≤ c * (guess N + clash Q N) := by
  rw [mul_add]; gcongr
end RimeCapped.Levers.Any.Middle
