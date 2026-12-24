import Graupel.Adaptive.Keygen.Statement.ManyRuns
import Graupel.Adaptive.Keygen.Proof.ManyRounds.Lays
import Graupel.Adaptive.Keygen.Proof.Rounds.Towers
import Graupel.Adaptive.Keygen.Proof.NetBack.Early
/-! # The guess among runs: cells that are drawn early, and the shape of the runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.ByRuns
section
open Classical Function Common
open scoped ENNReal
variable {Q Q' K σ τ α : Type} {R : Q → Type} {R' : Q' → Type} (μ : PMF K) (blank : σ → Prop) (put : σ → K → σ)

/-- The value G does not change in the mean if the empty cell is drawn. -/
def Even (G : σ → ℝ≥0∞) : Prop := ∀ s, blank s → G s = mean μ fun v => G (put s v)
/-- The same holds before each answer of the host g. -/
def Early (g : (x : Q) → σ → PMF (R x × σ)) : Prop :=
  ∀ x (G : R x × σ → ℝ≥0∞), (∀ a, Even μ blank put fun s => G (a, s)) → Even μ blank put fun s => mean (g x s) G
variable {μ blank put} {g : (x : Q) → σ → PMF (R x × σ)}
theorem Early.law (e : Early μ blank put g) (p : Prog Q R α) (G : α × σ → ℝ≥0∞) (even : ∀ a, Even μ blank put fun s => G (a, s)) :
    Even μ blank put fun s => mean (lawWith g p s) G := by
  induction p with
  | ret a => exact fun s b => (mean_pure ..).trans ((even a s b).trans (congrArg _ (funext fun _ => (mean_pure ..).symm)))
  | draw q k ih =>
    intro s b
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun y => ih y s b)
  | ask x k ih =>
    intro s b
    simp only [lawWith, mean_bind]
    exact e x (fun r => mean (lawWith g (k r.1) r.2) G) ih s b
theorem Early.under (e : Early μ blank put g) (k : (x : Q') → τ → Prog Q R (R' x × τ)) :
    Early μ (fun s : τ × σ => blank s.2) (fun s v => (s.1, put s.2 v)) (under g k) := fun x G even s b => by
  simp only [Common.under, mean_map]
  exact e.law (k x s.1) (fun r => G (r.1.1, r.1.2, r.2)) (fun a t b => even a.1 (a.2, t) b) s.2 b
section
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (H : (x : Q) → σ → PMF (R x × σ)) (c : Z)
theorem early_both : Early (ν c) (fun s : Tab V × σ => s.1 c = none) (fun s v => (update s.1 c (some v), s.2))
    (Keygen.Links.both (ro ν) H) := by
  rintro (y | x) G even ⟨Y, z⟩ b <;> simp only [Keygen.Links.both, mean_map]
  swap
  · rw [mean_comm]; exact congrArg _ (funext fun r => even r.1 (Y, r.2) b)
  by_cases q : y = c
  · subst q
    rw [ro_none ν b, mean_map]
    exact congrArg _ (funext fun v => by rw [ro_some ν (update_self ..), mean_pure])
  rcases u : Y y with _ | w
  · have u' (v) : update Y c (some v) y = none := (update_of_ne q ..).trans u
    simp only [ro_none ν u, ro_none ν (u' _), mean_map]
    rw [mean_comm]
    refine congrArg _ (funext fun w => (even w (update Y y (some w), z) ((update_of_ne (Ne.symm q) ..).trans b)).trans ?_)
    simp only [update_comm q]
  · have u' (v) : update Y c (some v) y = some w := (update_of_ne q ..).trans u
    simp only [ro_some ν u, ro_some ν (u' _), mean_pure]
    exact even w (Y, z) b
/-- What an answer does to the table. -/
theorem both_step (x) (s : Tab V × σ) : ∀ r ∈ (Keygen.Links.both (ro ν) H x s).support, ∀ z,
    r.2.1 z = s.1 z ∨ x = .inl z ∧ s.1 z = none := fun r m z => by
  rcases x with y | x <;> obtain ⟨u, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  swap
  · exact .inl rfl
  obtain ⟨e, e'⟩ := mem_ro ν m'
  by_cases q : z = y
  · subst q
    rcases a : s.1 z with _ | v
    exacts [.inr ⟨rfl, rfl⟩, .inl (by dsimp only; rw [e, update_self, e' v a])]
  · exact .inl (by dsimp only; rw [e, update_of_ne q])
/-- A weight on the table that is even at each cell does not rise. -/
theorem both_risk (w : Tab V → ℝ≥0∞) (even : ∀ c Y, Y c = none → mean (ν c) (fun v => w (update Y c (some v))) ≤ w Y) (x) (s : Tab V × σ) :
    mean (Keygen.Links.both (ro ν) H x s) (fun r => w r.2.1) ≤ w s.1 := by
  rcases x with y | x <;> simp only [Keygen.Links.both, mean_map]
  swap
  · exact (mean_const ..).le
  rcases u : s.1 y with _ | v
  · rw [ro_none ν u, mean_map]; exact even y _ u
  · rw [ro_some ν u, mean_pure]
end
theorem under_risk {w : σ → ℝ≥0∞} (step : ∀ x s, mean (g x s) (fun r => w r.2) ≤ w s) (k : (x : Q') → τ → Prog Q R (R' x × τ)) (x) (s : τ × σ) :
    mean (under g k x s) (fun r => w r.2.2) ≤ w s.2 := by
  rw [under, mean_map]; exact NetBack.mean_risk g w step _ _
theorem under_inv {I : σ → Prop} (step : ∀ x s, I s → ∀ r ∈ (g x s).support, I r.2) (k : (x : Q') → τ → Prog Q R (R' x × τ)) (x) (s : τ × σ)
    (i : I s.2) : ∀ r ∈ (under g k x s).support, I r.2.2 := fun r m => by
  obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact lawWith_inv step _ i y m'
/-- Each point of the left law of a coupling with no loss has a partner. -/
theorem partner {β : Type} {Rel : α → β → Prop} {p : PMF α} {q : PMF β} (e : Coupled Rel 1 0 p q) {a} (m : a ∈ p.support) : ∃ b, Rel a b := by
  by_contra n
  have := e (fun x => ind (x = a)) (fun _ => 0) (fun _ => ind_le_one _) fun x y r => (ind_neg fun f : x = a => n ⟨y, f ▸ r⟩).le
  rw [mean_ind_eq, mean_const, mul_zero, add_zero] at this
  exact (PMF.mem_support_iff ..).1 m (le_antisymm this zero_le)
end
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo PartyProg)
open Net (Seat Base World Sim Ended)
open Rounds (Joint Line)
variable {N n : ℕ} {J : Joint N} {h : Seat N}

variable (h) in
/-- The code has a twin in the static game, so that no message of it carries the last echo. -/
def Mild (p : PartyProg (Base N) (Option (Net.Ends N))) : Prop := ∃ p', Sim (C := Net.rivals N h) (Ended (C := Net.rivals N h)) p p'
variable (h) in
def Waits (w : World N) : Prop := ∀ j, ∀ a ∈ w.runs j, ∀ e k, a.wait = some (e, k) →
  e ≠ some .final ∧ ∀ b y x, Mild h (k ⟨b, y, 0, x, 0, none⟩).run
theorem after_spec {w : World N} (ok : Waits h w) (j i d) {p} (mild : Mild h p) : ∀ y ∈ (Net.advance p (w.tape j)).support,
    Waits h (w.after j i d y).2 ∧ ∃ b : Net.Run N, b.dg = d ∧ (w.after j i d y).2.runs = update w.runs j ((w.runs j).set i b) := fun y m => by
  obtain ⟨p', sim⟩ := mild
  have mem : (y.1, (0, 0, 1, 0)) ∈ (Net.aheadWith p).support := (PMF.mem_support_bind_iff ..).2 ⟨y.1,
    Net.advance_law p (w.tape j) ▸ (PMF.mem_support_map_iff ..).2 ⟨y, m, rfl⟩, (PMF.mem_support_map_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩⟩
  obtain ⟨b, step⟩ := partner sim.law mem
  have put (a₂ : Net.Run N) (e) (good : ∀ e k, a₂.wait = some (e, k) → e ≠ some .final ∧ ∀ b y x, Mild h (k ⟨b, y, 0, x, 0, none⟩).run) :
      Waits h (World.put { w with tape := update w.tape j y.2 } j i a₂ e) := fun k b m => by
    simp only [World.put] at m
    by_cases f : k = j
    · subst f; rw [update_self] at m
      exact (List.mem_or_eq_of_mem_set m).elim (ok k b) fun f => f ▸ good
    · rw [update_of_ne f] at m; exact ok k b m
  obtain ⟨(_ | k) | ⟨x, k⟩, l⟩ := y
  · exact ⟨put ⟨d, none, none⟩ none nofun, _, rfl, rfl⟩
  · exact ⟨put ⟨d, none, some k⟩ (some .final) nofun, _, rfl, rfl⟩
  rcases b with _ | ⟨x', k'⟩
  · exact step.elim
  refine ⟨put ⟨d, some (x.echo, k), none⟩ x.echo fun e k₂ q => ?_, _, rfl, rfl⟩
  cases q
  refine ⟨fun q => ?_, fun b y x => ⟨_, step.2 _ ⟨Net.body b, y, 0, Net.coins x, 0, none⟩ ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by simp⟩⟩⟩
  rcases step.1.opens _ q with o | o | o <;> cases o
variable (n h) in
/-- The first reply of a run lists its nonces, its own nonce is its number, and a party has n runs at most. -/
structure Fine (u : Rounds.Front J) : Prop where
  waits : Waits h u.world
  first : ∀ j i a, (u.world.runs j)[i]? = some a → a.dg ≠ [] → a.dg.getLast?.map (·.nonces) = (u.lines j i).nonces
  named : ∀ j i s, (u.lines j i).nonces = some s → s j = .inl i ∧ i < (u.world.runs j).length
  few : ∀ j, (u.world.runs j).length ≤ n
def Keeps (u u' : Rounds.Front J) : Prop := ∀ j i s, (u.lines j i).nonces = some s → (u'.lines j i).nonces = some s
theorem put_lines (u : Rounds.Front J) (w j i l k i') : (u.put w j i l).lines k i' = if k = j ∧ i' = i then l else u.lines k i' := by
  simp only [Rounds.Front.put]
  by_cases a : k = j
  · subst a; rw [update_self]
    by_cases b : i' = i
    · subst b; rw [update_self, if_pos ⟨rfl, rfl⟩]
    · rw [update_of_ne b, if_neg fun q => b q.2]
  · rw [update_of_ne a, if_neg fun q => a q.1]
theorem Fine.put {u : Rounds.Front J} (ok : Fine n h u) {w : World N} {j i} {l : Line J} {L} (waits : Waits h w) (runs : w.runs = update u.world.runs j L)
    (others : ∀ i' a, i' ≠ i → L[i']? = some a → (u.world.runs j)[i']? = some a) (long : (u.world.runs j).length ≤ L.length) (short : L.length ≤ n)
    (keep : ∀ s, (u.lines j i).nonces = some s → l.nonces = some s) (name : ∀ s, l.nonces = some s → s j = .inl i ∧ i < L.length)
    (here : ∀ a, L[i]? = some a → a.dg ≠ [] → a.dg.getLast?.map (·.nonces) = l.nonces) :
    Fine n h (u.put w j i l) ∧ Keeps u (u.put w j i l) := by
  have at' (k) : (u.put w j i l).world.runs k = if k = j then L else u.world.runs k := by
    show w.runs k = _
    rw [runs, update_apply]
  refine ⟨⟨waits, fun k i' a r ne => ?_, fun k i' s e => ?_, fun k => ?_⟩, fun k i' s e => ?_⟩
  · rw [at'] at r; rw [put_lines]
    split_ifs with q
    · obtain ⟨rfl, rfl⟩ := q
      rw [if_pos rfl] at r; exact here a r ne
    · by_cases f : k = j
      · subst f; rw [if_pos rfl] at r; exact ok.first k i' a (others i' a (fun z => q ⟨rfl, z⟩) r) ne
      · rw [if_neg f] at r; exact ok.first k i' a r ne
  · rw [put_lines] at e; rw [at']
    split_ifs at e with q
    · obtain ⟨rfl, rfl⟩ := q
      rw [if_pos rfl]; exact name s e
    · refine ⟨(ok.named k i' s e).1, ?_⟩
      split_ifs with f
      · subst f; exact (ok.named k i' s e).2.trans_le long
      · exact (ok.named k i' s e).2
  · rw [at']; split_ifs; exacts [short, ok.few k]
  · rw [put_lines]
    split_ifs with q
    · obtain ⟨rfl, rfl⟩ := q; exact keep s e
    · exact e
end Graupel.Adaptive.Keygen.ManyRounds.ByRuns
