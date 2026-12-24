import SeedEngine.Specified.Proof.JoinAfter
/-! Before the first admission nobody reads, so the keys of the engine may be drawn when a name is admitted. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Join
open Finset Classical Common Streaming
open Function hiding eval
open SeedEngine.Setting (Has hiddenKeys)
open Setup.Setting (Serves Gate Look Draw naming idealWith)
open Setup.Proof.Stored
open Setup.Proof.Feed (beside beside_congr mem_leaves run_along Reader looked Admits admitted Clean low_clean Adm adm_first Match looked_same
  looked_gate looked_more looked_agree Lock merge mean_merge merge_merge idleReader value both mean_both streams mean_put merge_put match_put
  unif_tables)
open Keyed (answering)
open scoped ENNReal

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (F : P.Dg → S.short.Fn) (F₀ : S.short.Fn) {B α : Type} {RB : B → Type}
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) {C : Finset E.Sets}

/-- The state before the first admission. -/
structure Before (x : Gate E P × Below Y Z) : Prop where
  name : x.1.name = none
  runs : x.1.runs = fun _ => none
  clean : Clean x.2.2.2.2
  adm : Adm (fun _ => False) x.2.1

/-- The call is an admission that passes. -/
def Opens (c : (B ⊕ P.Look) ⊕ Top S P) (x : Gate E P × Below Y Z) : Prop :=
  ∃ i m a v, c = .inr (.admit i m) ∧ x.2.2.2.2.kept m = some (a, v) ∧ Admits T x.1 i ⟨a, fun _ => none⟩

variable {Z} (C) in
theorem Before.step (rd : Reader E S.short P) (c x) (h : Before Z x) (hc : ¬ Opens T Z c x) :
    ∃ shown : P.Dg → Prop, (∀ n, x.1.shown n → shown n) ∧
    (∀ rd' w w', (∀ z, ¬ Lock T shown z → w z = w' z) → hostL T X I opens Z rd' w c x = hostL T X I opens Z rd w' c x) ∧
    (∀ w g, hostR T X I F F₀ opens Z C w g c (embT Z none x) = (hostL T X I opens Z rd w c x).map fun y => (y.1, embT Z none y.2)) ∧
    ∀ w, ∀ y ∈ (hostL T X I opens Z rd w c x).support, Before Z y.2 ∧ y.2.1.shown = shown := by
  obtain ⟨t, x⟩ := x
  have none' (i) : t.runs i = none := congrFun h.runs i
  have idle {a} (e : ∀ rd : Reader E S.short P, ∀ w, hostL T X I opens Z rd w c (t, x) = .pure (a, t, x))
      (e' : ∀ w g, hostR T X I F F₀ opens Z C w g c (embT Z none (t, x)) = .pure (a, embT Z none (t, x))) :
      ∃ shown : P.Dg → Prop, (∀ n, t.shown n → shown n) ∧
      (∀ rd' w w', (∀ z, ¬ Lock T shown z → w z = w' z) → hostL T X I opens Z rd' w c (t, x) = hostL T X I opens Z rd w' c (t, x)) ∧
      (∀ w g, hostR T X I F F₀ opens Z C w g c (embT Z none (t, x)) =
        (hostL T X I opens Z rd w c (t, x)).map fun y => (y.1, embT Z none y.2)) ∧
      ∀ w, ∀ y ∈ (hostL T X I opens Z rd w c (t, x)).support, Before Z y.2 ∧ y.2.1.shown = shown :=
    ⟨t.shown, fun _ => id, fun _ w w' _ => by rw [e, e], fun w g => by rw [e, e', PMF.pure_map], fun w y hy => by
      rw [e, PMF.mem_support_pure_iff] at hy; rw [hy]; exact ⟨h, rfl⟩⟩
  rcases c with (c | c) | c
  · refine ⟨t.shown, fun _ => id, fun rd' w w' _ => ?_, fun w g => ?_, fun w y hy => ?_⟩ <;> unfold hostL at *
    · rw [gate_message, gate_message, midL_low, midL_low, low_message opens Z w w']
    · rw [hostR, embT, gate_message, gate_message, midL_low, midR_low]
      simp only [PMF.map_comp]; rfl
    · rw [gate_message, midL_low, PMF.map_comp, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨⟨h.name, h.runs, low_clean opens Z w _ h.clean z hz, h.adm⟩, rfl⟩
  · let w₀ : Draws P := fun _ => Classical.arbitrary _
    refine ⟨(looked T (seen w₀ x.2.2.2) t c).2.shown, looked_more T _ t c, fun rd' w w' e => ?_, fun w g => ?_, fun w y hy => ?_⟩ <;>
      unfold hostL at *
    · rw [gate_look T t (lookedL X I opens Z rd' w x), gate_look T t (lookedL X I opens Z rd w' x),
        looked_agree T _ h.name c (looked_gate T w₀ w _ t c ▸ e)]
    · rw [hostR, embT, gate_look T t (lookedL X I opens Z rd w x), gate_look T t (lookedR T X I F F₀ opens Z C w _ _ x), PMF.pure_map]
      rfl
    · rw [gate_look T t (lookedL X I opens Z rd w x), PMF.mem_support_pure_iff] at hy
      obtain ⟨a, b⟩ := looked_same (T := T) (seen w x.2.2.2) t c
      rw [hy]
      exact ⟨⟨a.trans h.name, b.trans h.runs, h.clean, h.adm⟩, congrArg (·.shown) (looked_gate T w w₀ _ t c)⟩
  rcases admit_or c with ⟨i, m, rfl⟩ | hc'
  · refine idle (a := ()) (fun rd w => (gate_admit T t (lookedL X I opens Z rd w x) i m).trans ?_)
      fun w g => (gate_admit T t (lookedR T X I F F₀ opens Z C w g none x) i m).trans ?_
    all_goals
      simp only [seen]
      rcases e : x.2.2.2.kept m with _ | ⟨a, v⟩
      · rfl
      · exact if_neg fun q => hc ⟨i, m, a, v, rfl, e, q⟩
  rcases gate_host (RB := RB) T hc' t with ⟨a, e⟩ | ⟨d, f, p, e⟩
  · exact idle (fun _ _ => e ..) fun _ _ => e ..
  have same (a a' : (y : E.H × S.short.Label) → S.short.Ans y.2) :
      lawWith (beside Y.law a) (code X I d x.1) x.2.1 = lawWith (beside Y.law a') (code X I d x.1) x.2.1 :=
    beside_congr (fun y hy => by simp [none'] at hy) (p.asked X I (h.adm.mono fun _ => False.elim)) _
  refine ⟨t.shown, fun _ => id, fun rd' w w' _ => ?_, fun w g => ?_, fun w y hy => ?_⟩ <;> unfold hostL at *
  · rw [e, e, midL_down, midL_down, same]
  · rw [hostR, embT, e, e, midL_down, midR_down T X I F F₀ opens Z C w _ _ x p.not_fix, same]
    simp only [PMF.map_comp]; rfl
  · rw [e, midL_down, PMF.map_comp, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨⟨h.name, h.runs, h.clean, mem_leaves (adm_code X I h.adm fun i z e => by simpa [none'] using p.draws i z e) z hz⟩, rfl⟩

variable (φ : α → ℝ≥0∞)

/-- A family of worlds on a table and a further value. -/
structure Side (A τ : Type) where
  ν : PMF A
  host : Draws P → A → (c : (B ⊕ P.Look) ⊕ Top S P) → τ → PMF (Two (Two RB Look.Ans) Top.Ans c × τ)
  emb : Gate E P × Below Y Z → τ
  pre : ∀ c x, Before Z x → ¬ Opens T Z c x → ∀ w a,
    host w a c (emb x) = (hostL T X I opens Z idleReader w c x).map fun y => (y.1, emb y.2)

variable {A A' τ τ' : Type}
section
variable {T X I opens Z}
/-- Its mean, with the table fixed at the names that are shown. -/
def Side.run (L : Side T X I opens Z A τ) (p : Joint S P B RB α) (x : Gate E P × Below Y Z) (u₀ : Draws P) : ℝ≥0∞ :=
  mean (tables (Draw.Ans P)) fun u => mean L.ν fun a =>
    mean (lawWith (L.host (merge (Lock T x.1.shown) u₀ u) a) p (L.emb x)) fun r => φ r.1

theorem Side.run_ask (L : Side T X I opens Z A τ) (c f) {x} (h : Before Z x) (hc : ¬ Opens T Z c x) (u₀ : Draws P) {sh : P.Dg → Prop}
    (more : ∀ n, x.1.shown n → sh n)
    (e₁ : ∀ w w', (∀ z, ¬ Lock T sh z → w z = w' z) → hostL T X I opens Z idleReader w c x = hostL T X I opens Z idleReader w' c x)
    (e₃ : ∀ w, ∀ y ∈ (hostL T X I opens Z idleReader w c x).support, y.2.1.shown = sh) :
    L.run φ (.ask c f) x u₀ = mean (tables (Draw.Ans P)) fun v =>
      mean (hostL T X I opens Z idleReader (merge (Lock T x.1.shown) u₀ v) c x) fun y =>
        L.run φ (f y.1) y.2 (merge (Lock T x.1.shown) u₀ v) := by
  have sub (z) (k : Lock T sh z) : Lock T x.1.shown z := by
    rcases z with n | z
    exacts [fun y => k (more _ y), ⟨fun y => k.1 (more _ y), k.2⟩]
  have e₄ (w u) : hostL T X I opens Z idleReader (merge (Lock T sh) w u) c x = hostL T X I opens Z idleReader w c x :=
    e₁ _ _ fun z k => if_neg k
  rw [Side.run, mean_merge (Lock T sh)]
  refine mean_congr _ fun v _ => ?_
  simp only [lawWith, mean_bind, merge_merge sub, L.pre c x h hc, e₄, mean_map]
  rw [mean_congr _ fun u _ => mean_comm .., mean_comm]
  exact mean_congr _ fun y hy => by rw [Side.run, e₃ _ y hy]

theorem before_run (L : Side T X I opens Z A τ) (L' : Side T X I opens Z A' τ')
    (go : ∀ c f x u₀, Before Z x → Opens T Z c x → L.run φ (.ask c f) x u₀ = L'.run φ (.ask c f) x u₀)
    (p : Joint S P B RB α) {x} (h : Before Z x) (u₀ : Draws P) : L.run φ p x u₀ = L'.run φ p x u₀ := by
  induction p generalizing x u₀ with
  | ret a => simp only [Side.run, lawWith, mean_pure, mean_const]
  | draw l f ih =>
    have e {A τ : Type} (L : Side T X I opens Z A τ) : L.run φ (.draw l f) x u₀ = mean l fun b => L.run φ (f b) x u₀ := by
      simp only [Side.run, lawWith, mean_bind]
      rw [mean_congr _ fun u _ => mean_comm .., mean_comm]
    rw [e, e]; exact mean_congr l fun b _ => ih b h u₀
  | ask c f ih =>
    by_cases hc : Opens T Z c x
    · exact go c f x u₀ h hc
    · obtain ⟨sh, more, e₁, -, e₃⟩ := h.step T X I (fun _ _ _ => Classical.arbitrary _) (fun _ _ => Classical.arbitrary _) opens ∅
        idleReader c x hc
      rw [L.run_ask φ c f h hc u₀ more (e₁ _) fun w y hy => (e₃ w y hy).2, L'.run_ask φ c f h hc u₀ more (e₁ _) fun w y hy => (e₃ w y hy).2]
      exact mean_congr _ fun v _ => mean_congr _ fun y hy => ih y.1 (e₃ _ y hy).1 _
end

/-- Worlds in which parties read from their runs. -/
def sideL (ν : PMF A) (rd : Draws P → A → Reader E S.short P) : Side T X I opens Z A (Gate E P × Below Y Z) where
  ν := ν
  host w a := hostL T X I opens Z (rd w a) w
  emb := id
  pre c x h hc w a := by
    obtain ⟨_, -, e₁, -⟩ := h.step T X I (fun _ _ _ => Classical.arbitrary _) (fun _ _ => Classical.arbitrary _) opens ∅ idleReader c x hc
    exact (e₁ _ w w fun _ _ => rfl).trans (PMF.map_id _).symm
variable (C) in
/-- Worlds on named keys. -/
def sideR (ν : PMF A) (g : A → S.short.Streams) :
    Side T X I opens Z A (Gate E P × (Z.σ × P.Func) × (E.Real × Option S.short.Named) × Tab Y.Ans) where
  ν := ν
  host w a := hostR T X I F F₀ opens Z C w (g a)
  emb := embT Z none
  pre c x h hc w a := by
    obtain ⟨_, -, -, e₂, -⟩ := h.step T X I F F₀ opens C idleReader c x hc
    exact e₂ w _

variable (C) in
/-- The run of the second world after the first admission. -/
def afterR (p : Joint S P B RB α) (n : P.Dg) (v : (P.S → P.K) × P.Streams) (x : Gate E P × Below Y Z) (u : Draws P)
    (g : S.short.Streams) : ℝ≥0∞ :=
  mean (lawWith (hostR T X I F F₀ opens Z C u g) p (embT Z (some (naming T F n v (u (.inl n)))) x)) fun r => φ r.1

variable {T Z} in
/-- At the first admission. -/
theorem opens_at {c x} (h : Before Z x) (hc : Opens T Z c x) (f) : ∃ n v x' p, ¬ x.1.shown n ∧
    (∀ rd w u g, Match T F F₀ C n v rd w u g →
      mean (lawWith (hostL T X I opens Z rd w) (.ask c f) x) (fun r => φ r.1) = afterR T X I F F₀ opens Z C φ p n v x' u g) ∧
    ∀ u g, mean (lawWith (hostR T X I F F₀ opens Z C u g) (.ask c f) (embT Z none x)) (fun r => φ r.1) =
      afterR T X I F F₀ opens Z C φ p n v x' u g := by
  obtain ⟨i, m, a, v, rfl, e, q⟩ := hc
  obtain ⟨t, x⟩ := x
  have nm : x.2.2.2.named a.name = some v := (kept_iff.1 e).2.2.1
  let x' : Gate E P × Below Y Z := (admitted t i m a.name, { x.1 with known := some fun _ => x.1.hid }, x.2)
  have l (rd : Reader E S.short P) (w) : hostL T X I opens Z rd w (.inr (.admit i m)) (t, x) = .pure ((), x') := by
    rw [hostL, gate_admit T t (lookedL X I opens Z rd w x)]
    simp only [seen, show x.2.2.2.kept m = _ from e, Option.map_some, Option.elim]
    rw [if_pos (by exact q), midL_fix, PMF.pure_map]
  have r (w g) : hostR T X I F F₀ opens Z C w g (.inr (.admit i m)) (embT Z none (t, x)) = .pure ((),
      embT Z (some (naming T F a.name v (w (.inl a.name)))) x') := by
    rw [hostR, embT, gate_admit T t (lookedR T X I F F₀ opens Z C w g none x)]
    simp only [seen, show x.2.2.2.kept m = _ from e, Option.map_some, Option.elim]
    rw [if_pos (by exact q), midR_fix, PMF.pure_map]
    simp only [Setup.Proof.Feed.named, nm, Option.getD_some, Option.getD_none]; rfl
  have aft : After T Z a.name v x' := by
    refine ⟨rfl, h.clean, ⟨m, a, e, rfl⟩, fun j m' z => ?_, Adm.mono ⟨h.adm.salt, h.adm.runs, h.adm.joined⟩ fun _ => False.elim⟩
    dsimp only [x', admitted] at z ⊢
    by_cases c : j = i
    · subst c
      rw [update_self] at z; cases z
      exact ⟨_, q.2.1, by rw [show x.2.2.2.kept m = _ from e, ← show a.party = _ from q.1]⟩
    · rw [update_of_ne c, show t.runs = _ from h.runs] at z; cases z
  refine ⟨a.name, v, x', f (), (q.2.2.resolve_left fun z => nomatch z.symm.trans h.name).2, fun rd w u g M => ?_, fun u g => ?_⟩
  · simp only [lawWith, mean_bind, l, mean_pure]
    exact run_along _ (fun c y => After.step X I opens M c y) (After.keep X I opens rd w) _ φ aft
  · simp only [lawWith, mean_bind, r, mean_pure, afterR]

variable (Y) in
/-- The first state. -/
def start (s : Z.σ) : Gate E P × Below Y Z :=
  (⟨none, fun _ => none, fun _ => False⟩, .first (Classical.arbitrary _), fun _ => none, s, empty P)
theorem before_start (s : Z.σ) : Before Z (start Y Z s) := ⟨rfl, rfl, fun _ _ _ e => (nomatch e), adm_first _⟩

variable {T X I opens Z} in
/-- The whole game of a family. -/
def Side.whole (L : Side T X I opens Z A τ) (p : Joint S P B RB α) : ℝ≥0∞ := mean Z.first fun s => mean (tables (Draw.Ans P)) fun u =>
  mean L.ν fun a => mean (lawWith (L.host u a) p (L.emb (start Y Z s))) fun r => φ r.1

variable {T X I opens Z} in
theorem whole_eq (L : Side T X I opens Z A τ) (L' : Side T X I opens Z A' τ')
    (go : ∀ c f x u₀, Before Z x → Opens T Z c x → L.run φ (.ask c f) x u₀ = L'.run φ (.ask c f) x u₀) (p : Joint S P B RB α) :
    L.whole φ p = L'.whole φ p := mean_congr _ fun s _ => by
  rw [mean_merge (Lock T (start Y Z s).1.shown), mean_merge (Lock T (start Y Z s).1.shown) fun u => mean L'.ν _]
  exact mean_congr _ fun v _ => before_run φ L L' go p (before_start Z s) v

/-- The engine on stored keys. -/
def stored : Side T X I opens Z Unit (Gate E P × Below Y Z) := sideL T X I opens Z (.pure ()) fun w _ s => value T F (seen w s)

theorem mean_above (p : Joint S P B RB α) :
    mean ((idealWith opens Z).law (above T X I F p)) φ = (stored T X I F opens Z).whole φ p := by
  rw [mean_ideal]
  refine mean_congr _ fun s _ => mean_congr _ fun u _ => Eq.trans ?_ (mean_pure ..).symm
  rw [above_eq, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, gated, mean_lawWith_map,
    mean_lawWith_serve, onRuns_eq]
  rfl

variable (C) in
theorem mean_exposed (p : Joint S P B RB α) (g) :
    mean (Y.oracle.law ((exposed X I C F₀ (beneath T F opens Z p)).via (answering g))) φ =
      mean Z.first fun s => mean (tables (Draw.Ans P)) fun u =>
        mean (lawWith (hostR T X I F F₀ opens Z C u g) p (embT Z none (start Y Z s))) fun r => φ r.1 := by
  rw [Env.mean_law]
  refine (mean_pure ..).trans ?_
  show mean (lawWith (ro Y.law) _ fun _ => none) (fun r : α × Tab Y.Ans => φ r.1) = _
  rw [lawWith_via, exposed, mean_lawWith_map, mean_lawWith_serve, beneath_eq, mean_lawWith_sample_seq]
  refine mean_congr _ fun s _ => ?_
  rw [law_eq, aside_tables]
  refine mean_congr _ fun u _ => ?_
  rw [lawWith_via, mean_lawWith_map, mean_lawWith_serve, gated, mean_lawWith_map, mean_lawWith_serve]; rfl

variable (C) in
theorem mean_keyed (D : Finset E.KeyName) (p : Joint S P B RB α) : mean (keyed X I C F₀ D (beneath T F opens Z p)) φ =
    (sideR T X I F F₀ opens Z C (both S.short) fun a l =>
      if S.short.keyOf l ∈ D then a.2 l else F₀ (a.1 (S.short.keyOf l)) l).whole φ p := by
  rw [keyed, unif_tables (V := fun _ : E.KeyName => S.short.Key), unif_tables (V := S.short.Ans), mean_bind]
  simp only [mean_bind, mean_exposed, Side.whole, sideR, mean_both]
  refine Eq.symm (Eq.trans (mean_congr _ fun s _ => ?_) ((mean_comm ..).trans (mean_congr _ fun k _ => mean_comm ..)))
  exact (mean_comm ..).trans (mean_congr _ fun k _ => mean_comm ..)

variable {T Z} in
theorem stored_opens (hC : ∀ U ∈ C, E.corrupt ⊆ U.1) {n v x x' p c f} (new : ¬ x.1.shown n)
    (l : ∀ rd w u g, Match T F F₀ C n v rd w u g →
      mean (lawWith (hostL T X I opens Z rd w) (.ask c f) x) (fun r => φ r.1) = afterR T X I F F₀ opens Z C φ p n v x' u g)
    (d : Sym2 P.H) (u₀) :
    (stored T X I F opens Z).run φ (.ask c f) x u₀ = mean (tables (Draw.Ans P)) fun u => mean (both S.short) fun a =>
      afterR T X I F F₀ opens Z C φ p n v x' (merge (Lock T x.1.shown) u₀ u) (streams (F n) a.1 a.2) := by
  rw [Side.run, mean_put T C n d]
  simp only [mean_both]
  refine mean_congr _ fun u _ => mean_congr _ fun k _ => mean_congr _ fun r _ => (mean_pure ..).trans ?_
  rw [merge_put T C n d new]
  exact l _ _ _ _ (match_put T F F₀ hC d _ k r)

end SeedEngine.Specified.Proof.Join
