import SeedEngine.Setup.Proof.FeedsAfter
/-! The ideal step gives the keys of the engine. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Feed
open Finset Classical Common _root_.SeedEngine.Setup.Setting Stored
open Function hiding eval
open SeedEngine.Setting (KCall Has hiddenKeys asks partly runOn exposed)
open SeedEngine.Keyed.Proof (IsFix)
open scoped ENNReal

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) (X : E.Profile) (F : P.Dg → K.Fn) (F₀ : K.Fn)
  {B α : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) {C : Finset E.Sets}

/-- The state before the first admission. -/
structure Before (x : Gate E P × Below E S) : Prop where
  name : x.1.name = none
  runs : x.1.runs = fun _ => none
  clean : Clean x.2.2.2.2
  adm : Adm (fun _ => False) x.2.1

theorem looked_gate (w w' : Draws P) (s : P.Func) (t : Gate E P) (c : P.Look) :
    (looked T (seen w s) t c).2 = (looked T (seen w' s) t c).2 := by
  rcases c with m | ⟨m, l, y⟩ <;> simp only [looked, seen] <;> rcases s.kept m with _ | ⟨a, v⟩ <;>
    simp only [Option.map_some, Option.map_none, Option.elim] <;> split_ifs <;> rfl
theorem looked_more (val) (t : Gate E P) (c : P.Look) (n) (h : t.shown n) : (looked T val t c).2.shown n := by
  rcases c with m | ⟨m, l, y⟩ <;> simp only [looked] <;> cases val (.result m) <;> dsimp only [Option.elim] <;> (try split_ifs) <;>
    first | exact h | exact .inl h
theorem looked_agree {w w' : Draws P} (s : P.Func) {t : Gate E P} (h : t.name = none) (c : P.Look)
    (e : ∀ z, ¬ Lock T (looked T (seen w s) t c).2.shown z → w z = w' z) : looked T (seen w s) t c = looked T (seen w' s) t c := by
  rcases c with m | ⟨m, l, y⟩ <;> simp only [looked, seen, h] at e ⊢ <;> rcases q : s.kept m with _ | ⟨a, v⟩ <;>
    simp only [q, Option.map_some, Option.map_none, Option.elim, reduceCtorEq, if_false, Option.bind_some, Option.bind_none] at e ⊢
  · rw [e (.inl a.name) fun z => z (.inr rfl)]
  · by_cases c : y ∈ Set.range T.label
    · simp only [if_pos c] at e ⊢
      rw [e (.inr (a.name, _, y)) fun z => z.1 (.inr rfl)]
    · simp only [if_neg c] at e ⊢
      rw [e (.inr (a.name, _, y)) fun z => c z.2]

/-- The call is an admission that passes. -/
def Opens (c : (B ⊕ P.Look) ⊕ Top K P) (x : Gate E P × Below E S) : Prop :=
  ∃ i m a v, c = .inr (.admit i m) ∧ x.2.2.2.2.kept m = some (a, v) ∧ Admits T x.1 i ⟨a, fun _ => none⟩

variable {S} (C) in
theorem Before.step (rd : Reader E K P) (N : K.Named) (c x) (h : Before S x) (hc : ¬ Opens T S c x) : ∃ shown : P.Dg → Prop, (∀ n, x.1.shown n → shown n) ∧
    (∀ rd' w w', (∀ z, ¬ Lock T shown z → w z = w' z) → hostL T X opens S rd' w c x = hostL T X opens S rd w' c x) ∧
    (∀ w g, hostR T X F F₀ opens S C w g c (embT S N none x) = (hostL T X opens S rd w c x).map fun y => (y.1, embT S N none y.2)) ∧
    ∀ w, ∀ y ∈ (hostL T X opens S rd w c x).support, Before S y.2 ∧ y.2.1.shown = shown := by
  obtain ⟨t, x⟩ := x
  have none' (i) : t.runs i = none := congrFun h.runs i
  have idle {a} (e : ∀ rd : Reader E K P, ∀ w, hostL T X opens S rd w c (t, x) = .pure (a, t, x))
      (e' : ∀ w g, hostR T X F F₀ opens S C w g c (embT S N none (t, x)) = .pure (a, embT S N none (t, x))) :
      ∃ shown : P.Dg → Prop, (∀ n, t.shown n → shown n) ∧
      (∀ rd' w w', (∀ z, ¬ Lock T shown z → w z = w' z) → hostL T X opens S rd' w c (t, x) = hostL T X opens S rd w' c (t, x)) ∧
      (∀ w g, hostR T X F F₀ opens S C w g c (embT S N none (t, x)) =
        (hostL T X opens S rd w c (t, x)).map fun y => (y.1, embT S N none y.2)) ∧
      ∀ w, ∀ y ∈ (hostL T X opens S rd w c (t, x)).support, Before S y.2 ∧ y.2.1.shown = shown :=
    ⟨t.shown, fun _ => id, fun _ w w' _ => by rw [e, e], fun w g => by rw [e, e', PMF.pure_map], fun w y hy => by
      rw [e, PMF.mem_support_pure_iff] at hy; rw [hy]; exact ⟨h, rfl⟩⟩
  rcases c with (c | c) | (c | ⟨i, m⟩ | ⟨i, a, z⟩)
  · refine ⟨t.shown, fun _ => id, fun rd' w w' _ => ?_, fun w g => ?_, fun w y hy => ?_⟩ <;> unfold hostL at *
    · rw [gate_message, gate_message, midL_low, midL_low, low_message opens S w w']
    · rw [hostR, embT, gate_message, gate_message, midL_low, midR_low]
      simp only [PMF.map_comp]; rfl
    · rw [gate_message, midL_low, PMF.map_comp, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨⟨h.name, h.runs, low_clean opens S w _ h.clean z hz, h.adm⟩, rfl⟩
  · let w₀ : Draws P := fun _ => Classical.arbitrary _
    refine ⟨(looked T (seen w₀ x.2.2.2) t c).2.shown, looked_more T _ t c, fun rd' w w' e => ?_, fun w g => ?_, fun w y hy => ?_⟩ <;>
      unfold hostL at *
    · rw [gate_look T t (lookedL X opens S rd' w x), gate_look T t (lookedL X opens S rd w' x),
        looked_agree T _ h.name c (looked_gate T w₀ w _ t c ▸ e)]
    · rw [hostR, embT, gate_look T t (lookedL X opens S rd w x), gate_look T t (lookedR T X F F₀ opens S C w _ _ _ x), PMF.pure_map]
      rfl
    · rw [gate_look T t (lookedL X opens S rd w x), PMF.mem_support_pure_iff] at hy
      obtain ⟨a, b⟩ := looked_same (T := T) (seen w x.2.2.2) t c
      rw [hy]
      exact ⟨⟨a.trans h.name, b.trans h.runs, h.clean, h.adm⟩, congrArg (·.shown) (looked_gate T w w₀ _ t c)⟩
  · by_cases q : ∀ i, c = .draw i → (t.runs i).isSome
    swap
    · push Not at q
      obtain ⟨i, rfl, q⟩ := q
      exact idle (fun _ w => gate_shut T t i q) fun w g => gate_shut T t i q
    by_cases f : IsFix c
    · obtain ⟨_, rfl⟩ := f
      exact idle (fun _ w => (gate_run T t _ q).trans (by rw [midL_void, PMF.pure_map]))
        fun w g => (gate_run T t _ q).trans (by rw [midR_void, PMF.pure_map]; rfl)
    have same (a a' : (y : E.H × E.Program × E.Use) → SeedEngine.Setting.Use.Ans E y.2.2) :
        lawWith (beside (hashLaw E) a) (asks X c x.1) x.2.1 = lawWith (beside (hashLaw E) a') (asks X c x.1) x.2.1 :=
      beside_congr (fun y hy => by simp at hy) (adm_reads h.adm c) _
    refine ⟨t.shown, fun _ => id, fun rd' w w' _ => ?_, fun w g => ?_, fun w y hy => ?_⟩ <;> unfold hostL at *
    · rw [gate_run T t c q, gate_run T t c q, midL_run X opens S rd' w x f, midL_run X opens S rd w' x f, same]
    · rw [hostR, embT, gate_run T t c q, gate_run T t c q, midL_run X opens S rd w x f, midR_run T X F F₀ opens S C w _ _ _ x f, same]
      simp only [PMF.map_comp]; rfl
    · rw [gate_run T t c q, midL_run X opens S rd w x f, PMF.map_comp, PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨⟨h.name, h.runs, h.clean, mem_leaves (adm_asks h.adm c fun i e => by simpa [none'] using q i e) z hz⟩, rfl⟩
  · refine idle (a := ()) (fun rd w => (gate_admit T t (lookedL X opens S rd w x) i m).trans ?_)
      fun w g => (gate_admit T t (lookedR T X F F₀ opens S C w g N none x) i m).trans ?_
    all_goals
      simp only [seen]
      rcases e : x.2.2.2.kept m with _ | ⟨a, v⟩
      · rfl
      · exact if_neg fun q => hc ⟨i, m, a, v, rfl, e, q⟩
  · exact idle (a := none) (fun _ w => (gate_stream T t i a z).trans (by rw [none']; rfl))
      fun w g => (gate_stream T t i a z).trans (by rw [none']; rfl)

variable (φ : α → ℝ≥0∞)

/-- A reader that serves before the first admission, where nobody reads. -/
def idleReader : Reader E K P := fun _ _ _ _ => Classical.arbitrary _

/-- A family of worlds on a table and a further value. -/
structure Side (A τ : Type) where
  ν : PMF A
  host : Draws P → A → (c : (B ⊕ P.Look) ⊕ Top K P) → τ → PMF (Two (Two RB Look.Ans) Top.Ans c × τ)
  emb : Gate E P × Below E S → τ
  pre : ∀ c x, Before S x → ¬ Opens T S c x → ∀ w a,
    host w a c (emb x) = (hostL T X opens S idleReader w c x).map fun y => (y.1, emb y.2)

variable {A A' τ τ' : Type}
section
variable {T X opens S}
/-- Its mean, with the table fixed at the names that are shown. -/
def Side.run (L : Side T X opens S A τ) (p : Joint K P B RB α) (x : Gate E P × Below E S) (u₀ : Draws P) : ℝ≥0∞ :=
  mean (tables (Draw.Ans P)) fun u => mean L.ν fun a =>
    mean (lawWith (L.host (merge (Lock T x.1.shown) u₀ u) a) p (L.emb x)) fun r => φ r.1

theorem Side.run_ask (L : Side T X opens S A τ) (c f) {x} (h : Before S x) (hc : ¬ Opens T S c x) (u₀ : Draws P) {sh : P.Dg → Prop}
    (more : ∀ n, x.1.shown n → sh n)
    (e₁ : ∀ w w', (∀ z, ¬ Lock T sh z → w z = w' z) → hostL T X opens S idleReader w c x = hostL T X opens S idleReader w' c x)
    (e₃ : ∀ w, ∀ y ∈ (hostL T X opens S idleReader w c x).support, y.2.1.shown = sh) :
    L.run φ (.ask c f) x u₀ = mean (tables (Draw.Ans P)) fun v =>
      mean (hostL T X opens S idleReader (merge (Lock T x.1.shown) u₀ v) c x) fun y =>
        L.run φ (f y.1) y.2 (merge (Lock T x.1.shown) u₀ v) := by
  have sub (z) (k : Lock T sh z) : Lock T x.1.shown z := by
    rcases z with n | z
    exacts [fun y => k (more _ y), ⟨fun y => k.1 (more _ y), k.2⟩]
  have e₄ (w u) : hostL T X opens S idleReader (merge (Lock T sh) w u) c x = hostL T X opens S idleReader w c x :=
    e₁ _ _ fun z k => if_neg k
  rw [Side.run, mean_merge (Lock T sh)]
  refine mean_congr _ fun v _ => ?_
  simp only [lawWith, mean_bind, merge_merge sub, L.pre c x h hc, e₄, mean_map]
  rw [mean_congr _ fun u _ => mean_comm .., mean_comm]
  exact mean_congr _ fun y hy => by rw [Side.run, e₃ _ y hy]

theorem before_run (L : Side T X opens S A τ) (L' : Side T X opens S A' τ')
    (go : ∀ c f x u₀, Before S x → Opens T S c x → L.run φ (.ask c f) x u₀ = L'.run φ (.ask c f) x u₀)
    (p : Joint K P B RB α) {x} (h : Before S x) (u₀ : Draws P) : L.run φ p x u₀ = L'.run φ p x u₀ := by
  induction p generalizing x u₀ with
  | ret a => simp only [Side.run, lawWith, mean_pure, mean_const]
  | draw l f ih =>
    have e {A τ : Type} (L : Side T X opens S A τ) : L.run φ (.draw l f) x u₀ = mean l fun b => L.run φ (f b) x u₀ := by
      simp only [Side.run, lawWith, mean_bind]
      rw [mean_congr _ fun u _ => mean_comm .., mean_comm]
    rw [e, e]; exact mean_congr l fun b _ => ih b h u₀
  | ask c f ih =>
    by_cases hc : Opens T S c x
    · exact go c f x u₀ h hc
    · obtain ⟨sh, more, e₁, -, e₃⟩ := h.step T X (fun _ _ _ => Classical.arbitrary _) (fun _ _ => Classical.arbitrary _) opens ∅
        idleReader (Classical.arbitrary _) c x hc
      rw [L.run_ask φ c f h hc u₀ more (e₁ _) fun w y hy => (e₃ w y hy).2, L'.run_ask φ c f h hc u₀ more (e₁ _) fun w y hy => (e₃ w y hy).2]
      exact mean_congr _ fun v _ => mean_congr _ fun y hy => ih y.1 (e₃ _ y hy).1 _

end

/-- Worlds in which parties read from their runs. -/
def sideL (ν : PMF A) (rd : Draws P → A → Reader E K P) : Side T X opens S A (Gate E P × Below E S) where
  ν := ν
  host w a := hostL T X opens S (rd w a) w
  emb := id
  pre c x h hc w a := by
    obtain ⟨_, -, e₁, -⟩ := h.step T X (fun _ _ _ => Classical.arbitrary _) (fun _ _ => Classical.arbitrary _) opens ∅
      idleReader (Classical.arbitrary _) c x hc
    exact (e₁ _ w w fun _ _ => rfl).trans (PMF.map_id _).symm
variable (C) in
/-- Worlds on named keys. -/
def sideR (ν : PMF A) (g : A → K.Streams) :
    Side T X opens S A (Gate E P × ((S.σ × P.Func) × K.Named) × (E.Real × Option K.Named) × Hashes E) where
  ν := ν
  host w a := hostR T X F F₀ opens S C w (g a)
  emb := embT S (Classical.arbitrary _) none
  pre c x h hc w a := by
    obtain ⟨_, -, -, e₂, -⟩ := h.step T X F F₀ opens C idleReader (Classical.arbitrary _) c x hc
    exact e₂ w _

variable (C) in
/-- The run of the second world after the first admission. -/
def afterR (p : Joint K P B RB α) (n : P.Dg) (v : (P.S → P.K) × P.Streams) (x : Gate E P × Below E S) (u : Draws P) (g : K.Streams) : ℝ≥0∞ :=
  mean (lawWith (hostR T X F F₀ opens S C u g) p
    (embT S (Setting.naming T F n v (u (.inl n))) (some (Setting.naming T F n v (u (.inl n)))) x)) fun r => φ r.1

variable {T S} in
/-- At the first admission. -/
theorem opens_at {c x} (h : Before S x) (hc : Opens T S c x) (f) : ∃ n v x' p, ¬ x.1.shown n ∧
    (∀ rd w u g, Match T F F₀ C n v rd w u g →
      mean (lawWith (hostL T X opens S rd w) (.ask c f) x) (fun r => φ r.1) = afterR T X F F₀ opens S C φ p n v x' u g) ∧
    ∀ u g N, mean (lawWith (hostR T X F F₀ opens S C u g) (.ask c f) (embT S N none x)) (fun r => φ r.1) =
      afterR T X F F₀ opens S C φ p n v x' u g := by
  obtain ⟨i, m, a, v, rfl, e, q⟩ := hc
  obtain ⟨t, x⟩ := x
  have nm : x.2.2.2.named a.name = some v := (kept_iff.1 e).2.2.1
  let x' : Gate E P × Below E S := (admitted t i m a.name, { x.1 with known := some fun _ => x.1.hid }, x.2)
  have l (rd : Reader E K P) (w) : hostL T X opens S rd w (.inr (.admit i m)) (t, x) = .pure ((), x') := by
    rw [hostL, gate_admit T t (lookedL X opens S rd w x)]
    simp only [seen, show x.2.2.2.kept m = _ from e, Option.map_some, Option.elim]
    rw [if_pos (by exact q), midL_fix, PMF.pure_map]
  have r (w g N) : hostR T X F F₀ opens S C w g (.inr (.admit i m)) (embT S N none (t, x)) = .pure ((),
      embT S (Setting.naming T F a.name v (w (.inl a.name))) (some (Setting.naming T F a.name v (w (.inl a.name)))) x') := by
    rw [hostR, embT, gate_admit T t (lookedR T X F F₀ opens S C w g N none x)]
    simp only [seen, show x.2.2.2.kept m = _ from e, Option.map_some, Option.elim]
    rw [if_pos (by exact q), midR_fix, PMF.pure_map]
    simp only [Feed.named, nm, Option.getD_some, Option.getD_none]; rfl
  have aft : After T S a.name v x' := by
    refine ⟨rfl, h.clean, ⟨m, a, e, rfl⟩, fun j m' z => ?_, Adm.mono ⟨h.adm.salt, h.adm.runs, h.adm.joined⟩ fun _ => False.elim⟩
    dsimp only [x', admitted] at z ⊢
    by_cases c : j = i
    · subst c
      rw [update_self] at z; cases z
      exact ⟨_, q.2.1, by rw [show x.2.2.2.kept m = _ from e, ← show a.party = _ from q.1]⟩
    · rw [update_of_ne c, show t.runs = _ from h.runs] at z; cases z
  refine ⟨a.name, v, x', f (), (q.2.2.resolve_left fun z => nomatch z.symm.trans h.name).2, fun rd w u g M => ?_, fun u g N => ?_⟩
  · simp only [lawWith, mean_bind, l, mean_pure]
    exact run_along _ (fun c y => After.step X opens M c y) (After.keep X opens rd w) _ φ aft
  · simp only [lawWith, mean_bind, r, mean_pure, afterR]

/-- The first state. -/
def start (s : S.σ) : Gate E P × Below E S :=
  (⟨none, fun _ => none, fun _ => False⟩, .first (Classical.arbitrary _), fun _ => none, s, empty P)
theorem before_start (s : S.σ) : Before (E := E) S (start S s) := ⟨rfl, rfl, fun _ _ _ e => (nomatch e), adm_first _⟩

variable {T X opens S} in
/-- The whole game of a family. -/
def Side.whole (L : Side T X opens S A τ) (p : Joint K P B RB α) : ℝ≥0∞ := mean S.first fun s => mean (tables (Draw.Ans P)) fun u =>
  mean L.ν fun a => mean (lawWith (L.host u a) p (L.emb (start S s))) fun r => φ r.1

variable {T X opens S} in
theorem whole_eq (L : Side T X opens S A τ) (L' : Side T X opens S A' τ')
    (go : ∀ c f x u₀, Before S x → Opens T S c x → L.run φ (.ask c f) x u₀ = L'.run φ (.ask c f) x u₀) (p : Joint K P B RB α) :
    L.whole φ p = L'.whole φ p := mean_congr _ fun s _ => by
  rw [mean_merge (Lock T (start (E := E) S s).1.shown), mean_merge (Lock T (start (E := E) S s).1.shown) fun u => mean L'.ν _]
  exact mean_congr _ fun v _ => before_run φ L L' go p (before_start S s) v

/-- The engine on stored keys. -/
def stored : Side T X opens S Unit (Gate E P × Below E S) := sideL T X opens S (.pure ()) fun w _ s => value T F (seen w s)

theorem mean_above (p : Joint K P B RB α) : mean ((idealWith opens S).law (above T X F p)) φ = (stored T X F opens S).whole φ p := by
  rw [mean_ideal]
  refine mean_congr _ fun s _ => mean_congr _ fun u _ => Eq.trans ?_ (mean_pure ..).symm
  rw [above, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, onRuns_eq]; rfl

variable (C) in
theorem mean_runOn (p : Joint K P B RB α) (g) : mean (runOn X C F₀ g (beneath T F opens S C p)) φ =
    mean S.first fun s => mean (tables (Draw.Ans P)) fun u =>
      mean (lawWith (hostR T X F F₀ opens S C u g) p (embT S (Classical.arbitrary _) none (start S s))) fun r => φ r.1 := by
  rw [runOn, Env.mean_law]
  refine (mean_pure ..).trans ?_
  show mean (lawWith (ro (hashLaw E)) _ fun _ => none) (fun r : α × Hashes E => φ r.1) = _
  rw [lawWith_via, exposed, mean_lawWith_map, mean_lawWith_serve, beneath, mean_lawWith_sample_seq]
  refine mean_congr _ fun s _ => ?_
  rw [law_eq, aside_tables]
  refine mean_congr _ fun u _ => ?_
  rw [lawWith_via, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]; rfl

variable (K) in
/-- Uniform keys and streams. -/
def both : PMF (K.Keys × K.Streams) := (tables fun _ : E.KeyName => K.Key).bind fun k => (tables K.Ans).map (k, ·)
theorem mean_both (ψ : K.Keys × K.Streams → ℝ≥0∞) :
    mean (both K) ψ = mean (tables fun _ : E.KeyName => K.Key) fun k => mean (tables K.Ans) fun r => ψ (k, r) := by
  simp only [both, mean_bind, mean_map]

variable (C) in
theorem mean_partly (D : Finset E.KeyName) (p : Joint K P B RB α) : mean (partly X C F₀ D (beneath T F opens S C p)) φ =
    (sideR T X F F₀ opens S C (both K) fun a l => if K.keyOf l ∈ D then a.2 l else F₀ (a.1 (K.keyOf l)) l).whole φ p := by
  rw [partly, unif_tables (V := fun _ : E.KeyName => K.Key), unif_tables (V := K.Ans), mean_bind]
  simp only [mean_bind, mean_runOn, Side.whole, sideR, mean_both]
  refine Eq.symm (Eq.trans (mean_congr _ fun s _ => ?_) ((mean_comm ..).trans (mean_congr _ fun k _ => mean_comm ..)))
  exact (mean_comm ..).trans (mean_congr _ fun k _ => mean_comm ..)

variable {T S} in
theorem stored_opens (hC : ∀ U ∈ C, E.corrupt ⊆ U.1) {n v x x' p c f} (new : ¬ x.1.shown n)
    (l : ∀ rd w u g, Match T F F₀ C n v rd w u g →
      mean (lawWith (hostL T X opens S rd w) (.ask c f) x) (fun r => φ r.1) = afterR T X F F₀ opens S C φ p n v x' u g) (d : Sym2 P.H) (u₀) :
    (stored T X F opens S).run φ (.ask c f) x u₀ = mean (tables (Draw.Ans P)) fun u => mean (both K) fun a =>
      afterR T X F F₀ opens S C φ p n v x' (merge (Lock T x.1.shown) u₀ u) (streams (F n) a.1 a.2) := by
  rw [Side.run, mean_put T C n d]
  simp only [mean_both]
  refine mean_congr _ fun u _ => mean_congr _ fun k _ => mean_congr _ fun r _ => (mean_pure ..).trans ?_
  rw [merge_put T C n d new]
  exact l _ _ _ _ (match_put T F F₀ hC d _ k r)

end Feed
open Common _root_.SeedEngine.Setup.Setting Feed

theorem feeds : Feeds := fun E _ K P T X F B RB opens S C hC α A => ext_mean fun φ => by
  rw [mean_above, mean_partly]
  refine whole_eq φ _ _ (fun c f x u₀ h hc => ?_) A
  obtain ⟨n, v, x', p, new, l, r⟩ := opens_at (C := C) X (fun _ => F) F opens φ h hc f
  obtain ⟨i, -⟩ := hc
  rw [stored_opens X _ F opens φ hC new l s(T.same i, T.same i)]
  exact mean_congr _ fun u _ => mean_congr _ fun a _ => (r ..).symm

end SeedEngine.Setup.Proof
