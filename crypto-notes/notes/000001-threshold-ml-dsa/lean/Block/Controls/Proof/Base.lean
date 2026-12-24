import Block.Controls.Statement
import Block.Witness.Zero
import Block.Proof.First.Top
/-! # The relay's moves at a fixed table, for all draws -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)
open scoped ENNReal

/-! ## Mixtures -/
section
variable {A B Ω Ω' : Type} {q : PMF A} {k : A → PMF B} {μ : PMF Ω} {ν : PMF Ω'}
/-- `q` draws a label from `μ`, and then a result that meets `P` at this label. -/
def Mixes (q : PMF A) (μ : PMF Ω) (P : Ω → A → Prop) : Prop :=
  ∃ κ : Ω → PMF A, q = μ.bind κ ∧ ∀ ω ∈ μ.support, ∀ a ∈ (κ ω).support, P ω a
theorem Mixes.mono {P P' : Ω → A → Prop} (h : Mixes q μ P) (i : ∀ ω ∈ μ.support, ∀ a, P ω a → P' ω a) : Mixes q μ P' :=
  let ⟨κ, e, h⟩ := h; ⟨κ, e, fun ω hω a ha => i ω hω a (h ω hω a ha)⟩
theorem Mixes.const {P : Ω → A → Prop} (h : ∀ a ∈ q.support, ∀ ω ∈ μ.support, P ω a) : Mixes q μ P :=
  ⟨fun _ => q, (PMF.bind_const ..).symm, fun ω hω a ha => h a ha ω hω⟩
theorem Mixes.map (f : Ω → A) : Mixes (μ.map f) μ fun ω a => a = f ω :=
  ⟨fun ω => .pure (f ω), rfl, fun _ _ _ h => (PMF.mem_support_pure_iff ..).1 h⟩
theorem Mixes.then {P : Ω → B → Prop} (h : Mixes q μ fun ω a => ∀ b ∈ (k a).support, P ω b) : Mixes (q.bind k) μ P := by
  obtain ⟨κ, rfl, h⟩ := h
  refine ⟨fun ω => (κ ω).bind k, PMF.bind_bind .., fun ω hω b hb => ?_⟩
  obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
  exact h ω hω a ha b hb
theorem Mixes.later {P : Ω → B → Prop} (h : ∀ a ∈ q.support, Mixes (k a) μ P) : Mixes (q.bind k) μ P := by
  have this (a) : ∃ κ : Ω → PMF B, k a = μ.bind κ ∧ (a ∈ q.support → ∀ ω ∈ μ.support, ∀ b ∈ (κ ω).support, P ω b) := by
    by_cases m : a ∈ q.support
    · obtain ⟨κ, e, h⟩ := h a m; exact ⟨κ, e, fun _ => h⟩
    · exact ⟨fun _ => k a, (PMF.bind_const ..).symm, fun x => absurd x m⟩
  choose κ e h using this
  refine ⟨fun ω => q.bind (κ · ω), (congrArg q.bind (funext e)).trans (PMF.bind_comm ..), fun ω hω b hb => ?_⟩
  obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
  exact h a ha ω hω b hb
theorem Mixes.bind {ν : Ω → PMF Ω'} {P : Ω × Ω' → B → Prop} (h : Mixes q μ fun ω a => Mixes (k a) (ν ω) fun ω' => P (ω, ω')) :
    Mixes (q.bind k) (μ.bind fun ω => (ν ω).map (ω, ·)) P := by
  obtain ⟨κ, rfl, h⟩ := h
  have this (ω) : ∃ κ' : Ω' → PMF B, (κ ω).bind k = (ν ω).bind κ' ∧
      (ω ∈ μ.support → ∀ ω' ∈ (ν ω).support, ∀ b ∈ (κ' ω').support, P (ω, ω') b) := by
    by_cases m : ω ∈ μ.support
    · obtain ⟨κ', e, h⟩ := Mixes.later (h ω m); exact ⟨κ', e, fun _ => h⟩
    · exact ⟨fun _ => (κ ω).bind k, (PMF.bind_const ..).symm, fun x => absurd x m⟩
  choose κ' e h using this
  refine ⟨fun w => κ' w.1 w.2, ?_, fun w hw => ?_⟩
  · rw [PMF.bind_bind, PMF.bind_bind]; exact congrArg μ.bind (funext fun ω => by rw [e, PMF.bind_map]; rfl)
  · obtain ⟨ω, hω, hw⟩ := (PMF.mem_support_bind_iff ..).1 hw
    obtain ⟨ω', hω', rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
    exact h ω hω ω' hω'
theorem Mixes.le_mean {φ : A → ℝ≥0∞} {ψ : Ω → ℝ≥0∞} (h : Mixes q μ fun ω a => ψ ω ≤ φ a) : mean μ ψ ≤ mean q φ := by
  obtain ⟨κ, rfl, h⟩ := h
  rw [mean_bind]; exact mean_mono _ fun ω hω => Common.le_mean _ (h ω hω)
theorem Mixes.mean_le {φ : A → ℝ≥0∞} {ψ : Ω → ℝ≥0∞} (h : Mixes q μ fun ω a => φ a ≤ ψ ω) : mean q φ ≤ mean μ ψ := by
  obtain ⟨κ, rfl, h⟩ := h
  rw [mean_bind]; exact mean_mono _ fun ω hω => Common.mean_le _ (h ω hω)
end

/-! ## Runs of the relay -/
abbrev named0 : Named := ⟨0, 0, 0, 0, 0, 0, 0⟩
variable (e : Fetched → Fetched) (g : Table)
abbrev Cfg := Config (upon caps (edited caps e))
abbrev Relay := Net (edited caps e)
variable {e} {α β Ω Ω' : Type}
def law (p : Relay e α) (c : Cfg e) : PMF (Option α × Cfg e) := fixed g (p.run.serve (capped _ caps).answer c)
def Must (p : Relay e α) (c : Cfg e) (P : Option α → Cfg e → Prop) : Prop := ∀ r ∈ (law g p c).support, P r.1 r.2
def Mix (μ : PMF Ω) (p : Relay e α) (c : Cfg e) (P : Ω → Option α → Cfg e → Prop) : Prop :=
  Mixes (law g p c) μ fun ω r => P ω r.1 r.2
/-- The relay gets `a`, and the game ends in a state that meets `Q`. -/
def Yields (p : Relay e α) (c : Cfg e) (a : Option α) (Q : Cfg e → Prop) : Prop := Must g p c fun o c' => o = a ∧ Q c'
variable {g} {c : Cfg e} {p : Relay e α} {f : α → Relay e β} {μ : PMF Ω}
theorem law_bind : law g (p >>= f) c = (law g p c).bind fun r => r.1.elim (.pure (none, r.2)) fun a => law g (f a) r.2 := by
  refine (congrArg (fixed g) (serve_seq ..)).trans ((fixed_bind' ..).trans (congrArg _ (funext fun r => ?_)))
  rcases r with ⟨_ | _, _⟩ <;> rfl
theorem Must.pure {a : α} {P} (h : P (some a) c) : Must g (pure a : Relay e α) c P := fun _ m => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
theorem Must.mono {P P' : Option α → Cfg e → Prop} (h : Must g p c P) (i : ∀ a c, P a c → P' a c) : Must g p c P' :=
  fun r m => i _ _ (h r m)
theorem Yields.mono {a Q Q'} (h : Yields g p c a Q) (i : ∀ c, Q c → Q' c) : Yields g p c a Q' :=
  Must.mono h fun _ _ x => ⟨x.1, i _ x.2⟩
theorem Yields.bind {a Q P} (h : Yields g p c (some a) Q) (i : ∀ c', Q c' → Must g (f a) c' P) : Must g (p >>= f) c P := fun r m => by
  rw [law_bind] at m
  obtain ⟨⟨_, c'⟩, m', m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨rfl, x⟩ := h _ m'
  exact i c' x r m
theorem Yields.stop {Q P} (h : Yields g p c none Q) (i : ∀ c', Q c' → P none c') : Must g (p >>= f) c P := fun r m => by
  rw [law_bind] at m
  obtain ⟨⟨_, c'⟩, m', m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨rfl, x⟩ := h _ m'
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  exact i c' x
theorem Yields.mix {a Q P} (h : Yields g p c (some a) Q) (i : ∀ c', Q c' → Mix g μ (f a) c' P) : Mix g μ (p >>= f) c P := by
  rw [Mix, law_bind]
  refine .later fun ⟨_, c'⟩ m => ?_
  obtain ⟨rfl, x⟩ := h _ m
  exact i c' x
theorem Must.mix {P : Ω → Option α → Cfg e → Prop} (h : Must g p c fun o c' => ∀ ω ∈ μ.support, P ω o c') : Mix g μ p c P := .const h
theorem Mix.mono {P P' : Ω → Option α → Cfg e → Prop} (h : Mix g μ p c P) (i : ∀ ω ∈ μ.support, ∀ a c, P ω a c → P' ω a c) :
    Mix g μ p c P' := Mixes.mono h fun ω m _ => i ω m _ _
theorem Mix.must {P} (h : Mix g μ p c fun ω o c' => o.elim (P ω none c') fun a => Must g (f a) c' (P ω)) : Mix g μ (p >>= f) c P := by
  rw [Mix, law_bind]
  refine .then (Mixes.mono h fun ω _ ⟨o, c'⟩ x r m => ?_)
  cases o
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact x
  · exact x r m
theorem Mix.bind {ν : Ω → PMF Ω'} {P} (h : Mix g μ p c fun ω o c' => ∃ a, o = some a ∧ Mix g (ν ω) (f a) c' fun ω' => P (ω, ω')) :
    Mix g (μ.bind fun ω => (ν ω).map (ω, ·)) (p >>= f) c P := by
  rw [Mix, law_bind]
  refine Mixes.bind (Mixes.mono h fun ω _ ⟨o, c'⟩ ⟨a, x, y⟩ => ?_)
  obtain rfl : o = some a := x
  exact y

/-! ## The state of the game -/
def bad (i : ℕ) : Prop := i = 1 ∨ i = 3
def Good (i : ℕ) : Prop := i = 0 ∨ i = 2
theorem Good.hon {i} (h : Good i) : ¬ bad i := by unfold Good at h; unfold bad; omega
/-- The runs `cmds` were started and `notes` were noted. Party `i` is in the state `m`, and the other honest party in `o`. -/
structure At (c : Cfg e) (cmds : List (ℕ × ℕ × Command τ)) (notes : List (ℕ × ℕ × Note τ)) (i : ℕ) (m o : Machine) (z : Middle.Real) : Prop where
  good : Good i
  corrupt : c.log.Corrupt = bad
  started : ∀ i n t, c.log.Started i n t ↔ (i, n, t) ∈ cmds
  noted : ∀ i n y, c.log.Noted i n y ↔ (i, n, y) ∈ notes
  one : ∀ i n h S msg sid a, (i, n, .sign ⟨h, S, msg, .attempt sid a⟩) ∈ cmds → (sid, a) = (2, 0)
  state : c.state i = m
  other : c.state (2 - i) = o
  shared : c.shared = z
/-- A way to answer the acts of a party. -/
abbrev Acts (σ : Type) := (y : Act rounds Val F) → σ → y.Ans × σ
variable (e g) in
/-- What answers the calls of party `i`. -/
def hostOn {σ : Type} (A : Acts σ) (i : ℕ) : (c : PCall) → (Prep × Pair) × σ → PMF (PAns c × (Prep × Pair) × σ)
  | .inl (.inl z), s => .pure (g z, s)
  | .inl (.inr y), s => (fixed g (edited caps e bad (some i) y s.1)).map fun r => (r.1, r.2, s.2)
  | .inr y, s => .pure ((A y s.2).1, s.1, (A y s.2).2)
abbrev onBoard (i : ℕ) : Acts (Board rounds) := fun y B => B.act bad i y
variable (e g) in
abbrev host (i : ℕ) := hostOn e g (onBoard i) i
theorem host_step {i} (h : Good i) (n x m z) :
    fixed g (((upon caps (edited caps e)).step i n x () m).serve ((upon caps (edited caps e)).link bad i) z) =
    lawWith (host e g i) (m.step i n x) z := by
  refine (congrArg (fixed g) (serve_via ..)).trans ((fixed_serve ..).trans ?_)
  congr 1; funext c s
  rcases c with (y | y) | y
  · rfl
  · exact (fixed_bind' ..).trans ((PMF.bind_pure _).trans (fixed_map ..))
  · show PMF.pure (if bad i then _ else _) = _
    rw [if_neg h.hon]; rfl
variable {cmds notes} {m o : Machine} {z : Middle.Real} {i n : ℕ} {x : Command τ ⊕ In}
theorem At.swap (A : At c cmds notes i m o z) : At c cmds notes (2 - i) o m z := by
  have := A.good; unfold Good at this
  exact ⟨by unfold Good; omega, A.corrupt, A.started, A.noted, A.one, A.other, (congrArg c.state (show 2 - (2 - i) = i by omega)).trans A.state, A.shared⟩
theorem At.up (A : At c cmds notes 0 m o z) : At c cmds notes 2 o m z := A.swap
theorem At.down (A : At c cmds notes 2 m o z) : At c cmds notes 0 o m z := A.swap
/-- The step may run: a reply, or a command in a new run that names no other attempt. -/
def May (cmds : List (ℕ × ℕ × Command τ)) (i n : ℕ) : Command τ ⊕ In → Prop
  | .inl t => (∀ t', (i, n, t') ∉ cmds) ∧ ∀ h S msg sid a, t = .sign ⟨h, S, msg, .attempt sid a⟩ → (sid, a) = (2, 0)
  | .inr _ => True
theorem May.inr {y} : May cmds i n (.inr y) := trivial
theorem May.inl {t} (h : ∀ t', (i, n, t') ∉ cmds) (h' : ∀ h S msg sid a, t = .sign ⟨h, S, msg, .attempt sid a⟩ → (sid, a) = (2, 0)) :
    May cmds i n (.inl t) := ⟨h, h'⟩
def begun (cmds : List (ℕ × ℕ × Command τ)) (i n : ℕ) : Command τ ⊕ In → List (ℕ × ℕ × Command τ)
  | .inl t => (i, n, t) :: cmds | .inr _ => cmds
abbrev Shown := Option (ℕ × LateSeed × (Fin 21 → Fq))
def next (c : Cfg e) (i n : ℕ) (x : Command τ ⊕ In) (r : ((Shown × List (Note τ)) × Machine) × Middle.Real) : Cfg e :=
  ⟨c.log.add (.step i n x r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩
theorem law_go (A : At c cmds notes i m o z) (h : May cmds i n x) : law g (go i n x) c =
    (lawWith (host e g i) (m.step i n x) z).map fun r => (some ((r.1.1.1.map (·.2.2)).getD 0), next c i n x r) := by
  have ok : ¬ c.log.Corrupt i ∧ (capped _ caps).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t) := by
    refine ⟨A.corrupt ▸ A.good.hon, ?_, fun l t s => ?_⟩
    · refine (Set.encard_le_encard (t := {(2, 0)}) fun y hy => ?_).trans (Set.encard_singleton _).le
      obtain ⟨h', S, msg, rfl | ⟨i, n', s⟩⟩ := hy
      · exact h.2 _ _ _ _ _ rfl
      · exact A.one _ _ _ _ _ _ _ ((A.started ..).1 s)
    · cases x
      · exact h.1 _ ((A.started ..).1 s)
      · cases l
  have l : law g (move (.step i n x)) c = (lawWith (host e g i) (m.step i n x) z).map fun r => (some (some r.1.1), next c i n x r) := by
    have : law g (move (.step i n x)) c = (fixed g ((capped _ caps).answer (.step i n x) c)).map fun r => (some r.1, r.2) :=
      fixed_bind' ..
    rw [this, answer_step _ g c i n x () rfl ok, A.corrupt, host_step A.good, A.state, A.shared, PMF.map_comp]; rfl
  rw [go, law_bind, l, PMF.bind_map]; rfl
theorem At.next (A : At c cmds notes i m o z) (h : May cmds i n x) (r) :
    At (next c i n x r) (begun cmds i n x) (r.1.1.2.map (i, n, ·) ++ notes) i r.1.2 o r.2 := by
  refine ⟨A.good, ?_, fun i' n' t => ?_, fun i' n' y => ?_, ?_, by simp only [Controls.next, update_self], ?_, rfl⟩
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans A.corrupt
  · have := A.started i' n' t
    simp only [Log.Started, Log.add, Controls.next, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    cases x
    · simp only [begun, List.mem_cons, Prod.mk.injEq, Sum.inl.injEq]
      exact or_congr_left ⟨fun ⟨_, _, a, b, c, _⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨_, _, a, b, c, rfl, rfl⟩⟩
    · simp [begun]
  · have := A.noted i' n' y
    simp only [Log.Noted, Log.add, Controls.next, List.mem_cons, or_and_right, exists_or, Event.step.injEq, List.mem_append, List.mem_map,
      Prod.mk.injEq] at this ⊢
    rw [this]
    exact or_congr_left ⟨fun ⟨_, _, _, ⟨a, b, _, _, e⟩, h'⟩ => ⟨y, e ▸ h', a.symm, b.symm, rfl⟩,
      fun ⟨_, h', a, b, e⟩ => ⟨_, _, _, ⟨a.symm, b.symm, rfl, rfl, rfl⟩, e ▸ h'⟩⟩
  · intro i' n' h' S msg sid a j
    cases x
    · rcases List.mem_cons.1 j with j | j
      · exact h.2 _ _ _ _ _ (Prod.mk.inj (Prod.mk.inj j).2).2.symm
      · exact A.one _ _ _ _ _ _ _ j
    · exact A.one _ _ _ _ _ _ _ j
  · have := A.good; unfold Good at this
    simp only [Controls.next]; rw [update_of_ne (by omega)]; exact A.other
end Block.Controls
