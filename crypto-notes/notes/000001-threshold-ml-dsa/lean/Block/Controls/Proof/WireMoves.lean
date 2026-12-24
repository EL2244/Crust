import Block.Controls.Proof.WireCode
/-! # The relay's moves on real messages, at a fixed table -/
noncomputable section
namespace Block.Controls.Wire
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Suite
open MoulinUnaided hiding Functions suite wireForgery
open Block.Wire (Functions suite wireForgery)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)

variable {f : Functions} (g : Table) {α β Ω Ω' : Type}
abbrev Cfg (f : Functions) := Config (Real (protocol caps) (suite f))
def law (p : Net f α) (c : Cfg f) : PMF (Option α × Cfg f) := fixed g (p.run.serve (wired (model caps)).answer c)
def Must (p : Net f α) (c : Cfg f) (P : Option α → Cfg f → Prop) : Prop := ∀ r ∈ (law g p c).support, P r.1 r.2
def Mix (μ : PMF Ω) (p : Net f α) (c : Cfg f) (P : Ω → Option α → Cfg f → Prop) : Prop :=
  Mixes (law g p c) μ fun ω r => P ω r.1 r.2
/-- The relay gets `a`, and the game ends in a state that meets `Q`. -/
def Yields (p : Net f α) (c : Cfg f) (a : Option α) (Q : Cfg f → Prop) : Prop := Must g p c fun o c' => o = a ∧ Q c'
variable {g} {c : Cfg f} {p : Net f α} {k : α → Net f β} {μ : PMF Ω}
theorem law_bind : law g (p >>= k) c = (law g p c).bind fun r => r.1.elim (.pure (none, r.2)) fun a => law g (k a) r.2 := by
  refine (congrArg (fixed g) (serve_seq ..)).trans ((fixed_bind' ..).trans (congrArg _ (funext fun r => ?_)))
  rcases r with ⟨_ | _, _⟩ <;> rfl
theorem Must.pure {a : α} {P} (h : P (some a) c) : Must g (pure a : Net f α) c P := fun _ m => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
theorem Must.mono {P P' : Option α → Cfg f → Prop} (h : Must g p c P) (i : ∀ a c, P a c → P' a c) : Must g p c P' :=
  fun r m => i _ _ (h r m)
theorem Yields.mono {a Q Q'} (h : Yields g p c a Q) (i : ∀ c, Q c → Q' c) : Yields g p c a Q' :=
  Must.mono h fun _ _ x => ⟨x.1, i _ x.2⟩
theorem Yields.bind {a Q P} (h : Yields g p c (some a) Q) (i : ∀ c', Q c' → Must g (k a) c' P) : Must g (p >>= k) c P := fun r m => by
  rw [law_bind] at m
  obtain ⟨⟨_, c'⟩, m', m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨rfl, x⟩ := h _ m'
  exact i c' x r m
theorem Yields.stop {Q P} (h : Yields g p c none Q) (i : ∀ c', Q c' → P none c') : Must g (p >>= k) c P := fun r m => by
  rw [law_bind] at m
  obtain ⟨⟨_, c'⟩, m', m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨rfl, x⟩ := h _ m'
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  exact i c' x
theorem Yields.mix {a Q P} (h : Yields g p c (some a) Q) (i : ∀ c', Q c' → Mix g μ (k a) c' P) : Mix g μ (p >>= k) c P := by
  rw [Mix, law_bind]
  refine .later fun ⟨_, c'⟩ m => ?_
  obtain ⟨rfl, x⟩ := h _ m
  exact i c' x
theorem Must.mix {P : Ω → Option α → Cfg f → Prop} (h : Must g p c fun o c' => ∀ ω ∈ μ.support, P ω o c') : Mix g μ p c P := .const h
theorem Mix.mono {P P' : Ω → Option α → Cfg f → Prop} (h : Mix g μ p c P) (i : ∀ ω ∈ μ.support, ∀ a c, P ω a c → P' ω a c) :
    Mix g μ p c P' := Mixes.mono h fun ω m _ => i ω m _ _
theorem Mix.must {P} (h : Mix g μ p c fun ω o c' => o.elim (P ω none c') fun a => Must g (k a) c' (P ω)) : Mix g μ (p >>= k) c P := by
  rw [Mix, law_bind]
  refine .then (Mixes.mono h fun ω _ ⟨o, c'⟩ x r m => ?_)
  cases o
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact x
  · exact x r m
theorem Mix.bind {ν : Ω → PMF Ω'} {P} (h : Mix g μ p c fun ω o c' => ∃ a, o = some a ∧ Mix g (ν ω) (k a) c' fun ω' => P (ω, ω')) :
    Mix g (μ.bind fun ω => (ν ω).map (ω, ·)) (p >>= k) c P := by
  rw [Mix, law_bind]
  refine Mixes.bind (Mixes.mono h fun ω _ ⟨o, c'⟩ ⟨a, x, y⟩ => ?_)
  obtain rfl : o = some a := x
  exact y

/-! ## Steps -/
structure At (c : Cfg f) (cmds : List (ℕ × ℕ × Command τ)) (notes : List (ℕ × ℕ × Note τ)) (i : ℕ) (m o : Machine × (suite f).Local)
    (z : (Prep × Pair) × Tabs f) : Prop where
  good : Good i
  corrupt : c.log.Corrupt = bad
  started : ∀ i n t, c.log.Started i n t ↔ (i, n, t) ∈ cmds
  noted : ∀ i n y, c.log.Noted i n y ↔ (i, n, y) ∈ notes
  one : ∀ i n h S msg sid a, (i, n, .sign ⟨h, S, msg, .attempt sid a⟩) ∈ cmds → (sid, a) = (2, 0)
  state : c.state i = m
  other : c.state (2 - i) = o
  shared : c.shared = z
variable {cmds notes} {m m' m'' : Machine} {l l₁ : (suite f).Local} {w : Machine × (suite f).Local} {z z' : Prep × Pair} {T : Tabs f} {i n j : ℕ}
  {x : Command τ ⊕ In} {e : (suite f).Proof}
theorem At.swap {m z} (A : At c cmds notes i m w z) : At c cmds notes (2 - i) w m z := by
  have := A.good; unfold Good at this
  exact ⟨by unfold Good; omega, A.corrupt, A.started, A.noted, A.one, A.other, (congrArg c.state (show 2 - (2 - i) = i by omega)).trans A.state, A.shared⟩
theorem At.up {m z} (A : At c cmds notes 0 m w z) : At c cmds notes 2 w m z := A.swap
theorem At.down {m z} (A : At c cmds notes 2 m w z) : At c cmds notes 0 w m z := A.swap
theorem At.shared' {m z} (A : At c cmds notes i m w z) (y) : At ({ c with shared := y } : Cfg f) cmds notes i m w y :=
  ⟨A.good, A.corrupt, A.started, A.noted, A.one, A.state, A.other, rfl⟩
abbrev Said := List (Act rounds Val F)
abbrev RunW (g : Table) (i : ℕ) (ok : Prop) (e : (suite f).Proof) {γ : Type} (p : Party γ) (z : Prep × Pair) (t : Said) :=
  RunOn (edit true true) g i (Suite.answer ok e) p z t
theorem code_serve (p : (suite f).Code α) (z T) : fixed g (((protocol caps).code (suite f) p).serve
    ((Real (protocol caps) (suite f)).link bad i) (z, T)) = (code g i p T).map fun r => (r.1, z, r.2) := by
  induction p generalizing T with
  | ret a => exact (PMF.pure_map (fun r : α × Tabs f => (r.1, z, r.2)) (a, T)).symm
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    have e : code g i (.ask y k) T = (fixed g (Suite.serve (suite f).keyed bad (some i) y T)).bind fun r => code g i (k r.1) r.2 := fixed_bind' ..
    rw [e, PMF.map_bind]
    refine (fixed_bind' g (_ <$> Suite.serve (suite f).keyed bad (some i) y T) _).trans ?_
    rw [fixed_map, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem party_serve {γ : Type} (ok) (p : Party γ) (t z T) : fixed g ((p.serve ((protocol caps).inStep (suite f) (fun x => call x) ok e) t).serve
    ((Real (protocol caps) (suite f)).link bad i) (z, T)) = (RunW g i ok e p z t).map fun r => ((r.1, r.2.2), r.2.1, T) := by
  induction p generalizing t z with
  | ret a => exact (PMF.pure_map (fun r : γ × (Prep × Pair) × Said => ((r.1, r.2.2), r.2.1, T)) (a, z, t)).symm
  | draw d k ih => exact (congrArg d.bind (funext fun b => ih b t z)).trans (by rw [RunW, RunOn, lawWith_draw, PMF.map_bind])
  | ask y k ih =>
    rw [RunW, RunOn, lawWith_ask, PMF.map_bind]
    rcases y with (y | y) | y
    · rw [hostOn, PMF.pure_bind]; exact ih _ _ _
    · refine (fixed_bind' g (_ <$> Prog.via _ _) _).trans ?_
      rw [fixed_map, via_self, PMF.bind_map, hostOn, PMF.bind_map, ← ideal_eq]
      exact congrArg _ (funext fun r => ih r.1 t r.2)
    · rw [hostOn, PMF.pure_bind]; exact ih _ _ _
def next (c : Cfg f) (i n : ℕ) (x : Command τ ⊕ In) (e : (suite f).Proof) (r : ((Shown × List (Note τ)) × Machine) × (Prep × Pair) × Said)
    (b : (List (suite f).Msg × (suite f).Local) × Tabs f) : Cfg f :=
  ⟨c.log.add (.step i n (x.map id (·, e)) (r.1.1.1, b.1.1) r.1.1.2), update c.state i (r.1.2, b.1.2), r.2.1, b.2⟩
theorem plain_started {w : Log (Real (protocol caps) (suite f))} {i n t} : (plain w).Started i n t ↔ w.Started i n t := by
  simp only [Log.Started, plain, List.mem_map]
  constructor
  · rintro ⟨_, _, ⟨_, _, x | x, o, l⟩ | _, h, e⟩ <;> cases e; exact ⟨_, _, h⟩
  · rintro ⟨o, l, h⟩; exact ⟨_, _, _, h, rfl⟩
theorem law_go {ok} (A : At c cmds notes i (m, l) w (z, T)) (h : May cmds i n x) (he : x.isLeft → e = .none)
    (hr : code g i (hear i l e) T = .pure ((ok, l₁), T)) : law g (go i n x e) c = (RunW g i ok e (m.step i n x) z []).bind fun r =>
      (code g i (emitAll (emit i n e) r.2.2 l₁) T).map fun b => (some ((r.1.1.1.map (·.2.2)).getD 0, b.1.1), next c i n x e r b) := by
  have ok' : ¬ c.log.Corrupt i ∧ (wired (model caps)).allows c.log i n (x.map id (·, e)) ∧ ((x.map id (·, e)).isLeft → ∀ t, ¬ c.log.Started i n t) := by
    refine ⟨A.corrupt ▸ A.good.hon, ?_, fun l t s => ?_⟩
    · refine (Set.encard_le_encard (t := {(2, 0)}) fun y hy => ?_).trans (Set.encard_singleton _).le
      obtain ⟨h', S, msg, hy | ⟨i, n', s⟩⟩ := hy
      · cases x; exacts [h.2 _ _ _ _ _ (Sum.inl.inj hy), nomatch hy]
      · exact A.one _ _ _ _ _ _ _ ((A.started ..).1 (plain_started.1 s))
    · cases x; exacts [h.1 _ ((A.started ..).1 s), nomatch l]
  have e₁ : (x.map id (·, e)).elim (fun _ => .none) (·.2) = e := by cases x; exacts [(he rfl).symm, rfl]
  have e₂ : (x.map id (·, e)).map id (·.1) = x := by cases x <;> rfl
  have : law g (go i n x e) c = (fixed g ((wired (model caps)).answer (.step i n (x.map id (·, e))) c)).bind fun r =>
      r.1.elim (.pure (none, r.2)) fun y => .pure (some ((y.1.1.map (·.2.2)).getD 0, y.1.2), r.2) :=
    law_bind.trans (congrArg (PMF.bind · _) (congrArg (fixed g) (serve_call ..)))
  rw [this, answer_step _ g c i n _ () rfl ok', A.corrupt, A.state, A.shared, PMF.bind_map]
  simp only [e₁, e₂]
  erw [serve_seq, fixed_bind', code_serve, hr, PMF.pure_map, PMF.pure_bind, serve_seq, fixed_bind', party_serve, PMF.bind_map, PMF.bind_bind]
  refine congrArg _ (funext fun r => ?_)
  erw [comp_apply, serve_seq, fixed_bind', code_serve, PMF.bind_map, PMF.bind_bind]
  exact congrArg _ (funext fun b => PMF.pure_bind ..)
theorem At.next {m z} (A : At c cmds notes i m w z) (h : May cmds i n x) (r b) :
    At (next c i n x e r b) (begun cmds i n x) (r.1.1.2.map (i, n, ·) ++ notes) i (r.1.2, b.1.2) w (r.2.1, b.2) := by
  refine ⟨A.good, ?_, fun i' n' t => ?_, fun i' n' y => ?_, ?_, by simp only [Wire.next, update_self], ?_, rfl⟩
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans A.corrupt
  · have := A.started i' n' t
    simp only [Log.Started, Log.add, Wire.next, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    cases x
    · simp only [begun, List.mem_cons, Prod.mk.injEq, Sum.map_inl, id, Sum.inl.injEq]
      exact or_congr_left ⟨fun ⟨_, _, a, b, c, _⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨_, _, a, b, c, rfl, rfl⟩⟩
    · simp [begun]
  · have := A.noted i' n' y
    simp only [Log.Noted, Log.add, Wire.next, List.mem_cons, or_and_right, exists_or, Event.step.injEq, List.mem_append, List.mem_map,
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
    simp only [Wire.next]; rw [update_of_ne (by omega)]; exact A.other
theorem must_go {ok o nt acts P} {k : _ → Net f β} (A : At c cmds notes i (m, l) w (z, T)) (h : May cmds i n x) (he : x.isLeft → e = .none)
    (hr : code g i (hear i l e) T = .pure ((ok, l₁), T)) (r : RunW g i ok e (m.step i n x) z [] = .pure (((o, nt), m'), z', acts))
    (fin : ∀ b ∈ (code g i (emitAll (emit i n e) acts l₁) T).support, ∀ c', At c' (begun cmds i n x) (nt.map (i, n, ·) ++ notes) i (m', b.1.2) w (z', b.2) →
      Must g (k ((o.map (·.2.2)).getD 0, b.1.1)) c' P) : Must g (go i n x e >>= k) c P := fun y hy => by
  rw [law_bind, law_go A h he hr, r, PMF.pure_bind, PMF.bind_map] at hy
  obtain ⟨b, hb, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  exact fin b hb _ (A.next h (((o, nt), m'), z', acts) b) y hy
theorem hear_none : code g i (hear i l .none) T = .pure ((False, l), T) := rfl
theorem emit_one {y b} (h : b ∈ (code g i (emitAll (emit i n e) [y] l) T).support) :
    ∃ a ∈ (code g i (emit i n e l y) T).support, b = (([a.1.1], a.1.2), a.2) := by
  obtain ⟨a, ha, h⟩ := mem_code (p := emit i n e l y) h; exact ⟨a, ha, (PMF.mem_support_pure_iff ..).1 h⟩
theorem emit_two {y y' b} (h : b ∈ (code g i (emitAll (emit i n e) [y, y'] l) T).support) : ∃ a ∈ (code g i (emit i n e l y) T).support,
    ∃ a' ∈ (code g i (emit i n e a.1.2 y') a.2).support, b = (([a.1.1, a'.1.1], a'.1.2), a'.2) := by
  obtain ⟨a, ha, h⟩ := mem_code (p := emit i n e l y) h
  obtain ⟨a', ha', h⟩ := mem_code (p := emitAll (emit i n e) [y'] a.1.2) h
  obtain ⟨a', hb, rfl⟩ := emit_one ha'
  exact ⟨a, ha, a', hb, (PMF.mem_support_pure_iff ..).1 h⟩
theorem law_ideal (y) : law g (move (.ideal none y)) c =
    (fixed g ((Real (protocol caps) (suite f)).ideal c.log.Corrupt none y c.shared)).map fun r => (some (some r.1), { c with shared := r.2 }) := by
  have : law g (move (.ideal none y)) c = (fixed g ((wired (model caps)).answer (.ideal none y) c)).map fun r => (some r.1, r.2) := fixed_bind' ..
  rw [this]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true, fixed_map, PMF.map_comp]; rfl
theorem yields_name {m b s} (A : At c cmds notes i m w ((b, s), T)) (sid t) :
    Yields g (name sid t) c (some ()) fun c' => At c' cmds notes i m w ((b.name caps bad sid t named0, s), T) := by
  refine Yields.bind (a := some ()) (Q := fun c' => At c' cmds notes i m w ((b.name caps bad sid t named0, s), T)) (fun _ i => ?_)
    fun _ A => .pure ⟨rfl, A⟩
  rw [law_ideal, A.corrupt, A.shared] at i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((PMF.pure_map ..) ▸ i)
  exact ⟨rfl, A.shared' _⟩
theorem yields_plain {p : Prog Oracle Oracle.Answer (Option α)} (h : NoDraw p) :
    Yields g (OptionT.mk (p.via fun z => call (Move.oracle (S := Real (protocol caps) (suite f)) z)) : Net f α) c (Hop.eval g p) (· = c) := by
  have : law g (OptionT.mk (p.via fun z => call (Move.oracle (S := Real (protocol caps) (suite f)) z)) : Net f α) c = .pure (Hop.eval g p, c) := by
    induction p with
    | ret => rfl
    | draw => exact h.elim
    | ask z k ih => exact ih _ (h _)
  intro _ i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (this ▸ i); exact ⟨rfl, rfl⟩
end Block.Controls.Wire
