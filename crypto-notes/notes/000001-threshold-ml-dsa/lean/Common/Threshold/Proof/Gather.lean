import Common.Threshold.Statement.Gather
import Common.Threshold.Proof.ListMain
/-! # Proof that the list reaches a signature -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Statement N → Bytes) (g : (x : Q) → R x)

/-- The game passes the adversary's oracle calls on and keeps its configuration. -/
theorem oracle_serve {τ : Types} {S : Scheme τ Q R} (M : Model S) {α : Type} (p : Prog Q R α) (c : Config S) :
    (p.via fun o => call (R := Move.Reply) (Move.oracle (S := S) o)).serve M.answer c = (fun a => (a, c)) <$> p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext fun r => ih r)

variable (C : Finset (Fin N)) (r : Request (ListTypes N Γ)) (ks : Fin N → Γ.PK × Γ.SK)

/-- While the network collects signatures, the keys stay, and the log holds the first corruptions and approvals of the
request in run 0. -/
def Collecting (c : Config (list (Γ := Γ) code)) : Prop :=
  c.log.pub = (fun i => (ks i).1) ∧ (∀ i, c.state i = some (ks i).2) ∧ (∀ i, c.log.Corrupt i ↔ i ∈ C) ∧
  ∀ e ∈ c.log.events, (∃ i, e = .corrupt i) ∨ ∃ i o, e = .step i 0 (.inl (.sign r)) o [.release ()]
/-- What the adversary holds from the start: the keys of the corrupt machines. -/
def heldKeys : Fin N → Option (Option Γ.SK) := fun i => if i ∈ C then some (some (ks i).2) else none

theorem collect_one (hcom : r.share.com = committeeOf r.share.key) (held : Fin N → Option (Option Γ.SK))
    (hheld : ∀ j, held j = heldKeys C ks j) (j : Fin N) (c c' : Config (list (Γ := Γ) code))
    (y : Option Γ.Sig) (hc : Collecting code C r ks c) (fresh : ∀ t, ¬ c.log.Started j 0 t)
    (h : (y, c') ∈ (fixed g ((collect code r held j).serve (listModel (Γ := Γ) code).answer c)).support) :
    Collecting code C r ks c' ∧ (∀ e ∈ c.log.events, e ∈ c'.log.events) ∧
    (∀ i t, c'.log.Started i 0 t → i = j ∨ c.log.Started i 0 t) ∧
    (j ∈ r.signers → y ∈ (fixed g (Γ.sign (ks j).2 (code (r.share.key, r.signers, r.msg)))).support ∧
      (j ∉ C → c'.log.Started j 0 (.sign r))) := by
  unfold collect at h
  by_cases hj : j ∈ r.signers
  · rw [if_pos hj] at h
    by_cases hC : j ∈ C
    · simp only [hheld j, heldKeys, if_pos hC, Option.elim] at h
      rw [oracle_serve, fixed_map, PMF.support_map] at h
      obtain ⟨a, ha, e⟩ := h
      cases e
      exact ⟨hc, fun _ he => he, fun i t hs => Or.inr hs, fun _ => ⟨ha, fun n => absurd hC n⟩⟩
    · simp only [hheld j, heldKeys, if_neg hC] at h
      have hst : statementFor j r = some (r.share.key, r.signers, r.msg) := by
        simp only [statementFor, statementOf, if_pos hj, if_pos hcom]
      obtain ⟨log, state, ⟨⟩⟩ := c
      rw [Pg.serve_map, Pg.serve_call, Model.answer_step _ _ _ _ _ ⟨fun d => hC ((hc.2.2.1 j).mp d), trivial, fun _ => fresh⟩,
        fixed_map, PMF.support_map] at h
      obtain ⟨⟨y', c₁⟩, h, e⟩ := h
      cases e
      rw [sample_bind, fixed_draw] at h
      change _ ∈ ((PMF.pure ()).bind _).support at h
      rw [PMF.pure_bind] at h
      have hs : state j = some (ks j).2 := hc.2.1 j
      dsimp only at h
      simp only [hst, hs] at h
      rw [serve_onOracles, Pg.bind_map, mem_support_fixed_bind] at h
      obtain ⟨a, ha, h⟩ := h
      rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h
      cases h
      refine ⟨⟨hc.1, fun i => ?_, fun i => ?_, fun e he => ?_⟩, fun e he => List.mem_cons_of_mem _ he, fun i t ⟨o, n, he⟩ => ?_,
        fun _ => ⟨ha, fun _ => ⟨_, _, List.mem_cons_self⟩⟩⟩
      · have keep : ∀ {τ : Types} {β : Type} (st : τ.Id → β) (j i : τ.Id) (v : β), st j = v → update st j v i = st i :=
          fun st j i v e => by rw [← e, update_eq_self]
        exact (keep (τ := ListTypes N Γ) state j i _ hs).trans (hc.2.1 i)
      · rw [← hc.2.2.1 i]; simp [Log.Corrupt, Log.add]
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr ⟨j, a, rfl⟩
        · exact hc.2.2.2 e he
      · rcases List.mem_cons.mp he with e | he
        · cases e; exact Or.inl rfl
        · exact Or.inr ⟨o, n, he⟩
  · rw [if_neg hj, Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h
    cases h
    exact ⟨hc, fun _ he => he, fun i t hs => Or.inr hs, fun n => absurd n hj⟩

theorem collect_all (hcom : r.share.com = committeeOf r.share.key) (held : Fin N → Option (Option Γ.SK))
    (hheld : ∀ j, held j = heldKeys C ks j) : ∀ (n : ℕ) (u : Fin n → Fin N), Injective u →
    ∀ (c c' : Config (list (Γ := Γ) code)) (v : Fin n → Option Γ.Sig), Collecting code C r ks c →
    (∀ k t, ¬ c.log.Started (u k) 0 t) →
    (v, c') ∈ (fixed g ((each n fun k => collect code r held (u k)).serve (listModel (Γ := Γ) code).answer c)).support →
    Collecting code C r ks c' ∧ (∀ e ∈ c.log.events, e ∈ c'.log.events) ∧ ∀ k, u k ∈ r.signers →
      v k ∈ (fixed g (Γ.sign (ks (u k)).2 (code (r.share.key, r.signers, r.msg)))).support ∧
      (u k ∉ C → c'.log.Started (u k) 0 (.sign r))
  | 0, _, _, c, c', v, hc, _, h => by
    change (v, c') ∈ (PMF.pure _).support at h
    rw [PMF.support_pure, Set.mem_singleton_iff] at h
    cases h
    exact ⟨hc, fun _ he => he, fun k => k.elim0⟩
  | n + 1, u, hu, c, c', v, hc, fresh, h => by
    change (v, c') ∈ (fixed g ((collect code r held (u 0) >>= fun a =>
      (each n fun k => collect code r held (u k.succ)) >>= fun w =>
        Prog.ret (Fin.cons a w : Fin (n + 1) → Option Γ.Sig)).serve (listModel (Γ := Γ) code).answer c)).support at h
    rw [Pg.serve_bind, mem_support_fixed_bind] at h
    obtain ⟨⟨a, c₁⟩, h₁, h⟩ := h
    rw [Pg.serve_bind, mem_support_fixed_bind] at h
    obtain ⟨⟨w, c₂⟩, h₂, h⟩ := h
    change (v, c') ∈ (PMF.pure _).support at h
    rw [PMF.support_pure, Set.mem_singleton_iff] at h
    cases h
    obtain ⟨hc₁, grow₁, new₁, got₁⟩ := collect_one code g C r ks hcom held hheld (u 0) c c₁ a hc (fresh 0) h₁
    obtain ⟨hc₂, grow₂, got₂⟩ := collect_all hcom held hheld n (fun k => u k.succ) (fun a b e => Fin.succ_injective _ (hu e)) c₁ c₂ w hc₁
      (fun k t hs => (new₁ _ t hs).elim (fun e => Fin.succ_ne_zero k (hu e)) (fresh k.succ t)) h₂
    refine ⟨hc₂, fun e he => grow₂ e (grow₁ e he), fun k => Fin.cases (fun hk => ?_) (fun k hk => got₂ k hk) k⟩
    obtain ⟨s, st⟩ := got₁ hk
    exact ⟨s, fun hC => let ⟨o, m, he⟩ := st hC; ⟨o, m, grow₂ _ he⟩⟩

/-- A step that signs nothing, at fixed oracles, adds one event and changes no state. -/
theorem plain_answer (c : Config (list (Γ := Γ) code)) (i : Fin N) (run : ℕ) (y : Command (ListTypes N Γ) ⊕ (ListTypes N Γ).Sig)
    (hi : ¬ c.log.Corrupt i) (fresh : y.isLeft → ∀ t, ¬ c.log.Started i run t)
    (hy : ∀ q, y = .inl (.sign q) → statementFor i q = none) (a : Option (Option Γ.Sig × List (Note (ListTypes N Γ))))
    (c' : Config (list (Γ := Γ) code)) (h : (a, c') ∈ (fixed g ((listModel (Γ := Γ) code).answer (.step i run y) c)).support) :
    c'.log = c.log.add (.step i run y none (plainNotes y)) := by
  rw [Model.answer_step _ _ _ _ _ ⟨hi, trivial, fresh⟩, sample_bind, fixed_draw] at h
  change _ ∈ ((PMF.pure ()).bind _).support at h
  rw [PMF.pure_bind, step_plain code i run y _ hy, Pg.serve_pure, Pg.ret_bind, Pg.pure_eq, fixed_ret, PMF.support_pure,
    Set.mem_singleton_iff] at h
  cases h
  rfl

variable (held : Fin N → Option (Option Γ.SK))
open scoped ENNReal

/-! ## The chance of reaching a signature -/

/-- What signer `j` gives for the request: a signature on the statement under its own key, if it is a signer. -/
def sigOf (j : Fin N) : Prog Q R (Option Γ.Sig) :=
  if j ∈ r.signers then Γ.sign (ks j).2 (code (r.share.key, r.signers, r.msg)) else pure none

/-- At fixed oracles the network collects from signer `j` what `sigOf` gives, with the same distribution. -/
theorem collect_one_law (hcom : r.share.com = committeeOf r.share.key) (hheld : ∀ j, held j = heldKeys C ks j) (j : Fin N)
    (c : Config (list (Γ := Γ) code)) (hc : Collecting code C r ks c) (fresh : ∀ t, ¬ c.log.Started j 0 t) :
    (fixed g ((collect code r held j).serve (listModel (Γ := Γ) code).answer c)).map Prod.fst =
      fixed g (sigOf code r ks j) := by
  unfold collect sigOf
  by_cases hj : j ∈ r.signers
  · rw [if_pos hj, if_pos hj]
    by_cases hC : j ∈ C
    · simp only [hheld j, heldKeys, if_pos hC, Option.elim]
      rw [oracle_serve, fixed_map, PMF.map_comp]
      exact PMF.map_id _
    · simp only [hheld j, heldKeys, if_neg hC]
      have hst : statementFor j r = some (r.share.key, r.signers, r.msg) := by
        simp only [statementFor, statementOf, if_pos hj, if_pos hcom]
      obtain ⟨log, state, ⟨⟩⟩ := c
      have hs : state j = some (ks j).2 := hc.2.1 j
      rw [Pg.serve_map, Pg.serve_call, Model.answer_step _ _ _ _ _ ⟨fun d => hC ((hc.2.2.1 j).mp d), trivial, fun _ => fresh⟩,
        fixed_map, PMF.map_comp, sample_bind, fixed_draw]
      change PMF.map _ ((PMF.pure ()).bind _) = _
      rw [PMF.pure_bind]
      dsimp only
      simp only [hst, hs]
      rw [serve_onOracles, Pg.bind_map, fixed_bind, PMF.map_bind]
      conv_rhs => rw [← PMF.bind_pure (fixed g (Γ.sign (ks j).2 (code (r.share.key, r.signers, r.msg))))]
      refine congrArg _ (funext fun s => ?_)
      rw [Pg.pure_eq, fixed_ret, PMF.pure_map]; rfl
  · rw [if_neg hj, if_neg hj, Pg.serve_pure, fixed_ret, PMF.pure_map, Pg.pure_eq, fixed_ret]

/-- The signatures that the network collects are independent, each with the distribution of `sigOf`. -/
theorem collect_all_law (hcom : r.share.com = committeeOf r.share.key) (hheld : ∀ j, held j = heldKeys C ks j) :
    ∀ (n : ℕ) (u : Fin n → Fin N), Injective u →
    ∀ (c : Config (list (Γ := Γ) code)), Collecting code C r ks c → (∀ k t, ¬ c.log.Started (u k) 0 t) →
    (fixed g ((each n fun k => collect code r held (u k)).serve (listModel (Γ := Γ) code).answer c)).map Prod.fst =
      fixed g (each n fun k => sigOf code r ks (u k))
  | 0, _, _, c, _, _ => by
    change (PMF.pure _).map Prod.fst = PMF.pure _
    rw [PMF.pure_map]
  | n + 1, u, hu, c, hc, fresh => by
    change (fixed g ((collect code r held (u 0) >>= fun a =>
      (each n fun k => collect code r held (u k.succ)) >>= fun w =>
        Prog.ret (Fin.cons a w : Fin (n + 1) → Option Γ.Sig)).serve (listModel (Γ := Γ) code).answer c)).map Prod.fst =
      fixed g (sigOf code r ks (u 0) >>= fun a => (each n fun k => sigOf code r ks (u k.succ)) >>= fun w =>
        Prog.ret (Fin.cons a w : Fin (n + 1) → Option Γ.Sig))
    rw [Pg.serve_bind, fixed_bind, PMF.map_bind, fixed_bind,
      ← collect_one_law code g C r ks held hcom hheld (u 0) c hc (fresh 0), PMF.bind_map]
    refine bind_congr_support _ _ _ fun ⟨a, c₁⟩ h₁ => ?_
    obtain ⟨hc₁, -, new₁, -⟩ := collect_one code g C r ks hcom held hheld (u 0) c c₁ a hc (fresh 0) h₁
    dsimp only [Function.comp]
    rw [Pg.serve_bind, fixed_bind, PMF.map_bind, fixed_bind]
    have ih := collect_all_law hcom hheld n (fun k => u k.succ) (fun a b e => Fin.succ_injective _ (hu e)) c₁ hc₁
      (fun k t hs => (new₁ _ t hs).elim (fun e => Fin.succ_ne_zero k (hu e)) (fresh k.succ t))
    rw [← ih, PMF.bind_map]
    refine congrArg _ (funext fun ⟨w, c₂⟩ => ?_)
    show PMF.map Prod.fst (PMF.pure ((Fin.cons a w : Fin (n + 1) → Option Γ.Sig), c₂)) = _
    rw [PMF.pure_map]; rfl

theorem bind_const_of_support {α β : Type} (μ : PMF α) (f : α → PMF β) (ν : PMF β) (h : ∀ a ∈ μ.support, f a = ν) :
    μ.bind f = ν := by
  rw [bind_congr_support μ f (fun _ => ν) h, PMF.bind_const]
/-- After the signatures are collected, the coordinator's two steps note the signature, and the goal of reaching a
signature is then the verdict of the list's verifier on it. -/
theorem rest_delivered (hcom : r.share.com = committeeOf r.share.key) (hsub : r.signers ⊆ r.share.key.2)
    (hT : r.share.key.1 ≤ #r.signers) (i : Fin N) (hi : i ∉ C) (hC : #(r.share.key.2 ∩ C) < r.share.key.1)
    (sigs : Fin N → Option Γ.Sig) (c₁ : Config (list (Γ := Γ) code)) (hc : Collecting code C r ks c₁)
    (got : ∀ j ∈ r.signers, j ∉ C → c₁.log.Started j 0 (.sign r))
    (a : Session (ListTypes N Γ) × Request (ListTypes N Γ)) (c : Config (list (Γ := Γ) code))
    (h : (a, c) ∈ (fixed g ((Prog.ask (Move.step (S := list (Γ := Γ) code) i 1 (.inl (.coordinate r))) fun _ =>
        Prog.ask (Move.step (S := list (Γ := Γ) code) i 1 (.inr (r.share.key, r.signers, r.msg, sigs))) fun _ =>
          Prog.ret ((⟨r.share, i, 1⟩, r) : Session (ListTypes N Γ) × Request (ListTypes N Γ))).serve
            (listModel (Γ := Γ) code).answer c₁)).support) :
    fixed g ((listModel (Γ := Γ) code).delivered a c) =
      fixed g ((list (Γ := Γ) code).verify (fun j => (ks j).1) r.share.key r.msg (r.share.key, r.signers, r.msg, sigs)) := by
  have e1 : (Prog.ask (Move.step (S := list (Γ := Γ) code) i 1 (.inl (.coordinate r))) fun _ =>
        Prog.ask (Move.step (S := list (Γ := Γ) code) i 1 (.inr (r.share.key, r.signers, r.msg, sigs))) fun _ =>
          Prog.ret ((⟨r.share, i, 1⟩, r) : Session (ListTypes N Γ) × Request (ListTypes N Γ))) =
      (call (R := Move.Reply) (Move.step (S := list (Γ := Γ) code) i 1 (.inl (.coordinate r))) >>= fun _ =>
        call (R := Move.Reply) (Move.step (S := list (Γ := Γ) code) i 1 (.inr (r.share.key, r.signers, r.msg, sigs))) >>= fun _ =>
          pure (⟨r.share, i, 1⟩, r)) := rfl
  rw [e1] at h
  rw [Pg.serve_bind, Pg.serve_call, mem_support_fixed_bind] at h
  obtain ⟨⟨a₂, c₂⟩, h₂, h⟩ := h
  have e₂ := plain_answer code g c₁ i 1 _ (fun d => hi ((hc.2.2.1 i).mp d))
    (fun _ t ⟨o, n, he⟩ => by rcases hc.2.2.2 _ he with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e) (fun _ e => by cases e) a₂ c₂ h₂
  rw [Pg.serve_bind, Pg.serve_call, mem_support_fixed_bind] at h
  obtain ⟨⟨a₃, c₃⟩, h₃, h⟩ := h
  have e₃ := plain_answer code g c₂ i 1 _ (fun d => hi ((hc.2.2.1 i).mp (by
    rw [e₂] at d; simpa [Log.Corrupt, Log.add] using d))) (fun e => by cases e) (fun _ e => by cases e) a₃ c₃ h₃
  rw [Pg.serve_pure, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h
  cases h
  have hlog : c₃.log = (c₁.log.add (.step i 1 (.inl (.coordinate r)) none [])).add
      (.step i 1 (.inr (r.share.key, r.signers, r.msg, sigs)) none [.signature (r.share.key, r.signers, r.msg, sigs)]) := by
    rw [e₃, e₂]; rfl
  have mem : ∀ e, e ∈ c₃.log.events ↔ e = .step i 1 (.inr (r.share.key, r.signers, r.msg, sigs)) none
      [.signature (r.share.key, r.signers, r.msg, sigs)] ∨ e = .step i 1 (.inl (.coordinate r)) none [] ∨ e ∈ c₁.log.events := by
    intro e; rw [hlog]; simp [Log.add]
  have bad : ∀ j, c₃.log.Corrupt j ↔ j ∈ C := fun j => by rw [← hc.2.2.1 j, Log.Corrupt, mem]; simp [Log.Corrupt]
  have clean : ∀ j, c₃.log.Clean j ↔ j ∉ C := fun j =>
    ⟨fun h d => h.2 ⟨j, rfl, (bad j).mpr d⟩, fun h => ⟨⟨j, rfl, trivial⟩, fun ⟨k, e, d⟩ => h (e ▸ (bad k).mp d)⟩⟩
  have hon : ∀ j, (listModel (Γ := Γ) code).Honest c₃.log r.share j ↔ j ∉ C := fun j =>
    ⟨fun h d => h.2 ⟨j, rfl, (bad j).mpr d, fun x => x.1⟩, fun h => ⟨⟨j, rfl, trivial⟩, fun ⟨k, e, d, _⟩ => h (e ▸ (bad k).mp d)⟩⟩
  have bears : ∀ B : Finset (Fin N), (∀ j, j ∈ B ↔ j ∈ r.share.com.parties ∧ j ∈ C) →
      (listModel (Γ := Γ) code).tolerates r.share.com B := by
    intro B hB
    have : B = r.share.key.2 ∩ C := by ext j; simp [hB, hcom, committeeOf]
    rw [this]
    have hT' : r.share.com.T = r.share.key.1 := by rw [hcom]; rfl
    exact ⟨hT' ▸ hC, by show _ ≤ r.share.com.T - 1; omega⟩
  have fit : (listModel (Γ := Γ) code).Fit c₃.log r.share := bears _ fun j => by rw [mem_filter, hon, not_not]
  have steps : ∀ j run x o n, Event.step j run x o n ∈ c₃.log.events → n = [.signature (r.share.key, r.signers, r.msg, sigs)] ∧ (∃ y, x = .inr y) ∨
      n = [] ∧ x = .inl (.coordinate r) ∨ n = [.release ()] ∧ x = .inl (.sign r) := by
    intro j run x o n he
    rcases (mem _).mp he with e | e | e
    · cases e; exact Or.inl ⟨rfl, _, rfl⟩
    · cases e; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases hc.2.2.2 _ e with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have live : (listModel (Γ := Γ) code).Live c₃.log true ⟨r.share, i, 1⟩ r := by
    refine ⟨fun d => hi ((bad i).mp d), ⟨none, [], (mem _).mpr (Or.inr (Or.inl rfl))⟩,
      ⟨by rw [hcom]; exact hsub, by rw [hcom]; exact hT, fun j hj hcl => ⟨Or.inl hcom, ?_, ?_, fun x hx => by cases hx⟩, Or.inl rfl⟩,
      bears _ fun j => by rw [mem_filter, clean, not_not], protects_of _ _ (Or.inl hcom) fit (not_agreed_of_fit _ _ (fun _ _ (h : _ ∧ _) => h.1) fit ?_ false),
      Model.Line.first⟩
    · rintro ⟨k, -, run, x, o, n, he, hn⟩
      rcases steps _ _ _ _ _ he with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hn
    · obtain ⟨o, n, he⟩ := got j hj ((clean j).mp hcl)
      exact ⟨j, rfl, 0, o, n, (mem _).mpr (Or.inr (Or.inr he))⟩
    · rintro k run new aux ⟨o, n, he⟩
      rcases steps _ _ _ _ _ he with ⟨-, _, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
  have notes : c₃.log.notes i 1 = [.signature (r.share.key, r.signers, r.msg, sigs)] := by
    have rest : c₁.log.notes i 1 = [] := List.flatMap_eq_nil_iff.mpr fun e he => by
      rcases hc.2.2.2 e he with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    rw [hlog]
    simp only [Log.notes, Log.add, List.flatMap_cons, and_self, if_true, List.nil_append] at rest ⊢
    rw [rest]; rfl
  have pub : c₃.log.pub = fun j => (ks j).1 := by rw [hlog]; exact hc.1
  change fixed g (c₃.log.signed ⟨r.share, i, 1⟩ r >>= fun d =>
    Prog.ret ((listModel (Γ := Γ) code).Live c₃.log true ⟨r.share, i, 1⟩ r ∧ d)) = _
  unfold Log.signed
  rw [notes, pub]
  change fixed g ((((list (Γ := Γ) code).verify (fun j => (ks j).1) r.share.key r.msg (r.share.key, r.signers, r.msg, sigs) >>=
    fun a => Prog.ret [a]) >>= fun ok => Prog.ret (∃ v ∈ ok, v)) >>= fun d =>
      Prog.ret ((listModel (Γ := Γ) code).Live c₃.log true ⟨r.share, i, 1⟩ r ∧ d)) = _
  rw [Pg.bind_assoc, Pg.bind_assoc]
  conv_rhs => rw [← Pg.bind_ret ((list (Γ := Γ) code).verify (fun j => (ks j).1) r.share.key r.msg (r.share.key, r.signers, r.msg, sigs))]
  refine congrArg (fixed g) (congrArg (Bind.bind _) (funext fun b => ?_))
  show Prog.ret ((listModel (Γ := Γ) code).Live c₃.log true ⟨r.share, i, 1⟩ r ∧ ∃ v ∈ [b], v) = Prog.ret b
  congr 1
  simp only [List.mem_singleton, eq_iff_iff]
  exact ⟨fun ⟨_, v, e, hv⟩ => e.mp hv, fun hb => ⟨live, b, Iff.rfl, hb⟩⟩

/-- The network's run with the keys `ks`, read by the goal of reaching a signature: the signatures are drawn as
`sigOf` draws them, and the goal is the verdict of the list's verifier on them. -/
theorem gather_law (hcom : r.share.com = committeeOf r.share.key) (hsub : r.signers ⊆ r.share.key.2)
    (hT : r.share.key.1 ≤ #r.signers) (i : Fin N) (hi : i ∉ C) (hC : #(r.share.key.2 ∩ C) < r.share.key.1)
    (hheld : ∀ j, held j = heldKeys C ks j) :
    fixed g ((gather code r i (fun i => (ks i).1, held)).serve (listModel (Γ := Γ) code).answer
        ⟨⟨fun i => (ks i).1, C.toList.map .corrupt⟩, fun i => some (ks i).2, ()⟩ >>= fun x =>
          (listModel (Γ := Γ) code).delivered x.1 x.2) =
      (fixed g (each N (sigOf code r ks))).bind fun sigs =>
        fixed g ((list (Γ := Γ) code).verify (fun j => (ks j).1) r.share.key r.msg (r.share.key, r.signers, r.msg, sigs)) := by
  have start : Collecting code C r ks ⟨⟨fun i => (ks i).1, C.toList.map .corrupt⟩, fun i => some (ks i).2, ()⟩ :=
    ⟨rfl, fun _ => rfl, fun j => by simp [Log.Corrupt], fun e he => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp he; exact Or.inl ⟨j, rfl⟩⟩
  have law := collect_all_law code g C r ks held hcom hheld N id injective_id _ start (fun k t ⟨o, n, he⟩ => by simp at he)
  simp only [id] at law
  unfold gather
  rw [Pg.serve_bind, Pg.bind_assoc, fixed_bind, ← law, PMF.bind_map]
  refine bind_congr_support _ _ _ fun ⟨sigs, c₁⟩ h₁ => ?_
  obtain ⟨hc₁, -, got⟩ := collect_all code g C r ks hcom held hheld N id injective_id _ c₁ sigs start
    (fun k t ⟨o, n, he⟩ => by simp at he) h₁
  rw [fixed_bind]
  refine bind_const_of_support _ _ _ fun ⟨a, c⟩ h => ?_
  exact rest_delivered code g C r ks hcom hsub hT i hi hC sigs c₁ hc₁ (fun j hj hjC => (got j hj).2 hjC) a c h

/-- The game of reaching a signature, at fixed oracles: keys from the set-up, signatures as `sigOf` draws them, and the
verdict of the list's verifier. -/
theorem game_law (hcom : r.share.com = committeeOf r.share.key) (hsub : r.signers ⊆ r.share.key.2)
    (hT : r.share.key.1 ≤ #r.signers) (i : Fin N) (hi : i ∉ C) (hC : #(r.share.key.2 ∩ C) < r.share.key.1) :
    fixed g ((listModel (Γ := Γ) code).game C (listModel code).delivered (gather code r i)) =
      (fixed g (each N fun _ => Γ.keygen)).bind fun ks => (fixed g (each N (sigOf code r ks))).bind fun sigs =>
        fixed g ((list (Γ := Γ) code).verify (fun j => (ks j).1) r.share.key r.msg (r.share.key, r.signers, r.msg, sigs)) := by
  unfold Model.game Model.play
  rw [Pg.bind_assoc, fixed_bind]
  have setup : (list (Γ := Γ) code).setup = (each N fun _ => Γ.keygen) >>= fun ks =>
      Prog.ret (fun i => (ks i).1, fun i => some (ks i).2, ()) := Pg.bind_assoc _ _ _
  rw [setup, fixed_bind, PMF.bind_bind]
  refine congrArg _ (funext fun ks => ?_)
  rw [fixed_ret, PMF.pure_bind]
  exact gather_law code g C r ks _ hcom hsub hT i hi hC fun j => by simp only [heldKeys]

/-! ## The bound -/

/-- The mean over independent draws of a function of one place is the mean over that place's draw. -/
theorem mean_fixed_each_at {β : Type} (n : ℕ) (f : Fin n → Prog Q R β) (j : Fin n) (φ : β → ℝ≥0∞) :
    mean (fixed g (each n f)) (fun v => φ (v j)) = mean (fixed g (f j)) φ := by
  rw [fixed_each_swap g f j, mean_bind]
  refine mean_congr _ fun a _ => ?_
  rw [mean_congr _ (g' := fun _ => φ a) fun v hv => ?_, mean_const]
  have h : v j ∈ (fixed g (if j = j then Prog.ret a else f j)).support := mem_support_each g _ v hv j
  rw [if_pos rfl, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h
  rw [h]

theorem pure_prop_false (p : Prop) : (PMF.pure p) False = ind (¬ p) := by
  rw [PMF.pure_apply]; unfold ind; by_cases h : p <;> simp [h]

theorem mean_not (μ : PMF Prop) : mean μ (fun a => ind (¬ a)) = μ False := by
  rw [← mean_ind_eq]
  exact mean_congr _ fun a _ => ind_congr ⟨fun h => eq_false h, fun h => of_eq_false h⟩

/-- The list's verifier rejects the collected signatures only if it rejects the signature of some signer. -/
theorem verify_false_le (hsub : r.signers ⊆ r.share.key.2) (hT : r.share.key.1 ≤ #r.signers) (pub : Fin N → Γ.PK)
    (sigs : Fin N → Option Γ.Sig) :
    fixed g ((list (Γ := Γ) code).verify pub r.share.key r.msg (r.share.key, r.signers, r.msg, sigs)) False ≤
      ∑ c ∈ r.signers, fixed g ((sigs c).elim (pure False) (Γ.verify (pub c) (code (r.share.key, r.signers, r.msg)))) False := by
  change fixed g ((each N fun c => if c ∈ r.signers then (sigs c).elim (pure False) (Γ.verify (pub c) (code (r.share.key, r.signers, r.msg)))
      else pure True) >>= fun ok => Prog.ret (r.share.key = r.share.key ∧ r.msg = r.msg ∧ r.signers ⊆ r.share.key.2 ∧
        r.share.key.1 ≤ #r.signers ∧ ∀ c, ok c)) False ≤ _
  rw [fixed_bind, PMF.bind_apply]
  change mean _ (fun ok => PMF.pure _ False) ≤ _
  simp only [pure_prop_false]
  calc _ ≤ mean (fixed g (each N fun c => if c ∈ r.signers then (sigs c).elim (pure False)
          (Γ.verify (pub c) (code (r.share.key, r.signers, r.msg))) else pure True)) (fun ok => ∑ c ∈ r.signers, ind (¬ ok c)) := by
        refine mean_mono _ fun ok hok => (ind_mono fun h => ?_).trans (ind_exists_mem_le _ _)
        by_contra hn
        push Not at hn
        refine h ⟨trivial, trivial, hsub, hT, fun c => ?_⟩
        by_cases hc : c ∈ r.signers
        · exact hn c hc
        · have := mem_support_each g _ ok hok c
          simp only [if_neg hc, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at this
          rw [this]; trivial
    _ = _ := by
        rw [mean_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [mean_fixed_each_at g N _ c (fun b => ind (¬ b)), mean_not, if_pos hc]

/-- The network fails to reach a signature with chance at most the sum, over the signers, of the chance that a signer's
signature under a fresh key fails. -/
theorem game_false_le (hcom : r.share.com = committeeOf r.share.key) (hsub : r.signers ⊆ r.share.key.2)
    (hT : r.share.key.1 ≤ #r.signers) (i : Fin N) (hi : i ∉ C) (hC : #(r.share.key.2 ∩ C) < r.share.key.1) :
    fixed g ((listModel (Γ := Γ) code).game C (listModel code).delivered (gather code r i)) False ≤
      ∑ _c ∈ r.signers, fixed g (Γ.keygen >>= fun k => Γ.sign k.2 (code (r.share.key, r.signers, r.msg)) >>=
        verifyOpt Γ k (code (r.share.key, r.signers, r.msg))) False := by
  rw [game_law code g C r hcom hsub hT i hi hC, PMF.bind_apply]
  change mean _ (fun ks => ((fixed g (each N (sigOf code r ks))).bind _) False) ≤ _
  refine le_trans (mean_mono (fixed g (each N fun _ => Γ.keygen)) (g' := fun ks => mean (fixed g (each N (sigOf code r ks)))
    fun sigs => ∑ c ∈ r.signers, fixed g ((sigs c).elim (pure False) (Γ.verify (ks c).1 (code (r.share.key, r.signers, r.msg))))
      False) fun ks _ => ?_) (le_of_eq ?_)
  · rw [PMF.bind_apply]
    exact mean_mono _ fun sigs _ => verify_false_le code g r hsub hT _ sigs
  calc mean (fixed g (each N fun _ => Γ.keygen)) (fun ks => mean (fixed g (each N (sigOf code r ks))) fun sigs =>
          ∑ c ∈ r.signers, fixed g ((sigs c).elim (pure False) (Γ.verify (ks c).1 (code (r.share.key, r.signers, r.msg))))
            False)
      = ∑ c ∈ r.signers, mean (fixed g (each N fun _ => Γ.keygen)) (fun ks => mean (fixed g (Γ.sign (ks c).2
          (code (r.share.key, r.signers, r.msg)))) fun o => fixed g (verifyOpt Γ (ks c) (code (r.share.key, r.signers, r.msg)) o)
            False) := by
        refine (mean_congr _ fun ks _ => ?_).trans (mean_sum _ _ _)
        rw [mean_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [mean_fixed_each_at g N (sigOf code r ks) c (fun o => fixed g (o.elim (pure False)
          (Γ.verify (ks c).1 (code (r.share.key, r.signers, r.msg)))) False)]
        simp only [sigOf, if_pos hc]
        refine mean_congr _ fun o _ => ?_
        cases o <;> rfl
    _ = ∑ _c ∈ r.signers, fixed g (Γ.keygen >>= fun k => Γ.sign k.2 (code (r.share.key, r.signers, r.msg)) >>=
        verifyOpt Γ k (code (r.share.key, r.signers, r.msg))) False := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mean_fixed_each_at g N _ c (fun k => mean (fixed g (Γ.sign k.2 (code (r.share.key, r.signers, r.msg)))) fun o =>
          fixed g (verifyOpt Γ k (code (r.share.key, r.signers, r.msg)) o) False), fixed_bind, PMF.bind_apply]
        refine tsum_congr fun k => ?_
        rw [fixed_bind, PMF.bind_apply]; rfl

/-! ## From the bound to the claims -/

theorem pure_prop_true (p : Prop) : (PMF.pure p) True = ind p := by
  rw [PMF.pure_apply]; unfold ind; by_cases h : p <;> simp [h]

theorem prop_true_add_false (μ : PMF Prop) : μ True + μ False = 1 := by
  rw [← mean_ind_true, ← mean_not]; exact mean_ind_add_not μ id

/-- Negating a verdict swaps its chances. -/
theorem pr_not_map (E : Env Q R) (p : Prog Q R Prop) : E.Pr ((¬ ·) <$> p) = 1 - E.Pr p := by
  have h : (E.law ((¬ ·) <$> p)) True = E.law p False := by
    rw [Common.Env.law_map, PMF.map, PMF.bind_apply]
    change mean _ (fun a => PMF.pure (¬ a) True) = _
    rw [← mean_not]
    refine mean_congr _ fun a _ => ?_
    rw [PMF.pure_apply]; unfold ind; by_cases ha : a <;> simp [ha]
  have s := prop_true_add_false (E.law p)
  have := congrArg ENNReal.toReal s
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
  unfold Env.Pr
  rw [h]; linarith

/-- A claim of reaching a signature follows from a bound on failing by a sum of failures of one signature each. -/
theorem reaches_of_fails {τ : Types} {S : Scheme τ Q R} (M : Model S) (E : Env Q R) (C : Finset τ.Id)
    (A : Adversary S (Session τ × Request τ)) {ι : Type} (s : Finset ι) (q : Prog Q R Prop) (δ : ℝ)
    (h : E.Pr ((¬ ·) <$> M.game C M.delivered A) ≤ ∑ _c ∈ s, E.Pr ((¬ ·) <$> q)) (hq : 1 - δ ≤ E.Pr q) :
    M.Reaches E C A (#s * δ) := by
  unfold Model.Reaches Model.adv
  rw [pr_not_map, pr_not_map, Finset.sum_const, nsmul_eq_mul] at h
  nlinarith [show (0 : ℝ) ≤ #s from Nat.cast_nonneg _]

/-- At each fixed oracle, the network fails with chance at most the sum over the signers of the chance that one signature
under a fresh key fails. -/
theorem gather_fails (hcom : r.share.com = committeeOf r.share.key) (hsub : r.signers ⊆ r.share.key.2)
    (hT : r.share.key.1 ≤ #r.signers) (i : Fin N) (hi : i ∉ C) (hC : #(r.share.key.2 ∩ C) < r.share.key.1) :
    (Env.fixed g).Pr ((¬ ·) <$> (listModel (Γ := Γ) code).game C (listModel code).delivered (gather code r i)) ≤
      ∑ _c ∈ r.signers, (Env.fixed g).Pr ((¬ ·) <$> (Γ.keygen >>= fun k => Γ.sign k.2 (code (r.share.key, r.signers, r.msg)) >>=
        verifyOpt Γ k (code (r.share.key, r.signers, r.msg)))) := by
  rw [pr_not_map, pr_not_map, Finset.sum_const, nsmul_eq_mul, Env.Pr_fixed, Env.Pr_fixed]
  have b := game_false_le code g C r hcom hsub hT i hi hC
  rw [Finset.sum_const, nsmul_eq_mul] at b
  have t := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at t
  have e1 := prop_true_add_false (fixed g ((listModel (Γ := Γ) code).game C (listModel code).delivered (gather code r i)))
  have e2 := prop_true_add_false (fixed g (Γ.keygen >>= fun k => Γ.sign k.2 (code (r.share.key, r.signers, r.msg)) >>=
    verifyOpt Γ k (code (r.share.key, r.signers, r.msg))))
  have f1 := congrArg ENNReal.toReal e1
  have f2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at f1 f2
  nlinarith [show (0 : ℝ) ≤ #r.signers from Nat.cast_nonneg _]

theorem list_reaches : ListReaches := by
  intro Q R N Γ code g C r i δ hs hcom hsub hT hi hC
  have h := gather_fails code g C r hcom hsub hT i hi hC
  have hq : 1 - δ ≤ (Env.fixed g).Pr (Γ.keygen >>= fun k => Γ.sign k.2 (code (r.share.key, r.signers, r.msg)) >>=
      verifyOpt Γ k (code (r.share.key, r.signers, r.msg))) := by
    rw [Env.Pr_fixed]; exact hs
  exact reaches_of_fails (listModel code) (Env.fixed g) C (gather code r i) r.signers _ δ h hq

theorem list_reaches_random : ListReachesRandom := by
  intro Q R _ N Γ code ν C r i δ hs hcom hsub hT hi hC
  have h := random_le_sum ν r.signers _ (fun _ => (¬ ·) <$> (Γ.keygen >>= fun k =>
    Γ.sign k.2 (code (r.share.key, r.signers, r.msg)) >>= verifyOpt Γ k (code (r.share.key, r.signers, r.msg))))
    fun g => gather_fails code g C r hcom hsub hT i hi hC
  exact reaches_of_fails (listModel code) (Env.random ν) C (gather code r i) r.signers _ δ h hs

/-! ## The careless list, with a signer that may fail -/

theorem careless_play_law (hN : 0 < N) (g : (x : Q) → R x) (m : Bytes) :
    (fixed g ((Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).play ∅ (grab code hN m))).map
        (fun x => (x.1, x.2.log)) =
      (fixed g (each N fun _ => Γ.keygen)).bind fun ks =>
        (fixed g (Γ.sign (ks ⟨0, hN⟩).2 (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)))).map fun y =>
          ((⟨⟨(1, {⟨0, hN⟩}), committeeOf (1, {⟨0, hN⟩})⟩, m, ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m, fun _ => y)⟩ : Forgery (ListTypes N Γ)),
            (⟨fun i => (ks i).1, [Event.step ⟨0, hN⟩ 0 (Sum.inr ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) y []]⟩ : Log (careless (Γ := Γ) code))) := by
  simp only [Model.play]
  rw [fixed_bind, PMF.map_bind, Pg.map_eq, Pg.bind_assoc, fixed_bind, PMF.bind_bind]
  refine congrArg _ (funext fun ks => ?_)
  rw [Pg.pure_eq, Pg.ret_bind, fixed_ret, PMF.pure_bind]
  dsimp only
  simp only [grab, call_bind, Prog.serve, Model.answer]
  have hc : ¬ Log.Corrupt (S := careless (Γ := Γ) code) ⟨fun i => (ks i).1, List.map Event.corrupt (∅ : Finset (Fin N)).toList⟩ ⟨0, hN⟩ ∧
      (Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).allows ⟨fun i => (ks i).1, List.map Event.corrupt (∅ : Finset (Fin N)).toList⟩ ⟨0, hN⟩ 0
        (Sum.inr ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) ∧
      ((Sum.inr ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m) : Command (ListTypes N Γ) ⊕ Statement N).isLeft = true →
        ∀ t, ¬ Log.Started (S := careless (Γ := Γ) code) ⟨fun i => (ks i).1, List.map Event.corrupt (∅ : Finset (Fin N)).toList⟩ ⟨0, hN⟩ 0 t) := by
    refine ⟨?_, trivial, by simp⟩
    simp [Log.Corrupt]
  rw [if_pos hc]
  rw [fixed_bind', sample_bind, fixed_draw, PMF.pure_bind, serve_onOracles, Option.elim, Pg.map_eq, Pg.bind_assoc, fixed_bind,
    PMF.map_bind]
  rw [PMF.bind_bind, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun y => ?_)
  simp only [Pg.ret_bind, Pg.pure_eq, fixed_ret, PMF.pure_bind, Prog.serve, PMF.pure_map, Function.comp, Log.add,
    Finset.toList_empty, List.map_nil, Option.bind_some]

/-- The goal at each level reads the log alone: on the log that the careless game leaves, it is the verdict on party 0's
signature. -/
theorem careless_goal (hN : 0 < N) (g : (x : Q) → R x) (m : Bytes) (level : Fin 5) (x : Bool)
    (did : Log (careless (Γ := Γ) code) → Fin N → Request (ListTypes N Γ) → Prop) (hd : ∀ w c r, did w c r → w.Approved c r)
    (ks : Fin N → Γ.PK × Γ.SK) (y : Option Γ.Sig) :
    fixed g ((Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).forged level
      (fun w => (Model.static fun c => c.T - 1).New w (did w) x level)
      ⟨⟨(1, {⟨0, hN⟩}), committeeOf (1, {⟨0, hN⟩})⟩, m, ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m, fun _ => y)⟩
      ⟨⟨fun i => (ks i).1, [Event.step ⟨0, hN⟩ 0 (Sum.inr ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) y []]⟩, fun _ => none, ()⟩) True =
      fixed g (verifyOpt Γ (ks ⟨0, hN⟩) (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) y) True := by
  have hns : ∀ i run (t : Command (ListTypes N Γ)), ¬ Log.Started (S := careless (Γ := Γ) code)
      ⟨fun i => (ks i).1, [Event.step ⟨0, hN⟩ 0 (Sum.inr ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) y []]⟩ i run t := by
    intro i run t; simp [Log.Started]
  have hon : ∀ h c, (Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).Honest
      ⟨fun i => (ks i).1, [Event.step ⟨0, hN⟩ 0 (Sum.inr ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) y []]⟩ h c := by
    intro h c; simp [Model.Honest, Log.Party, Log.Corrupt]
  have hM : ∀ c B, (Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).tolerates c B → #B < c.T := fun _ _ h => h.1
  have hfit : (Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).Fit
      ⟨fun i => (ks i).1, [Event.step ⟨0, hN⟩ 0 (Sum.inr ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) y []]⟩
      ⟨(1, {⟨0, hN⟩}), committeeOf (1, {⟨0, hN⟩})⟩ := by
    show #(Finset.filter _ _) < _ ∧ #(Finset.filter _ _) ≤ _
    rw [Finset.filter_false_of_mem (fun c _ => not_not_intro (hon _ c))]
    simp [committeeOf]
  have hA := fun b => not_agreed_of_fit _ _ hM hfit (fun i run new aux => hns i run _) b
  unfold Model.forged Model.valid
  rw [careless_verify]
  simp only [Pg.bind_assoc, Pg.ret_bind, Pg.pure_eq]
  rw [fixed_bind, PMF.bind_apply]
  change mean _ (fun ok => PMF.pure _ True) = _
  simp only [pure_prop_true]
  have e : fixed g (verifyOpt Γ (ks ⟨0, hN⟩) (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) y) =
      fixed g ((fun c => if c ∈ ({⟨0, hN⟩} : Finset (Fin N)) then y.elim (Prog.ret False)
        (Γ.verify (ks c).1 (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m))) else Prog.ret True) ⟨0, hN⟩) := by
    simp only [Finset.mem_singleton_self, if_true]; cases y <;> rfl
  rw [← mean_ind_true, e, ← mean_fixed_each_at g N (fun c => if c ∈ ({⟨0, hN⟩} : Finset (Fin N)) then y.elim (Prog.ret False)
    (Γ.verify (ks c).1 (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m))) else Prog.ret True) ⟨0, hN⟩ ind]
  refine mean_congr _ fun ok hok => ind_congr ⟨fun h => h.1.1.2.2.2.2 _, fun h => ⟨⟨⟨trivial, trivial, subset_refl _,
    by simp, fun c => ?_⟩, protects_of _ _ (Or.inl rfl) hfit (hA _)⟩, new_of _ _ hM hfit (hA _) (fun c r _ _ h => by
      obtain ⟨i, -, run, hr⟩ := hd _ c r h; exact hns i run _ hr) x⟩⟩
  by_cases h0 : c = ⟨0, hN⟩
  · subst h0; exact h
  · have := mem_support_each g _ ok hok c
    rw [if_neg (by simpa using h0), fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at this
    rw [this]; trivial

/-- The chance that the careless list loses is the chance that one signature on the grabbed statement, under a fresh key,
verifies. -/
theorem careless_adv (hN : 0 < N) (g : (x : Q) → R x) (m : Bytes) (level : Fin 5) (x : Bool)
    (did : Log (careless (Γ := Γ) code) → Fin N → Request (ListTypes N Γ) → Prop) (hd : ∀ w c r, did w c r → w.Approved c r) :
    (Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).adv (.fixed g) ∅
      ((Model.static fun c => c.T - 1).forged level fun w => (Model.static fun c => c.T - 1).New w (did w) x level)
      (grab code hN m) =
      (fixed g (Γ.keygen >>= fun k => Γ.sign k.2 (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) >>=
        verifyOpt Γ k (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m))) True).toReal := by
  rw [Model.adv, Env.Pr_fixed]
  congr 1
  unfold Model.game
  rw [fixed_bind, PMF.bind_apply]
  let G : Forgery (ListTypes N Γ) × Log (careless (Γ := Γ) code) → ℝ≥0∞ := fun p =>
    fixed g (((Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).forged level
      fun w => (Model.static fun c => c.T - 1).New w (did w) x level) p.1 ⟨p.2, fun _ => none, ()⟩) True
  have key : ∀ (a : Forgery (ListTypes N Γ)) (c : Config (careless (Γ := Γ) code)),
      fixed g (((Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).forged level
        fun w => (Model.static fun c => c.T - 1).New w (did w) x level) a c) True = G (a, c.log) := fun _ _ => rfl
  refine (mean_congr _ (g' := fun p => G (p.1, p.2.log)) fun p _ => ?_).trans ?_
  · obtain ⟨a, c⟩ := p; exact key a c
  rw [← mean_map, careless_play_law code hN g m, mean_bind]
  simp only [mean_map]
  rw [fixed_bind, PMF.bind_apply]
  change _ = mean _ fun k => (fixed g (Γ.sign k.2 (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) >>=
    verifyOpt Γ k (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)))) True
  simp only [fixed_bind, PMF.bind_apply]
  rw [← mean_fixed_each_at g N (fun _ => Γ.keygen) ⟨0, hN⟩]
  refine mean_congr _ fun ks _ => mean_congr _ fun y _ => ?_
  exact careless_goal code hN g m level x did hd ks y

theorem careless_loses : CarelessLoses := fun _ _ _ hN _ code g m _ hs level =>
  ⟨(careless_adv code hN g m level false (fun w => w.Approved) fun _ _ _ h => h).symm ▸ hs,
    (careless_adv code hN g m level true (fun w => w.Answered) fun w _ _ h => Log.Answered.approved w h).symm ▸ hs⟩

theorem careless_loses_random : CarelessLosesRandom := by
  intro Q R _ N hN Γ code ν m δ hs level
  have one : ∀ (x : Bool) (did : Log (careless (Γ := Γ) code) → Fin N → Request (ListTypes N Γ) → Prop),
      (∀ w c r, did w c r → w.Approved c r) →
      1 - δ ≤ (Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).adv (.random ν) ∅
        ((Model.static fun c => c.T - 1).forged level fun w => (Model.static fun c => c.T - 1).New w (did w) x level)
        (grab code hN m) := by
    intro x did hd
    have h := random_le_sum ν ({()} : Finset Unit)
      ((¬ ·) <$> (Model.static (S := careless (Γ := Γ) code) fun c => c.T - 1).game ∅
        ((Model.static fun c => c.T - 1).forged level fun w => (Model.static fun c => c.T - 1).New w (did w) x level)
        (grab code hN m))
      (fun _ => (¬ ·) <$> (Γ.keygen >>= fun k => Γ.sign k.2 (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)) >>=
        verifyOpt Γ k (code ((1, {⟨0, hN⟩}), {⟨0, hN⟩}, m)))) fun g => by
      rw [Finset.sum_singleton, pr_not_map, pr_not_map]
      have := careless_adv code hN g m level x did hd
      unfold Model.adv at this
      rw [this, Env.Pr_fixed]
    rw [Finset.sum_singleton, pr_not_map, pr_not_map] at h
    unfold Model.adv
    unfold SignsExceptIn at hs
    linarith
  exact ⟨one false (fun w => w.Approved) fun _ _ _ h => h,
    one true (fun w => w.Answered) fun w _ _ h => Log.Answered.approved w h⟩

end Common.Threshold.Witness
