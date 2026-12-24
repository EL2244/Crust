import Refine.Nunatak.Proof.Sem
/-! # The model's steps under SHAKE256, as equations

Under fixed hashes a step of signing draws nothing, so it returns at once. Each lemma gives its reply and state once the guards
hold and the message is received. -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function

/-- The model's parties, with the rule of specs/nunatak.md at step 3. -/
abbrev model (c : Corruption) (K : Keys) : Host := @Protocol.parties _ EarlyRule.specified world c K.a K.s K.piece
abbrev Keys.t (K : Keys) : Vec 6 Fq := image K.a.2 K.s
abbrev Keys.at (K : Keys) (r : Protocol.AttemptRec etaMac) (n : Protocol.NonceRec) : Setting := ⟨K.a, K.t, K.piece, n, r⟩
variable (c : Corruption) (K : Keys) {st : MState} {j : ℕ} {r : Protocol.AttemptRec etaMac} {n : Protocol.NonceRec}

/-- The entry of the log when an attempt opens. -/
def entry (n : Protocol.NonceRec) (r : Protocol.AttemptRec etaMac) (msg : Bytes) : Log :=
  match logEntry world c K.a K.s n r msg with | .ret l => l | _ => []
theorem logEntry_eq (msg : Bytes) : logEntry world c K.a K.s n r msg = pure (entry c K n r msg) := rfl
theorem entry_cases (msg : Bytes) : entry c K n r msg = [] ∨ ∃ σ, entry c K n r msg = [(msg, some σ)] := by
  have : ∃ o : Option Sig, entry c K n r msg = o.elim [] fun σ => [(msg, some σ)] := ⟨_, rfl⟩
  obtain ⟨_ | σ, e⟩ := this
  exacts [.inl e, .inr ⟨σ, e⟩]
theorem law_pure {α : Type} (a : α) : LowerBounds.Exact.law (pure a) = PMF.pure a := by
  simp [LowerBounds.Exact.law, Env.law, Env.closed, Env.fixed, lawWith, pure, PMF.pure_map]
/-- The verdict of the model's verifier under H. -/
theorem accepts_eq (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (σ : Sig) :
    accepts world.hash 55 (.of a t) msg σ = pure (Accepts a t msg σ) := by
  have : ∃ P : Prop, accepts world.hash 55 (.of a t) msg σ = pure P := ⟨_, rfl⟩
  obtain ⟨P, e⟩ := this
  have e' : accepts (LowerBounds.Exact.fixedHash H) 55 (.of a t) msg σ = pure P := e
  rw [e, Accepts, e', law_pure]
  congr 1
  refine propext ⟨fun h => by rw [eq_true h], fun h => ?_⟩
  have := congrArg (fun p : PMF Prop => p.support) h
  simp only [PMF.support_pure, Set.singleton_eq_singleton_iff] at this
  exact this ▸ trivial

theorem model_abandon (p : Party) : model c K (.inr (.abandon p)) st = pure ((), st.endSession p) := rfl
theorem model_step1 (msg : Bytes) (f : st.find j = some (r, n)) (h : ¬ c.At n.roles 1) (h₁ : r.message 0 = none)
    (h₂ : n.spent 0 = false) (h₃ : n.live 0 = none) : model c K (.inr (.step1 j msg)) st =
    pure (some (r.eta 0, (r.tag 0).2.2),
      st.put j { r with message := update r.message 0 (some msg), sent1 := some (r.eta 0, (r.tag 0).2.2) }
        (n.serve 0 (some j)) (if c.At n.roles 2 then [(msg, none)] else [])) := by
  simp only [model, Protocol.parties, f]; rw [if_pos ⟨h, h₁, h₂, h₃⟩]
theorem model_step2 (msg : Bytes) (named m : Msg1 etaMac) (f : st.find j = some (r, n)) (h : ¬ c.At n.roles 2)
    (h₁ : r.message 1 = none) (h₂ : n.spent 1 = false) (got : received (c.At n.roles 1) named r.sent1 = some m)
    (same : c.At n.roles 1 ∨ r.message 0 = some msg) : model c K (.inr (.step2 j msg named)) st =
    let used := { r with message := update r.message 1 (some msg) }
    let ch := challengeAt (muOf K.a K.t msg) (r.maskedW1 - m.1 - r.eta 1)
    let out : Msg2 etaMac := (r.eta 1, (r.tag 1).2.2, topBits ((K.at r n).v ch.2.2 1).2)
    pure (if m.2 = etaMac.tag (r.key 0).2.2 m.1 then
      (some out, st.put j { used with challenge := update r.challenge 1 (some ch), sent2 := some out }
        (n.serve 1 (some j)) [(msg, none)])
      else (none, (st.put j used (n.spend 1) [(msg, none)]).abort c n.roles 1)) := by
  simp only [model, Protocol.parties, f, got]; rw [if_pos ⟨h, h₁, h₂⟩]
  by_cases e : m.2 = etaMac.tag (r.key 0).2.2 m.1
  · rw [if_pos ⟨same, e⟩, if_pos e]; rfl
  · rw [if_neg (fun x => e x.2), if_neg e, if_pos same]
theorem model_step3 (msg : Bytes) (named m : Msg2 etaMac) (f : st.find j = some (r, n)) (h : ¬ c.At n.roles 1)
    (h₁ : r.message 0 = some msg) (h₂ : n.live 0 = some j) (h₃ : n.spent 0 = false)
    (got : received (c.At n.roles 2) named r.sent2 = some m) (top : ¬ EarlyRule.specified.drops m.2.2) :
    model c K (.inr (.step3 j named)) st =
    let ch := challengeAt (muOf K.a K.t msg) (r.maskedW1 - r.eta 0 - m.1)
    let v := (K.at r n).v ch.2.2
    let out : Msg3 := (v 0, proverTag r ch.2.2 0)
    pure (if m.2.1 = etaMac.tag (r.key 1).2.2 m.1 then
      if EarlyRule.specified.opens K.t ch.2.2 ch.1 ((v 0).2 + (v 2).2) m.2.2 then
        (some (some out), st.put j
          { r with challenge := update r.challenge 0 (some ch), topHeard := some m.2.2, sent3 := some out }
          (n.spend 0) (if c.role n.roles = 2 then entry c K n r msg else []))
      else (some none, st.put j { r with closed := true } (n.serve 0 none) [])
    else (none, st.abort c n.roles 0)) := by
  simp only [model, Protocol.parties, f, got, h₁]; rw [if_pos ⟨h, h₂, h₃⟩]
  by_cases e : m.2.1 = etaMac.tag (r.key 1).2.2 m.1
  · rw [if_pos e, if_pos e]
    show (if _ then _ else _) = _
    split
    · rename_i o; rw [if_pos (by exact o)]; rfl
    · rename_i o; rw [if_neg (by exact o)]
  · rw [if_neg e, if_neg e]
theorem model_step4 (msg : Bytes) (ch : Challenge) (named m : Msg3) (f : st.find j = some (r, n)) (h : ¬ c.At n.roles 2)
    (h₁ : r.message 1 = some msg) (h₂ : r.challenge 1 = some ch) (h₃ : n.live 1 = some j) (h₄ : n.spent 1 = false)
    (got : received (c.At n.roles 1) named r.sent3 = some m) : model c K (.inr (.step4 j named)) st =
    let v := (K.at r n).v ch.2.2
    let sum := m.1 + v 1 + v 2
    let out : Option Msg4 := if Passes K.t ch.2.2 (ch.1, sum.2, sum.1) then
      some (lowBits7 (v 1).2, (v 1).1, proverTag r ch.2.2 1, dither (n.X 1), maskOf (r.P 1)) else none
    pure (if m.2 = expectedTag r ch.2.2 0 m.1 then
      (some out, st.put j { r with sent4 := some out } ((n.spend 1).serve 1 none) (entry c K n r msg))
    else (none, st.abort c n.roles 1)) := by
  simp only [model, Protocol.parties, f, got, h₁, h₂]; rw [if_pos ⟨h, h₃, h₄⟩]
  by_cases e : m.2 = expectedTag r ch.2.2 0 m.1
  · rw [if_pos e, if_pos e, logEntry_eq]
    show (if _ then _ else _) = _
    split <;> rfl
  · rw [if_neg e, if_neg e]
theorem model_reject {msg ch hi} (named : Option Msg4) (f : st.find j = some (r, n)) (h : ¬ c.At n.roles 1)
    (h₁ : r.message 0 = some msg) (h₂ : r.challenge 0 = some ch) (h₃ : r.topHeard = some hi) (h₄ : n.live 0 = some j)
    (h₅ : n.spent 0 = true) (got : received (c.At n.roles 2) named r.sent4 = some none) :
    model c K (.inr (.step5 j named)) st = pure (some none, st.put j r (n.serve 0 none) []) := by
  simp only [model, Protocol.parties, f, got, h₁, h₂, h₃]; rw [if_pos ⟨h, h₄, h₅⟩]
theorem model_close (f : st.find j = some (r, n)) (h : ¬ c.At n.roles 2) (got : c.At n.roles 1 ∨ r.closed = true)
    (h₁ : n.live 1 = some j) (h₂ : n.spent 1 = false) :
    model c K (.inr (.close j)) st = pure ((), st.put j r (n.serve 1 none) []) := by
  simp only [model, Protocol.parties, f]; rw [if_pos ⟨h, got, h₁, h₂⟩]
theorem model_skip (named m : Msg3) (f : st.find j = some (r, n)) (h : ¬ c.At n.roles 2) (h₁ : n.live 1 = some j)
    (h₂ : n.spent 1 = false) (got : received (c.At n.roles 1) named r.sent3 = some m) :
    model c K (.inr (.skip j named)) st =
      pure (some (), st.put j { r with sent4 := some none } ((n.spend 1).serve 1 none) []) := by
  simp only [model, Protocol.parties, f, got]; rw [if_pos ⟨h, h₁, h₂⟩]

/-- The corruption under which alone plays a step of signer i. -/
abbrev peer (n : Protocol.NonceRec) (i : Signer) : Corruption := ⟨n.roles (roleOf i.rev), true⟩
theorem alone_step {x : Protocol.Ask etaMac} {i : Signer} (e : stepOf x = some (j, i)) (f : st.find j = some (r, n)) :
    alone K (.inr x) st = model (peer n i) K (.inr x) st := by
  simp only [alone, Sum.elim_inr, e, Option.bind_some, f, Option.map_some, Option.getD_some]
theorem alone_abandon (p : Party) : alone K (.inr (.abandon p)) st = pure ((), st.endSession p) := rfl
theorem peer_at (i : Signer) (k : Role) : (peer n i).At n.roles k ↔ k = roleOf i.rev := by
  simp [Corruption.At, Corruption.role, eq_comm]
theorem peer_role (i : Signer) : (peer n i).role n.roles = roleOf i.rev := by simp [Corruption.role]

end Refine.Nunatak
