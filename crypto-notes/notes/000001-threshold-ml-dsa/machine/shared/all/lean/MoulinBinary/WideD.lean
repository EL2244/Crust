import MoulinBinary.WideC
/-! In a callee the events do not depend on the number of commits; body and result of a callee. -/
namespace Small.Wide
open Threshold Threshold.Processor
open Lang Ir
variable {C : Cfg} {G : Globe} {V : Proc → Option (Fn × (Dyn → Processor.K Unit))} {L : List Proc}

def Neutral (f : Flow) : Prop := ∀ d k κ, f d k κ = f d 0 fun _ => κ k
theorem neutral_of (g : Dyn → Processor.K Unit) : Neutral (.of g) := fun _ _ _ => rfl
theorem Neutral.bind {f : Flow} (hf : Neutral f) (d : Dyn) {g : Nat → Processor.K Nat} (hg : ∀ k κ, g k κ = g 0 fun _ => κ k) (k : Nat) (κ : Nat → Tr) :
    f d k (fun a => g a κ) = f d 0 fun a => g a fun _ => κ k :=
  (hf d k _).trans ((congrArg (f d 0) (funext fun _ => hg k κ)).trans (hf d 0 fun a => g a fun _ => κ k).symm)
theorem Neutral.rounds {f : Flow} (hf : Neutral f) (d : Dyn) : ∀ n k κ, K.rounds (f d) n k κ = K.rounds (f d) n 0 fun _ => κ k
  | 0, _, _ => rfl
  | n + 1, k, κ => hf.bind d (hf.rounds d n) k κ
theorem both_cases {w low y body res n z} (h : both C w low y body res n = some z) :
    wideGet y body res n = some z ∨ widePut y body res n = some z ∨ plain C low y res n = some z := by
  simp only [both, Option.or_eq_some_iff] at h
  rcases h with h | h
  · split at h
    · exact (Option.or_eq_some_iff.1 h).imp id fun k => .inl k.2
    · cases h
  · exact .inr (.inr h.2)
theorem neutral_both {w low y body res n b r o f} (h : both C w low y body res n = some (b, r, o, f))
    (hl : ∀ p e, low y n = some (p, e) → Neutral e) : Neutral f := by
  rcases both_cases h with h | h | h
  · simp only [wideGet, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨_, -, _, _, -, _, -, _, -, h⟩ := h
    split at h
    · cases h; exact neutral_of _
    · split at h <;> cases h; exact neutral_of _
  · simp only [widePut, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨_, -, _, _, -, _, -, h⟩ := h
    split at h
    · cases h; exact neutral_of _
    · split at h <;> cases h; exact neutral_of _
  · simp only [plain, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨p, e, h1, _, _, _, _, -, -, -, -, rfl⟩ := h
    exact fun d k κ => hl p e h1 d k _
theorem neutral (c : Stmt) : ∀ {w x n p f}, lowW C V c w x n = some (p, f) → x.top = false → Neutral f := by
  induction c with
  | skip => intro w x n p f h _; cases h; exact fun _ _ _ => rfl
  | seq a b iha ihb =>
    intro w x n p f h ht
    simp only [lowW, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨_, f1, h1, _, f2, h2, -, rfl⟩ := h
    exact fun d => (iha h1 ht).bind d (ihb h2 ht d)
  | ite c a b iha ihb =>
    intro w x n p f h ht
    simp only [lowW, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨_, fa, h1, _, fb, h2, _, _, _, _, z, -, -, rfl⟩ := h
    refine fun d k κ => congrArg (z.shown d) (funext fun v => ?_)
    show (if v = 0 then do K.put [0]; fb d k else do K.put [1]; fa d k : Processor.K Nat) κ =
      (if v = 0 then do K.put [0]; fb d 0 else do K.put [1]; fa d 0 : Processor.K Nat) fun _ => κ k
    split
    · exact congrArg (Tr.put [0]) (ihb h2 ht d k κ)
    · exact congrArg (Tr.put [1]) (iha h1 ht d k κ)
  | «for» i lo hi body ih =>
    intro w x n p f h ht
    simp only [lowW, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨_, _, _, f1, -, _, _, _, f2, -, _, e, h3, _, -, -, rfl⟩ := h
    exact fun d k κ => congrArg (f1.shown d) (funext fun l => congrArg (f2.shown d) (funext fun h =>
      congrArg _ (funext fun _ => (ih h3 ht).rounds d _ k κ)))
  | call g body res dst args arrs ih =>
    intro w x n p f h _
    simp only [lowW, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨_, -, _, _, _, f1, -, _, _, _, f2, -, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨_, _, _, e, h3, h⟩ := h
      have ne := neutral_both h3 fun _ _ k => ih k rfl
      have : Neutral fun d k => (do f1 d; let rs ← f2 d; e { d with ad := rs.map (·.1) } k) :=
        fun d k κ => congrArg (f1 d) (funext fun _ => congrArg (f2 d) (funext fun _ => ne _ k κ))
      cases dst with
      | none => cases h; exact this
      | some z => obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; cases h; exact this
    · cases dst with
      | none => cases h; exact fun _ _ _ => rfl
      | some z => obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; cases h; exact fun _ _ _ => rfl
  | stop => intro w x n p f h ht; simp [lowW, lowC, ht] at h
  | commit =>
    intro w x n p f h ht
    simp only [lowW, lowC, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, gd, -⟩ := h
    have := (guard_some gd).1
    rw [ht] at this; cases this
  | set =>
    intro w x n p f h _
    simp only [lowW, lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, -, _, -, -, rfl⟩ := h
    exact neutral_of _
  | put =>
    intro w x n p f h _
    simp only [lowW, lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, _, _, _, _, -, _, _, _, _, -, -, rfl⟩ := h
    exact neutral_of _
  | xof =>
    intro w x n p f h _
    simp only [lowW, lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨_, -, _, _, _, _, -, -, rfl⟩ := h
    exact neutral_of _
  | reveal =>
    intro w x n p f h _
    simp only [lowW, lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, -, _, -, -, rfl⟩ := h
    exact neutral_of _
  | reveals | reply =>
    intro w x n p f h _
    simp only [lowW, lowC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨_, -, _, _, _, _, -, _, _, _, _, -, -, rfl⟩ := h
    exact neutral_of _

variable {y : Ctx} {d : Dyn} {bl : List Blk} {ρ : Places} {m : Lang.St} {s : Ir.St} {n dep : Nat} {b r : Code} {o : Opd} {f : Flow}
  {body : Stmt} {res : Expr}
theorem both_does (hG : G.Ok) (hb : ClaimW G V L body) {w w'} (h : both G.C w (lowW G.C V body w') y body res n = some (b, r, o, f))
    (hk : Knows G V L body) (kt : ∀ T ∈ res.tables, G.tab T) (ht : y.top = false) (hf : Fit G dep (d.fp + y.frame) b)
    (hr : Rel G y n d bl ρ m s) (hs : scalars body = true → Scratch y d bl s) : Does G y n dep d bl ρ b r o (f d) body res m s := by
  rcases both_cases h with h | h | h
  · exact load_does h hr
  · exact store_does hG h hr
  intro t e hB
  simp only [plain, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨_, f1, h1, _, _, n1, f2, h2, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨u2, z, s2, e2, nl, k⟩ := hb _ y n _ f1 h1 hk dep d bl ρ m s t e hf hr hs hB
  rcases e with _ | ⟨m', k'⟩
  · have := k.2.1; rw [ht] at this; cases this
  obtain ⟨rfl, k1, k2, k3, k4⟩ := k
  refine ⟨m', k', rfl, fun v ev => ?_⟩
  obtain ⟨-, -, x3, u3, s3, e3, q3, v3, w3⟩ := lowE_sound (enter := run G.E dep) (frame := y.frame) k2.dyn.1 res h2 (Nat.le_refl _)
    (k2.view hG) (only_true _) (fun T hT => k2.dyn.1 ▸ k2.mem.tab hG (kt T hT)) ev
  exact ⟨x3, u2, s2, _, s3, e2, e3, by simpa using v3, q3.done.trans k1, k2.mem.same q3, k3.trans (.of_same q3 (Nat.le_refl _)),
    by rw [noLeak_append, nl, noLeak_leaks, List.append_nil], fun κ => (k4 _).trans (Words.run_turns w3 _)⟩

end Small.Wide
