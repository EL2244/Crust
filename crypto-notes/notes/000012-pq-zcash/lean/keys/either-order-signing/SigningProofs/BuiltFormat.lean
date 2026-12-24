import SigningProofs.HeadlineTheorems
/-! The two hashes of the free link in the hosts' code (code/keys/either-order-signing/hosts) are an instance of the model's, which are arbitrary.
    There the link's item is H_26(A, 0, l, A_prev), and the rows sign H_197(item, m). -/
namespace EitherOrderSigning.FreeLink
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} (H : Nat → List W → W) (o : W)
/-- the calls of H that one call of the model makes, the outer one first -/
def builtCalls : Call W → Call W × List (Call W)
  | (26, [A, m, l, p]) => ((197, [H 26 [A, o, l, p], m]), [(26, [A, o, l, p])])
  | (200, l) => ((26, l), [])
  | c => (c, [])
/-- the model's hashes, read off the code's -/
def built (t : Nat) (l : List W) : W := let c := (builtCalls H o (t, l)).1; H c.1 c.2
def builtAll (D : List (Call W)) : List (Call W) := D.flatMap fun c => (builtCalls H o c).1 :: (builtCalls H o c).2
def Shaped (c : Call W) : Prop := c.1 ≠ 197 ∧ (c.1 = 26 → c.2.length = 4)
variable {H o}
theorem builtCalls_cases {c : Call W} (s : Shaped c) : (∃ A m l p, c = (26, [A, m, l, p])) ∨ (∃ l, c = (200, l)) ∨ c.1 ≠ 197 ∧ c.1 ≠ 26 ∧ builtCalls H o c = (c, []) := by
  unfold builtCalls; split
  · exact .inl ⟨_, _, _, _, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · next n _ =>
    refine .inr (.inr ⟨s.1, fun e => ?_, rfl⟩)
    obtain ⟨t, l⟩ := c; cases e
    match l, s.2 rfl with | [A, m, l, p], _ => exact n A m l p rfl
theorem built_nc {D : List (Call W)} (s : ∀ c ∈ D, Shaped c) (nc : NC H o (builtAll H o D)) : NC (built H o) o D := by
  have top : ∀ c ∈ D, (builtCalls H o c).1 ∈ builtAll H o D := fun c m => mem_flatMap.2 ⟨c, m, .head _⟩
  have low : ∀ c ∈ D, ∀ u ∈ (builtCalls H o c).2, u ∈ builtAll H o D := fun c m u x => mem_flatMap.2 ⟨c, m, .tail _ x⟩
  refine ⟨fun a x b y e => ?_, fun a x => nc.nz _ (top a x)⟩
  have e := nc.inj _ (top a x) _ (top b y) e
  rcases builtCalls_cases (H := H) (o := o) (s a x) with ⟨A, m, l, p, rfl⟩ | ⟨l, rfl⟩ | ⟨a1, a2, a3⟩ <;>
    rcases builtCalls_cases (H := H) (o := o) (s b y) with ⟨A', m', l', p', rfl⟩ | ⟨l', rfl⟩ | ⟨b1, b2, b3⟩
  · simp only [builtCalls, Prod.mk.injEq, cons.injEq, true_and, and_true] at e
    have := nc.inj _ (low _ x _ (.head _)) _ (low _ y _ (.head _)) e.1
    simp only [Prod.mk.injEq, cons.injEq, true_and, and_true] at this
    rw [this.1, e.2, this.2.1, this.2.2]
  · exact absurd (congrArg (·.1) e) (show 197 ≠ 26 by decide)
  · rw [b3] at e; exact absurd (congrArg (·.1) e).symm b1
  · exact absurd (congrArg (·.1) e) (show 26 ≠ 197 by decide)
  · exact congrArg (200, ·) (congrArg (·.2) e)
  · rw [b3] at e; exact absurd (congrArg (·.1) e).symm b2
  · rw [a3] at e; exact absurd (congrArg (·.1) e) a1
  · rw [a3] at e; exact absurd (congrArg (·.1) e) a2
  · rwa [a3, b3] at e
variable [DecidableEq W] {E : Env W} {G : Cls W}
theorem calls_shaped (x : RunEither E) : ∀ c ∈ x.calls E G [], Shaped c := by
  intro c m
  simp only [RunEither.calls, Lw.calls, RowPress.calls, Acc.calls, Open.calls, pwC, climbC, treeC, ndC, mem_append, mem_flatMap, mem_map, mem_cons, not_mem_nil, or_false] at m
  casesm* _ ∨ _, ∃ _, _, _ ∧ _ <;> subst c <;>
    simp [Shaped, RunEither.itC, dlC, Head.fC, dsC, auEither, Acc.auC, owC, alC, akC, keyC, exC, Open.rkC, Open.aC]
/-- any hashes and numbers give operations that meet the first premise of built_format -/
theorem built_ops (o : Ops W) : let o' : Ops W := { o with H := built o.H (val o).z }; o'.H = built o.H (val o').z := rfl
/-- Under these hashes and with M off, the link's item and the message that the rows sign are those of the code,
    and the first clause of Col in frontJ is a collision of H or of the signer's oracles, or a preimage of 0. -/
theorem built_format [Fintype W] (e : E.o.H = built H (z E)) (on' : G.off = none' ∧ G.M = false) (x : RunEither E) (kw : ∀ j, x.kw j = z E) :
    (∀ j, let item := H 26 [x.b.As.getD j (z E), z E, (val E.o).n (.ofNat j), x.b.As.getD ((if j = 0 then x.b.As.length else j) - 1) (z E)]
      hs E (x.itC E [] j) = item ∧ x.b.f E G j = H 197 [item, x.b.m]) ∧
    ∀ K, Safe.NumInj E.o → (∀ h h', E.enc h = E.enc h' → h = h') → 0 < G.C ∧ 0 < G.T → ¬ (x.Short → Clean1 _ G x [] K) →
      ¬ (NK (x.kcalls _ G ++ K) ∧ NC H (z E) (builtAll H (z E) (x.calls _ G []))) := by
  refine ⟨fun j => ⟨?_, ?_⟩, fun K num enc C h c => RunEither.col G on' num enc C h ⟨c.1, ?_⟩⟩
  · simp only [hs, e, RunEither.itC, dlC, kw, v, not_mem_nil, ite_false]; rfl
  · simp only [Head.f, Head.fC, hs, e, dsC, u_on on'.1, on'.2, Bool.false_eq_true, ite_false]; rfl
  · rw [append_nil, e]; exact built_nc (calls_shaped x) c.2
end EitherOrderSigning.FreeLink
#print axioms EitherOrderSigning.FreeLink.built_format
