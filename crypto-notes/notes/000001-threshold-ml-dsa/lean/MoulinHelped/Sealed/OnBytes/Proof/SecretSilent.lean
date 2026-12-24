import MoulinHelped.Sealed.OnBytes.SecretClaims
/-! # A guess of a secret gives no forgery to pass on -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Silent
open MoulinMajority
open Classical Common Common.Threshold Shared.Games Moulin Moulin.Proof
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem lb {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (hp : Leaves P p) (h : ∀ a, P a → Leaves P' (k a)) :
    Leaves P' (p >>= k) := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem lall (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun b => ih b
theorem lany {P' : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, Leaves P' (k a)) : Leaves P' (p >>= k) := lb (lall p) fun a _ => h a
theorem lserve {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (hp : Leaves P p) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b s (hp b)
  | ask x k ih => exact lany _ fun r => ih r.1 r.2 (hp r.1)
theorem lvia {P : β → Prop} (e : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β) (hp : Leaves P p) : Leaves P (p.via e) := by
  induction p with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact lany _ fun r => ih r (hp r)
theorem lrun {I I' α' : Type} (L : Common.Layer I R α I' R' α') (A : I → Prog Q R α) {P : α → Prop} {P' : α' → Prop}
    (hA : ∀ i, Leaves P (A i)) (hl : ∀ a s, P a → Leaves P' (L.last a s)) (i : I') : Leaves P' (L.run A i) := by
  unfold Layer.run aside
  refine lb (lserve _ _ _ ?_) fun r hr => hr
  exact lany _ fun y => lb (lserve _ (A y.1) y.2 (hA y.1)) fun r hr => hl _ _ hr
theorem lw {P : α → Prop} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (hp : Leaves P p) :
    ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; simp only [lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hp
  | draw q k ih => intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr; obtain ⟨b, -, hb⟩ := hr; exact ih b s (hp b) r hb
  | ask x k ih => intro r hr; simp only [lawWith, PMF.mem_support_bind_iff] at hr; obtain ⟨b, -, hb⟩ := hr; exact ih b.1 b.2 (hp b.1) r hb
theorem pr0 (E : Env Q R) (p : Prog Q R Prop) (hp : Leaves (fun a => ¬ a) p) : E.Pr p = 0 := by
  unfold Env.Pr
  rw [(PMF.apply_eq_zero_iff _ _).2 ?_]; · rfl
  intro m
  simp only [Env.law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at m
  obtain ⟨s, -, r, hr, e⟩ := m
  have := lw _ _ _ hp r hr
  rw [e] at this; exact this trivial
end
variable {G : Setup} {V : Type} {D : Form G V}
def NF (o : Win) : Prop := ∀ a b c, o ≠ .forged a b c
theorem lmapfst {Q α β : Type} {R : Q → Type} {P : α → Prop} (p : Prog Q R (α × β)) (h : Leaves (fun r => P r.1) p) : Leaves P (Prod.fst <$> p) :=
  lb (P := fun r : α × β => P r.1) h fun r hr => (hr : P r.1)
theorem silent (A : Threshold.Adversary (layered D) Guess) (i) : Leaves NF ((exposing D).run A i) := by
  refine lrun _ A (P := fun _ => True) (fun i => lall _) (fun a s _ => ?_) i
  refine lmapfst _ (lserve (P := NF) _ _ _ (lany _ fun y => ?_))
  show NF (a.win _)
  cases a <;> intro a b c h <;> cases h
theorem simLast (o : Win) (s : State G) (ho : NF o) :
    Leaves (fun r : Box.Output => r.forgery = none) (Sim.last o s) := by
  cases o with
  | forged => exact (ho _ _ _ rfl).elim
  | key no k => exact rfl
  | shareModP no x => exact rfl
  | shareModQ no x =>
    simp only [Sim.last]
    cases s.stored[no]? with
    | none => exact rfl
    | some y => exact lany _ fun _ => rfl
theorem inner_silent (κ : ℕ) (B : Adversary G Win) (hB : ∀ i, Leaves NF (B i)) (i) :
    Leaves (fun r : Box.Output => r.forgery = none) (KeyOnly.innerProbed G true κ B i) := by
  unfold KeyOnly.innerProbed
  refine lrun _ _ (P := fun r : Box.Output => r.forgery = none) (fun i => ?_) (fun o s h => ?_) i
  · refine lrun (simulatorProbed G) _ (P := NF) (fun i => ?_) (fun o (s : GameState G) h => lvia _ _ (simLast o s.2 h)) i
    refine lb (hB i) fun o h => ?_
    show NF (KeyOnly.trim true o)
    unfold KeyOnly.trim; split_ifs
    · exact h
    · intro a b c h; cases h
  · show Option.bind o.forgery _ = none
    rw [h]; rfl
theorem forger_default (C) (B : IdealSigner.Caller) (hB : ∀ i, Leaves (fun r : Box.Output => r.forgery = none) (B i)) (k) :
    Leaves (fun f => f.2.ct = []) (KeyOnly.forger C B k) := by
  unfold KeyOnly.forger
  refine lany _ fun ω => ?_
  refine lrun _ _ (P := fun o : Chain.Claim => o.1 = none) (fun i => ?_) (fun o s h => ?_) _
  · refine lrun _ _ (P := fun r : Box.Output => r.forgery = none) hB (fun o s h => ?_) i
    show Option.bind o.forgery _ = none
    rw [h]; rfl
  · show (Option.getD o.1 _).2.ct = []
    rw [h]; rfl
theorem nma_zero (F : Ladder.KeyOnly .rom) (h : ∀ k, Leaves (fun f => f.2.ct = []) (F k)) : World.rom.nma65 true F = 0 := by
  refine pr0 _ _ (lany _ fun k => lb (h _) fun f h => ?_)
  obtain ⟨m, s⟩ := f
  have key (pk : PK) : Leaves (fun a => ¬ a) (Common.accepts (M := World.rom.Prog) World.rom.hash 55 pk m s) := by
    unfold Common.accepts
    refine lb (P := fun a => ¬ a) ?_ fun a h => fun u => h u.1
    unfold Common.verify
    refine lany _ fun r => lany _ fun o => ?_
    intro u
    have := congrArg List.length (h.symm.trans u.2)
    rw [Common.take, List.length_take, List.length_ofFn] at this
    exact absurd this (by decide)
  exact key _
/-- The reduction never outputs a forgery, so the forger that passes one on has no advantage. -/
theorem first_term_zero (κ : ℕ) (A : Threshold.Adversary (layered D) Guess) :
    World.rom.nma65 true (KeyOnly.forger G.caps (KeyOnly.innerProbed G true κ ((exposing D).run A))) = 0 :=
  by
    have h := inner_silent κ _ (silent A)
    generalize KeyOnly.innerProbed G true κ ((exposing D).run A) = B at h ⊢
    have h' := forger_default G.caps B h
    generalize KeyOnly.forger G.caps B = F at h' ⊢
    exact nma_zero F h'
end MoulinHelped.Sealed.OnBytes.Silent
