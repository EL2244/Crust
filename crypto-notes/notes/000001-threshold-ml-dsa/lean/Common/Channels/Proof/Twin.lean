import Common.Channels.Proof.Open
import Common.Threshold.Proof.Simulate
/-! # Two runs with equal means along a relation, and the channel code inside a step -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite Prog
open scoped ENNReal
section
variable {α β α' β' γ Q Q₁ Q₂ σ₁ σ₂ υ₁ υ₂ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
/-- Tests that agree along `Rel` have equal means. -/
def Twin (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ F F', (∀ a b, Rel a b → F a = F' b) → mean p F = mean p' F'
theorem Twin.maps {Rel : α → β → Prop} (p : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ c ∈ p.support, Rel (f c) (g c)) :
    Twin Rel (p.map f) (p.map g) := fun F F' e => by
  rw [mean_map, mean_map]; exact mean_congr p fun c hc => e _ _ (h c hc)
theorem Twin.pure {Rel : α → β → Prop} {a b} (h : Rel a b) : Twin Rel (.pure a) (.pure b) := fun F F' e => by
  rw [mean_pure, mean_pure, e a b h]
theorem Twin.bind {Rel : α → β → Prop} {Rel' : α' → β' → Prop} {p p'} {f : α → PMF α'} {f' : β → PMF β'}
    (h : Twin Rel p p') (k : ∀ a b, Rel a b → Twin Rel' (f a) (f' b)) : Twin Rel' (p.bind f) (p'.bind f') := fun F F' e => by
  rw [mean_bind, mean_bind]; exact h _ _ fun a b r => k a b r F F' e
theorem Twin.mono {Rel Rel' : α → β → Prop} {p p'} (h : Twin Rel p p') (m : ∀ a b, Rel a b → Rel' a b) : Twin Rel' p p' :=
  fun F F' e => h F F' fun a b r => e a b (m a b r)
theorem Twin.congr {Rel : α → β → Prop} {p q p' q'} (e : p = q) (e' : p' = q') (h : Twin Rel q q') : Twin Rel p p' := e ▸ e' ▸ h
theorem Twin.same (p : PMF α) : Twin Eq p p := fun F F' e => mean_congr p fun a _ => e a a rfl
variable {g₁ : (x : Q₁) → υ₁ → PMF (R₁ x × υ₁)} {g₂ : (x : Q₂) → υ₂ → PMF (R₂ x × υ₂)}
theorem Twin.seq {Rel : α × υ₁ → β × υ₂ → Prop} {Rel' : α' × υ₁ → β' × υ₂ → Prop} {p : Prog Q₁ R₁ α} {p' : Prog Q₂ R₂ β}
    {f : α → Prog Q₁ R₁ α'} {f' : β → Prog Q₂ R₂ β'} {u v} (h : Twin Rel (lawWith g₁ p u) (lawWith g₂ p' v))
    (k : ∀ a b, Rel a b → Twin Rel' (lawWith g₁ (f a.1) a.2) (lawWith g₂ (f' b.1) b.2)) :
    Twin Rel' (lawWith g₁ (p >>= f) u) (lawWith g₂ (p' >>= f') v) := by
  rw [lawWith_seq, lawWith_seq]; exact h.bind k
/-- One program served by two hosts, each under a host of its own. -/
theorem Twin.serve {k₁ : (x : Q) → σ₁ → Prog Q₁ R₁ (R x × σ₁)} {k₂ : (x : Q) → σ₂ → Prog Q₂ R₂ (R x × σ₂)}
    {Inv : σ₁ → υ₁ → σ₂ → υ₂ → Prop}
    (h : ∀ x s u t v, Inv s u t v → Twin (fun a b => a.1.1 = b.1.1 ∧ Inv a.1.2 a.2 b.1.2 b.2)
      (lawWith g₁ (k₁ x s) u) (lawWith g₂ (k₂ x t) v)) (p : Prog Q R α) {s u t v} (i : Inv s u t v) :
    Twin (fun a b => a.1.1 = b.1.1 ∧ Inv a.1.2 a.2 b.1.2 b.2) (lawWith g₁ (p.serve k₁ s) u) (lawWith g₂ (p.serve k₂ t) v) := by
  induction p generalizing s u t v with
  | ret a => exact .pure ⟨rfl, i⟩
  | draw d f ih => exact (Twin.same d).bind fun a b e => e ▸ ih a i
  | ask x f ih => exact (h x s u t v i).seq fun a b r => by rw [← r.1]; exact ih _ r.2
theorem leaves_served {T : α → Prop} {p : Prog Q R α} (hp : Leaves T p) (k : (x : Q) → σ₁ → Prog Q₁ R₁ (R x × σ₁)) (s) :
    Leaves (fun r => T r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw d f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => ih _ (hp _) _
theorem Draws.leaves {T : α → Prop} {p : Draws α} (hp : Leaves T p) : ∀ a ∈ p.law.support, T a := fun a ha => by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  exact lawWith_leaves hp _ r hr
theorem Draws.law_map (f : α → β) (p : Draws α) : Draws.law (f <$> p) = p.law.map f := by
  rw [Draws.law, Draws.law, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
theorem Draws.law_pure (a : α) : Draws.law (Pure.pure a) = .pure a := PMF.pure_map _ _
theorem draws_law (p : Draws α) (u : υ₁) : lawWith g₁ (p.via fun x => x.elim) u = p.law.map (·, u) := by
  induction p with
  | ret a => rw [show Draws.law (.ret a) = .pure a from Draws.law_pure a, PMF.pure_map]; rfl
  | draw d f ih =>
    show d.bind _ = _
    simp only [ih, Draws.law, lawWith, PMF.map_bind]
  | ask x => exact x.elim
end
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}
  {P : Protocol τ O RO ρ}
theorem lookup_via {Q Q' X Y : Type} {R : Q → Type} {R' : Q' → Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X)
    (h : (x : Q) → Prog Q' R' (R x)) : (lookup T x : Prog Q R _).via h = lookup T x := by
  unfold lookup; cases T x <;> rfl
theorem serve_draws (bad : τ.Id → Prop) (c) (y : Γ.Prim) (z : Γ.Net × Table Γ) :
    Suite.serve (Γ.random : Γ.Source O RO) bad c y z =
      (Suite.serve (Γ.random : Γ.Source Empty fun _ => Unit) bad c y z).via fun x => x.elim := by
  rcases y with ⟨j, x⟩ | _ | _
  · cases c with
    | none => rfl
    | some i =>
      simp only [Suite.serve]
      split_ifs
      · rfl
      · rfl
      · simp only [via_map, Suite.random, lookup_via]
  · simp only [Suite.serve, via_map, lookup_via]; rfl
  · rfl
variable (E : Env O RO) (bad : τ.Id → Prop)
/-- The primitives on random streams. -/
def onTab (c : Option τ.Id) : (y : Γ.Prim) → Γ.Net × Table Γ → Draws (y.Ans × Γ.Net × Table Γ) := Suite.serve Γ.random bad c
/-- The channel code of a party, inside the game on random streams. -/
theorem code_law (i : τ.Id) (p : Γ.Code β) (a : P.Shared) (z : Γ.Net × Table Γ) (u : E.σ) :
    lawWith E.answer ((P.code Γ p).serve ((On P Γ.random).link bad i) (a, z)) u =
      (Draws.law (p.serve (onTab bad (some i)) z)).map fun r => ((r.1, a, r.2), u) := by
  have e : (P.code Γ p).serve ((On P Γ.random).link bad i) (a, z) =
      (fun r : β × Γ.Net × Table Γ => (r.1, ((a, r.2) : (On P Γ.random).Shared))) <$>
        ((p.serve (onTab bad (some i)) z).via fun x => x.elim : Prog O RO _) := by
    rw [Protocol.code, serve_via, via_serve]
    refine (serve_abs (fun t : Γ.Net × Table Γ => ((a, t) : (On P Γ.random).Shared)) (fun x t => ?_) p z).symm
    refine Eq.trans ?_ (bind_pure ((On P Γ.random).ideal bad (some i) (.inr x) (a, t))).symm
    exact congrArg (_ <$> ·) (serve_draws (O := O) (RO := RO) bad (some i) x t).symm
  rw [e, lawWith_map, draws_law, PMF.map_comp]; rfl
theorem lift_law {σ : Type} (h : (x : Core Γ) → σ → Draws (x.Ans × σ)) (p : Prog O RO β) (u : E.σ) (s : σ) :
    lawWith (beside E h) (lift p) (u, s) = (lawWith E.answer p u).map fun r => (r.1, r.2, s) := by
  induction p generalizing u with
  | ret a => exact (PMF.pure_map (fun r : β × E.σ => (r.1, r.2, s)) (a, u)).symm
  | draw d f ih =>
    show d.bind _ = _
    simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b u)
  | ask x f ih =>
    show ((E.answer x u).map _).bind _ = _
    simp only [lawWith, PMF.map_bind, PMF.bind_map]; exact congrArg _ (funext fun r => ih _ _)
theorem core_law {σ : Type} (h : (x : Core Γ) → σ → Draws (x.Ans × σ)) (x : Core Γ) (u : E.σ) (s : σ) :
    lawWith (beside E h) (.ask (.inr x) .ret : Around O RO Γ x.Ans) (u, s) = (h x s).law.map fun r => (r.1, u, r.2) :=
  lawWith_call (h := beside E h) (.inr x) (u, s)
end Common.Channels
