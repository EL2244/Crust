import Common.Tools.Law
import Common.Tools.Prog
import Common.Tools.OracleTable
import Common.Tools.Coupled
/-! # One path of a program, beside a host that is given as a relation -/
noncomputable section
namespace MoulinUnaided.Played
open Common Classical Function
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- From a state, the call may get the answer and leave the state. -/
abbrev Host (R : Q → Type) (σ : Type) := (x : Q) → σ → R x → σ → Prop
inductive Walk (h : Host R σ) : Prog Q R α → σ → α → σ → Prop
  | ret (a s) : Walk h (.ret a) s a s
  | draw {γ : Type} {μ : PMF γ} {k s a s'} (b) : b ∈ μ.support → Walk h (k b) s a s' → Walk h (.draw μ k) s a s'
  | ask {x k s a s'} (r s₁) : h x s r s₁ → Walk h (k r) s₁ a s' → Walk h (.ask x k) s a s'
variable {h : Host R σ} {s s' s'' : σ}
theorem Walk.bind {p : Prog Q R α} {f : α → Prog Q R β} {a b} (r : Walk h p s a s') (r' : Walk h (f a) s' b s'') : Walk h (p >>= f) s b s'' := by
  induction r with
  | ret => exact r'
  | draw b hb _ ih => exact .draw b hb (ih r')
  | ask y s₁ hy _ ih => exact .ask y s₁ hy (ih r')
theorem Walk.pure (a : α) (s : σ) : Walk h (pure a) s a s := .ret a s
theorem Walk.map {p : Prog Q R α} (f : α → β) {a} (r : Walk h p s a s') : Walk h (f <$> p) s (f a) s' := r.bind (.ret _ _)
theorem Walk.sample {μ : PMF α} {a} (m : a ∈ μ.support) (s : σ) : Walk h (Common.sample μ) s a s := .draw a m (.ret _ _)
theorem Walk.call {x r} (m : h x s r s') : Walk h (Common.call x) s r s' := .ask r s' m (.ret _ _)
theorem Walk.mapM {ι : Type} {f : ι → Prog Q R β} {v : ι → β} : ∀ l : List ι, (∀ x ∈ l, Walk h (f x) s (v x) s) → Walk h (l.mapM f) s (l.map v) s
  | [], _ => .ret _ _
  | x :: l, m => by
    rw [List.mapM_cons]
    exact (m x (by simp)).bind ((Walk.mapM l fun y e => m y (by simp [e])).bind (.ret _ _))
theorem Walk.split {p : Prog Q R α} {f : α → Prog Q R β} {b} (r : Walk h (p >>= f) s b s'') : ∃ a s', Walk h p s a s' ∧ Walk h (f a) s' b s'' := by
  induction p generalizing s with
  | ret a => exact ⟨a, s, .ret _ _, r⟩
  | draw μ k ih => cases r with | draw c hc r => obtain ⟨a, s', r₁, r₂⟩ := ih c r; exact ⟨a, s', .draw c hc r₁, r₂⟩
  | ask x k ih => cases r with | ask y s₁ hy r => obtain ⟨a, s', r₁, r₂⟩ := ih y r; exact ⟨a, s', .ask y s₁ hy r₁, r₂⟩
/-- The host that a layer `g` makes of the host below it. -/
def atop (h : Host R' σ) (g : (x : Q) → τ → Prog Q' R' (R x × τ)) : Host R (τ × σ) := fun x u r u' => Walk h (g x u.1) u.2 (r, u'.1) u'.2
theorem Walk.serve {h : Host R' σ} {g : (x : Q) → τ → Prog Q' R' (R x × τ)} {p : Prog Q R α} {u a u'} (r : Walk (atop h g) p u a u') :
    Walk h (p.serve g u.1) u.2 (a, u'.1) u'.2 := by
  induction r with
  | ret => exact .ret _ _
  | draw b hb _ ih => exact .draw b hb ih
  | ask y u₁ hy _ ih => exact Walk.bind hy ih
theorem Walk.unserve {h : Host R' σ} {g : (x : Q) → τ → Prog Q' R' (R x × τ)} {p : Prog Q R α} {t a t'} (r : Walk h (p.serve g t) s (a, t') s') :
    Walk (atop h g) p (t, s) a (t', s') := by
  induction p generalizing t s with
  | ret b => cases r; exact .ret _ _
  | draw μ k ih => cases r with | draw c hc r => exact .draw c hc (ih c r)
  | ask x k ih => obtain ⟨y, s₁, r₁, r₂⟩ := Walk.split (p := g x t) r; exact .ask y.1 (y.2, s₁) r₁ (ih _ r₂)
theorem Walk.via {h : Host R' σ} {g : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R α} {a} (r : Walk (fun x s y s' => Walk h (g x) s y s') p s a s') :
    Walk h (p.via g) s a s' := by
  induction r with
  | ret => exact .ret _ _
  | draw b hb _ ih => exact .draw b hb ih
  | ask y u₁ hy _ ih => exact Walk.bind hy ih
/-- A second host that can follow each step of the first can follow the path. -/
theorem Walk.sim {h' : Host R τ} {I : σ → τ → Prop} (step : ∀ x s r s₁ u, I s u → h x s r s₁ → ∃ u₁, h' x u r u₁ ∧ I s₁ u₁)
    {p : Prog Q R α} {a} (r : Walk h p s a s') : ∀ u, I s u → ∃ u', Walk h' p u a u' ∧ I s' u' := by
  induction r with
  | ret => exact fun u i => ⟨u, .ret _ _, i⟩
  | draw b hb _ ih => exact fun u i => (ih u i).imp fun _ m => ⟨.draw b hb m.1, m.2⟩
  | ask y s₁ hy _ ih =>
    intro u i
    obtain ⟨u₁, m, i₁⟩ := step _ _ _ _ u i hy
    exact (ih u₁ i₁).imp fun _ k => ⟨.ask y u₁ m k.1, k.2⟩
theorem Walk.mono {h' : Host R σ} (le : ∀ x s r s₁, h x s r s₁ → h' x s r s₁) {p : Prog Q R α} {a} (r : Walk h p s a s') : Walk h' p s a s' := by
  obtain ⟨_, m, rfl⟩ := r.sim (I := Eq) (fun x s r s₁ _ e m => ⟨s₁, e ▸ le x s r s₁ m, rfl⟩) s rfl
  exact m
theorem Walk.mem {H : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {a} (r : Walk (fun x s y s' => (y, s') ∈ (H x s).support) p s a s') :
    (a, s') ∈ (lawWith H p s).support := by
  induction r with
  | ret => exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw b hb _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih⟩
  | ask y s₁ hy _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨(y, s₁), hy, ih⟩
/-- The host that answers by fixed functions. -/
def still (g : (x : Q) → R x) : Host R Unit := fun x _ r _ => r = g x
theorem walk_fixed {g : (x : Q) → R x} {p : Prog Q R α} {a} : Walk (still g) p () a () ↔ a ∈ (fixed g p).support := by
  refine ⟨fun r => ?_, fun m => ?_⟩
  · generalize () = u at r
    generalize e : u = u' at r
    rw [← e] at r; clear e u'
    induction p with
    | ret b => cases r; exact (PMF.mem_support_pure_iff ..).2 rfl
    | draw μ k ih => cases r with | draw c hc r => exact (PMF.mem_support_bind_iff ..).2 ⟨c, hc, ih c r⟩
    | ask x k ih => cases r with | ask y _ hy r => cases hy; exact ih _ r
  · induction p with
    | ret b => cases (PMF.mem_support_pure_iff ..).1 m; exact .ret _ _
    | draw μ k ih => obtain ⟨c, hc, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact .draw c hc (ih c m)
    | ask x k ih => exact .ask (g x) () rfl (ih _ m)
/-- A path to `True` on values that the random oracles can take gives a positive chance. -/
theorem Walk.pos {ν : (x : Q) → PMF (R x)} {g : (x : Q) → R x} (hg : ∀ x, g x ∈ (ν x).support) {p : Prog Q R Prop}
    (r : Walk (still g) p () True ()) : 0 < (Env.random ν).Pr p := by
  obtain ⟨T, m, -⟩ := r.sim (h' := fun x T y T' => (y, T') ∈ ((Env.random ν).answer x T).support)
    (I := fun _ T => ∀ z v, T z = some v → v = g z) (fun x _ y _ T i e => by
      cases e
      rcases e : T x with _ | v
      · refine ⟨update T x (some (g x)), by simp only [Env.random, e]; exact (PMF.mem_support_map_iff ..).2 ⟨_, hg x, rfl⟩, fun z v e' => ?_⟩
        by_cases c : z = x
        · subst c; exact (Option.some.inj ((update_self (β := fun z => Option (R z)) z (some (g z)) T).symm.trans e')).symm
        · exact i z v ((update_of_ne c ..).symm.trans e')
      · exact ⟨T, by simp only [Env.random, e, i x v e]; exact (PMF.mem_support_pure_iff ..).2 rfl, i⟩) (fun _ => none) nofun
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  exact (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_map_iff ..).2 ⟨_, m.mem, rfl⟩⟩
end MoulinUnaided.Played
