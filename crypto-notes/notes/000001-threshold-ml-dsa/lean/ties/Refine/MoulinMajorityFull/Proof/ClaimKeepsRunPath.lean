import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraFn
open MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {Z Q : Type} {V : Z → Type} {R : Q → Type} {α β γ σ : Type}

theorem tracedAt_ret (g : (z : Z) → V z) (a : α) : tracedAt g (Prog.ret a : Prog Z V α) = PMF.pure (a, []) := rfl
theorem tracedAt_bind_mem (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) (b : β) (pts : List Z)
    (h : (b, pts) ∈ (tracedAt g (p.bind f)).support) :
    ∃ a p1 p2, (a, p1) ∈ (tracedAt g p).support ∧ (b, p2) ∈ (tracedAt g (f a)).support ∧ pts = p1 ++ p2 := by
  induction p generalizing pts with
  | ret a => exact ⟨a, [], pts, by simp [tracedAt], h, rfl⟩
  | draw p k ih =>
    simp only [Prog.bind, tracedAt, PMF.support_bind, Set.mem_iUnion] at h
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨a, p1, p2, h1, h2, e⟩ := ih c pts h
    exact ⟨a, p1, p2, by simp only [tracedAt, PMF.support_bind, Set.mem_iUnion]; exact ⟨c, hc, h1⟩, h2, e⟩
  | ask z k ih =>
    simp only [Prog.bind, tracedAt, PMF.support_map, Set.mem_image] at h
    obtain ⟨⟨b', q⟩, hq, e⟩ := h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨a, p1, p2, h1, h2, e⟩ := ih (g z) q hq
    exact ⟨a, z :: p1, p2, by simp only [tracedAt, PMF.support_map, Set.mem_image]; exact ⟨(a, p1), h1, rfl⟩, h2, by simp [e]⟩
theorem tracedAt_map_mem (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) (b : β) (pts : List Z)
    (h : (b, pts) ∈ (tracedAt g (f <$> p)).support) : ∃ a, (a, pts) ∈ (tracedAt g p).support ∧ b = f a := by
  induction p generalizing pts with
  | ret a => simp [Functor.map, Prog.bind, tracedAt] at h; exact ⟨a, by simp [tracedAt, h.2], h.1⟩
  | draw p k ih =>
    simp only [Functor.map, Prog.bind, tracedAt, PMF.support_bind, Set.mem_iUnion] at h
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨a, h1, e⟩ := ih c pts h
    exact ⟨a, by simp only [tracedAt, PMF.support_bind, Set.mem_iUnion]; exact ⟨c, hc, h1⟩, e⟩
  | ask z k ih =>
    simp only [Functor.map, Prog.bind, tracedAt, PMF.support_map, Set.mem_image] at h
    obtain ⟨⟨b', q⟩, hq, e⟩ := h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨a, h1, e⟩ := ih (g z) q hq
    exact ⟨a, by simp only [tracedAt, PMF.support_map, Set.mem_image]; exact ⟨(a, q), h1, rfl⟩, e⟩

theorem tracedAt_serve_via_mem {Z' : Type} {V' : Z' → Type} (g : (z : Z') → V' z) (H : (y : Q) → σ → Prog Z V (R y × σ))
    (φ : (z : Z) → Prog Z' V' (V z)) (P : Prog Q R α) (s : σ) (l0 : List Z') (b : α × σ) (pts : List Z')
    (h : (b, pts) ∈ (tracedAt g ((P.serve H s).via φ)).support) :
    MoulinMajority.Approvals.Path (fun y (z : σ × List Z') r (z' : σ × List Z') => ∃ q, ((r, z'.1), q) ∈ (tracedAt g ((H y z.1).via φ)).support ∧
      z'.2 = z.2 ++ q) P (s, l0) b.1 (b.2, l0 ++ pts) := by
  induction P generalizing s l0 pts with
  | ret a =>
    simp only [Prog.serve, Prog.via, tracedAt, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp⟩
  | draw p k ih =>
    simp only [Prog.serve, Prog.via, tracedAt, PMF.support_bind, Set.mem_iUnion] at h
    obtain ⟨c, -, h⟩ := h
    exact ⟨c, ih c s l0 pts h⟩
  | ask y k ih =>
    simp only [Prog.serve] at h
    rw [via_bind] at h
    obtain ⟨r, q1, q2, h1, h2, e⟩ := tracedAt_bind_mem g ((H y s).via φ) _ b pts h
    refine ⟨r.1, (r.2, l0 ++ q1), ⟨q1, h1, rfl⟩, ?_⟩
    have := ih r.1 r.2 (l0 ++ q1) q2 h2
    rw [e, ← List.append_assoc]; exact this

theorem path_mono {σ' : Type} (act : (x : Q) → σ → R x → σ → Prop) (act' : (x : Q) → σ' → R x → σ' → Prop) (F : σ → σ')
    (hact : ∀ x z r z', act x z r z' → act' x (F z) r (F z')) (p : Prog Q R α) (z : σ) (b : α) (z' : σ)
    (h : MoulinMajority.Approvals.Path act p z b z') : MoulinMajority.Approvals.Path act' p (F z) b (F z') := by
  induction p generalizing z with
  | ret a => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | draw p k ih => obtain ⟨c, h⟩ := h; exact ⟨c, ih c z h⟩
  | ask x k ih => obtain ⟨y, z1, h1, h2⟩ := h; exact ⟨y, F z1, hact x z y z1 h1, ih y z1 h2⟩
theorem path_via_inl {Q' : Type} {R' : Q' → Type} (act : (x : Q ⊕ Q') → σ → Two R R' x → σ → Prop) (p : Prog Q R α)
    (z : σ) (b : α) (z' : σ) (h : MoulinMajority.Approvals.Path act (p.via fun y => Prog.ask (Sum.inl y : Q ⊕ Q') Prog.ret) z b z') :
    MoulinMajority.Approvals.Path (fun y => act (.inl y)) p z b z' := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => obtain ⟨c, h⟩ := h; exact ⟨c, ih c z h⟩
  | ask x k ih => obtain ⟨y, z1, h1, h2⟩ := h; exact ⟨y, z1, h1, ih y z1 h2⟩
theorem via_right {G Z Z₀ Q' : Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type} {R' : Q' → Type}
    (Φ : (y : G ⊕ Z₀ ⊕ Z) → Prog Q' R' (Two RG (Two V₀ V) y)) (p : Prog (G ⊕ Z) (Two RG V) α) :
    (right (V₀ := V₀) p).via Φ = p.via (fun | .inl g => Φ (.inl g) | .inr z => Φ (.inr (.inr z))) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask y k ih =>
    rcases y with g | z
    · show (Φ (.inl g)).bind (fun r => (right (k r)).via Φ) = _
      exact congrArg _ (funext ih)
    · show (Φ (.inr (.inr z))).bind (fun r => (right (k r)).via Φ) = _
      exact congrArg _ (funext ih)
theorem tracedAt_via_via_mem {Q' Q'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : (z : Q'') → R'' z)
    (h : (x : Q) → Prog Q' R' (R x)) (H : (y : Q') → Prog Q'' R'' (R' y)) (p : Prog Q R α) (b : α) (pts : List Q'')
    (hm : (b, pts) ∈ (tracedAt g ((p.via h).via H)).support) : (b, pts) ∈ (tracedAt g (p.via fun x => (h x).via H)).support := by
  rwa [via_via] at hm
theorem tracedAt_mem_of_eq {Q' : Type} {R' : Q' → Type} (g : (z : Q') → R' z) {p q : Prog Q' R' α} (e : p = q) (b : α)
    (pts : List Q') (hm : (b, pts) ∈ (tracedAt g p).support) : (b, pts) ∈ (tracedAt g q).support := e ▸ hm
end Refine.MoulinMajorityFull
