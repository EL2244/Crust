import Common.Tools.Law
/-! # Matched draws

Two distributions are *matched* along a relation if some joint distribution has them as its two marginals and keeps to the
relation. Matches compose along binds, so two runs of one program under two hosts are matched once each step is. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common
open scoped ENNReal
variable {α β α' β' : Type}

/-- Some joint distribution has the marginals `p` and `q`, and each pair in its support is related. -/
def Match (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop :=
  ∃ μ : PMF (α × β), μ.map Prod.fst = p ∧ μ.map Prod.snd = q ∧ ∀ c ∈ μ.support, Rel c.1 c.2

namespace Match
variable {Rel Rel' : α → β → Prop} {p : PMF α} {q : PMF β}

theorem mean_eq (m : Match Rel p q) {Φ : α → ℝ≥0∞} {Ψ : β → ℝ≥0∞} (h : ∀ a b, Rel a b → Φ a = Ψ b) :
    mean p Φ = mean q Ψ := by
  obtain ⟨μ, rfl, rfl, hs⟩ := m
  rw [mean_map, mean_map]
  exact mean_congr _ fun c hc => h _ _ (hs c hc)

theorem supp (m : Match Rel p q) : Match (fun a b => Rel a b ∧ a ∈ p.support ∧ b ∈ q.support) p q := by
  obtain ⟨μ, rfl, rfl, hs⟩ := m
  refine ⟨μ, rfl, rfl, fun c hc => ⟨hs c hc, ?_, ?_⟩⟩
  · exact (PMF.mem_support_map_iff _ _ _).2 ⟨c, hc, rfl⟩
  · exact (PMF.mem_support_map_iff _ _ _).2 ⟨c, hc, rfl⟩

theorem mono (m : Match Rel p q) (h : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b → Rel' a b) : Match Rel' p q := by
  obtain ⟨μ, e1, e2, hs⟩ := m.supp
  exact ⟨μ, e1, e2, fun c hc => h _ (hs c hc).2.1 _ (hs c hc).2.2 (hs c hc).1⟩

theorem pure {a : α} {b : β} (r : Rel a b) : Match Rel (PMF.pure a) (PMF.pure b) :=
  ⟨PMF.pure (a, b), PMF.pure_map _ _, PMF.pure_map _ _, fun c hc => by
    rw [PMF.mem_support_pure_iff] at hc; subst hc; exact r⟩

/-- Any two values of the supports are related. -/
theorem of_forall (h : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b) : Match Rel p q := by
  refine ⟨p.bind fun a => q.map (a, ·), ?_, ?_, fun c hc => ?_⟩
  · rw [PMF.map_bind]
    conv_rhs => rw [← PMF.bind_pure p]
    congr 1; funext a
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  · rw [PMF.map_bind]
    have : ∀ a : α, (q.map (a, ·)).map Prod.snd = q := fun a => by rw [PMF.map_comp]; exact PMF.map_id _
    simp only [this]
    exact PMF.bind_const _ _
  · obtain ⟨a, ha, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact h a ha b hb

/-- One draw, read in two ways. -/
theorem same {γ : Type} (l : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ x ∈ l.support, Rel (f x) (g x)) :
    Match Rel (l.map f) (l.map g) := by
  refine ⟨l.map fun x => (f x, g x), by rw [PMF.map_comp]; rfl, by rw [PMF.map_comp]; rfl, fun c hc => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  exact h x hx

theorem refl {R : α → α → Prop} (p : PMF α) (h : ∀ a ∈ p.support, R a a) : Match R p p := by
  have := same (Rel := R) p (f := id) (g := id) h
  rwa [PMF.map_id] at this

theorem bind {f : α → PMF α'} {g : β → PMF β'} {R₂ : α' → β' → Prop} (m : Match Rel p q)
    (h : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b → Match R₂ (f a) (g b)) : Match R₂ (p.bind f) (q.bind g) := by
  obtain ⟨μ, e1, e2, hs⟩ := m.supp
  have h' : ∀ c : α × β, c ∈ μ.support → Match R₂ (f c.1) (g c.2) := fun c hc =>
    h _ (hs c hc).2.1 _ (hs c hc).2.2 (hs c hc).1
  let κ : α × β → PMF (α' × β') := fun c =>
    if hc : c ∈ μ.support then (h' c hc).choose else (f c.1).bind fun x => (g c.2).map (x, ·)
  refine ⟨μ.bind κ, ?_, ?_, fun d hd => ?_⟩
  · rw [PMF.map_bind, ← e1, PMF.bind_map]
    refine bind_congr_support _ fun c hc => ?_
    simp only [κ, dif_pos hc]
    exact (h' c hc).choose_spec.1
  · rw [PMF.map_bind, ← e2, PMF.bind_map]
    refine bind_congr_support _ fun c hc => ?_
    simp only [κ, dif_pos hc]
    exact (h' c hc).choose_spec.2.1
  · obtain ⟨c, hc, hd⟩ := (PMF.mem_support_bind_iff _ _ _).1 hd
    simp only [κ, dif_pos hc] at hd
    exact (h' c hc).choose_spec.2.2 d hd

/-- One draw, then two matched parts. -/
theorem draw {γ : Type} (l : PMF γ) {f : γ → PMF α} {g : γ → PMF β} (h : ∀ x ∈ l.support, Match Rel (f x) (g x)) :
    Match Rel (l.bind f) (l.bind g) :=
  (refl (R := Eq) l fun _ _ => rfl).bind fun a ha _ _ e => e ▸ h a ha

theorem map {f : α → α'} {g : β → β'} {R₂ : α' → β' → Prop} (m : Match Rel p q)
    (h : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b → R₂ (f a) (g b)) : Match R₂ (p.map f) (q.map g) :=
  m.bind (f := fun a => PMF.pure (f a)) (g := fun b => PMF.pure (g b)) fun a ha b hb r => pure (h a ha b hb r)
end Match

/-! ## Runs -/
section Runs
variable {Q σ τ : Type} {R : Q → Type}

variable {Q' : Type} {R' : Q' → Type} {g : (y : Q) → σ → PMF (R y × σ)} {g' : (y : Q') → τ → PMF (R' y × τ)}
/-- Sequencing of two matched programs under two hosts. -/
theorem match_seq {α β α' β' : Type} {Rel : α × σ → α' × τ → Prop} {Rel₂ : β × σ → β' × τ → Prop} {p : Prog Q R α}
    {p' : Prog Q' R' α'} {f : α → Prog Q R β} {f' : α' → Prog Q' R' β'} {s : σ} {t : τ}
    (m : Match Rel (lawWith g p s) (lawWith g' p' t))
    (h : ∀ r ∈ (lawWith g p s).support, ∀ r' ∈ (lawWith g' p' t).support, Rel r r' →
      Match Rel₂ (lawWith g (f r.1) r.2) (lawWith g' (f' r'.1) r'.2)) :
    Match Rel₂ (lawWith g (p >>= f) s) (lawWith g' (p' >>= f') t) := by
  rw [lawWith_seq, lawWith_seq]; exact m.bind h
theorem match_ret {α α' : Type} {Rel : α × σ → α' × τ → Prop} {a : α} {a' : α'} {s : σ} {t : τ} (r : Rel (a, s) (a', t)) :
    Match Rel (lawWith g (pure a) s) (lawWith g' (pure a') t) := Match.pure r
theorem match_sample {γ β β' : Type} {Rel : β × σ → β' × τ → Prop} (l : PMF γ) {f : γ → Prog Q R β}
    {f' : γ → Prog Q' R' β'} {s : σ} {t : τ} (h : ∀ x ∈ l.support, Match Rel (lawWith g (f x) s) (lawWith g' (f' x) t)) :
    Match Rel (lawWith g (sample l >>= f) s) (lawWith g' (sample l >>= f') t) := Match.draw l h
end Runs
end Nunatak.Engine.Links
