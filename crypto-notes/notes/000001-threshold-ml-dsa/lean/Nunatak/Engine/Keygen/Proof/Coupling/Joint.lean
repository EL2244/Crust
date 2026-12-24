import Common.Tools.OracleTable
/-! # Exact couplings, and couplings that read the end of the run

`Joint Rel p p'` says that some joint distribution has the marginals `p` and `p'` and lies in `Rel`. Two runs of programs
under two hosts are coupled call by call (`Until`) until the first host reaches a state that a property `D` marks and that
stays marked. A coupling may also be chosen for each value of a quantity that only the end of the run fixes
(`mean_le_of_each`): the chances are summed over those values. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Function Common
open scoped ENNReal
variable {α β α' β' γ σ τ Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-- Some joint distribution with the marginals `p` and `p'` lies in `Rel`. -/
def Joint (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∃ μ : PMF (α × β), μ.map Prod.fst = p ∧ μ.map Prod.snd = p' ∧ ∀ c ∈ μ.support, Rel c.1 c.2

namespace Joint
variable {Rel Rel' : α → β → Prop} {p : PMF α} {p' : PMF β}

theorem pure {a : α} {b : β} (h : Rel a b) : Joint Rel (PMF.pure a) (PMF.pure b) :=
  ⟨PMF.pure (a, b), PMF.pure_map _ _, PMF.pure_map _ _, fun c hc => by
    rw [PMF.mem_support_pure_iff] at hc; subst hc; exact h⟩

theorem mono_support (j : Joint Rel p p') (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, Rel a b → Rel' a b) :
    Joint Rel' p p' := by
  obtain ⟨μ, h1, h2, hs⟩ := j
  refine ⟨μ, h1, h2, fun c hc => h _ ?_ _ ?_ (hs c hc)⟩
  · rw [← h1, PMF.mem_support_map_iff]; exact ⟨c, hc, rfl⟩
  · rw [← h2, PMF.mem_support_map_iff]; exact ⟨c, hc, rfl⟩

theorem mono (j : Joint Rel p p') (h : ∀ a b, Rel a b → Rel' a b) : Joint Rel' p p' :=
  j.mono_support fun a _ b _ => h a b

theorem symm (j : Joint Rel p p') : Joint (fun b a => Rel a b) p' p := by
  obtain ⟨μ, h1, h2, hs⟩ := j
  refine ⟨μ.map Prod.swap, ?_, ?_, fun c hc => ?_⟩
  · rw [PMF.map_comp]; exact h2
  · rw [PMF.map_comp]; exact h1
  · obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc; exact hs d hd

/-- Independent draws. -/
theorem indep (p : PMF α) (p' : PMF β) (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, Rel a b) : Joint Rel p p' := by
  refine ⟨p.bind fun a => p'.map (a, ·), ?_, ?_, fun c hc => ?_⟩
  · rw [PMF.map_bind]; simp only [PMF.map_comp]
    exact (congrArg p.bind (funext fun a => PMF.map_const p' a)).trans (PMF.bind_pure p)
  · rw [PMF.map_bind]; simp only [PMF.map_comp]
    exact (congrArg p.bind (funext fun a => PMF.map_id p')).trans (PMF.bind_const _ _)
  · obtain ⟨a, ha, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact h a ha b hb

/-- Two images of one draw. -/
theorem of_map (ν : PMF γ) (f : γ → α) (g : γ → β) (h : ∀ x ∈ ν.support, Rel (f x) (g x)) :
    Joint Rel (ν.map f) (ν.map g) := by
  refine ⟨ν.map fun x => (f x, g x), ?_, ?_, fun c hc => ?_⟩
  · rw [PMF.map_comp]; rfl
  · rw [PMF.map_comp]; rfl
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc; exact h x hx

theorem refl (p : PMF α) {Rel : α → α → Prop} (h : ∀ a ∈ p.support, Rel a a) : Joint Rel p p := by
  simpa [PMF.map_id] using of_map (Rel := Rel) p id id h

theorem map {f : α → α'} {g : β → β'} {Rel : α' → β' → Prop} (j : Joint (fun a b => Rel (f a) (g b)) p p') :
    Joint Rel (p.map f) (p'.map g) := by
  obtain ⟨μ, rfl, rfl, hs⟩ := j
  rw [PMF.map_comp, PMF.map_comp]
  exact of_map μ _ _ hs

theorem bind {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ : α' → β' → Prop} (j : Joint Rel p p')
    (h : ∀ a b, Rel a b → Joint Rel₂ (f a) (f' b)) : Joint Rel₂ (p.bind f) (p'.bind f') := by
  obtain ⟨μ, h1, h2, hs⟩ := j
  have hc : ∀ c : α × β, ∃ ν : PMF (α' × β'), ν.map Prod.fst = f c.1 ∧ ν.map Prod.snd = f' c.2 ∧
      (Rel c.1 c.2 → ∀ d ∈ ν.support, Rel₂ d.1 d.2) := fun c => by
    by_cases r : Rel c.1 c.2
    · obtain ⟨ν, e1, e2, e3⟩ := h _ _ r; exact ⟨ν, e1, e2, fun _ => e3⟩
    · obtain ⟨ν, e1, e2, -⟩ := indep (Rel := fun _ _ => True) (f c.1) (f' c.2) fun _ _ _ _ => trivial
      exact ⟨ν, e1, e2, fun r' => absurd r' r⟩
  choose ν e1 e2 e3 using hc
  refine ⟨μ.bind ν, ?_, ?_, fun d hd => ?_⟩
  · rw [PMF.map_bind, ← h1, PMF.bind_map]; exact congrArg μ.bind (funext e1)
  · rw [PMF.map_bind, ← h2, PMF.bind_map]; exact congrArg μ.bind (funext e2)
  · obtain ⟨c, hc, hd⟩ := (PMF.mem_support_bind_iff _ _ _).1 hd
    exact e3 c (hs c hc) d hd

/-- A draw on the left alone. -/
theorem bind_left {f : α → PMF α'} {Rel₂ : α' → β → Prop} (h : ∀ a ∈ p.support, Joint Rel₂ (f a) p') :
    Joint Rel₂ (p.bind f) p' := by
  have := (indep (Rel := fun a (_ : Unit) => a ∈ p.support) p (PMF.pure ()) fun a ha _ _ => ha).bind
    (f := f) (f' := fun _ => p') (Rel₂ := Rel₂) fun a _ ha => h a ha
  rwa [PMF.pure_bind] at this

/-- A draw on the right alone. -/
theorem bind_right {f : β → PMF β'} {Rel₂ : α → β' → Prop} (h : ∀ b ∈ p'.support, Joint Rel₂ p (f b)) :
    Joint Rel₂ p (p'.bind f) :=
  (bind_left (Rel₂ := fun b a => Rel₂ a b) fun b hb => (h b hb).symm).symm

theorem mean_le (j : Joint Rel p p') {F : α → ℝ≥0∞} {F' : β → ℝ≥0∞} (h : ∀ a b, Rel a b → F a ≤ F' b) :
    mean p F ≤ mean p' F' := by
  obtain ⟨μ, rfl, rfl, hs⟩ := j
  rw [mean_map, mean_map]
  exact mean_mono μ fun c hc => h _ _ (hs c hc)

theorem of_eq {p p' : PMF α} (e : p = p') {Rel : α → α → Prop} (h : ∀ a ∈ p.support, Rel a a) : Joint Rel p p' :=
  e ▸ refl p h
end Joint

/-! ## Two runs, coupled until a marked state -/

/-- A property of states that every answer of the host keeps. -/
def Sticky (h : (x : Q) → σ → PMF (R x × σ)) (D : σ → Prop) : Prop := ∀ x s, D s → ∀ r ∈ (h x s).support, D r.2

/-- The runs of `p` under `h` from `s` and of `p'` under `h'` from `t` have a coupling in which the first ends in a state that
`D` marks or the two ends meet `Rel`. -/
def Until (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → τ → PMF (R' x × τ)) (D : σ → Prop)
    (Rel : α × σ → β × τ → Prop) (p : Prog Q R α) (s : σ) (p' : Prog Q' R' β) (t : τ) : Prop :=
  Joint (fun r r' => D r.2 ∨ Rel r r') (lawWith h p s) (lawWith h' p' t)

namespace Until
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)} {D : σ → Prop}
  {Rel Rel' : α × σ → β × τ → Prop} {p : Prog Q R α} {p' : Prog Q' R' β} {s : σ} {t : τ}

theorem dead (hD : Sticky h D) (hs : D s) : Until h h' D Rel p s p' t :=
  Joint.indep _ _ fun r hr _ _ => Or.inl (lawWith_inv hD p hs r hr)

theorem pure {a : α} {b : β} (r : Rel (a, s) (b, t)) : Until h h' D Rel (pure a) s (pure b) t :=
  Joint.pure (Or.inr r)

theorem mono (u : Until h h' D Rel p s p' t) (i : ∀ r r', ¬ D r.2 → Rel r r' → Rel' r r') :
    Until h h' D Rel' p s p' t :=
  Joint.mono u fun r r' e => by
    by_cases d : D r.2
    · exact Or.inl d
    · exact Or.inr (i r r' d (e.resolve_left d))

/-- The relation may read what the supports of both runs give. -/
theorem mono_support (u : Until h h' D Rel p s p' t)
    (i : ∀ r ∈ (lawWith h p s).support, ∀ r' ∈ (lawWith h' p' t).support, ¬ D r.2 → Rel r r' → Rel' r r') :
    Until h h' D Rel' p s p' t :=
  Joint.mono_support u fun r hr r' hr' e => by
    by_cases d : D r.2
    · exact Or.inl d
    · exact Or.inr (i r hr r' hr' d (e.resolve_left d))

theorem bind (hD : Sticky h D) {f : α → Prog Q R α'} {f' : β → Prog Q' R' β'} {Rel₂ : α' × σ → β' × τ → Prop}
    (u : Until h h' D Rel p s p' t) (k : ∀ r r', ¬ D r.2 → Rel r r' → Until h h' D Rel₂ (f r.1) r.2 (f' r'.1) r'.2) :
    Until h h' D Rel₂ (p >>= f) s (p' >>= f') t := by
  unfold Until; rw [lawWith_seq, lawWith_seq]
  refine Joint.bind u fun r r' e => ?_
  by_cases d : D r.2
  · exact dead hD d
  · exact k r r' d (e.resolve_left d)

/-- A program on the left alone. -/
theorem bind_left (hD : Sticky h D) {f : α → Prog Q R α'} {Rel₂ : α' × σ → β × τ → Prop}
    (k : ∀ r ∈ (lawWith h p s).support, ¬ D r.2 → Until h h' D Rel₂ (f r.1) r.2 p' t) :
    Until h h' D Rel₂ (p >>= f) s p' t := by
  unfold Until; rw [lawWith_seq]
  refine Joint.bind_left fun r hr => ?_
  by_cases d : D r.2
  · exact dead hD d
  · exact k r hr d

/-- A program on the right alone. -/
theorem bind_right {f : β → Prog Q' R' β'} {Rel₂ : α × σ → β' × τ → Prop}
    (k : ∀ r ∈ (lawWith h' p' t).support, Until h h' D Rel₂ p s (f r.1) r.2) :
    Until h h' D Rel₂ p s (p' >>= f) t := by
  unfold Until; rw [lawWith_seq]
  exact Joint.bind_right k

theorem map {f : α → α'} {g : β → β'} {Rel₂ : α' × σ → β' × τ → Prop}
    (u : Until h h' D (fun r r' => Rel₂ (f r.1, r.2) (g r'.1, r'.2)) p s p' t) :
    Until h h' D Rel₂ (f <$> p) s (g <$> p') t := by
  unfold Until; rw [lawWith_map, lawWith_map]; exact Joint.map u

theorem call {x : Q} {x' : Q'} {Rel : R x × σ → R' x' × τ → Prop}
    (j : Joint (fun r r' => D r.2 ∨ Rel r r') (h x s) (h' x' t)) : Until h h' D Rel (call x) s (call x') t := by
  unfold Until; rwa [lawWith_call, lawWith_call]

theorem sample {l : PMF α} {l' : PMF β} (j : Joint (fun a b => Rel (a, s) (b, t)) l l') :
    Until h h' D Rel (sample l) s (sample l') t := by
  unfold Until; rw [lawWith_sample, lawWith_sample]; exact Joint.map (j.mono fun _ _ r => Or.inr r)

theorem of_law {q : Prog Q R α} {q' : Prog Q' R' β} (u : Until h h' D Rel q s q' t) (e : lawWith h p s = lawWith h q s)
    (e' : lawWith h' p' t = lawWith h' q' t) : Until h h' D Rel p s p' t := by
  unfold Until; rw [e, e']; exact u
end Until

/-- **One program under two hosts.** If the hosts answer each call alike and keep a relation of their states, until the first
reaches a marked state, then so does a whole run. -/
theorem Until.run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {D : σ → Prop} (hD : Sticky h D)
    {Inv : σ → τ → Prop}
    (hh : ∀ x s t, ¬ D s → Inv s t → Joint (fun r r' => D r.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2)) (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Until h h' D (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) p s p t := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => exact Until.pure ⟨rfl, hs⟩
  | hs β l k ih =>
    refine Until.bind hD (Rel := fun r r' => r.1 = r'.1 ∧ r.2 = s ∧ r'.2 = t)
      (Until.sample (Joint.refl l fun _ _ => ⟨rfl, rfl, rfl⟩)) fun r r' _ e => ?_
    obtain ⟨e1, e2, e3⟩ := e
    rw [← e1, e2, e3]; exact ih r.1 hs
  | hc x k ih =>
    by_cases d : D s
    · exact Until.dead hD d
    refine Until.bind hD (Until.call (hh x s t d hs)) fun r r' _ e => ?_
    rw [← e.1]; exact ih r.1 e.2

/-! ## A coupling for each value of a quantity read at the end -/

theorem mean_eq_tsum_ind {C : Type} (μ : PMF α) (ctx : α → C) (F : α → ℝ≥0∞) :
    mean μ F = ∑' c, mean μ fun a => ind (ctx a = c) * F a := by
  unfold mean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (ctx a) fun c hc => by simp [ind_neg (Ne.symm hc)]]
  simp

/-- If for each value `c` the part of a mean where `ctx` is `c` lies below the part of another where `ctx'` is `c`, the first
mean lies below the second. -/
theorem mean_le_of_each {C : Type} (μ : PMF α) (ν : PMF β) (ctx : α → C) (ctx' : β → C) (F : α → ℝ≥0∞)
    (F' : β → ℝ≥0∞) (h : ∀ c, mean μ (fun a => ind (ctx a = c) * F a) ≤ mean ν fun b => ind (ctx' b = c) * F' b) :
    mean μ F ≤ mean ν F' := by
  rw [mean_eq_tsum_ind μ ctx, mean_eq_tsum_ind ν ctx']
  exact ENNReal.tsum_le_tsum h

end Nunatak.Engine.Keygen.Couple
