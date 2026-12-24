import Rime.Witness.Live.Spec
noncomputable section
namespace Rime.Live
open Classical Function Shared.Games Common
variable {I Q Z α β : Type} {R : Q → Type} {V : Z → Type}
theorem fixed_bind (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem mem_bind {g : (z : Z) → V z} {p : Prog Z V α} {f : α → Prog Z V β} {a b} (h : a ∈ (fixed g p).support)
    (h' : b ∈ (fixed g (f a)).support) : b ∈ (fixed g (p >>= f)).support := by
  rw [fixed_bind]; exact (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem mem_pure (g : (z : Z) → V z) (a : α) : a ∈ (fixed g (pure a : Prog Z V α)).support :=
  (PMF.mem_support_pure_iff ..).2 rfl
theorem mem_map {g : (z : Z) → V z} {p : Prog Z V α} (f : α → β) {a} (h : a ∈ (fixed g p).support) :
    f a ∈ (fixed g (f <$> p)).support := mem_bind (f := fun a => pure (f a)) h (mem_pure g _)
def onGame (g : (z : Z) → V z) : (z : Empty ⊕ Z) → Two Nothing V z | .inl _ => () | .inr z => g z
theorem fixed_lower (g : (z : Z) → V z) (p : Prog Z V α) : fixed (onGame g) (Hop.lower p) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem mem_keeps (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (hg : ∀ z, g z ∈ (ν z).support)
    (p : Prog (Empty ⊕ Z) (Two Nothing V) α) (a : α) (h : a ∈ (fixed (onGame g) p).support)
    (T : (z : Z) → Option (V z)) (hT : ∀ z v, T z = some v → v = g z) :
    ∃ T', (a, T') ∈ (fixed (fun _ => ()) (p.serve (keeps ν) T)).support := by
  induction p generalizing T with
  | ret b => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨T, mem_pure _ _⟩
  | draw q k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨T', h'⟩ := ih b h T hT
    exact ⟨T', (PMF.mem_support_bind_iff ..).2 ⟨b, hb, h'⟩⟩
  | ask z k ih =>
    rcases z with z | z
    · exact z.elim
    cases e : T z with
    | some v =>
      obtain rfl := hT z v e
      obtain ⟨T', h'⟩ := ih _ h T hT
      refine ⟨T', mem_bind (p := keeps ν (.inr z) T) (a := (g z, T)) ?_ h'⟩
      simp only [keeps, e]; exact mem_pure _ _
    | none =>
      obtain ⟨T', h'⟩ := ih _ h (update T z (some (g z))) fun z' v e => by
        by_cases c : z' = z
        · subst c; rw [update_self] at e; exact (Option.some.inj e).symm
        · rw [update_of_ne c] at e; exact hT _ _ e
      refine ⟨T', mem_bind (p := keeps ν (.inr z) T) (a := (g z, update T z (some (g z)))) ?_ h'⟩
      simp only [keeps, e]
      exact mem_map (fun v => (v, update T z (some v))) ((PMF.mem_support_bind_iff ..).2 ⟨g z, hg z, mem_pure _ _⟩)
theorem mem_aside (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (hg : ∀ z, g z ∈ (ν z).support)
    (p : Prog (Empty ⊕ Z) (Two Nothing V) α) (a : α) (h : a ∈ (fixed (onGame g) p).support) :
    a ∈ (fixed (fun _ => ()) (aside ν p)).support := by
  obtain ⟨T', h'⟩ := mem_keeps ν g hg p a h (fun _ => none) fun _ _ e => nomatch e
  exact mem_map Prod.fst h'
inductive Goes {σ : Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) : σ → Play R → σ → Prop
  | nil (s) : Goes g h s [] s
  | cons {s s' s'' x r l} : (r, s') ∈ (fixed g (h x s)).support → Goes g h s' l s'' → Goes g h s (⟨x, r⟩ :: l) s''
theorem Goes.append {σ : Type} {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)} {s s' s'' l l'}
    (a : Goes g h s l s') (b : Goes g h s' l' s'') : Goes g h s (l ++ l') s'' := by
  induction a with
  | nil => exact b
  | cons m _ ih => exact .cons m (ih b)
theorem Goes.mem {σ : Type} {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)} {s s' l} (a : Goes g h s l s') :
    (l, s') ∈ (fixed g ((script l).serve h s)).support := by
  have key : ∀ (p : Prog Q R (Play R)) (f : Play R → Play R) s, (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    intro p f s
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih =>
      show (h x s >>= fun r => (f <$> k r.1).serve h r.2) = _ <$> (h x s >>= fun r => (k r.1).serve h r.2)
      simp only [ih]
      generalize h x s = q
      induction q with
      | ret a => rfl
      | draw q k ih => exact congrArg _ (funext ih)
      | ask x k ih => exact congrArg _ (funext ih)
  induction a with
  | nil => exact mem_pure _ _
  | @cons s s₁ s₂ x r l m _ ih =>
    refine mem_bind (p := h x s) m ?_
    show _ ∈ (fixed g (((⟨x, r⟩ :: ·) <$> script l).serve h s₁)).support
    rw [key]; exact mem_map (fun r' : Play R × σ => ((⟨x, r⟩ :: r'.1 : Play R), r'.2)) ih
theorem plays_of (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {y s l}
    (h₀ : y ∈ (fixed (onGame g) (Γ.first ())).support) (h : Goes (onGame g) Γ.host y.2 l s) : Plays Γ l :=
  mem_aside Γ.ν g hg _ _ (mem_bind h₀ (mem_map Prod.fst h.mem))
theorem wins_of (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {y s l} (a : α)
    (h₀ : y ∈ (fixed (onGame g) (Γ.first ())).support) (h : Goes (onGame g) Γ.host y.2 l s)
    (h₁ : true ∈ (fixed (onGame g) (Γ.last a s)).support) : ∃ A, 0 < Γ.chance A := by
  have key : ∀ (p : Prog Q R (Play R)) s, ((fun _ => a) <$> p).serve Γ.host s = (fun r => (a, r.2)) <$> p.serve Γ.host s := by
    intro p s
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih =>
      show (Γ.host x s >>= fun r => ((fun _ => a) <$> k r.1).serve Γ.host r.2) = _ <$> (Γ.host x s >>= fun r => (k r.1).serve Γ.host r.2)
      simp only [ih]
      generalize Γ.host x s = q
      induction q with
      | ret a => rfl
      | draw q k ih => exact congrArg _ (funext ih)
      | ask x k ih => exact congrArg _ (funext ih)
  refine ⟨fun _ => (fun _ => a) <$> script l, ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)⟩
  refine mem_aside Γ.ν g hg _ _ (mem_bind h₀ (mem_bind (a := (a, s)) ?_ h₁))
  rw [key]; exact mem_map (fun r : Play R × Γ.σ => (a, r.2)) h.mem
end Rime.Live
