import Common.Tools.OracleTable
import Common.Tools.Calls
import Common.OracleGames.Proof.Law
/-! # General steps on programs

Values that a program reads once may be drawn as they are read or all at the start. Tables may be read through a map. Counts
follow a host's state. -/
noncomputable section
namespace Fips204.Derived.Hops
open Common Function Classical
open scoped ENNReal
variable {Q Q' ι α β γ σ : Type} {A : Q → Type} {A' : Q' → Type}

theorem seq_assoc (p : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    (p >>= f) >>= g = p >>= fun a => f a >>= g := Prog.bind_assoc p f g
theorem map_seq (f : β → γ) (p : Prog Q A α) (k : α → Prog Q A β) : f <$> (p >>= k) = p >>= fun a => f <$> k a :=
  seq_assoc p k _
theorem seq_map (f : α → β) (p : Prog Q A α) (k : β → Prog Q A γ) : (f <$> p) >>= k = p >>= fun a => k (f a) :=
  seq_assoc p _ k
theorem map_twice (f : α → β) (g : β → γ) (p : Prog Q A α) : g <$> (f <$> p) = (fun a => g (f a)) <$> p := seq_assoc p _ _

/-! ## Steps that read the results of a program -/

theorem leaves_map {P : β → Prop} (p : Prog Q A α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind {P : β → Prop} (p : Prog Q A α) {f : α → Prog Q A β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem _root_.Common.Leaves.imp' {P P' : α → Prop} {p : Prog Q A α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun x => ih x (hp x)
  | ask x k ih => exact fun x => ih x (hp x)
theorem _root_.Common.Leaves.bind' {P : α → Prop} {P' : β → Prop} {p : Prog Q A α} {f : α → Prog Q A β} (hp : Leaves P p)
    (h : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun x => ih x (hp x)
  | ask x k ih => exact fun x => ih x (hp x)
theorem same_leaves {P : α → Prop} {p : Prog Q A α} (hp : Leaves P p) {f f' : α → Prog Q A β}
    (e : ∀ a, P a → (f a).Same (f' a)) : (p >>= f).Same (p >>= f') := fun σ h s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (lawWith_leaves hp s r hr) σ h r.2
theorem calls_leaves {o : Q → Bool} {P : α → Prop} {p : Prog Q A α} {a c : ℕ} (hp : p.Calls o a) (hl : Leaves P p)
    {k : α → Prog Q A β} (hk : ∀ x, P x → (k x).Calls o c) : (p >>= k).Calls o (a + c) := by
  induction p generalizing a with
  | ret x => exact (hk x hl).mono (by omega)
  | draw l f ih => exact fun x => ih x (hp x) (hl x)
  | ask y f ih => exact ⟨hp.1.trans (by omega), fun r => (ih r (hp.2 r) (hl r)).mono (by have := hp.1; omega)⟩
/-- A count that the host's state pays for. -/
theorem calls_serve {o : Q' → Bool} {h : (x : Q) → σ → Prog Q' A' (A x × σ)} (φ : σ → ℕ)
    (hh : ∀ x s, ∃ w ≤ φ s, (h x s).Calls o w ∧ Leaves (fun r => w + φ r.2 ≤ φ s) (h x s)) {k : α × σ → Prog Q' A' β} {c : ℕ}
    (hk : ∀ r, (k r).Calls o c) (p : Prog Q A α) (s : σ) : (p.serve h s >>= k).Calls o (φ s + c) := by
  induction p generalizing s with
  | ret a => exact (hk _).mono (by omega)
  | draw l f ih => exact fun x => ih x s
  | ask x f ih =>
    obtain ⟨w, hw, h1, h2⟩ := hh x s
    show (((h x s) >>= fun r => (f r.1).serve h r.2) >>= k).Calls o _
    rw [bind_assoc]
    exact (calls_leaves (c := φ s - w + c) h1 h2 fun r hr => (ih r.1 r.2).mono (by omega)).mono (by omega)
/-- Two hosts that differ only once the state has counted N messages. -/
theorem serve_cap {o : Q → Bool} {h h' : (x : Q) → σ → Prog Q' A' (A x × σ)} (count : σ → ℕ) {N : ℕ}
    (e : ∀ x s, o x = true ∨ count s < N → (h x s).Same (h' x s))
    (step : ∀ x s, Leaves (fun r => count r.2 ≤ count s + (!o x).toNat) (h' x s)) {p : Prog Q A α} {m : ℕ}
    (hp : Law.Calls (!o ·) p m) {s : σ} (hs : count s + m ≤ N) : (p.serve h s).Same (p.serve h' s) := by
  induction p generalizing m s with
  | ret a => exact .refl _
  | draw l k ih => exact Prog.Same.sample_right l fun x hx => ih x (hp x hx) hs
  | ask x k ih =>
    have h1 : (!o x).toNat ≤ m := hp.1
    refine (Prog.Same.left (e x s ?_) _).trans
      (same_leaves (step x s) fun r hr => ih r.1 (m := m - (!o x).toNat) (hp.2 r.1) (by omega))
    cases ho : o x
    · rw [ho] at h1; exact .inr (by simp at h1; omega)
    · exact .inl rfl

/-! ## A part of a uniform value may be drawn again -/

theorem unif_lens [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ] (get : α → γ) (put : α → γ → α)
    (h1 : ∀ a k, get (put a k) = k) (h2 : ∀ a k, put (put a k) (get a) = a) (F : α → ℝ≥0∞) :
    mean (unif α) F = mean (unif α) fun a => mean (unif γ) fun k => F (put a k) := by
  have inv : Involutive fun x : α × γ => (put x.1 x.2, get x.1) := fun x => by simp only [h1, h2]
  have := mean_unif_equiv inv.toPerm fun x => F x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa using this.symm

/-! ## Values that are read once -/

/-- The program reads each place of S at most once, and no other place. -/
def Once : Prog (Q ⊕ ι) (Two A fun _ => β) α → Set ι → Prop
  | .ret _, _ => True
  | .draw _ k, S => ∀ x, Once (k x) S
  | .ask (.inl _) k, S => ∀ r, Once (k r) S
  | .ask (.inr i) k, S => i ∈ S ∧ ∀ r, Once (k r) (S \ {i})
/-- Each read of a place is a new draw. -/
def fresh (μ : PMF β) : (x : Q ⊕ ι) → Prog Q A (Two A (fun _ => β) x) | .inl y => call y | .inr _ => sample μ
/-- Places hold the values v. -/
def fill (v : ι → β) : (x : Q ⊕ ι) → Prog Q A (Two A (fun _ => β) x) | .inl y => call y | .inr i => pure (v i)
namespace Once
variable {p : Prog (Q ⊕ ι) (Two A fun _ => β) α} {S T : Set ι}
theorem mono (h : Once p S) (hS : S ⊆ T) : Once p T := by
  induction p generalizing S T with
  | ret a => trivial
  | draw l k ih => exact fun x => ih x (h x) hS
  | ask x k ih =>
    cases x with
    | inl y => exact fun r => ih r (h r) hS
    | inr i => exact ⟨hS h.1, fun r => ih r (h.2 r) (Set.sdiff_subset_sdiff_left hS)⟩
theorem bind {k : α → Prog (Q ⊕ ι) (Two A fun _ => β) γ} (h : Once p S) (hS : S ⊆ T)
    (hk : Leaves (fun a => Once (k a) (T \ S)) p) : Once (p >>= k) T := by
  induction p generalizing S T with
  | ret a => exact mono hk Set.sdiff_subset
  | draw l f ih => exact fun x => ih x (h x) hS (hk x)
  | ask x f ih =>
    cases x with
    | inl y => exact fun r => ih r (h r) hS (hk r)
    | inr i =>
      have e : (T \ {i}) \ (S \ {i}) = T \ S := by
        ext j; have := h.1; simp only [Set.mem_sdiff, Set.mem_singleton_iff]; constructor
        · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, fun d => c ⟨d, b⟩⟩
        · rintro ⟨a, b⟩; exact ⟨⟨a, fun d => b (d ▸ this)⟩, fun c => b c.1⟩
      exact ⟨hS h.1, fun r => ih r (h.2 r) (Set.sdiff_subset_sdiff_left hS) (e ▸ hk r)⟩
theorem seq {k : α → Prog (Q ⊕ ι) (Two A fun _ => β) γ} (h : Once p S) (hS : S ⊆ T) (hk : ∀ a, Once (k a) (T \ S)) :
    Once (p >>= k) T := by
  refine bind h hS ?_
  clear h
  induction p with
  | ret a => exact hk a
  | draw l f ih => exact ih
  | ask x f ih => exact ih
theorem free {k : α → Prog (Q ⊕ ι) (Two A fun _ => β) γ} (h : Once p ∅) (hk : ∀ a, Once (k a) T) : Once (p >>= k) T :=
  seq h (Set.empty_subset _) fun a => by simpa using hk a
theorem map (h : Once p S) (f : α → γ) : Once (f <$> p) S := seq h subset_rfl fun _ => trivial
theorem serve {h : (x : Q') → σ → Prog (Q ⊕ ι) (Two A fun _ => β) (A' x × σ)} (U : σ → Set ι)
    (hh : ∀ x s, ∃ S ⊆ U s, Once (h x s) S ∧ Leaves (fun r => U r.2 ⊆ U s \ S) (h x s))
    {k : α × σ → Prog (Q ⊕ ι) (Two A fun _ => β) γ} (hk : ∀ r, Once (k r) ∅) (p : Prog Q' A' α) (s : σ) :
    Once (p.serve h s >>= k) (U s) := by
  induction p generalizing s with
  | ret a => exact mono (hk _) (Set.empty_subset _)
  | draw l f ih => exact fun x => ih x s
  | ask x f ih =>
    obtain ⟨S, h0, h1, h2⟩ := hh x s
    show Once (((h x s) >>= fun r => (f r.1).serve h r.2) >>= k) _
    rw [bind_assoc]
    refine bind h1 h0 ?_
    generalize h x s = u at h2
    induction u with
    | ret a => exact mono (ih a.1 a.2) h2
    | draw l g ih' => exact fun y => ih' y (h2 y)
    | ask y g ih' => exact fun y => ih' y (h2 y)
theorem fill_congr (h : Once p S) {v v' : ι → β} (e : ∀ i ∈ S, v i = v' i) : p.via (fill v) = p.via (fill v') := by
  induction p generalizing S with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun x => ih x (h x) e)
  | ask x k ih =>
    cases x with
    | inl y => exact congrArg (Prog.ask y) (funext fun r => ih r (h r) e)
    | inr i =>
      show (k (v i)).via _ = (k (v' i)).via _
      rw [e i h.1]; exact ih _ (h.2 _) fun j hj => e j hj.1
/-- **Early draws.** -/
theorem early [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (h : Once p S) :
    (p.via (fresh (unif β))).Same (sample (unif (ι → β)) >>= fun v => p.via (fill v)) := by
  induction p generalizing S with
  | ret a => exact (Prog.Same.sample_const _ _).symm
  | draw l k ih => exact (Prog.Same.sample_right l fun x _ => ih x (h x)).trans (Prog.Same.sample_swap l _ fun x v => (k x).via (fill v))
  | ask x k ih =>
    cases x with
    | inl y => exact (Prog.Same.call_right y fun r => ih r (h r)).trans (Prog.Same.sample_comm _ (call y) fun v r => (k r).via (fill v)).symm
    | inr i =>
      refine (Prog.Same.sample_right (unif β) fun r _ => ih r (h.2 r)).trans fun τ g t => ext_mean fun F => ?_
      simp only [mean_lawWith_sample_seq]
      rw [unif_lens (α := ι → β) (· i) (fun v r => update v i r) (by simp) (by simp) (fun v => mean (lawWith g _ t) F), mean_comm]
      refine congrArg _ (funext fun v => congrArg _ (funext fun (r : β) => ?_))
      have e : (Prog.ask (Sum.inr i) k).via (fill (update v i r)) = (k r).via (fill (update v i r)) :=
        congrArg (fun x : β => (k x).via (fill (update v i r))) (update_self i r v)
      rw [e, fill_congr (h.2 r) (v := v) (v' := update v i r) fun j hj => (update_of_ne hj.2 ..).symm]
end Once

/-! ## A table read through a map -/

theorem lazy_route {Z Z' Y : Type} (μ : PMF Y) (pre : Z → Option Y) {e : Z → Z'} (he : Injective e)
    (p : Prog Z (fun _ => Y) α) {T : Z → Option Y} {T' : Z' → Option Y} (h : ∀ z, T z = (pre z).or (T' (e z))) :
    lazy (fun _ => μ) (p.via fun z => (pre z).elim (call (e z)) pure) T' = lazy (fun _ => μ) p T := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun x => ih x h)
  | ask z k ih =>
    have hz := h z
    show lazy _ (((pre z).elim (call (e z)) pure).bind fun r => (k r).via _) T' = _
    cases hp : pre z with
    | some v => exact (ih v h).trans (lazy_ask_some k (by simpa [hp] using hz)).symm
    | none =>
      rw [hp, Option.none_or] at hz
      show lazy _ (.ask (e z) fun r => (k r).via _) T' = _
      cases ht : T' (e z) with
      | some v => rw [lazy_ask_some _ ht, lazy_ask_some k (hz.trans ht)]; exact ih v h
      | none =>
        rw [lazy_ask_none _ ht, lazy_ask_none k (hz.trans ht)]
        refine congrArg _ (funext fun v => ih v fun y => ?_)
        by_cases hy : y = z
        · subst hy; rw [update_self, update_self, hp, Option.none_or]
        · rw [update_of_ne hy, update_of_ne (he.ne hy), h y]

end Fips204.Derived.Hops
