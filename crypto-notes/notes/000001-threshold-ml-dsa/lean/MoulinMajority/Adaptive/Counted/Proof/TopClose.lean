import MoulinMajority.Counted.Proof.Forgery.Close
import MoulinMajority.Counted.Proof.Forgery.Ways
import MoulinMajority.Counted.Proof.Programs.LawValue
/-! # From the certificate of a chain of layers to the cost of one reduction

The lemmas hold for any type of calls. The port U carries the moves alone, and a separate code answers the queries. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Counted.Join
open Classical Function Common Cost Cost.Val Cost.Circuit MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Counted.Forgery.Close (keep run_keep seen)
open scoped ENNReal
variable {Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {E : Library} {δ : ℝ≥0∞} {M M' : Reduction}
  {o : Q → Bool} {U : Port Q R} {L : Layer Unit R α I' R' α'} {rα : Rep α} {rI' : Rep I'} {rα' : Rep α'} {f start out next : ℕ}

/-- The certificate of a chain under the port U, with one fee f for all moves. -/
def Top (E : Library) (δ : ℝ≥0∞) (M : Reduction) (o : Q → Bool) (U : Port Q R) (L : Layer Unit R α I' R' α')
    (J : Port (Q' ⊕ L.Z) (Two R' L.V)) (S : ℕ → Rep L.σ) (rα : Rep α) (rI' : Rep I') (rα' : Rep α') (f start out next : ℕ) : Prop :=
  (∀ x u, U.call x u → ¬ o x) ∧ Cert' E δ M o L { U with fee := fun _ => f } J S any rα rI' rα' start (fun _ => out) fun _ => next
theorem Top.void {J S} (C : Top E δ M o U L J S rα rI' rα' f start out next) : Top E δ M o U L J S rα never rα' f start out next :=
  ⟨C.1, C.2.void _⟩
theorem Top.more {J S f' start' out'} (C : Top E δ M o U L J S rα rI' rα' f start out next) (h : f ≤ f') (h' : start ≤ start') (h'' : out ≤ out') :
    Top E δ M o U L J S rα rI' rα' f' start' out' next := ⟨C.1, C.2.more (fee := fun _ => f') (fun _ => h) h' fun _ => h''⟩
theorem Top.below {L' : Layer I' R' α' I'' R'' α''} {W : Port Q' R'} {W' : Port Q'' R''} {o' e n e' n' m S S' rI'' rα'' start' out' next'}
    (C : Top E δ M o U L (ontoPort E W 64 e n) S rα rI' rα' f start out next)
    (C' : Cert' E δ M' o' L' W (ontoPort E W' m e' n') S' rI' rα' rI'' rα'' start' (fun _ => out') fun _ => next') (tag : Tagged W o') (ho : out' ≤ next) :
    Top E δ (Programs.below M M') o U (L.comp L') (ontoPort E W' m (Sum.elim e e') (joint n n')) (twice' S S') rα rI'' rα'' (f + 21)
      (start + start' + 12) (out + 12) next' :=
  ⟨C.1, (C.2.comp (C'.more (fee := W.fee) (out' := fun _ => next) (fun _ => le_rfl) le_rfl fun _ => ho) (fits_marker tag)
    fun x _ _ _ _ hx hc _ => absurd hx (C.1 x _ hc)).at join_onto⟩

/-- The layer L with its answers to queries replaced by ans. -/
@[reducible] def flat (L : Layer Unit R α I' R' α') (o : Q → Bool) (ans : L.σ → (z : Q) → Prog (Q' ⊕ L.Z) (Two R' L.V) (R z)) :
    Layer Unit R α I' R' α' := { L with host := fun z s => if o z then (·, s) <$> ans s z else L.host z s }
theorem flat_same {ans} (H : ∀ z s, o z → Programs.Twin (L.host z s) ((·, s) <$> ans s z)) (A : Unit → Prog Q R α) (i) :
    Quantum.Same (L.run A i) ((flat L o ans).run A i) := by
  have := twin_same L call (flat L o ans).host (fun z s => ?_) A i
  · simp only [Common.via_self] at this; exact this
  rw [show (call z).serve L.host s = L.host z s from Sim.bind_ret _]
  dsimp only
  split_ifs with h
  exacts [H z s h, .inl rfl]
/-- The reduction that keeps a view of its state for the code a, which answers queries. -/
def sealed (M : Reduction) (v a : Code) : Reduction :=
  ⟨.comp (keep v) (.comp (.pair (.num 0) .snd) M.first), .comp a toView', .comp (keep v) (.comp M.host toState), .comp M.last toState⟩
theorem size_sealed (M : Reduction) (v a : Code) : (sealed M v a).size ≤ M.size + 2 * v.size + a.size + 36 := by
  simp only [sealed, Counted.Forgery.Close.keep, Reduction.size, Code.size, Nat.size_zero]; omega

variable [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] [Inj Q']
  {e : L.Z → ℕ × Val} {n : (z : L.Z) → Val → L.V z} {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ} {good : Q → Prop}
  {ρ b b₀ b' m w d ι B T N : ℕ} {v a : Code} {view : Val → Val} {τ : Q → ℕ} {φ : Shape} {Φ : Val → ℕ}
/-- Good moves are calls of the port, of at most w bits, and their replies are codes of at most b bits. -/
def Meets (o : Q → Bool) (U : Port Q R) (good : Q → Prop) (w b : ℕ) : Prop := ∀ x, ¬ o x → good x →
  U.call x (.inl (code x)) ∧ (code x).size ≤ w ∧ ∀ r u, U.reply x r u → sized b r u
theorem bounded {ans} (C : Top E δ M o U L J S rα (fun i w => w = code i) (sized b') f start out 0) (hJ : Lands J (Port.low E R' ρ e n))
    (hU : Meets o U good w b) (hα : ∀ x, (code x).size ≤ B → rα x (code x)) (hb : 1 ≤ b₀ ∧ b₀ ≤ b)
    (hv : ∀ j s t, S j s t → ∃ i ≤ m, run E v t = pure (view t, i))
    (ha : ∀ j s t, S j s t → ∀ z, o z → Sim 0 (Port.low E R' ρ e n) (fun r (u : Val × ℕ) g => sized b₀ r u.1 ∧ u.2 + (code z).size + g + 6 ≤ τ z)
      (ans s z) (run E a (pair (code z) (view t)))) :
    Bounded E δ (sealed M v a) o good (fun x => (code x).size ≤ B) (flat L o ans) (Port.low E R' ρ e n) (seen view S) ι
      (start + m + 12 + ι) b b₀ τ (f + m + 13 + w) (out + 6 + B + b') where
  wide := hb.2
  first i hi := by
    change Sim _ _ _ _ (Prog.bind (Prog.bind (run E M.first (code i)) _) _)
    rw [← Sim.bind_ret ((flat L o ans).first i)]
    refine ((Sim.lands hJ (C.2.first i _ rfl)).right' _).bind ?_
    rintro u _ g ⟨z, ⟨g', l, -, k, h5, h6⟩, rfl⟩
    obtain ⟨i', h7, h8⟩ := hv k _ _ h5
    change Sim _ _ _ _ (Prog.bind (run E (keep v) (pair (num 0) z.1.snd)) _)
    rw [run_keep (w := pair (num 0) z.1.snd) h8]
    exact .ret ⟨⟨rfl, hb.1.trans hb.2⟩, k, ⟨_, h5, rfl⟩, by simp only [Nat.size_zero]; omega⟩
  ans z s _ k hz := by
    rintro ⟨t, hS, rfl⟩
    dsimp only
    rw [if_pos hz]
    refine (congrArg (Sim 0 _ _ _) (run_toView' E a _ t _)).mpr (((ha k s t hS z hz).right' _).left _ ?_)
    rintro r _ g ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, rfl, by dsimp only; omega⟩
  host z s _ k hz hg := by
    rintro ⟨t, hS, rfl⟩
    obtain ⟨u1, u2, u3⟩ := hU z hz hg
    change Sim _ _ _ (ite _ _ _) (Prog.bind (run E (.comp M.host toState) _) _)
    rw [if_neg hz, run_state, ← Sim.bind_ret (L.host z s)]
    refine ((Sim.lands hJ (C.2.host z _ s t k hz u1 hS)).right' _).bind ?_
    rintro u _ g ⟨r, ⟨g', l, h1, k', h2, h3⟩, rfl⟩
    obtain ⟨i', h7, h8⟩ := hv k' _ _ h2
    change Sim _ _ _ _ (Prog.bind (run E (keep v) r.1) _)
    rw [run_keep h8]
    exact .ret ⟨u3 _ _ h1, k', ⟨_, h2, rfl⟩, by dsimp only at h3 ⊢; omega⟩
  last u s _ k hu := by
    rintro ⟨t, hS, rfl⟩
    refine (congrArg (Sim δ _ _ _) (run_state E M.last _ t _)).mpr ((Sim.lands hJ (C.2.last u (code u) s t k (hα u hu) hS)).right _ ?_)
    rintro r z g ⟨g', l, h1, h2⟩
    exact ⟨h1.1, by have := h1.2; dsimp only; omega⟩
/-- A move gets a reply of the port. It writes at most d + 1 bits to the copies of tables beside what Φ gains, if a second certificate S' tracks the writes. -/
theorem kept {S' r₁ r₂ r₃ r₄ f' start' out' next'} (C : Top E δ M o U L J S rα rI' r₁ f start out next)
    (C' : Top E δ M o U L J S' r₂ r₃ r₄ f' start' out' next') (hJ : Lands J (Port.low E R' ρ e n)) (hU : Meets o U good w b)
    (hv : ∀ j s t, S j s t → ∃ i ≤ m, run E v t = pure (view t, i)) {j j' s t} (hS : S j s t) (hS' : S' j' s t)
    (H : ∀ j s t', S' j s t' → ∃ m, φ.Writes keyBits (view t) (view t') m ∧ m + Φ t ≤ d + Φ t') (z : Q) (hz : ¬ o z) (hg : good z) :
    Cost.Ends R' E ρ (fun r _ => (∃ y, U.reply z y r.1.fst) ∧
      ∃ m, (beside' φ).Writes keyBits (pair t (view t)) r.1.snd m ∧ m + (Φ t + 1) ≤ d + 1 + (Φ r.1.snd.fst + 1)) (run E (sealed M v a).host (pair (code z) (pair t (view t)))) 0 := by
  have A := (Sim.lands hJ (C.2.host z _ s t j hz (hU z hz hg).1 hS)).ends low_grounded 0
  have A' := (Sim.lands hJ (C'.2.host z _ s t j' hz (hU z hz hg).1 hS')).ends low_grounded 0
  change Ends _ _ _ _ (Prog.bind (run E (.comp M.host toState) _) _) _
  rw [run_state, ends_bind, ends_bind]
  refine ends_mono ?_ (ends_and A A')
  rintro r i ⟨⟨u, g, ⟨_, -, h3, k, h4, -⟩, -⟩, u', g', ⟨_, -, -, k', h5, -⟩, -⟩
  obtain ⟨i', -, h8⟩ := hv k _ _ h4
  obtain ⟨w, h6, h7⟩ := H k' _ _ h5
  change Ends _ _ _ _ (Prog.bind (run E (keep v) r.1) _) _
  rw [run_keep h8]
  exact ⟨⟨_, h3⟩, w + 1, ⟨0, Nat.succ_pos _, trivial, h6⟩, show w + 1 + (Φ t + 1) ≤ d + 1 + (Φ r.1.snd + 1) by omega⟩
end MoulinMajority.Counted.Join
