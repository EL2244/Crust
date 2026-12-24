import Common.Ladder.Proof.Embed
import Common.Ladder.Proof.Each
import Common.Tools.StatDistBind
/-! # Many matrices written into ExpandA -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function Seeded
open scoped ENNReal

/-- The table with the value `v` at `x`. -/
def setAt {Q : Type} {R : Q → Type} (T : (x : Q) → Option (R x)) (x : Q) (v : R x) : (x : Q) → Option (R x) := update T x (some v)
theorem setAt_ne {Q : Type} {R : Q → Type} (T : (x : Q) → Option (R x)) {x y : Q} (e : y ≠ x) (v : R x) : setAt T x v y = T y :=
  update_of_ne e _ _
section Seeds
variable {X S M Z α : Type} {Y : X → Type} {V : Z → Type} [Fintype S] [Nonempty S] [Fintype M] [Nonempty M]
/-- Three families of oracles, where the middle one maps seeds to matrices. -/
abbrev Value (Y : X → Type) (S M : Type) (V : Z → Type) : X ⊕ S ⊕ Z → Type := Two Y (Two (fun _ : S => M) V)
/-- The table with the listed values written at their seeds. -/
def fill : List (S × M) → ((c : X ⊕ S ⊕ Z) → Option (Value Y S M V c)) → (c : X ⊕ S ⊕ Z) → Option (Value Y S M V c)
  | [], T => T
  | a :: l, T => fill l (setAt T (.inr (.inl a.1)) a.2)
/-- A uniform seed with the oracle's value at it. -/
def seeded : Prog (X ⊕ S ⊕ Z) (Value Y S M V) (S × M) := .draw (unif S) fun r => .ask (.inr (.inl r)) fun A : M => .ret (r, A)
/-- One more draw, which may fall into the set `s`. -/
theorem step_le {β : Type} (s : Finset S) (f f' : S → PMF β) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ r ∉ s, statDist (f r) (f' r) ≤ ε) :
    statDist ((unif S).bind f) ((unif S).bind f') ≤ #s / Fintype.card S + ε := by
  refine (statDist_bind_le_mean _ _ _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  calc _ ≤ mean (unif S) fun r => ind (r ∈ (s : Set S)) + .ofReal ε := mean_mono _ fun r _ => by
        by_cases e : r ∈ s
        · rw [ind_pos (mem_coe.2 e)]
          exact le_add_right (ENNReal.ofReal_le_one.2 (statDist_le_one _ _))
        · exact le_add_left (ENNReal.ofReal_le_ofReal (h r e))
    _ ≤ _ := by
        rw [mean_add_const, ENNReal.ofReal_add (by positivity) hε]
        refine add_le_add_left ((mean_unif_set _ #s (by rw [Set.encard_coe_eq_coe_finsetCard])).trans_eq ?_) _
        rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
theorem fill_near (μ : (c : X ⊕ S ⊕ Z) → PMF (Value Y S M V c)) (hμ : ∀ r, μ (.inr (.inl r)) = unif M) (G : ℕ)
    (f : (Fin G → S × M) → Prog (X ⊕ S ⊕ Z) (Value Y S M V) α) (T) (s : Finset S) (hs : ∀ r ∉ s, T (.inr (.inl r)) = none) :
    statDist (lazy μ ((each G fun _ => seeded) >>= f) T)
      ((each G fun _ => unif (S × M)).bind fun a => lazy μ (f a) (fill (List.ofFn a) T)) ≤
      (2 * G * #s + G ^ 2) / (Fintype.card S * 2) := by
  induction G generalizing T s with
  | zero =>
    show statDist (lazy μ (f Fin.elim0) T) ((PMF.pure Fin.elim0).bind _) ≤ _
    rw [PMF.pure_bind, List.ofFn_zero, fill, statDist_self]; simp
  | succ G ih =>
    have l : lazy μ ((each (G + 1) fun _ => seeded) >>= f) T = (unif S).bind fun r =>
        lazy μ (.ask (.inr (.inl r)) fun A : M => (each G fun _ => seeded) >>= fun v => f (Fin.cons (r, A) v)) T := by
      rw [each]; simp only [bind_assoc, pure_bind]; rfl
    have r : ((each (G + 1) fun _ => unif (S × M)).bind fun a => lazy μ (f a) (fill (List.ofFn a) T)) =
        (unif S).bind fun r => (unif M).bind fun A => (each G fun _ => unif (S × M)).bind fun v =>
          lazy μ (f (Fin.cons (r, A) v)) (fill (List.ofFn v) (setAt T (.inr (.inl r)) A)) := by
      rw [each_succ', PMF.bind_bind, pair_bind]
      simp only [PMF.bind_map, Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, fill]
      rfl
    have c : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
    rw [l, r]
    refine (step_le s _ _ (ε := (2 * G * (#s + 1) + G ^ 2) / (Fintype.card S * 2)) (by positivity) fun r hr => ?_).trans ?_
    · rw [lazy, hs r hr, hμ]
      refine statDist_bind_right _ fun A _ => (ih (fun v => f (Fin.cons (r, A) v)) (setAt T (.inr (.inl r)) A) (insert r s)
        fun r' h' => ?_).trans ?_
      · rw [mem_insert, not_or] at h'
        rw [setAt_ne _ fun e => h'.1 (Sum.inl.inj (Sum.inr.inj e))]; exact hs r' h'.2
      · rw [card_insert_of_notMem hr]; push_cast; rfl
    · push_cast
      rw [div_add_div _ _ c.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos c c]
theorem lazy_each_sample {Q β : Type} {R : Q → Type} (μ : (c : Q) → PMF (R c)) (G : ℕ) (p : PMF β)
    (f : (Fin G → β) → Prog Q R α) :
    (Env.random μ).law ((each G fun _ => sample p) >>= f) = (each G fun _ => p).bind fun a => lazy μ (f a) fun _ => none := by
  rw [((each_same fun _ => Same.refl (sample p)).left f).law, law_random]; rfl
end Seeds

variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The distributions of the hash, of ExpandA and of further oracles. -/
def laws : (c : Bytes ⊕ Rho ⊕ Z) → PMF (Value (fun _ => Out) Rho Mat V c) | .inl _ => unif Out | .inr z => withExpand ν z
theorem env_eq : (World.romWith (withExpand ν)).env = Env.random (laws ν) :=
  congrArg Env.random (funext fun c => by cases c <;> rfl)
theorem lazy_embeds (l : List (Rho × Mat)) (p : Prog (Bytes ⊕ Rho ⊕ Z) (Value (fun _ => Out) Rho Mat V) α) (T) :
    lazy (laws ν) (l.foldr (embed ν) p) T = lazy (laws ν) p (fill l T) := by
  induction l generalizing T with
  | nil => rfl
  | cons a l ih =>
    refine Eq.trans (lazy_via (laws ν) (Sum.inr (Sum.inl a.1)) a.2 _ ?_ (fun z hz => ?_) _ _) (ih (setAt T (.inr (.inl a.1)) a.2))
    · exact if_pos rfl
    · rcases z with y | r | z
      · rfl
      · exact if_neg fun h => hz (congrArg (fun x => Sum.inr (Sum.inl x)) h)
      · rfl
set_option exponentiation.threshold 300 in
theorem card_rho : (Fintype.card Rho : ℝ) * 2 = 2 ^ 257 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem embedMany : EmbedMany := fun Z α V ν G f => by
  have h := fill_near (laws ν) (fun _ => rfl) G f (fun _ => none) ∅ fun _ _ => rfl
  rw [card_rho, card_empty, Nat.cast_zero, mul_zero, zero_add] at h
  have l := (congrArg (fun E => Env.law E ((each G fun _ => (oracles ν).world.matrix) >>= f)) (env_eq ν)).trans (law_random _ _)
  have r := (congrArg (fun E => Env.law E ((each G fun _ => sample (unif (Rho × Mat))) >>= fun a =>
    (List.ofFn a).foldr (embed ν) (f a))) (env_eq ν)).trans ((lazy_each_sample (laws ν) G _ _).trans
      (congrArg _ (funext fun a => lazy_embeds ν _ _ _)))
  exact (congrArg₂ statDist l r).trans_le h
end Common.Ladder
