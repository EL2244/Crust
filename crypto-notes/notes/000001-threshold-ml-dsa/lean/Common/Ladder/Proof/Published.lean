import Common.Ladder.Statement.Published
import Common.Ladder.Proof.Stock
import Common.Ladder.Proof.OneOracle
import Common.Ladder.Proof.OracleLaw
import Common.Ladder.Proof.Bounds
/-! # Further oracles as private tables, and the chain to the published problems -/
noncomputable section
namespace Common.Ladder
open Classical Function

section Tables
variable {X Z α β : Type} {Y : X → Type} {V : Z → Type} (μ : (x : X) → PMF (Y x)) (ν : (z : Z) → PMF (V z))
/-- The distributions of two families of oracles. -/
def lawsOf : (c : X ⊕ Z) → PMF (Two Y V c) | .inl x => μ x | .inr z => ν z
/-- Two tables as one. -/
def joined (T : (x : X) → Option (Y x)) (T' : (z : Z) → Option (V z)) : (c : X ⊕ Z) → Option (Two Y V c)
  | .inl x => T x
  | .inr z => T' z
theorem joined_left (T : (x : X) → Option (Y x)) (T' : (z : Z) → Option (V z)) (x v) :
    update (joined T T') (.inl x) v = joined (update T x v) T' := funext fun
  | .inl y => by
    by_cases e : y = x
    · subst e; simp [joined]
    · rw [update_of_ne (by simpa using e)]; simp [joined, update_of_ne e]
  | .inr z => by rw [update_of_ne (by simp)]; rfl
theorem joined_right (T : (x : X) → Option (Y x)) (T' : (z : Z) → Option (V z)) (z v) :
    update (joined T T') (.inr z) v = joined T (update T' z v) := funext fun
  | .inr y => by
    by_cases e : y = z
    · subst e; simp [joined]
    · rw [update_of_ne (by simpa using e)]; simp [joined, update_of_ne e]
  | .inl x => by rw [update_of_ne (by simp)]; rfl
theorem lazy_of_some {p : X} {k : Y p → Prog X Y α} {T v} (e : T p = some v) : lazy μ (.ask p k) T = lazy μ (k v) T := by
  rw [lazy, e]
theorem lazy_of_none {p : X} {k : Y p → Prog X Y α} {T} (e : T p = none) :
    lazy μ (.ask p k) T = (μ p).bind fun v => lazy μ (k v) (update T p (some v)) := by rw [lazy, e]
theorem lazy_joined (p : Prog (X ⊕ Z) (Two Y V) α) (T T') :
    lazy (lawsOf μ ν) p (joined T T') = lazy μ (Prod.fst <$> p.serve (keeps ν) T') T := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw p k ih => exact congrArg (PMF.bind p) (funext fun b => ih b T T')
  | ask c k ih =>
    rcases c with x | z
    · show _ = lazy μ (.ask x fun v => Prod.fst <$> (k v).serve (keeps ν) T') T
      cases e : T x with
      | some v => rw [lazy_of_some μ e, lazy_of_some (lawsOf μ ν) (T := joined T T') (p := .inl x) e, ih]
      | none =>
        rw [lazy_of_none μ e, lazy_of_none (lawsOf μ ν) (T := joined T T') (p := .inl x) e]
        exact congrArg (PMF.bind _) (funext fun v => by rw [← ih, ← joined_left]; congr!)
    · show _ = lazy μ (_ <$> (keeps ν (.inr z) T' >>= _)) T
      cases e : T' z with
      | some v => rw [lazy_of_some (lawsOf μ ν) (T := joined T T') (p := .inr z) e, ih]; simp only [keeps, e]; rfl
      | none =>
        rw [lazy_of_none (lawsOf μ ν) (T := joined T T') (p := .inr z) e]; simp only [keeps, e]
        refine congrArg (PMF.bind _) (funext fun v => Eq.trans ?_ (ih v T (update T' z (some v))))
        rw [← joined_right]; congr!
theorem calls_keeps {p : Prog (X ⊕ Z) (Two Y V) α} {n : ℕ} (h : p.Calls Sum.isLeft n) (T') :
    (p.serve (keeps ν) T').Calls (fun _ => true) n := by
  induction p generalizing n T' with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b) T'
  | ask c k ih =>
    cases c with
    | inl x => exact ⟨h.1, fun v => ih v (h.2 v) T'⟩
    | inr z =>
      rw [Prog.serve, keeps]
      cases T' z with
      | some v => exact ih v (h.2 v) T'
      | none => exact fun v => ih v (h.2 v) _
theorem serve_seq' {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) : (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun r : R x × σ => ih r.1 r.2)).trans (bind_bind ..).symm
/-- A last part that reads no private table comes out of `aside`. -/
theorem aside_seq (p : Prog (X ⊕ Z) (Two Y V) α) {f : α → Prog (X ⊕ Z) (Two Y V) β} {g : α → Prog X Y β}
    (e : ∀ a T', Prod.fst <$> (f a).serve (keeps ν) T' = g a) : aside ν (p >>= f) = aside ν p >>= g := by
  simp only [aside, serve_seq', map_bind, bind_map_left, e]
theorem aside_sample (χ : PMF α) (f : α → Prog (X ⊕ Z) (Two Y V) β) :
    aside ν (sample χ >>= f) = sample χ >>= fun a => aside ν (f a) := rfl
end Tables

variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem pr_aside (p : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) Prop) :
    (World.romWith ν).Pr p = World.rom.Pr (aside ν p) := by
  have e : (World.romWith ν).Pr p = (Env.random (lawsOf (fun _ => unif Out) ν)).Pr p :=
    congrArg (fun μ => (Env.random μ).Pr p) (funext fun c => by cases c <;> rfl)
  have j : (joined (fun _ => none) fun _ => none : (c : Bytes ⊕ Z) → Option (Two (fun _ => Out) V c)) = fun _ => none :=
    funext fun c => by cases c <;> rfl
  rw [e, Env.Pr, law_random, ← j, lazy_joined]
  exact congrArg (fun x : PMF Prop => (x True).toReal) (law_random _ _).symm
theorem sideOracles : SideOracles := fun Z V ν => by
  refine ⟨pr_aside ν, fun χ D => ?_, fun b₁ b₂ B => ?_, fun b₁ b₂ B => ?_, fun α p n h => ?_⟩
  · exact congrArg₂ (· - ·) (pr_aside ν _) (pr_aside ν _)
  · refine (pr_aside ν _).trans (congrArg World.rom.Pr ?_)
    exact congrArg (sample _ >>= ·) (funext fun a => aside_seq ν (B a) fun ⟨_, _⟩ _ => rfl)
  · refine (pr_aside ν _).trans (congrArg World.rom.Pr ?_)
    exact congrArg (sample _ >>= ·) (funext fun a => congrArg (sample _ >>= ·) (funext fun t =>
      aside_seq ν (B a t) fun ⟨_, _, _⟩ _ => rfl))
  · exact calls_bind (m := 0) (calls_keeps ν h _) fun _ => trivial
theorem shrink {Q : Type} {R : Q → Type} (Γ : SigScheme Q R) (E : Env Q R) (f : Γ.PK → Γ.PK)
    (hf : ∀ pk, Γ.verify (f pk) = Γ.verify pk) (g : Prog Q R (Γ.PK × Γ.SK)) (hg : g = (fun k => (f k.1, k.2)) <$> Γ.keygen)
    (B : Γ.Forger (Bytes × Γ.Sig)) :
    SigScheme.euf { Γ with keygen := g } E B = Γ.euf E (fun pk => B (f pk)) ∧
    SigScheme.suf { Γ with keygen := g } E B = Γ.suf E fun pk => B (f pk) := by
  have o (sk : Γ.SK) : SigScheme.oracle { Γ with keygen := g } sk = Γ.oracle sk :=
    funext fun x => funext fun l => by cases x <;> rfl
  subst hg
  constructor <;> simp only [SigScheme.euf, SigScheme.suf, bind_map_left, hf, o]
theorem hidden_of (W : World) (χ : PMF Pair) (L ω : ℕ) (B : (W.mldsa false χ L ω).Forger (Bytes × Sig)) :
    (W.mldsa false χ L ω).euf W.env B = (W.mldsa true χ L ω).euf W.env (fun k => B (k.1, shown false k.2)) ∧
    (W.mldsa false χ L ω).suf W.env B = (W.mldsa true χ L ω).suf W.env fun k => B (k.1, shown false k.2) :=
  shrink (W.mldsa true χ L ω) W.env (fun k => (k.1, shown false k.2))
    (fun k => congrArg (accepts W.hash ω) (of_shown k.1 false k.2)) (W.mldsa false χ L ω).keygen
    (by simp only [World.mldsa, map_bind, map_pure]; rfl) B
theorem hiddenLow : HiddenLow := fun _ _ ν χ L ω B => hidden_of (World.romWith ν) χ L ω B
set_option exponentiation.threshold 600 in
theorem oracleSize : oracleLoss (2 ^ 128 + 1002 * 2 ^ 64 + 3) ≤ 1 / 2 ^ 127 := by
  unfold oracleLoss; push_cast; norm_num
theorem close {e a s b u l x y : ℝ} (h : e ≤ a + s + l) (o : s ≤ b + x) (o' : b ≤ u + y) : e ≤ a + u + l + (x + y) := by
  linarith
theorem close' {e a s b u l x y m m' : ℝ} (h : e ≤ a + s + m + l) (o : s ≤ b + x) (o' : b ≤ u + y) (hm : m ≤ m') :
    e ≤ a + u + l + (x + y) + m' := by linarith
theorem stockFromPublished : StockFromPublished := by
  refine ⟨fun Z V ν L qh qs B hB => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := stockFromLattices Z V ν L qh qs B hB
    obtain ⟨-, e1, e2, e3, e4⟩ := sideOracles Z V ν
    have c := (chosenMessage Z V ν Stock.key L qh qs B key_short hB).2.2
    have c' := fun a t => e4 _ _ _ ((keyOnlyForgery (World.romWith ν) true Stock.key 55 (toKeyOnly ν L B)).2.2 Sum.isLeft _ 1 c
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) a t).2
    obtain ⟨o1, o2⟩ := oneOracle 724481 _ _ (by norm_num) c'
    have o3 := uniform_ball.2.2.2 724481 _ _ o2
    have m := (bounds World.rom).2.1 fun a => aside ν (toMsisStrong ν Stock.key L B a)
    simp only [World.mlwe65, World.stmsis65, World.msis65, e1, e2, e3] at h1 h2 m ⊢
    simp only [oracleLoss, stmsisPublished, World.msisPublished] at m ⊢
    push_cast at o1 o3 ⊢
    rw [add_assoc _ (2 : ℝ) 1, show (2 : ℝ) + 1 = 3 by norm_num] at o3
    exact ⟨close h1 o1 o3, close' h2 o1 o3 m⟩
  · exact oracleSize
end Common.Ladder
