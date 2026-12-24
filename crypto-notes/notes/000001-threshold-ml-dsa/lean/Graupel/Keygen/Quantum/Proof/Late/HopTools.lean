import Graupel.Keygen.Quantum.Proof.Late.HopPlan
import Common.Tools.Same
import Common.Tools.OracleTable
/-! # A host that runs inside a program which acts as a quantum adversary -/
noncomputable section
namespace Graupel.Keygen.Quantum.Late
open Classical Function Common Links
open Common.Channels (win)
open scoped ENNReal
variable {Q Q' Q'' σ σ' τ α Z : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {q d n : ℕ}

instance twoNonempty [∀ x, Nonempty (R x)] [∀ x, Nonempty (R' x)] : (x : Q ⊕ Q') → Nonempty (Two R R' x)
  | .inl x => inferInstanceAs (Nonempty (R x))
  | .inr x => inferInstanceAs (Nonempty (R' x))
/-- With the host h inside, a program keeps its counts on the other calls. -/
def Hidden (h : Hosting R σ) (s : σ) (o : Q → Bool) : Prop := ∀ (Q' : Type) (R' : Q' → Type) [∀ x, Nonempty (R' x)] (o' : Q' → Bool) q d n
  (p : Prog (Q ⊕ Q') (Two R R') Prop), Acts (Sum.elim o o') q d n (fun _ : Unit => p) → Acts o' q d n fun _ : Unit => inLeft h p s
theorem acts_via [∀ x, Nonempty (R x)] {o : Q → Bool} {o' : Q' → Bool} {p : Prog Q R Prop} (u : Acts o q d n fun _ : Unit => p)
    (e : Q → Q') (m : (x : Q) → R' (e x) → R x) (same : ∀ x, o' (e x) = o x) :
    Acts o' q d n fun _ : Unit => p.via fun x => .ask (e x) fun r => .ret (m x r) := by
  refine (u.serve (g := fun _ x (s : Unit) => (·, s) <$> (.ask (e x) fun r => .ret (m x r) : Prog Q' R' (R x))) (fun _ => ())
    (fun _ x s hx => ⟨.ask (e x) fun r => .ret (m x r), ⟨(same x).trans hx, one_pos, fun _ => trivial⟩, rfl⟩)
    fun _ x s hx => ⟨by rw [same]; simpa using hx, fun _ => trivial⟩).same fun _ => Prog.Same.of_eq ?_
  rw [serve_still, Functor.map_map]; exact (id_map _).symm

/-! ## Hosts that are code on random oracles -/
theorem keeps_side (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) :
    ((p.via fun z => (.ask (.inr z) .ret : Prog (Q ⊕ Z) (Two R V) _)).serve (keeps ν) T).Same (sample (lawWith (ro ν) p T)) := by
  induction p generalizing T with
  | ret a => exact (Prog.Same.sample_pure (a, T) .ret).symm
  | draw l k ih => exact (Prog.Same.right (sample l) fun b => ih b T).trans (Prog.Same.sample_bind l _ .ret).symm
  | ask z k ih =>
    refine .trans ?_ (Prog.Same.sample_bind (ro ν z T) _ .ret).symm
    show Prog.Same (keeps ν (.inr z) T >>= fun r => _) _
    rcases e : T z with _ | v
    · rw [ro_none ν e]
      refine .trans (.of_eq ?_) ((Prog.Same.right (sample (ν z)) fun v => ih v (update T z (some v))).trans
        (Prog.Same.sample_map (ν z) (fun v => (v, update T z (some v))) fun r : V z × Tab V =>
          sample (lawWith (ro ν) (k r.1) r.2) >>= .ret).symm)
      simp only [keeps, e]; rfl
    · rw [ro_some ν e]
      refine .trans (.of_eq ?_) ((ih v T).trans (Prog.Same.sample_pure (v, T) fun r : V z × Tab V =>
        sample (lawWith (ro ν) (k r.1) r.2) >>= .ret).symm)
      simp only [keeps, e]; rfl
theorem leans_side {o' : Q' → Bool} {f : Prog Z V α} {k} (u : Law.Plain (fun _ => true) f k) :
    Leans o' (f.via fun z => (.ask (.inr z) .ret : Prog (Q' ⊕ Z) (Two R' V) _)) k := by
  induction f generalizing k with
  | ret a => trivial
  | draw => exact u.elim
  | ask z g ih => exact ⟨u.2.1, fun v => ih v (u.2.2 v)⟩
theorem quiet_side {o' : Q' → Bool} (f : Prog Z V α) :
    Law.Calls (onBelow o') (f.via fun z => (.ask (.inr z) .ret : Prog (Q' ⊕ Z) (Two R' V) _)) 0 := by
  induction f with
  | ret a => trivial
  | draw l g ih => exact fun b _ => ih b
  | ask z g ih => exact ⟨le_rfl, ih⟩
/-- The host h is the code c on random oracles, read through φ. -/
theorem hidden_of [∀ x, Nonempty (R x)] {h : Hosting R σ} {o : Q → Bool} (ν : (z : Z) → PMF (V z)) (c : (x : Q) → τ → Prog Z V (R x × τ)) (t : τ)
    (φ : τ × Tab V → σ) (k : ℕ) (step : ∀ x u, (lawWith (ro ν) (c x u.1) u.2).map (fun r => (r.1.1, φ (r.1.2, r.2))) = h x (φ u))
    (marked : ∀ x t, o x → ∃ f, Law.Plain (fun _ => true) f k ∧ c x t = (·, t) <$> f) : Hidden h (φ (t, fun _ => none)) o := by
  intro Q' R' _ o' q d n p u
  let g : (x : Q ⊕ Q') → τ → Prog (Q' ⊕ Z) (Two R' V) (Two R R' x × τ) := fun
    | .inl x, t => (c x t).via fun z => .ask (.inr z) .ret
    | .inr y, t => .ask (.inl y) fun r => .ret (r, t)
  let L : Layer Unit (Two R R') Prop Unit R' Prop := ⟨τ, Z, V, ν, fun _ => pure ((), t), g, fun a _ => pure a⟩
  have a := u.run (c := fun _ => false) (M := 0) (o' := o') L (k := k) (w₁ := 0) (w := 0) (w₃ := 0) (B := fun _ => True) ?_
    (fun _ => calls_none _) (fun _ => trivial) ?_ fun _ _ _ => trivial
  · refine a.same fun _ => ?_
    have all (p : Prog (Q ⊕ Q') (Two R R') Prop) (t T) : (inLeft h p (φ (t, T))).Same
        (Prod.fst <$> (p.serve g t >>= fun r => pure r.1).serve (keeps ν) T) := by
      induction p generalizing t T with
      | ret a => exact .refl _
      | draw l f ih => exact Prog.Same.right (sample l) fun b => ih b t T
      | ask x f ih =>
        rcases x with x | y
        · rw [inLeft, ← step x (t, T), Prog.draw_eq]
          refine (Prog.Same.sample_map _ _ _).trans ((Prog.Same.right (sample (lawWith (ro ν) (c x t) T)) fun r => ih r.1.1 r.1.2 r.2).trans ?_)
          refine (((keeps_side ν (c x t) T).left _).symm.trans (.of_eq ?_))
          rw [Prog.ask_eq, serve_seq g, serve_call, LawfulMonad.bind_assoc]
          exact ((congrArg (Prod.fst <$> ·) (serve_seq (keeps ν) (g (.inl x) t)
            (fun y => (f y.1).serve g y.2 >>= fun r => pure r.1) T)).trans (_root_.map_bind ..)).symm
        · exact Prog.Same.call_right y fun r => ih r t T
    exact all p t _
  · rintro (x | y) s hx
    · obtain ⟨f, a, e⟩ := marked x s hx
      exact ⟨_, leans_side a, by simp only [L, g, e, via_map]⟩
    · exact ⟨.ask (.inl y) .ret, ⟨hx, fun r => ⟨r, rfl⟩⟩, rfl⟩
  · rintro (x | y) s hx -
    · exact Law.calls_iff.1 (quiet_side _)
    · exact ⟨by simpa using hx, fun _ => trivial⟩
/-- A host with no marked call. -/
theorem hidden_plain [∀ x, Nonempty (R x)] (h : Hosting R σ) (s : σ) : Hidden h s fun _ => false :=
  hidden_of (V := Nothing) (fun _ => .pure ()) (fun x s => sample (h x s)) s Prod.fst 0
    (fun x u => by rw [lawWith_sample, PMF.map_comp]; exact PMF.map_id _) fun _ _ => nofun
theorem hidden_ro [∀ z, Nonempty (V z)] (ν : (z : Z) → PMF (V z)) (o : Z → Bool) : Hidden (ro ν) (fun _ => none) o :=
  hidden_of ν (fun z (s : Unit) => (·, s) <$> call z) () Prod.snd 1
    (fun x u => by rw [lawWith_map, lawWith_call, PMF.map_comp]; exact PMF.map_id _)
    fun z _ _ => ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem Hidden.both [∀ x, Nonempty (R x)] [∀ x, Nonempty (R' x)] {h : Hosting R σ} {h' : Hosting R' σ'} {s s' o o'}
    (a : Hidden h s o) (b : Hidden h' s' o') : Hidden (both h h') (s, s') (Sum.elim o o') := by
  intro Q'' R'' _ o'' q d n p u
  let e : (Q ⊕ Q') ⊕ Q'' → Q ⊕ Q' ⊕ Q'' := Equiv.sumAssoc ..
  let m : (x : (Q ⊕ Q') ⊕ Q'') → Two R (Two R' R'') (e x) → Two (Two R R') R'' x := fun
    | .inl (.inl _), r => r | .inl (.inr _), r => r | .inr _, r => r
  refine (b _ _ _ _ _ _ _ (a _ _ _ _ _ _ _ (acts_via u e m (by rintro ((_ | _) | _) <;> rfl)))).same fun _ => ?_
  clear u a b
  induction p generalizing s s' with
  | ret a => exact Prog.Same.refl _
  | draw l f ih => exact Prog.Same.right (sample l) fun b => ih b
  | ask x f ih =>
    rcases x with (x | x) | x
    · exact (Prog.Same.sample_map (h x s) _ _).trans (Prog.Same.right _ fun r => ih r.1)
    · exact (Prog.Same.sample_map (h' x s') _ _).trans (Prog.Same.right _ fun r => ih r.1)
    · exact Prog.Same.call_right x fun r => ih r
theorem Hidden.right [∀ x, Nonempty (R x)] [∀ x, Nonempty (R' x)] {h : Hosting R' σ'} {s o o'} (a : Hidden h s o')
    {p : Prog (Q ⊕ Q') (Two R R') Prop} (u : Acts (Sum.elim o o') q d n fun _ : Unit => p) : Acts o q d n fun _ : Unit => inRight h p s := by
  let m : (x : Q ⊕ Q') → Two R' R x.swap → Two R R' x := fun | .inl _, r => r | .inr _, r => r
  refine (a _ _ _ _ _ _ _ (acts_via u Sum.swap m (by rintro (_ | _) <;> rfl))).same fun _ => Prog.Same.of_eq ?_
  clear u a
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b)
  | ask x f ih =>
    rcases x with x | x
    exacts [congrArg (Prog.ask x) (funext fun r => ih r), congrArg (Prog.draw (h x s)) (funext fun r => ih r.1)]

/-! ## A relation between two chances, beside other hosts -/
/-- The chances under two hosts meet P, for each program with the counts q, d and n. -/
def Gain (P : ℝ≥0∞ → ℝ≥0∞ → Prop) (o : Q → Bool) (q d n : ℕ) (h₁ : Hosting R σ) (s₁ : σ) (h₂ : Hosting R τ) (s₂ : τ) : Prop :=
  ∀ A : Prog Q R Prop, Acts o q d n (fun _ : Unit => A) → P (win h₁ A s₁) (win h₂ A s₂)
variable {P : ℝ≥0∞ → ℝ≥0∞ → Prop} {o : Q → Bool} {o' : Q' → Bool} {h₁ : Hosting R σ} {s₁ : σ} {h₂ : Hosting R τ} {s₂ : τ}
  {g : Hosting R' σ'} {u : σ'} [∀ x, Nonempty (R x)] [∀ x, Nonempty (R' x)]
theorem Gain.left (a : Hidden g u o') (e : Gain P o q d n h₁ s₁ h₂ s₂) :
    Gain P (Sum.elim o o') q d n (both h₁ g) (s₁, u) (both h₂ g) (s₂, u) := fun A hA => by
  rw [win_inRight, win_inRight]; exact e _ (a.right hA)
omit [∀ x, Nonempty (R' x)] in
theorem Gain.right (a : Hidden g u o') (e : Gain P o q d n h₁ s₁ h₂ s₂) :
    Gain P (Sum.elim o' o) q d n (both g h₁) (u, s₁) (both g h₂) (u, s₂) := fun A hA => by
  rw [win_inLeft, win_inLeft]; exact e _ (a _ _ _ _ _ _ _ hA)
end Graupel.Keygen.Quantum.Late
