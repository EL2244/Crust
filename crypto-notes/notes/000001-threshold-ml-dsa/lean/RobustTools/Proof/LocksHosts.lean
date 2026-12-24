import RobustTools.Proof.Locks
import Common.Tools.Calls
/-! The end of a batch over two hosts side by side, and the rules that refuse a commit which breaks a promise. -/
noncomputable section
namespace RobustTools.Proof.Lock
open Finset Function Classical Common Tallying
open scoped ENNReal
set_option linter.unusedSectionVars false

section General
variable {Q Q' σ τ α : Type} {R : Q → Type} {R' : Q' → Type}
/-- Two hosts side by side. -/
def beside (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → τ → PMF (R' x × τ)) : (x : Q ⊕ Q') → σ × τ → PMF (Two R R' x × σ × τ)
  | .inl x, s => (h x s.1).map fun r => (r.1, r.2, s.2)
  | .inr x, s => (h' x s.2).map fun r => (r.1, s.1, r.2)
/-- The first host as draws of a program that passes the other calls on. -/
def inside (h : (x : Q) → σ → PMF (R x × σ)) : (x : Q ⊕ Q') → σ → Prog Q' R' (Two R R' x × σ)
  | .inl x, s => sample (h x s)
  | .inr x, s => (·, s) <$> call x
theorem under_inside (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q') → τ → PMF (R' x × τ)) : under h' (inside h) = beside h h' := by
  funext x s
  refine ext_mean fun g => ?_
  cases x <;> simp only [under, inside, beside, mean_map, mean_lawWith_sample, mean_lawWith_map, lawWith_call]
theorem mem_left {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)} {x : Q} {s : σ × τ} {r}
    (hr : r ∈ (lawWith (beside h h') (call (R := Two R R') (.inl x)) s).support) : (r.1, r.2.1) ∈ (h x s.1).support ∧ r.2.2 = s.2 := by
  rw [lawWith_call, beside, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact ⟨hy, rfl⟩
theorem mem_right {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q') → τ → PMF (R' x × τ)} {x : Q'} {s : σ × τ} {r}
    (hr : r ∈ (lawWith (beside h h') (call (R := Two R R') (.inr x)) s).support) : (r.1, r.2.2) ∈ (h' x s.2).support ∧ r.2.1 = s.1 := by
  rw [lawWith_call, beside, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact ⟨hy, rfl⟩
end General

variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f} {Seed : Type} [Fintype Seed] [Nonempty Seed] {α σ : Type}

/-- The steps of locks over their oracle. -/
abbrev lockHost (S : Locking H) (b : Prop) := under (lazyHash S) (Locking.steps b)
abbrev lockStart (S : Locking H) : S.State × Tb S := (.start S, fun _ => none)

theorem mean_latched (h : (x : G.commits.Act G.Own) → σ → PMF (x.Ans G.Blinds × σ)) (p : Both G Seed α) (t : σ) (ψ : α × σ → ℝ≥0∞) :
    mean (lawWith h (latched p) t) ψ =
      mean (lawWith (beside h (lockHost (G.locks Seed) False)) p (t, lockStart _)) fun r => ψ (r.1, r.2.1) := by
  rw [latched, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve,
    ← lawWith_abs (fun u : (G.locks Seed).State × Tb (G.locks Seed) × σ => (u.2.2, u.1, u.2.1)) ?_ p (.start _, fun _ => none, t), mean_map]
  rintro (x | x) ⟨s, T, t⟩
  · refine ext_mean fun g => ?_
    simp only [under, keeps, beside, mean_map, mean_lawWith_map, lawWith_call]
  · have one (z : (G.locks Seed).Hash) (T : Tb (G.locks Seed)) : (lazyHash _ z T).map (fun r => (r.1, r.2, t)) =
        under h (keeps fun _ : (G.locks Seed).Hash => unif G.Dg) (.inr z) (T, t) := by
      refine ext_mean fun g => ?_
      cases e : T z with
      | some v => simp only [under, keeps, e, lazyHash, ro_some _ e, mean_map, mean_pure, mean_lawWith_pure]
      | none => simp only [under, keeps, e, lazyHash, ro_none _ e, mean_map, mean_lawWith_map, mean_lawWith_sample]
    have := lawWith_abs (h := lazyHash (G.locks Seed)) (fun T => (T, t))
      (h' := fun z u => under h (keeps fun _ : (G.locks Seed).Hash => unif G.Dg) (.inr z) u) one (Locking.steps False x s) T
    refine ext_mean fun g => ?_
    rw [mean_map, under, mean_map, lawWith_via]
    simp only [lawWith_call]
    rw [← this]
    simp only [beside, under, mean_map]

theorem latched_calls {o : G.commits.Act G.Own → Bool} {p : Both G Seed α} {m : ℕ} (hp : p.Calls (Sum.elim o fun _ => false) m) :
    (latched p).Calls o m := by
  unfold latched aside
  refine (Prog.Calls.serve (o := Sum.elim o fun _ => false) (k := 1) ?_
    (Prog.Calls.map (Prog.Calls.serve (k := 1) ?_ hp _)) _).map.mono (by simp)
  · rintro (x | z) T
    · exact ⟨by simp, fun _ => trivial⟩
    · simp only [keeps]; split
      · trivial
      · exact fun _ => trivial
  · rintro (x | x) s
    · exact ⟨by simp, fun _ => trivial⟩
    · simpa using Prog.Calls.via (k := 0) (fun z => Prog.Calls.call_zero rfl _) (Prog.Calls.none (Locking.steps False x s) 0)

/-- The step of locks, read over two hosts side by side. -/
theorem locks_beside (h : (x : G.commits.Act G.Own) → σ → PMF (x.Ans G.Blinds × σ)) (p : Both G Seed α) {m n : ℕ}
    (hm : p.Calls (Sum.elim (fun _ => false) fun | .hash _ => true | _ => false) m)
    (hn : p.Calls (Sum.elim (fun _ => false) fun | .test .. => true | _ => false) n) (t : σ) {ψ : α × σ → ℝ≥0∞} (hψ : ∀ a, ψ a ≤ 1) :
    mean (lawWith (beside h (lockHost (G.locks Seed) False)) p (t, lockStart _)) (fun r => ψ (r.1, r.2.1)) ≤
      mean (lawWith (beside h (lockHost (G.locks Seed) True)) p (t, lockStart _)) (fun r => ψ (r.1, r.2.1)) + (G.locks Seed).bound m n := by
  have count (o : (G.locks Seed).Act → Bool) (k : ℕ) (hk : p.Calls (Sum.elim (fun _ => false) o) k) : (p.serve (inside h) t).Calls o k := by
    have := Prog.Calls.serve (o' := o) (k := 1) (h := inside h) ?_ hk t
    · simpa only [one_mul] using this
    · rintro (x | x) s
      · exact fun _ => trivial
      · exact ⟨by simp, fun _ => trivial⟩
  have e (b : Prop) : mean ((G.locks Seed).oracle.law ((p.serve (inside h) t).serve (Locking.steps b) (.start _))) (fun r => ψ r.1) =
      mean (lawWith (beside h (lockHost (G.locks Seed) b)) p (t, lockStart _)) fun r => ψ (r.1, r.2.1) := by
    rw [Env.mean_law]
    refine (mean_pure _ _).trans ((mean_lawWith_serve _ _ _ _ _ fun r => ψ r.1.1).trans ?_)
    exact (mean_lawWith_serve _ _ _ _ _ fun r => ψ r.1).trans (by rw [under_inside]; rfl)
  rw [← e, ← e]
  exact locks H _ _ _ m n ((count _ _ hm).of_le fun x => by cases x <;> simp) ((count _ _ hn).of_le fun x => by cases x <;> simp) ψ hψ

/-! ## Rules that refuse a foul -/

/-- The own tests of a preparer at a commit. -/
def Enters (m : G.Memory) (j : H) (a : G.Frame) (notes : H → G.Dg) : Prop :=
  m.note a.blind j = some (notes j) ∧ m.sent a.blind j = none ∧ ¬ m.dead a.blind j ∧ j ∈ a.P ∧ a.rings.Nonempty
/-- The step is a commit that breaks a promise. -/
def Breaks (m : G.Memory) : G.Step Seed → Prop
  | .commit κ j a _ notes => Enters m j a notes ∧ m.Fouls κ j a notes
  | _ => False
/-- The rules, with such commits refused. -/
def guarded (x : G.Step Seed) (m : G.Memory) : Both G Seed (G.Shown Seed × G.Memory) :=
  if Breaks m x then pure (.refused, m) else ending x m

variable {h : (x : G.commits.Act G.Own ⊕ (G.locks Seed).Act) → σ → PMF (Two (Committing.Act.Ans G.Blinds) Locking.Act.Ans x × σ)}

theorem foul_step (x : G.Step Seed) (m : G.Memory) (s : σ) (bad : m.foul ∨ Breaks m x) :
    ∀ r ∈ (lawWith h (ending x m) s).support, r.1.2.foul := by
  intro r hr
  rcases bad with bad | bad
  · cases x <;> simp only [ending] at hr
    case hash | hash' => obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact bad
    case note => obtain ⟨⟨_ | y, t⟩, -, rfl⟩ := mem_lawWith_map.1 hr <;> exact bad
    case commit =>
      split_ifs at hr
      · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact .inl bad
      · obtain rfl := mem_lawWith_pure.1 hr; exact bad
    case root | «open» | give =>
      split_ifs at hr <;> first | (obtain rfl := mem_lawWith_pure.1 hr; exact bad) | (obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact bad)
    case list =>
      split at hr
      · obtain ⟨y, -, hr⟩ := mem_lawWith_seq.1 hr
        split_ifs at hr
        · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact bad
        · obtain rfl := mem_lawWith_pure.1 hr; exact bad
      · obtain rfl := mem_lawWith_pure.1 hr; exact bad
    case ready =>
      split at hr
      · split_ifs at hr
        · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
          dsimp only; split_ifs <;> exact bad
        · obtain rfl := mem_lawWith_pure.1 hr; exact bad
      · obtain rfl := mem_lawWith_pure.1 hr; exact bad
  · cases x <;> try exact bad.elim
    simp only [ending] at hr
    split_ifs at hr with c
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr
      exact .inr bad.2
    · exact absurd bad.1 c

/-- A run with no foul is a run of the rules that refuse fouls. -/
theorem guarded_le (A : Prog (G.Step Seed) (fun _ => G.Shown Seed) α) (E : G.Memory → Prop) (m : G.Memory) (s : σ) :
    mean (lawWith h (A.serve ending m) s) (fun r => ind (E r.1.2 ∧ ¬ r.1.2.foul)) ≤
      mean (lawWith h (A.serve guarded m) s) fun r => ind (E r.1.2) := by
  induction A generalizing m s with
  | ret a => exact (mean_pure _ _).le.trans ((ind_mono And.left).trans (Eq.ge (mean_pure _ _)))
  | draw l k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b m s).trans (mean_bind _ _ _).ge)
  | ask x k ih =>
    have e (g : (x : G.Step Seed) → G.Memory → Both G Seed (G.Shown Seed × G.Memory)) (φ) :
        mean (lawWith h ((Prog.ask x k).serve g m) s) φ =
          mean (lawWith h (g x m) s) fun r => mean (lawWith h ((k r.1.1).serve g r.1.2) r.2) φ := mean_lawWith_seq ..
    rw [e, e, guarded]
    split_ifs with c
    · refine le_trans (mean_le _ fun r hr => mean_le _ fun y hy => (ind_neg fun n => n.2 ?_).le) zero_le
      exact lawWith_serve_inv (Inv := fun m _ => m.foul) (fun x m s b => foul_step x m s (.inl b)) _ (foul_step x m s (.inr c) r hr) y hy
    · exact mean_mono _ fun r _ => ih _ _ _

theorem guarded_calls {o' : G.commits.Act G.Own ⊕ (G.locks Seed).Act → Bool} {o : G.Step Seed → Bool}
    (h₁ : ∀ z, o' (.inl (.hash z)) = o (.hash z)) (h₂ : ∀ z, o' (.inr (.hash z)) = o (.hash' z))
    (h₃ : ∀ b j, o' (.inr (.note b j)) = false) (h₄ : ∀ κ j a d y, o' (.inl (.commit κ j a d)) = o (.commit κ j a d y))
    (h₅ : ∀ κ j ρ, o' (.inl (.root κ j ρ)) = o (.root κ j ρ)) (h₆ : ∀ κ j E, o' (.inl (.list κ j E)) = o (.list κ j E))
    (h₇ : ∀ b j, o' (.inr (.lock b j)) = false) (h₈ : ∀ κ j b P y z, o' (.inr (.test b P y z)) = o (.ready κ j z))
    (h₉ : ∀ b, o' (.inl (.free b)) = false) (h₀ : ∀ κ j, o' (.inl (.give κ j)) = false)
    {A : Prog (G.Step Seed) (fun _ => G.Shown Seed) α} {n : ℕ} (hA : A.Calls o n) (m : G.Memory) : (A.serve guarded m).Calls o' n := by
  have := Prog.Calls.serve (o' := o') (k := 1) (h := guarded) (fun x m => ?_) hA m
  · simpa only [one_mul] using this
  rw [one_mul, guarded]
  refine Prog.Calls.ite trivial ?_
  cases x <;> simp only [ending]
  case hash => exact ⟨by rw [h₁], fun _ => trivial⟩
  case hash' => exact ⟨by rw [h₂], fun _ => trivial⟩
  case note => exact ⟨by simp [h₃], fun _ => trivial⟩
  case commit κ j a d y => exact Prog.Calls.ite ⟨by rw [h₄ κ j a d y], fun _ => trivial⟩ trivial
  case root => exact Prog.Calls.ite trivial ⟨by rw [h₅], fun _ => trivial⟩
  case list =>
    split
    · exact ⟨by rw [h₆], fun _ => Prog.Calls.ite ⟨by simp [h₇], fun _ => trivial⟩ trivial⟩
    · trivial
  case ready κ j z =>
    split
    · exact Prog.Calls.ite ⟨by rw [h₈ κ j], fun _ => trivial⟩ trivial
    · trivial
  case «open» => exact Prog.Calls.ite ⟨by simp [h₉], fun _ => trivial⟩ trivial
  case give => exact Prog.Calls.ite ⟨by simp [h₀], fun _ => trivial⟩ trivial

end RobustTools.Proof.Lock
