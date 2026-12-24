import ExactSeeds.Prep.Statement.KeyDraws
import Common.Tools.Law
/-! # Properties of all paths of a program, and of all runs under a host -/
noncomputable section
namespace ExactSeeds.Prep.Key.Draws
open Classical Finset Function Common
open SeedEngine.Setting (Few)
open scoped ENNReal

variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- On each path all calls meet `ok`, and the result meets `P`. -/
def Walk (ok : Q → Prop) : Prog Q R α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw _ k, P => ∀ b, Walk ok (k b) P
  | .ask x k, P => ok x ∧ ∀ r, Walk ok (k r) P
namespace Walk
variable {ok : Q → Prop} {p : Prog Q R α} {P P' : α → Prop}
theorem pure {a : α} (h : P a) : Walk ok (pure a : Prog Q R α) P := h
theorem bind {f : α → Prog Q R β} {S : β → Prop} (h : Walk ok p P) (hf : ∀ a, P a → Walk ok (f a) S) : Walk ok (p >>= f) S := by
  induction p with
  | ret a => exact hf a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem mono (h : Walk ok p P) (i : ∀ a, P a → P' a) : Walk ok p P' := by
  induction p with
  | ret a => exact i a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {f : α → β} {S : β → Prop} (h : Walk ok p fun a => S (f a)) : Walk ok (f <$> p) S := h.bind fun _ a => a
theorem call {x : Q} (h : ok x) : Walk ok (call (R := R) x) fun _ => True := ⟨h, fun _ => trivial⟩
theorem sample (l : PMF α) : Walk ok (sample (Q := Q) (R := R) l) fun _ => True := fun _ => trivial
theorem any (h : ∀ x, ok x) (p : Prog Q R α) : Walk ok p fun _ => True := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨h _, ih⟩
theorem ite {c : Prop} [Decidable c] {p' : Prog Q R α} (h : c → Walk ok p P) (h' : ¬ c → Walk ok p' P) :
    Walk ok (if c then p else p') P := by
  split_ifs with a
  exacts [h a, h' a]
theorem via {ok' : Q' → Prop} {k : (x : Q) → Prog Q' R' (R x)} (h : Walk ok p P) (hk : ∀ x, ok x → Walk ok' (k x) fun _ => True) :
    Walk ok' (p.via k) P := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact (hk x h.1).bind fun r _ => ih r (h.2 r)
end Walk

/-- In each run under the host `h`, all calls meet `pre` in their states, and result and last state meet `P`. -/
def Runs (h : (x : Q) → σ → PMF (R x × σ)) (pre : Q → σ → Prop) : Prog Q R α → σ → (α → σ → Prop) → Prop
  | .ret a, s, P => P a s
  | .draw _ k, s, P => ∀ b, Runs h pre (k b) s P
  | .ask x k, s, P => pre x s ∧ ∀ r ∈ (h x s).support, Runs h pre (k r.1) r.2 P
namespace Runs
variable {h : (x : Q) → σ → PMF (R x × σ)} {pre : Q → σ → Prop} {p : Prog Q R α} {s : σ} {P P' : α → σ → Prop}
theorem pure {a : α} (i : P a s) : Runs h pre (pure a : Prog Q R α) s P := i
theorem bind {f : α → Prog Q R β} {S : β → σ → Prop} (a : Runs h pre p s P) (hf : ∀ a s, P a s → Runs h pre (f a) s S) :
    Runs h pre (p >>= f) s S := by
  induction p generalizing s with
  | ret _ => exact hf _ _ a
  | draw _ _ ih => exact fun b => ih b (a b)
  | ask _ _ ih => exact ⟨a.1, fun r m => ih r.1 (a.2 r m)⟩
theorem mono (a : Runs h pre p s P) (i : ∀ a s, P a s → P' a s) : Runs h pre p s P' := by
  induction p generalizing s with
  | ret _ => exact i _ _ a
  | draw _ _ ih => exact fun b => ih b (a b)
  | ask _ _ ih => exact ⟨a.1, fun r m => ih r.1 (a.2 r m)⟩
theorem map {f : α → β} {S : β → σ → Prop} (a : Runs h pre p s fun a => S (f a)) : Runs h pre (f <$> p) s S := a.bind fun _ _ a => a
theorem call {x : Q} {S : R x → σ → Prop} (a : pre x s) (b : ∀ r ∈ (h x s).support, S r.1 r.2) : Runs h pre (call x) s S := ⟨a, b⟩
theorem ite {c : Prop} [Decidable c] {p' : Prog Q R α} (a : c → Runs h pre p s P) (b : ¬ c → Runs h pre p' s P) :
    Runs h pre (if c then p else p') s P := by
  split_ifs with e
  exacts [a e, b e]
theorem mem (a : Runs h pre p s P) : ∀ r ∈ (lawWith h p s).support, P r.1 r.2 := by
  induction p generalizing s with
  | ret _ => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (a b) r hb
  | ask x k ih => intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (a.2 y hy) r hb
theorem mean_le' {Φ : σ → ℝ≥0∞} (hh : ∀ x s, pre x s → mean (h x s) (fun r => Φ r.2) ≤ Φ s) (a : Runs h pre p s P) :
    mean (lawWith h p s) (fun r => Φ r.2) ≤ Φ s := by
  induction p generalizing s with
  | ret _ => exact (mean_pure _ _).le
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (a b))
  | ask x k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r m => ih r.1 (a.2 r m)).trans (hh x s a.1))
end Runs
theorem Walk.runs {h : (x : Q) → σ → PMF (R x × σ)} {pre : Q → σ → Prop} {ok : Q → Prop} {I : σ → Prop} {p : Prog Q R α} {P : α → Prop}
    (w : Walk ok p P) (hh : ∀ x s, ok x → I s → pre x s ∧ ∀ r ∈ (h x s).support, I r.2) {s : σ} (i : I s) :
    Runs h pre p s fun a s' => P a ∧ I s' := by
  induction p generalizing s with
  | ret _ => exact ⟨w, i⟩
  | draw _ _ ih => exact fun b => ih b (w b) i
  | ask x _ ih => exact ⟨(hh x s w.1 i).1, fun r m => ih r.1 (w.2 _) ((hh x s w.1 i).2 r m)⟩
theorem Walk.mem {h : (x : Q) → σ → PMF (R x × σ)} {ok : Q → Prop} {p : Prog Q R α} {P : α → Prop} (w : Walk ok p P) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, P r.1 := fun r m =>
  ((w.runs (pre := fun _ _ => True) (I := fun _ => True) (fun _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩) trivial).mem r m).1
theorem Runs.right {h : (x : Q' ⊕ Q) → σ → PMF (Two R' R x × σ)} {pre : Q' ⊕ Q → σ → Prop} {p : Prog Q R α} {s : σ} {P : α → σ → Prop}
    (a : Runs (R := R) (fun x => h (.inr x)) (fun x => pre (.inr x)) p s P) :
    Runs h pre (p.via fun x => Common.call (R := Two R' R) (.inr x)) s P := by
  induction p generalizing s with
  | ret _ => exact a
  | draw _ _ ih => exact fun b => ih b (a b)
  | ask _ _ ih => exact ⟨a.1, fun r m => ih r.1 (a.2 r m)⟩

/-! ## Notes -/

theorem under_noting (h : (x : Q) → σ → PMF (R x × σ)) (f : (x : Q) → R x → β → β) (x : Q) (b : β) (s : σ) :
    under h (noting f) x (b, s) = (h x s).map fun r => (r.1, f x r.1 b, r.2) := by
  simp only [under, noting, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
theorem law_noting (W : Env Q R) (f : (x : Q) → R x → β → β) (b : β) (p : Prog Q R α) : (W.served (noting f) b).law p = W.law p := by
  have e (s : β × W.σ) := lawWith_abs (h := under W.answer (noting f)) (h' := W.answer) Prod.snd (fun x s => by
    rw [under_noting, PMF.map_comp]
    exact PMF.map_id _) p s
  refine ext_mean fun φ => ?_
  simp only [Env.mean_law, Env.served, mean_map]
  exact congrArg _ (funext fun s => by rw [← e (b, s), mean_map])
theorem mem_under {τ : Type} {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {x s t r}
    (m : r ∈ (under g k x (s, t)).support) : ((r.1, r.2.1), r.2.2) ∈ (lawWith g (k x s) t).support := by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  exact ha
/-- An invariant that reads the set of values so far holds at the end for a set within each bound on this set. -/
theorem few_run {h : (x : Q) → σ → PMF (R x × σ)} {f : (c : Q) → R c → Option β} {J : Finset β → σ → Prop}
    (hh : ∀ x s S, J S s → ∀ r ∈ (h x s).support, J (S ∪ (f x r.1).toFinset) r.2) (p : Prog Q R α) {S s} (i : J S s) :
    ∀ r ∈ (lawWith h p s).support, ∃ S', J S' r.2 ∧ ∀ m, Few f m p S → #S' ≤ m := by
  induction p generalizing s S with
  | ret _ => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨S, i, fun _ a => a⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨S', a, c⟩ := ih b i r hb
    exact ⟨S', a, fun m e => c m (e b)⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨S', a, c⟩ := ih y.1 (hh x s S i y hy) r hb
    exact ⟨S', a, fun m e => c m (e _)⟩
end ExactSeeds.Prep.Key.Draws
