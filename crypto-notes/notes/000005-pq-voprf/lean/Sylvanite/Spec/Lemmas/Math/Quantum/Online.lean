import Sylvanite.Spec.Lemmas.Math.Quantum.SearchMore
import Sylvanite.Spec.Lemmas.Math.Quantum.Extract
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Extract
/-!
Games with marks (`toE`, `mark`, `guard`), rules for `Tri`, and online extraction: the square root of a real game's
value is bounded by that of the guarded game plus error terms.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Function Privacy
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}
  {α α' β E : Type}
/-! ### Building games with marks -/

/-- A game without marks. -/
def toE (c : GameX R M β α) : GameE R M β E α :=
  c.subst fun x => Comp.ask (Q := CX R M β ⊕ E) (R := SumR CR fun _ => Unit) (.inl x)

def mark (a : E) : GameE R M β E Unit :=
  Comp.ask (Q := CX R M β ⊕ E) (R := SumR CR fun _ => Unit) (.inr a)

variable {g : E → Part R → β} {ok : E → β → Prop}

@[simp] theorem skip_toE (c : GameX R M β α) : skip (toE (E := E) c) = c := by
  simp [skip, toE, Comp.subst_subst, Comp.subst_ask_id]
@[simp] theorem skip_mark (a : E) : skip (mark (R := R) (M := M) (β := β) a) = pure () := rfl
@[simp] theorem skip_bind (c : GameE R M β E α) (k : α → GameE R M β E α') :
    skip (c >>= k) = skip c >>= fun a => skip (k a) := Comp.subst_bind ..
theorem guard_bind (c : GameE R M β E α) (k : α → GameE R M β E α') :
    guard g ok (c >>= k) = guard g ok c >>= fun o => o.elim (pure none) fun a => guard g ok (k a) := by
  induction c with
  | pure a => rfl
  | sample p k' ih => simp only [Comp.sample_bind, guard, ih]
  | query x k' ih =>
    rcases x with x | a <;> simp only [Comp.query_bind, guard, ih]
    congr 1; funext b; split_ifs <;> rfl

theorem guard_toE (c : GameX R M β α) : guard g ok (toE c) = some <$> c := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  | query x k ih => exact congrArg (Comp.query x) (funext ih)

theorem cost_guard {w : CX R M β → ℕ} (hw : ∀ a, w (.inr (g a)) = 0) {c : GameE R M β E α} {n}
    (h : c.Cost (Sum.elim w fun _ => 0) n) : (guard g ok c).Cost w n := by
  induction h with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ ih
  | query x k n _ ih =>
    rcases x with x | a
    · exact .query _ _ _ ih
    · refine .query' (n := n) (fun b => ?_) (by simp [hw])
      split_ifs
      · exact ih ()
      · exact .pure _ _

theorem costE_guard {d : CX R M β → ℝ≥0∞} (hd : ∀ a, d (.inr (g a)) = 0) {c : GameE R M β E α} {e}
    (h : c.CostE (Sum.elim d fun _ => 0) e) : (guard g ok c).CostE d e := by
  induction h with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ ih
  | query x k e e' _ he ih =>
    rcases x with x | a
    · exact .query _ _ _ _ ih he
    · refine .query _ _ e _ (fun b => ?_) (by simpa [hd] using he)
      split_ifs
      · exact ih ()
      · exact .pure _ _

/-! ### Rules for `Tri` -/
variable {pre : E → Log Q R → Prop}

theorem Tri.bind {c : GameE R M β E α} {k : α → GameE R M β E α'} {L post}
    (h : Tri pre c L fun a L' => Tri pre (k a) L' post) : Tri pre (c >>= k) L post := by
  induction c generalizing L with
  | pure a => exact h
  | sample p k' ih => exact fun b hb => ih b (h b hb)
  | query x k' ih =>
    rcases x with (((I | q) | (q | ⟨q, r⟩)) | g') | a
    · exact fun r => ih r (h r)
    · exact fun r => ih r (h r)
    · exact fun r => ⟨fun e => ih r ((h r).1 e), fun e => ih r ((h r).2 e)⟩
    · exact ih () h
    · exact fun r => ih r (h r)
    · exact ⟨h.1, ih () h.2⟩

theorem Tri.mono {c : GameE R M β E α} {L} {post post' : α → Log Q R → Prop}
    (h : Tri pre c L post) (hp : ∀ a L, post a L → post' a L) : Tri pre c L post' := by
  induction c generalizing L with
  | pure a => exact hp _ _ h
  | sample p k' ih => exact fun b hb => ih b (h b hb)
  | query x k' ih =>
    rcases x with (((I | q) | (q | ⟨q, r⟩)) | g') | a
    · exact fun r => ih r (h r)
    · exact fun r => ih r (h r)
    · exact fun r => ⟨fun e => ih r ((h r).1 e), fun e => ih r ((h r).2 e)⟩
    · exact ih () h
    · exact fun r => ih r (h r)
    · exact ⟨h.1, ih () h.2⟩

/-- A program without marks meets every `pre`. -/
theorem Tri.toE (c : GameX R M β α) (L) : Tri pre (toE c) L fun _ _ => True := by
  induction c generalizing L with
  | pure a => trivial
  | sample p k ih => exact fun b _ => ih b L
  | query x k ih =>
    rcases x with ((I | q) | (q | ⟨q, r⟩)) | g'
    · exact fun r => ih r L
    · exact fun r => ih r L
    · exact fun r => ⟨fun _ => ih r L, fun _ => ih r _⟩
    · exact ih () _
    · exact fun r => ih r L

/-- After a coin-free program has read the oracle, the table determines its result. -/
theorem Tri.reads {p : Comp Q R α} (hp : p.Det) (L) :
    Tri pre (Quantum.toE (toX (M := M) (β := β) (inGame (reads p)))) L
      fun a L' => L'.evalLog p = some a ∧ ∀ q r, L.get q = some r → L'.get q = some r := by
  induction hp generalizing L with
  | pure a => exact ⟨rfl, fun _ _ h => h⟩
  | query q k _ ih =>
    refine fun r => ⟨fun e => (ih r L).mono fun a L' h => ⟨?_, h.2⟩,
      fun e => (ih r _).mono fun a L' h => ⟨?_, fun q' r' e' => h.2 _ _ ?_⟩⟩
    · simp only [Log.evalLog, h.2 _ _ e, Option.bind_some, h.1]
    · simp only [Log.evalLog, h.2 q r (Log.get_cons_self ..), Option.bind_some, h.1]
    · rwa [Log.get_cons_ne fun h => by subst h; simp [e] at e']

/-! ### Online extraction -/
variable {Good : Part R → Prop} {rel rel' : Q → Prop} {s : ℕ} {d : CX R M β → ℝ≥0∞} {Dl : ℝ≥0∞}

theorem search_badW (hD : Dep Good rel) (hd : ∀ x, Step Good rel s x (d x)) {c : GameX R M β α}
    {T t : ℕ} (hT : c.Cost (wqX rel) T) (hc : c.CostE d Dl) (ht : t + T ≤ s) {L ψ}
    (hs : Supp rel t L ψ) (hg : OnGood Good L ψ) :
    wp (c.sim coX L) (fun o => badW Good o.2) ψ ≤ Dl ^ 2 * nsq ψ := by
  have h := search_amp hD hd hT hc ht (f := fun o => badW Good o.2) (fun o => Eff.proj _) hs hg
  have z : wp (c.sim (coG Good) L) (fun o => badW Good o.2) ψ = 0 :=
    wp_zero_of_always ((Always.sim (Inv := OnGood Good) (fun x L ψ _ =>
      coG_always (.of_forall _ (fun _ _ _ _ h => h) ψ)) c hg).mono fun o φ h => badW_eq_zero h)
  rw [z, rt_zero, zero_add] at h
  simpa only [mul_pow, rt_sq] using le_sq_of_rt_le h

/-- The generic part of online extraction, an upper bound on the real game `skip c`. `guard g ok c`
measures at each of `n` marks and stops if the outcome is not `ok`, which happens only in views that
are not `Good`. It drops the outcome, and its weight may be below one; `guard_le_run` passes the
outcome on. Programming inside `rel` forces `d ≥ 1`. -/
theorem online_search {e : ℝ≥0∞} (hg : ∀ a, Insens rel' e (g a))
    (h : ∀ a L (db : Db R M), pre a L → Good (view L db) → ok a (g a (view L db)))
    (hD : Dep Good rel) (hd : ∀ x, Step Good rel s x (d x)) (hd₀ : ∀ a, d (.inr (g a)) = 0)
    {c : GameE R M β E α} {T T' n t : ℕ} (hT : c.Cost (Sum.elim (wqX rel) fun _ => 0) T)
    (hE : c.CostE (Sum.elim d fun _ => 0) Dl) (hT' : c.Cost (wx rel') T') (hn : c.Cost wm n)
    (ht : t + T ≤ s) {L post} (hc : Tri pre c L post) {ψ} (hs : Supp rel t L ψ)
    (h0 : OnGood Good L ψ) {v : α → ℝ≥0∞} (hv : ∀ a, v a ≤ 1) :
    rt (wp ((skip c).sim coX L) (out fun o => v o.1) ψ) ≤
      rt (wp ((guard g ok c).sim coX L) (out fun o => o.1.elim 0 v) ψ + Dl ^ 2 * nsq ψ) +
        T' * (8 * rt (2 * n * e)) * rt (nsq ψ) :=
  online hg h hT' hn hc (search_badW hD hd (cost_guard (fun _ => rfl) hT) (costE_guard hd₀ hE)
    ht hs h0) hv

/-- The same for the law of a game `c₀` on the random oracle. -/
theorem online_law {e : ℝ≥0∞} (hg : ∀ a, Insens rel' e (g a))
    (h : ∀ a L (db : Db R M), pre a L → Good (view L db) → ok a (g a (view L db)))
    (hD : Dep Good rel) (hd : ∀ x, Step Good rel s x (d x)) (hd₀ : ∀ a, d (.inr (g a)) = 0)
    {c : GameE R M β E α} {c₀ : Game R M α} (hc₀ : skip c = toX β c₀) {T' n : ℕ}
    (hT : c.Cost (Sum.elim (wqX rel) fun _ => 0) s) (hE : c.CostE (Sum.elim d fun _ => 0) Dl)
    (hT' : c.Cost (wx rel') T') (hn : c.Cost wm n) {post} (hc : Tri pre c [] post)
    (h0 : Good fun _ => none) {v : α → ℝ≥0∞} (hv : ∀ a, v a ≤ 1) :
    rt (Ex (law c₀) v) ≤
      rt (wp ((guard g ok c).sim coX []) (out fun o => o.1.elim 0 v) (start R M) + Dl ^ 2) +
        T' * (8 * rt (2 * n * e)) := by
  have emp : ∀ b, start R M b ≠ 0 → b.2 = fun _ => none := fun b hb => by
    by_contra hn; exact hb (if_neg hn)
  have := online_search (t := 0) (ψ := start R M) hg h hD hd hd₀ hT hE hT' hn (zero_add _).le hc
    (fun b hb => by simp [size, emp b hb])
    (fun b hb => by
      have : view [] b.2 = fun _ => none := by funext c; simp [view, emp b hb, Log.get]
      rwa [this]) hv
  rwa [hc₀, sim_toX, nsq_start, rt_one, mul_one, mul_one, ← cval, ← law_eq_cval] at this

end Sylvanite.Quantum
