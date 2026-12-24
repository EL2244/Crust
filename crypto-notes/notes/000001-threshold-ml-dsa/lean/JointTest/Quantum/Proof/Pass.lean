import Quantum.Lift.Statement.Circuits
import Common.Hops.Main
import Common.Tools.Law
/-! # Gains pass through classical code that forwards the calls of oracles -/
noncomputable section
namespace JointTest.Quantum.Proof
open Common Common.Hop Classical _root_.Quantum
variable {I J Q G α β γ σ : Type} {R : Q → Type} {RG : G → Type} {o : Q → Bool} {a : G → Bool}

/-- A program on the calls below, as code of a layer with no oracle of its own. -/
def up (p : Prog G RG γ) : Prog (G ⊕ Empty) (Two RG Nothing) γ := p.via fun y => call (R := Two RG Nothing) (.inl y)
/-- Classical code as a layer with no oracle of its own. -/
def plain (c : Code I R α J RG β) : Layer I R α J RG β :=
  ⟨c.σ, Empty, Nothing, fun _ => .pure (), fun j => up (c.first j), fun x s => up (c.host x s), fun r s => up (c.last r s)⟩
theorem aside_up (ν : (z : Empty) → PMF (Nothing z)) (p : Prog G RG γ) : aside ν (up p) = p := by
  have all (T) : (up p).serve (keeps ν) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  rw [aside, all, Functor.map_map]; exact id_map _
theorem plain_run (c : Code I R α J RG β) (A : I → Prog Q R α) : (plain c).run A = c.run A := funext fun j => by
  rw [← aside_up (fun _ => .pure ()) (c.run A j)]
  simp only [Layer.run, plain, Code.run, up, Common.via_bind, Common.via_serve]
  rfl
theorem spends_up {c : G ⊕ Empty → Bool} {p : Prog G RG γ} {n} {P : γ → ℕ → Prop} (h : Law.Spends (fun y => c (.inl y)) p n P) :
    Law.Spends c (up p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- Each marked call is answered by a value or by one marked call, with no change of state. -/
def Forwards (o : Q → Bool) (a : G → Bool) (host : (x : Q) → σ → Prog G RG (R x × σ)) : Prop := ∀ x s, o x →
  (∃ r, host x s = pure (r, s)) ∨ ∃ (y : G) (m : RG y → R x), a y ∧ host x s = (fun v => (m v, s)) <$> call y
theorem profile_plain {c : Code I R α J RG β} (fw : Forwards o a c.host) : (plain c).Profile o a id := fun x s hx => by
  rcases fw x s hx with ⟨r, e⟩ | ⟨y, m, hy, e⟩
  · exact ⟨pure r, by simp only [plain, e]; rfl, fun _ => trivial⟩
  · exact ⟨.ask (.inl y) fun v => .ret (m v), by simp only [plain, e]; rfl, fun _ => ⟨hy, le_rfl, fun _ => trivial⟩⟩
theorem steps_plain {c : Code I R α J RG β} {m : G → Bool} {Inv : c.σ → Prop} {w : ℕ}
    (first : ∀ j, Law.Spends m (c.first j) w fun y _ => Inv y.2)
    (host : ∀ x s, ¬ o x → Inv s → Law.Spends m (c.host x s) w fun y _ => Inv y.2) (last : ∀ r s, Inv s → Law.Calls m (c.last r s) w) :
    (plain c).Steps o (onBelow m) Inv w :=
  ⟨fun j => spends_up (first j), fun x s hx h => spends_up (host x s hx h),
    fun r s h => Law.calls_iff.2 (spends_up (Law.calls_iff.1 (last r s h)))⟩
/-- Gains and counts of messages behind code that forwards, whose steps make at most `w` marked calls and `w'` others. -/
theorem pass_code {c : Code I R α J RG β} (s₀ : c.σ) (fw : Forwards o a c.host) {A : I → Prog Q R α} {v : Gains} {N w w' : ℕ} {Inv Inv'}
    (st : (plain c).Steps o (onBelow a) Inv w) (st' : (plain c).Steps o (onBelow (!a ·)) Inv' w') (b : v.Bounds o A) (s : Sends o A N) :
    (v.under id (w * (N + 2))).Bounds a (c.run A) ∧ Sends a (c.run A) (w' * (N + 2)) := by
  have p := Hop.passes _ _ _ _ _ _ _ _ (plain c) o a id (profile_plain fw)
  rw [← plain_run]
  exact ⟨p.1 ⟨s₀⟩ A v _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ s).1 _ _ st) b, p.2.1 A _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ s).1 _ _ st')⟩
theorem under_id (v : Gains) : v.under id 0 = v := by cases v; simp [Gains.under]
/-- A program that only renames the calls keeps its gains. -/
theorem bounds_via {A : I → Prog Q R α} {v : Gains} {N : ℕ} (f : J → I) (k : (x : Q) → Prog G RG (R x))
    (fw : ∀ x, o x → ∃ (y : G) (m : RG y → R x), a y ∧ k x = m <$> call y) (quiet : ∀ x, ¬ o x → Law.Calls a (k x) 0)
    (b : v.Bounds o A) (s : Sends o A N) : v.Bounds a fun j => (A (f j)).via k := by
  let c : Code I R α J RG α := ⟨Unit, fun j => pure (f j, ()), fun x s => (·, s) <$> k x, fun r _ => pure r⟩
  have e : c.run A = fun j => (A (f j)).via k := funext fun j => by
    simp only [Code.run, c, pure_bind]
    generalize A (f j) = p
    induction p with
    | ret a => rfl
    | draw l g ih => exact congrArg _ (funext ih)
    | ask x g ih =>
      simp only [Prog.serve, Prog.via, Law.map_eq, Prog.bind_eq, Law.bind_assoc] at ih ⊢
      exact congrArg _ (funext fun r => ih r)
  have p := Hop.passes _ _ _ _ _ _ _ _ (plain c) o a id (profile_plain fun x s hx =>
    let ⟨y, m, hy, e⟩ := fw x hx; .inr ⟨y, m, hy, by simp only [c, e, Functor.map_map]⟩)
  have := p.1 ⟨()⟩ A v _ ((Hop.owns _ _ _ _ _ _ _ _ _ _ _ _ _ s).1 (fun _ => True) 0 (steps_plain (fun _ => trivial)
    (fun x _ hx _ => Law.spends_map.2 (Law.calls_iff.1 (quiet x hx))) fun _ _ _ => trivial)) b
  rwa [zero_mul, under_id, plain_run, e] at this
/-- The gains hold at each input. -/
theorem bounds_at {A : I → Prog Q R α} {v : Gains} {N : ℕ} (b : v.Bounds o A) (s : Sends o A N) (i : I) :
    v.Bounds o fun _ : Unit => A i := by
  have := bounds_via (a := o) (fun _ : Unit => i) call (fun x hx => ⟨x, id, hx, (id_map _).symm⟩)
    (fun x hx => ⟨by simp [hx], fun _ => trivial⟩) b s
  simpa only [via_self] using this
/-- A step in root form, as a sum. -/
theorem le_of_near {l r x e : ℝ} (h : Near l r x e) (l1 : l ≤ 1) (r0 : 0 ≤ r) : l ≤ r + (max e 0 + 2 * |x| + |x| ^ 2) := by
  have a : √l ≤ √(r + max e 0) + |x| := h.trans (add_le_add (Real.sqrt_le_sqrt (by gcongr; exact le_max_left ..)) (le_abs_self x))
  have p : 0 ≤ r + max e 0 := add_nonneg r0 (le_max_right ..)
  have x0 := abs_nonneg x
  rcases le_total 1 (r + max e 0) with big | small
  · nlinarith
  rcases le_total l 0 with neg | pos
  · nlinarith
  have s1 : √(r + max e 0) ≤ 1 := Real.sqrt_le_one.2 small
  have := pow_le_pow_left₀ (Real.sqrt_nonneg l) a 2
  rw [Real.sq_sqrt pos, add_sq, Real.sq_sqrt p] at this
  nlinarith [Real.sqrt_nonneg (r + max e 0)]
end JointTest.Quantum.Proof
