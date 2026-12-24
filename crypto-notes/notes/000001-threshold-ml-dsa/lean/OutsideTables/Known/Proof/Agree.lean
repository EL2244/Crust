import OutsideTables.Known.Proof.Orders
import Common.Tools.Law

/-! # Programs that agree until both are won -/
noncomputable section
namespace OutsideTables.Wire.Known
open Common Function Classical
variable {Q Q' α σ τ γ : Type} {R : Q → Type} {R' : Q' → Type}

inductive Agree : Prog Q R Prop → Prog Q R Prop → Prop
  | won {p q} : Leaves id p → Leaves id q → Agree p q
  | ret (a) : Agree (.ret a) (.ret a)
  | draw {β} (l : PMF β) {k k'} : (∀ b, Agree (k b) (k' b)) → Agree (.draw l k) (.draw l k')
  | ask (x) {k k'} : (∀ b, Agree (k b) (k' b)) → Agree (.ask x k) (.ask x k')
theorem Agree.refl (p : Prog Q R Prop) : Agree p p := by
  induction p with
  | ret a => exact .ret a
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem Agree.bind {P : γ → Prop} {c : Prog Q R γ} (l : Leaves P c) {f g : γ → Prog Q R Prop} (h : ∀ r, P r → Agree (f r) (g r)) : Agree (c >>= f) (c >>= g) := by
  induction c with
  | ret a => exact h a l
  | draw q _ ih => exact .draw q fun b => ih b (l b)
  | ask x _ ih => exact .ask x fun b => ih b (l b)
theorem Agree.serve {p q : Prog Q R Prop} (h : Agree p q) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Agree (Prod.fst <$> p.serve k s) (Prod.fst <$> q.serve k s) := by
  induction h generalizing s with
  | won a b => exact .won (leaves_map (leaves_serve a k s)) (leaves_map (leaves_serve b k s))
  | ret a => exact .ret a
  | draw l _ ih => exact .draw l fun b => ih b s
  | ask x _ ih =>
    show Agree (_ <$> (k x s >>= _)) (_ <$> (k x s >>= _))
    rw [map_bind, map_bind]; exact .bind (leaves_true _) fun r _ => ih r.1 r.2
theorem won_law {p : Prog Q R Prop} (l : Leaves id p) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) : (lawWith h p s).map Prod.fst = .pure True := by
  induction p generalizing s with
  | ret a => rw [lawWith, PMF.pure_map, eq_true (show a from l)]
  | draw q k ih => simp only [lawWith, PMF.map_bind, ih _ (l _), PMF.bind_const]
  | ask x k ih => simp only [lawWith, PMF.map_bind, ih _ (l _), PMF.bind_const]
theorem Agree.law {p q : Prog Q R Prop} (a : Agree p q) (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) :
    (lawWith h p s).map Prod.fst = (lawWith h q s).map Prod.fst := by
  induction a generalizing s with
  | won a b => rw [won_law a, won_law b]
  | ret a => rfl
  | draw l _ ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x _ ih => simp only [lawWith, PMF.map_bind, ih]
theorem Agree.pr {p q : Prog Q R Prop} (a : Agree p q) (E : Env Q R) : E.Pr p = E.Pr q := by
  simp only [Env.Pr, Env.law, a.law]
theorem leaves_host {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (k : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw _ _ ih => exact fun b => ih b s hs
  | ask x _ ih => exact leaves_bind (k x s hs) fun r hr => ih r.1 r.2 hr
/-- Two hosts agree through a map of states until a mark is set, which stays in both and wins. -/
theorem agree_until (I : σ → Prop) (Bad : σ → Prop) (Bad' : τ → Prop) (abs : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, I s → ¬ Bad s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s) ∧ Leaves (fun r => Bad r.2 ∨ I r.2) (h x s))
    (b : ∀ x s, Bad s → Leaves (fun r => Bad r.2) (h x s)) (b' : ∀ x t, Bad' t → Leaves (fun r => Bad' r.2) (h' x t)) (m : ∀ s, Bad s → Bad' (abs s))
    {f : α × σ → Prog Q' R' Prop} {f' : α × τ → Prog Q' R' Prop} (same : ∀ a s, f (a, s) = f' (a, abs s)) (w : ∀ r, Bad r.2 → Leaves id (f r))
    (w' : ∀ r, Bad' r.2 → Leaves id (f' r)) (p : Prog Q R α) (s : σ) (hs : Bad s ∨ I s) : Agree (p.serve h s >>= f) (p.serve h' (abs s) >>= f') := by
  induction p generalizing s with
  | ret a => show Agree (f (a, s)) (f' (a, abs s)); rw [same]; exact .refl _
  | draw l _ ih => exact .draw l fun c => ih c s hs
  | ask x k ih =>
    by_cases c : Bad s
    · exact .won (leaves_bind (leaves_host b _ s c) w) (leaves_bind (leaves_host b' _ _ (m s c)) w')
    obtain ⟨e₁, e₂⟩ := e x s (hs.resolve_left c) c
    show Agree ((h x s >>= _) >>= f) ((h' x (abs s) >>= _) >>= f')
    rw [← e₁, bind_map_left, bind_assoc, bind_assoc]
    exact .bind e₂ fun r hr => ih r.1 r.2 hr

end OutsideTables.Wire.Known
