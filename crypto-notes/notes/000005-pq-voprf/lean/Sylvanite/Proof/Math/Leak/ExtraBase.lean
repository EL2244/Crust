import Sylvanite.Spec.Leak.Extra
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Final.TransferRefine
/-! A told adversary under a fixed hash function, and its counts. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak Leak' : Type} {M : Model Q R} {H : ∀ q, R q}
  {E : View → Comp Q R (Leak → Leak')} {e : View → Leak → Leak'} {α : Type}

theorem gives_views (hE : ∀ v, Gives H (E v) (e v)) (vs : List View) : Gives H (vs.mapM E) (vs.map e) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have ih : _ = _ := ih
    have : _ = _ := hE v
    show _ = _
    rw [List.mapM_cons]
    simp only [eval_bind, this, ih, PMF.pure_bind]; rfl

theorem eval_completed (hE : ∀ v, Gives H (E v) (e v)) (v) (c : Comp Q R (Leak × α)) :
    (completed E v c).eval H = (c.eval H).map fun r => (e v r.1, r.2) := by
  have : _ = _ := hE v
  simp only [completed, eval_bind, eval_map, this, PMF.pure_map]; rfl

theorem Lift.mapR {α β γ : Type} {Φ : α → β → Prop} {ε} {v : γ → β} {μ ν}
    (h : Lift (fun a c => Φ a (v c)) ε μ ν) : Lift Φ ε μ (ν.map v) := by
  simpa only [PMF.map_id] using Lift.map_iff (u := id) (v := v) h

variable {G σ σ' : Type} {Ans : Type → G → Type} (T : Teller G Ans)

def Teller.tell (E : View → Comp Q R (Leak → Leak')) (M : Model Q R) (q : G) (s : T.τ) :
    M.Adv G (Ans Leak) (Ans Leak' q × T.τ) := do
  let r ← call (RG := Ans Leak) q
  let fs ← alone (hon ((T.views q r s).mapM E))
  pure (T.attach q fs r, T.next q r s)

theorem Teller.told_eq (A : M.Adv G (Ans Leak') α) :
    T.told E A = Prod.fst <$> wrap (T.tell E M) A T.init := rfl

/-- Each call of `g'` answers as `g` does, with the leakage completed. -/
def Teller.Steps (e : View → Leak → Leak') (g' : ∀ q, σ' → M.Prog (Ans Leak' q × σ'))
    (g : ∀ q, σ → M.Prog (Ans Leak q × σ)) (Φ : σ' → T.τ → σ → Prop) : Prop :=
  ∀ q s' τ s t, Φ s' τ s → Lift (fun o' o =>
    o'.1.1 = T.attach q ((T.views q o.1.1 τ).map e) o.1.1 ∧ Φ o'.1.2 (T.next q o.1.1 τ) o.1.2 ∧ o'.2 = o.2) 0
    ((g' q s').run M.step t) ((g q s).run M.step t)

theorem Teller.run_through (hM : M.Fixed H) (hE : ∀ v, Gives H (E v) (e v))
    (g : ∀ q, σ → M.Prog (Ans Leak q × σ)) (q s t) :
    (through (T.tell E M) g q s).run M.step t = ((g q s.2).run M.step t).map fun o =>
      ((T.attach q ((T.views q o.1.1 s.1).map e) o.1.1, T.next q o.1.1 s.1, o.1.2), o.2) := by
  have h := fun vs => (gives_views hE vs : _ = _)
  simp only [through, Teller.tell, drive_bind, drive_call, drive_alone, run_map, run_bind, hM.hon, h,
    PMF.pure_map, PMF.pure_bind, PMF.map_bind]
  simp only [PMF.map]; congr 1; funext o
  exact PMF.pure_bind ..

/-- The output and the final states of a game, played by `A` on `g'` and by the told `A` on `g`. -/
theorem Teller.lift (hM : M.Fixed H) (hE : ∀ v, Gives H (E v) (e v)) {g' g} {Φ : σ' → T.τ → σ → Prop}
    (h : T.Steps (M := M) e g' g Φ) (A : M.Adv G (Ans Leak') α) {s' s} (hs : Φ s' T.init s) :
    Lift (fun o' o => o'.1 = o.1 ∧ ∃ τ, Φ o'.2 τ o.2) 0
      (M.run (drive g' A s')) (M.run (drive g (T.told E A) s)) := by
  refine run_lift_of fun t => ?_
  rw [told_eq, drive_map, drive_wrap, run_map, run_map, PMF.map_comp]
  have := drive_lift (g := g') (g' := through (T.tell E M) g) (fun s' s => Φ s' s.1 s.2)
    (fun q s' s t hs => by
      rw [T.run_through hM hE]
      exact Lift.mapR (h q s' s.1 s.2 t hs)) A (s := s') (s' := (T.init, s)) hs t
  exact Lift.mapR (this.mono (fun a b h => ⟨h.1, _, h.2.1⟩) le_rfl)

/-! ### Counts -/

theorem cost_views {c : ℕ} (hc : ∀ v, (E v).QBound (c * v.weight)) (vs : List View) :
    (vs.mapM E).QBound (c * (vs.map View.weight).sum) := by
  induction vs with
  | nil => exact Cost.pure ..
  | cons v vs ih =>
    rw [List.mapM_cons, List.map_cons, List.sum_cons, mul_add]
    exact Cost.bind (hc v) fun _ => Cost.bind (m := 0) ih fun _ => Cost.pure ..

theorem Teller.calls {A : M.Adv G (Ans Leak') α} {w n} (h : Calls A w n) : Calls (T.told E A) w n :=
  (Calls.wrap (w := w) (fun q _ => (Calls.call w q).bind (m := 0 + 0) fun _ =>
    (Calls.alone _ w).bind fun _ => Calls.pure ..) h _).map _

theorem Teller.hashes {c : ℕ} (hc : ∀ v, (E v).QBound (c * v.weight)) {w : G → ℕ}
    (hw : ∀ q (r : Ans Leak q) s, ((T.views q r s).map View.weight).sum ≤ w q)
    {A : M.Adv G (Ans Leak') α} {n m} (h : Model.Hashes A n) (h' : Calls A w m) :
    Model.Hashes (T.told E A) (n + c * m) :=
  (Hashes.wrap (w := fun q => c * w q) (fun q s => ((Hashes.call q).bind (m := c * w q + 0) fun r =>
    ((Hashes.hon (cost_views hc _)).mono (Nat.mul_le_mul_left _ (hw q r s))).bind
      fun _ => Hashes.pure ..).mono (by omega)) h (h'.smul c) _).map _

end Sylvanite.Final
