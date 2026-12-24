import Quantum.Proof.BaseLaw
import Rime.BoundSessions.Proof.Sessions.ShareHideLe
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
open scoped ENNReal
variable {Q Q' Z Z' σ σ' α Y : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
def lazyHost (ν : (z : Z) → PMF (V z)) : Host V (Tab V) := fun z T => lazyT ν (call z) T
theorem law_lazy (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) : lawWith (lazyHost ν) p T = lazyT ν p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask z k ih =>
    exact (congrArg (lazyT ν (call z) T).bind (funext fun r : V z × Tab V => ih r.1 r.2)).trans (lazyT_bind (call z) k T).symm
def beneath (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (w : (x : Q) → σ → Prog Z V (R x × σ)) :
    Host (Two R V') (σ × Tab V × Tab V')
  | .inl x, u => (lazyT ν (w x u.1) u.2.1).map fun r => (r.1.1, r.1.2, r.2, u.2.2)
  | .inr z, u => (lazyT ν' (call z) u.2.2).map fun r => (r.1, u.1, u.2.1, r.2)
theorem law_beneath (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (w : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog (Q ⊕ Z') (Two R V') α) (s : σ) (T : Tab V) (T' : Tab V') : lazyT ν ((p.serve (keeps ν') T').serve w s) T =
      (lawWith (beneath ν ν' w) p (s, T, T')).map fun r => (((r.1, r.2.2.2), r.2.1), r.2.2.1) := by
  induction p generalizing s T T' with
  | ret a => simp only [lawWith, PMF.pure_map]; rfl
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s T T')).trans (PMF.map_bind ..).symm
  | ask c k ih =>
    rcases c with x | z
    · refine (lazyT_bind (w x s) (fun r => ((k r.1).serve (keeps ν') T').serve w r.2) T).trans ?_
      simp only [lawWith, beneath, PMF.map_bind, PMF.bind_map]
      exact congrArg _ (funext fun r => ih _ _ _ _)
    · simp only [lawWith, beneath, PMF.map_bind, PMF.bind_map, Prog.serve, keeps, call]
      cases e : T' z with
      | some v => rw [lazyT_ask_some _ e, lazyT_ret, PMF.pure_bind]; exact ih v s T T'
      | none =>
        rw [lazyT_ask_none _ e, PMF.bind_bind]
        exact congrArg (ν' z).bind (funext fun v => by rw [lazyT_ret, PMF.pure_bind]; exact ih v s T _)
def peek (μ : PMF Y) (o : Option Y) (t : σ) (a : Y → σ) : PMF (Y × σ) := o.elim (μ.map fun v => (v, a v)) fun v => .pure (v, t)
theorem lazyT_call (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    lazyT ν (call z) T = peek (ν z) (T z) T fun v => update T z (some v) := by
  cases e : T z with
  | some v => exact lazyT_ask_some _ e
  | none => exact lazyT_ask_none _ e
theorem peek_map (μ : PMF Y) (o : Option Y) (t : σ) (a : Y → σ) (f : σ → σ') :
    (peek μ o t a).map (fun r => (r.1, f r.2)) = peek μ o (f t) fun v => f (a v) := by
  cases o with
  | some v => exact PMF.pure_map ..
  | none => exact PMF.map_comp ..
variable {h : Host R σ} {h' : Host R' σ'} {t : σ} {t' : σ'}
theorem law_call (x : Q) (t : σ) : lawWith h (call x) t = h x t := PMF.bind_pure _
theorem avg_map' {β : Type} (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := by
  rw [PMF.map, avg_bind']; exact congrArg _ (funext fun a => avg_pure _ _)
theorem Le.peek {p : Prog Q R Y} {p' : Prog Q' R' Y} {μ : PMF Y} {o : Option Y} {a : Y → σ} {a' : Y → σ'}
    {J : Y → σ → Y → σ' → Prop} (e : lawWith h p t = Share.peek μ o t a) (e' : lawWith h' p' t' = Share.peek μ o t' a')
    (old : ∀ v, J v t v t') (new : ∀ v, o = none → J v (a v) v (a' v)) : Le h h' p t p' t' J := fun F F' le => by
  rw [e, e']
  cases o with
  | some v => exact (avg_pure _ F).le.trans ((le _ _ _ _ (old v)).trans (avg_pure _ F').ge)
  | none =>
    simp only [Share.peek, Option.elim, avg_map']
    exact avg_le_avg _ fun v _ => le _ _ _ _ (new v rfl)
theorem law_sample (μ : PMF Y) (t : σ) : lawWith h (sample μ) t = peek μ none t fun _ => t := rfl
theorem via_call (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem Le.over {low : (z : Z) → Prog Q R (V z)} {low' : (z : Z) → Prog Q' R' (V z)} {I : σ → σ' → Prop} {ok : Z → Bool}
    (l : ∀ z u u', ok z → I u u' → Le h h' (low z) u (low' z) u' fun a v a' v' => a' = a ∧ I v v') {P : α → Prop} (p : Prog Z V α)
    (c : Law.Calls (!ok ·) p 0) (lv : Leaves P p) : ∀ t t', I t t' → Le h h' (p.via low) t (p.via low') t'
      fun a v a' v' => a' = a ∧ P a ∧ I v v' := by
  induction p with
  | ret a => exact fun _ _ i => .pure ⟨rfl, lv, i⟩
  | draw q k ih =>
    intro t t' i F F' le
    show avg (q.bind _) F ≤ avg (q.bind _) F'
    rw [avg_bind', avg_bind']; exact avg_le_avg _ fun b hb => ih b (c b hb) (lv b) t t' i F F' le
  | ask z k ih =>
    have o : ok z := by simpa using c.1
    exact fun t t' i => Le.bind (l z t t' o i) fun a v a' v' j => by
      rw [j.1]; exact ih a (by simpa using c.2 a) (lv a) v v' j.2
variable {ρ : Row} {W : World ρ.n}
def Low.plain : Low ρ W → Bool | .tok _ => false | _ => true
def Low.isMk : Low ρ W → Bool | .mk .. => true | _ => false
theorem inner_calls (i S a lab v K) : Law.Calls (!Low.isMk ·) (inner (ρ := ρ) (W := W) i S a lab v K) 0 := by
  refine Law.calls_map.2 ?_
  have (n : ℕ) (f : Fin n → L ρ W (Vec 5 Fq)) (h : ∀ j, Law.Calls (!Low.isMk ·) (f j) 0) : Law.Calls (!Low.isMk ·) (each n f) 0 := by
    simpa using Quantum.calls_each h
  exact this _ _ fun j => by split <;> [exact ⟨le_rfl, fun _ => trivial⟩; trivial]
theorem inner_leaves (i S a lab v K) : Leaves (fun r => r.2 = K) (inner (ρ := ρ) (W := W) i S a lab v K) := by
  have (β : Type) (p : L ρ W β) (f : β → Vec 5 Fq) : Leaves (fun r : Vec 5 Fq × Kept ρ W => r.2 = K) ((fun m => (f m, K)) <$> p) := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact ih
    | ask x k ih => exact ih
  exact this ..
theorem chance_lazy (T : Tools) {I σ₀ β : Type} (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ₀))
    (a : (x : Q) → σ₀ → Prog Z V (R x × σ₀)) (l : β → σ₀ → Prog Z V Bool) (A : I → Prog Q R β) :
    (Game.on ν f a l).chance A = (avg (lawWith (lazyHost ν) (play f a l A) fun _ => none) fun r => indB r.1).toReal := by
  rw [(T.fixes _ _ _ _ _ _ _ ν f a l A).2.1, law_lazy, lazy_eq_map]
  congr 1
  rw [← avg_map' _ Prod.fst indB]
  simp [avg, indB]
theorem avg_ne_top (p : PMF α) {F : α → ℝ≥0∞} (e : ∀ a, F a ≤ 1) : avg p F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le e)
theorem ind_le_one (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
end Rime.BoundSessions.Share
