import Flurry.Proof.Base
import Flurry.Proof.Base.BaseOra
import Common.Prog
import Common.Oracle
import Common.Laws
import Common.OracleGames.Proof.Law
/-! # Dealing: tools on paths, on cells that are read once, and on acts that ignore a part of the state -/
noncomputable section
open Common
namespace Flurry.Deal
open Classical Finset Function
open scoped ENNReal
variable {Q Z σ τ α β : Type} {R : Q → Type} {V : Z → Type}

/-! ## Paths -/
/-- Each call on each path passes ok, and each result meets P. -/
def Walks (ok : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Walks ok P (k b)
  | .ask x k => ok x ∧ ∀ r, Walks ok P (k r)
variable {ok : Q → Prop}
theorem Walks.bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Walks ok P p)
    (hf : ∀ a, P a → Walks ok P' (f a)) : Walks ok P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem Walks.map {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (hp : Walks ok P p)
    (hf : ∀ a, P a → P' (f a)) : Walks ok P' (f <$> p) := hp.bind hf
theorem Walks.leaves {P : α → Prop} {p : Prog Q R α} (h : Walks ok P p) : Leaves P p := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h.2 v)
theorem walks_call {x : Q} (h : ok x) : Walks (R := R) ok (fun _ => True) (call x) := ⟨h, fun _ => trivial⟩
theorem walks_sample (p : PMF α) : Walks (R := R) ok (fun _ => True) (sample p) := fun _ => trivial
/-- The act keeps J on each path, and its calls pass ok. -/
structure Holds (ok : Q → Prop) (J : σ → Prop) (p : Act σ R α) : Prop where
  run : ∀ s, J s → Walks ok (fun r => J r.2) (p.run s)
variable {J : σ → Prop}
theorem Holds.bind {p : Act σ R α} {f : α → Act σ R β} (hp : Holds ok J p) (hf : ∀ a, Holds ok J (f a)) :
    Holds ok J (p >>= f) := ⟨fun s hs => by
  rw [act_run_bind]
  refine (hp.run s hs).bind ?_
  rintro ⟨_ | a, s'⟩ h
  · exact h
  · exact (hf a).run s' h⟩
theorem Holds.pure (a : α) : Holds (R := R) ok J (pure a) := ⟨fun _ h => h⟩
theorem Holds.need (o : Option α) : Holds (R := R) ok J (need o) := ⟨fun _ h => h⟩
theorem Holds.test (p : Prop) : Holds (R := R) ok J (test p) := ⟨fun _ h => h⟩
theorem Holds.get : Holds (R := R) ok J get := ⟨fun _ h => h⟩
theorem Holds.modify {f : σ → σ} (h : ∀ s, J s → J (f s)) : Holds (R := R) ok J (modify f : Act σ R PUnit) := ⟨h⟩
theorem Holds.up {p : Prog Q R α} (h : Walks ok (fun _ => True) p) : Holds ok J (up p : Act σ R α) :=
  ⟨fun _ hs => h.map fun _ _ => hs⟩
theorem Holds.map {p : Act σ R α} (h : Holds ok J p) (f : α → β) : Holds ok J (f <$> p) := h.bind fun _ => .pure _
theorem Holds.ite (c : Prop) [Decidable c] {p p' : Act σ R α} (h : c → Holds ok J p) (h' : ¬ c → Holds ok J p') :
    Holds ok J (if c then p else p') := by split_ifs with hc; exacts [h hc, h' hc]
theorem Holds.each {n : ℕ} {f : Fin n → Act σ R α} (h : ∀ i, Holds ok J (f i)) : Holds ok J (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem Holds.imp {ok' : Q → Prop} {p : Act σ R α} (h : Holds ok J p) (i : ∀ x, ok x → ok' x) : Holds ok' J p := ⟨fun s hs => by
  have := h.run s hs
  generalize p.run s = q at this
  induction q with
  | ret a => exact this
  | draw p k ih => exact fun b => ih b (this b)
  | ask z k ih => exact ⟨i _ this.1, fun v => ih v (this.2 v)⟩⟩

/-! ## Cells that are read once -/
variable (mark : Z → Prop) (ν : (z : Z) → PMF (V z))
/-- On each path a marked call names a point outside the list l, which then joins the list. -/
def Once : Prog Z V α → List Z → (α → List Z → Prop) → Prop
  | .ret a, l, P => P a l
  | .draw _ k, l, P => ∀ b, Once (k b) l P
  | .ask z k, l, P => if mark z then z ∉ l ∧ ∀ v, Once (k v) (z :: l) P else ∀ v, Once (k v) l P
/-- A marked call becomes a draw. -/
def route (z : Z) : Prog Z V (V z) := if mark z then sample (ν z) else call z
variable {mark ν}
theorem Once.bind {p : Prog Z V α} {f : α → Prog Z V β} {l : List Z} {P : α → List Z → Prop} {P' : β → List Z → Prop}
    (h : Once mark p l P) (hf : ∀ a l, P a l → Once mark (f a) l P') : Once mark (p >>= f) l P' := by
  induction p generalizing l with
  | ret a => exact hf a l h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih =>
    show Once mark (.ask z fun v => k v >>= f) l P'
    unfold Once at h ⊢
    split_ifs at h ⊢
    exacts [⟨h.1, fun v => ih v (h.2 v)⟩, fun v => ih v (h v)]
theorem Walks.once {P : α → Prop} {p : Prog Z V α} (h : Walks (¬ mark ·) P p) (l : List Z) :
    Once mark p l fun a l' => l' = l ∧ P a := by
  induction p with
  | ret a => exact ⟨rfl, h⟩
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => unfold Once; rw [if_neg h.1]; exact fun v => ih v (h.2 v)
theorem Walks.via {P : α → Prop} {p : Prog Z V α} (h : Walks (¬ mark ·) P p) : p.via (route mark ν) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih =>
    rw [Prog.via, route, if_neg h.1]
    exact congrArg _ (funext fun v => ih v (h.2 v))
theorem once_eq {p : Prog Z V α} {P : α → List Z → Prop} : ∀ {l : List Z} {T T' : Tab V}, Once mark p l P →
    (∀ z, mark z → z ∉ l → T z = none) → (∀ z, ¬ mark z → T z = T' z) → lazy ν p T = lazy ν (p.via (route mark ν)) T' := by
  induction p with
  | ret a => intros; rfl
  | draw p k ih => intro l T T' h a b; exact congrArg p.bind (funext fun v => ih v (h v) a b)
  | ask z k ih =>
    intro l T T' h a b
    unfold Once at h
    rw [Prog.via, route]
    by_cases hz : mark z
    · rw [if_pos hz] at h ⊢
      rw [lazy_ask_none _ (a z hz h.1)]
      refine congrArg (ν z).bind (funext fun v => ih v (h.2 v) (fun y hy n => ?_) fun y hy => ?_)
      · rw [List.mem_cons, not_or] at n; rw [update_of_ne n.1]; exact a y hy n.2
      · rw [update_of_ne (by rintro rfl; exact hy hz)]; exact b y hy
    · rw [if_neg hz] at h ⊢
      show _ = lazy ν (.ask z fun v => (k v).via (route mark ν)) T'
      cases e : T z with
      | some v => rw [lazy_ask_some _ e, lazy_ask_some _ ((b z hz).symm.trans e)]; exact ih v (h v) a b
      | none =>
        rw [lazy_ask_none _ e, lazy_ask_none _ ((b z hz).symm.trans e)]
        refine congrArg (ν z).bind (funext fun v => ih v (h v) (fun y hy n => ?_) fun y hy => ?_)
        · rw [update_of_ne (by rintro rfl; exact hz hy)]; exact a y hy n
        · by_cases e : y = z
          · subst e; simp
          · rw [update_of_ne e, update_of_ne e]; exact b y hy
theorem once_serve {h : (x : Q) → σ → Prog Z V (R x × σ)} (I : σ → List Z → Prop)
    (step : ∀ x s l, I s l → Once mark (h x s) l fun r l' => I r.2 l') (p : Prog Q R α) :
    ∀ s l, I s l → Once mark (p.serve h s) l fun r l' => I r.2 l' := by
  induction p with
  | ret a => exact fun _ _ h => h
  | draw p k ih => exact fun s l h b => ih b s l h
  | ask x k ih => exact fun s l h => (step x s l h).bind fun r l' h => ih r.1 r.2 l' h

/-! ## Acts that ignore a part of the state -/
variable (g : (z : Z) → V z) (u : σ → τ)
/-- At the oracles g, p' on the state u s does what p does on s. -/
structure Follows (p : Act σ V α) (p' : Act τ V α) : Prop where
  run : ∀ s, Common.fixed g (p'.run (u s)) = (Common.fixed g (p.run s)).map fun r => (r.1, u r.2)
variable {g u}
theorem Follows.bind {p : Act σ V α} {p' : Act τ V α} {f : α → Act σ V β} {f' : α → Act τ V β} (hp : Follows g u p p')
    (hf : ∀ a, Follows g u (f a) (f' a)) : Follows g u (p >>= f) (p' >>= f') := ⟨fun s => by
  rw [act_run_bind, act_run_bind, fx_bind, fx_bind, hp.run s, PMF.bind_map, PMF.map_bind]
  congr 1; funext ⟨a, s'⟩
  cases a with
  | none => exact (PMF.pure_map (fun r : Option β × σ => (r.1, u r.2)) (none, s')).symm
  | some a => exact (hf a).run s'⟩
theorem Follows.need (o : Option α) : Follows g u (need o) (need o) :=
  ⟨fun s => (PMF.pure_map (fun r : Option α × σ => (r.1, u r.2)) (o, s)).symm⟩
theorem Follows.pure (a : α) : Follows g u (pure a) (pure a) := .need (some a)
theorem Follows.test (p : Prop) : Follows g u (test p) (test p) := .need _
theorem Follows.up (p : Prog Z V α) : Follows g u (up p) (up p) := ⟨fun s => by
  simp only [up_run, fx_map, PMF.map_comp]; rfl⟩
theorem Follows.modify {f : σ → σ} {f' : τ → τ} (h : ∀ s, f' (u s) = u (f s)) :
    Follows g u (modify f : Act σ V PUnit) (modify f') := ⟨fun s => by
  simp only [modify_run, fx_pure, PMF.pure_map, h]⟩
theorem Follows.get {f : σ → Act σ V β} {f' : τ → Act τ V β} (h : ∀ s, Follows g u (f s) (f' (u s))) :
    Follows g u (get >>= f) (get >>= f') := ⟨fun s => (h s).run s⟩
theorem Follows.map {p : Act σ V α} {p' : Act τ V α} (h : Follows g u p p') (f : α → β) :
    Follows g u (f <$> p) (f <$> p') := h.bind fun _ => .pure _
theorem Follows.ite (c : Prop) [Decidable c] {p q : Act σ V α} {p' q' : Act τ V α} (h : Follows g u p p')
    (h' : Follows g u q q') : Follows g u (if c then p else q) (if c then p' else q') := by split_ifs; exacts [h, h']
theorem Follows.each {n : ℕ} {f : Fin n → Act σ V α} {f' : Fin n → Act τ V α} (h : ∀ i, Follows g u (f i) (f' i)) :
    Follows g u (each n f) (each n f') := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _

/-! ## Parts that draw and keep the state -/
theorem each_law {n : ℕ} {f : Fin n → Act σ V α} {μ : Fin n → PMF α} {s : σ}
    (h : ∀ j, Common.fixed g ((f j).run s) = (μ j).map fun a => (some a, s)) :
    Common.fixed g ((each n f).run s) = (each n μ : PMF _).map fun a => (some a, s) := by
  induction n with
  | zero => exact (PMF.pure_map (fun a : Fin 0 → α => (some a, s)) _).symm
  | succ n ih =>
    rw [each_succ_run, act_run_bind, fx_bind, h 0, PMF.bind_map]
    have e : (each (n + 1) μ : PMF (Fin (n + 1) → α)) = (μ 0).bind fun a => (each n fun i => μ i.succ : PMF (Fin n → α)).bind
      fun v => PMF.pure (Fin.cons a v : Fin (n + 1) → α) := rfl
    rw [e, PMF.map_bind]
    congr 1; funext a
    show Common.fixed g ((each n (fun i => f i.succ) >>= _).run s) = _
    rw [act_run_bind, fx_bind, ih fun j => h j.succ, PMF.bind_map, PMF.map_bind]
    congr 1; funext v; rw [PMF.pure_map]; rfl
theorem each_map {n : ℕ} (μ : Fin n → PMF α) (φ : Fin n → α → β) :
    (each n fun j => (μ j).map (φ j) : PMF _) = (each n μ : PMF _).map fun v j => φ j (v j) := by
  induction n with
  | zero => exact ((PMF.pure_map _ _).trans (congrArg PMF.pure (Subsingleton.elim _ _))).symm
  | succ n ih =>
    show (((μ 0).map (φ 0)).bind fun a => (each n fun i => (μ i.succ).map (φ i.succ) : PMF _).bind fun w =>
      PMF.pure (Fin.cons a w : Fin (n + 1) → β)) = PMF.map _ ((μ 0).bind fun a => (each n fun i => μ i.succ : PMF _).bind
        fun w => PMF.pure (Fin.cons a w : Fin (n + 1) → α))
    rw [ih, PMF.bind_map, PMF.map_bind]
    congr 1; funext a
    rw [comp, PMF.bind_map, PMF.map_bind]
    congr 1; funext w
    rw [comp, PMF.pure_map]; congr 1; funext j; refine Fin.cases ?_ (fun j => ?_) j <;> rfl
end Flurry.Deal
