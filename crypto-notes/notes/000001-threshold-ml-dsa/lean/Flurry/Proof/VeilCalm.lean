import Flurry.Proof.VeilCode
import Flurry.Proof.BaseRun
import Common.Oracle
import Common.Prog
import Common.Basic
import Common.MLDSA
import Common.Tools.Mean
import Common.Laws
import Common.Dist
/-! # Acts that read neither log, openings nor cells, acts that never refuse, and runs with a bound on draws -/
noncomputable section
open Common
namespace Flurry.Veiled
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Z' σ τ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-- K with the log, openings, cells and mark dead of E. -/
def dress (K E : Mid G) : Mid G := { K with log := E.log, seed := E.seed, cells := E.cells, dead := E.dead }
/-- The act reads and changes none of these four fields, keeps x and calls G at no commitment. -/
structure Calm (p : MidAct G α) : Prop where
  blind : ∀ K E, p.run (dress K E) = (fun r => (r.1, dress r.2 E)) <$> p.run K
  x : ∀ K, Leaves (fun r => r.2.x = K.x) (p.run K)
  side : ACalls isHide p 0
theorem Calm.need (o : Option α) : Calm (G := G) (need o) := ⟨fun _ _ => rfl, fun _ => rfl, .need o⟩
theorem Calm.pure (a : α) : Calm (G := G) (pure a) := .need (some a)
theorem Calm.up {u : Prog (Bytes ⊕ Own G) (Plain G) α} (h : Law.Calls isHide u 0) : Calm (up u) :=
  ⟨fun _ _ => by rw [up_run, up_run, Functor.map_map], fun _ => leaves_map' u fun _ => rfl, .up h⟩
theorem Calm.modify (e : Mid G → Mid G) (h : ∀ K E, e (dress K E) = dress (e K) E) (hx : ∀ K, (e K).x = K.x) :
    Calm (modify e : MidAct G PUnit) := ⟨fun K E => by rw [modify_run, h]; rfl, hx, .modify e⟩
theorem Calm.bind {p : MidAct G α} {f : α → MidAct G β} (h : Calm p) (h' : ∀ a, Calm (f a)) : Calm (p >>= f) := by
  refine ⟨fun K E => ?_, fun K => ?_, h.side.bind fun a => (h' a).side⟩
  · rw [act_run_bind, act_run_bind, h.blind, bind_map_left, _root_.map_bind]
    congr 1; funext r; rcases r with ⟨_ | a, K'⟩; exacts [rfl, (h' a).blind K' E]
  · rw [act_run_bind]
    refine leaves_bind' (h.x K) ?_
    rintro ⟨_ | a, K'⟩ e; exacts [e, leaves_mono ((h' a).x K') fun _ e' => e'.trans e]
theorem Calm.map {p : MidAct G α} (h : Calm p) (e : α → β) : Calm (e <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => .pure _
theorem Calm.ite (c : Prop) [Decidable c] {p p' : MidAct G α} (h : Calm p) (h' : Calm p') : Calm (if c then p else p') := by
  split_ifs <;> assumption
theorem Calm.each {n : ℕ} {f : Fin n → MidAct G α} (h : ∀ i, Calm (f i)) : Calm (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem Calm.get {f : Mid G → MidAct G α}
    (h : ∀ K E, (f (dress K E)).run (dress K E) = (fun r => (r.1, dress r.2 E)) <$> (f K).run K)
    (hx : ∀ K, Leaves (fun r => r.2.x = K.x) ((f K).run K)) (hs : ∀ K, ACalls isHide (f K) 0) : Calm (get >>= f) :=
  ⟨h, hx, ACalls.get.bind hs⟩
theorem Calm.get' {f : Mid G → MidAct G α} (e : ∀ K E, f (dress K E) = f K) (h : ∀ K, Calm (f K)) : Calm (MonadState.get >>= f) :=
  .get (fun K E => by rw [e]; exact (h K).blind K E) (fun K => (h K).x K) fun K => (h K).side
theorem calm_byPair (m : Mem G) (i j x) : Calm (byPair m i j x) := .up (by split_ifs <;> exact ⟨le_rfl, fun _ => trivial⟩)
theorem calm_row (m : Mem G) (P : Party G → Prop) [DecidablePred P] (i) (x : (j : Party G) → Paired G)
    (e : (j : Party G) → MidAct G (x j).Ans → MidAct G Share) (q : Party G → MidAct G Share)
    (he : ∀ j p, Calm p → Calm (e j p)) (hq : ∀ j, Calm (q j)) :
    Calm (each G.N fun j => if P j then e j (byPair m i j (x j)) else q j) :=
  .each fun j => .ite _ (he j _ (calm_byPair ..)) (hq j)
theorem calm_base (m : Mem G) (k g sum) : Calm (baseOf m k g sum) :=
  (calm_row m (· ∈ k.D ∩ G.C) k.i (fun j => .deal k.grp j k.i (k.ds j)) (fun _ p => p) _ (fun _ _ h => h)
    fun _ => .pure 0).bind fun _ => .pure _
theorem calm_points (m : Mem G) (grp i d) : Calm (pointsOf m grp i d) := by
  refine (calm_row m (· ∈ G.C) i (fun j => .deal grp i j d) (fun _ p => p) _ (fun _ _ h => h)
    fun _ => .up (calls_sample (unif Share))).bind fun _ => Calm.bind ?_ fun _ => .pure _
  apply Calm.modify <;> intros <;> rfl
variable (A : Mat) (m : Mem G)
theorem calm_keep (κ k r w sum) : Calm ((masked A).keep m κ k r w sum) := by
  refine (calm_base ..).bind fun _ => Calm.bind ?_ fun _ => calm_byPair ..
  apply Calm.modify <;> intros <;> rfl
theorem calm_enter (κ k r w sum v) : Calm ((masked A).enter m κ k r w sum v) := by
  refine (calm_base ..).bind fun _ => .get' (fun _ _ => rfl) fun _ => (calm_byPair ..).bind fun _ =>
    (Calm.need _).bind fun _ => Calm.bind ?_ fun _ => .up (calls_sample _)
  apply Calm.modify <;> intros <;> rfl
theorem calm_give (k j x) : Calm ((masked A).give m k j x) := calm_byPair ..
theorem calm_take (k j x tag) : Calm ((masked A).take m k j x tag) := (calm_byPair ..).bind fun _ => .pure _
theorem calm_turns (k : Key G) : Calm (turnsOf k) := (Calm.up (u := own (.g (.turn k.kid))) ⟨le_rfl, fun _ => trivial⟩).map _
theorem calm_answer (n k a ct w e b) : Calm ((masked A).answer m n k a ct w e b) := by
  refine (calm_row m (· ∈ ct.S ∩ G.C) k.i (fun j => .mask k.kid b (min k.i j) (max k.i j)) (fun _ p => p) _
    (fun _ _ h => h) fun _ => .pure 0).bind fun _ => (calm_turns k).bind fun _ => .get (fun K E => ?_) (fun K => ?_) fun K => ?_
  · dsimp only; split_ifs <;> rfl
  · dsimp only; split_ifs; exacts [rfl, fun _ => rfl]
  · dsimp only; split_ifs; exacts [.pure _, fun _ _ _ => trivial]
theorem Calm.keeps {p : MidAct G α} (h : Calm p) (g) (K : Mid G) :
    ∀ r ∈ (Common.fixed g (p.run K)).support, r.2 = dress r.2 K ∧ r.2.x = K.x := fun r hr => by
  refine ⟨?_, fx_leaves g (h.x K) r hr⟩
  rw [show K = dress K K from rfl, h.blind, fx_map, PMF.support_map] at hr
  obtain ⟨r, -, rfl⟩ := hr; rfl

/-! ## Acts that never refuse -/
def Sure (p : Act σ R α) : Prop := ∀ s, Leaves (fun r => r.1 ≠ none) (p.run s)
theorem Sure.pure (a : α) : Sure (σ := σ) (R := R) (pure a) := fun _ => Option.some_ne_none _
theorem Sure.up (u : Prog Q R α) : Sure (σ := σ) (up u) := fun _ => leaves_map' u fun _ => Option.some_ne_none _
theorem Sure.modify (e : σ → σ) : Sure (R := R) (modify e : Act σ R PUnit) := fun _ => Option.some_ne_none _
theorem Sure.bind {p : Act σ R α} {f : α → Act σ R β} (h : Sure p) (h' : ∀ a, Sure (f a)) : Sure (p >>= f) := fun s => by
  rw [act_run_bind]
  refine leaves_bind' (h s) ?_
  rintro ⟨_ | a, s'⟩ e; exacts [(e rfl).elim, h' a s']
theorem Sure.each {n : ℕ} {f : Fin n → Act σ R α} (h : ∀ i, Sure (f i)) : Sure (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem Sure.via {p : Act σ R α} (h : Sure p) (e : (x : Q) → Prog Q' R' (R x)) : Sure (p.via e) := fun s => by
  show Leaves _ ((p.run s).via e)
  have := h s
  generalize p.run s = u at this
  induction u with
  | ret a => exact this
  | draw q k ih => exact fun b => ih b (this b)
  | ask x k ih => exact leaves_bind' (leaves_true' (e x)) fun r _ => ih r (this r)
theorem Sure.serve {p : Act σ R α} (h : Sure p) (e : (x : Q) → τ → Prog Q' R' (R x × τ)) : Sure (p.serve e) := fun s => by
  have all (u : Prog Q R (Option α × σ)) (hu : Leaves (fun r => r.1 ≠ none) u) :
      ∀ t, Leaves (fun r => r.1.1 ≠ none) (u.serve e t) := by
    induction u with
    | ret a => exact fun _ => hu
    | draw q k ih => exact fun t b => ih b (hu b) t
    | ask x k ih => exact fun t => leaves_bind' (leaves_true' (e x t)) fun r _ => ih r.1 (hu r.1) r.2
  exact leaves_bind' (all _ (h s.1) s.2) fun _ h => h
theorem sure_points (grp i d) : Sure (pointsOf m grp i d) :=
  (Sure.each fun _ => by split_ifs; exacts [.up _, .up _]).bind fun _ => (Sure.modify _).bind fun _ => .pure _
theorem Sure.le {g : (z : Z) → V z} {g' : (z : Z') → V' z} {T : σ → τ → Prop} {p : Act σ V α} {p' : Act τ V' α} (h : Sure p)
    (l : ALe g g' T p p' fun _ => T) : ALe g g' T p p' fun r s t => T s t ∧ r ≠ none := fun s t hs =>
  l.and_left (P := fun _ => True) (E := fun r _ => r ≠ none) (fun s _ => fx_leaves g (h s)) s t ⟨hs, trivial⟩
/-- With no number left, each result of an act that takes a number is bad. -/
theorem Sure.hook {g : (z : Z) → V z} {g' : (z : Z') → V' z} {I S} {n : ℕ} {Pre : σ → τ → Prop} {p : Act σ V α} (h : Sure p)
    (p' : Act τ V' α) {e : α → Mem G} (hn : ¬ m.next < n) (he : ∀ a, (e a).next = m.next + 1) :
    Hook g g' I S (fun m _ => n < m.next) Pre p p' m e := .of_bad fun s _ _ r hr => by
  have := fx_leaves g (h s) r hr
  obtain ⟨_ | a, s'⟩ := r
  · exact (this rfl).elim
  · exact .inl (by show n < (e a).next; rw [he]; omega)

/-! ## The bound on draws -/
def Below (b : ℕ) (q : Act σ R (α × Mem G)) : Prop := ∀ s, Leaves (fun r => ∀ a ∈ r.1, a.2.next ≤ b) (q.run s)
theorem Below.bind {b : ℕ} (p : Act σ R β) {f : β → Act σ R (α × Mem G)} (h : ∀ a, Below b (f a)) : Below b (p >>= f) :=
  fun s => by
    rw [act_run_bind]
    refine leaves_bind' (leaves_true' _) ?_
    rintro ⟨_ | a, s'⟩ -; exacts [fun _ e => (nomatch e), h a s']
theorem Below.pure {b : ℕ} {a : α × Mem G} (h : a.2.next ≤ b) : Below (σ := σ) (R := R) b (pure a) := by
  rintro _ _ ⟨⟩; exact h
theorem next_le (c : Code G σ R) (rho) (x : Call G) (s : σ) :
    Leaves (fun r => r.2.1.next ≤ m.next + x.isDraw.toNat) ((step c rho A x).run (m, s)) := by
  have b : Below (m.next + x.isDraw.toNat) (inner c rho A m x) := by
    cases x with
    | g x => rw [inner_h]; exact .bind _ fun _ => .pure le_rfl
    | h y => rw [inner_f]; exact .bind _ fun _ => .pure le_rfl
    | finish κ sp sum =>
      refine .bind _ fun k => ?_
      cases k.done <;> repeat first | exact .pure le_rfl | refine .bind _ fun _ => ?_
    | _ => repeat first | exact .pure le_rfl | refine .bind _ fun _ => ?_
  rw [step_run]
  refine leaves_bind' (b s) ?_
  rintro ⟨_ | a, s'⟩ h
  · show (m.refused x).next ≤ _
    unfold Mem.refused; split
    · split_ifs <;> exact Nat.le_add_right ..
    · exact Nat.le_add_right ..
  · exact h a rfl
/-- The run of an adversary with at most d more draws, while the numbers stay at most n. -/
theorem budget_le {g : (z : Z) → V z} {g' : (z : Z') → V' z} {c : Code G σ V} {c' : Code G τ V'} {rho} {I S} {n : ℕ}
    {W W'} (h : ∀ m, I m → Hooks g g' c c' rho A (fun _ _ _ => True) (fun _ _ _ => True) I S (fun m _ => n < m.next) m)
    (keep : ∀ x s, I s.1 → ∀ r ∈ (atFixed g c rho A x s).support, I r.2.1)
    (last : ∀ f ok x m s t, S m s t → W f ok x m s → W' f ok x m t) (p : Prog (Call G) Call.Reply (Forgery G)) :
    ∀ d s t, p.Calls Call.isDraw d → Both I S s t → s.1.next + d ≤ n →
      worth (atFixed g c rho A) (ends g c A W rho) p s ≤ worth (atFixed g' c' rho A) (ends g' c' A W' rho) p t := by
  induction p with
  | ret f =>
    rintro d ⟨m, s⟩ ⟨_, t⟩ - ⟨rfl, hi, hs⟩ -
    simpa using ends_le (h m hi).note (h m hi).f (fun f ok x => last f ok x m) f s t hs
  | draw q k ih => intro d s t hp r hn; simpa using mean_mono q fun b _ => ih b d s t (hp b) r hn
  | ask x k ih =>
    intro d s t hp r hn
    have h1 := hp.1
    rw [worth_ask, worth_ask, mean_congr (atFixed g c rho A x s) (g' := fun y => if y.2.1.next ≤ s.1.next + x.isDraw.toNat then
      worth (atFixed g c rho A) (ends g c A W rho) (k y.1) y.2 else 0)
      fun y hy => (if_pos (fx_leaves g (next_le A s.1 c rho x s.2) y hy)).symm]
    refine step_rel sees_true h keep x s t _ _ r (fun a s' b => if_neg (by dsimp only at b ⊢; omega)) fun a s' t' r' => ?_
    dsimp only
    split_ifs with e
    · exact ih a _ s' t' (hp.2 a) r' (by omega)
    · exact zero_le
end Flurry.Veiled
