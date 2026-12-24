import Common.Tools.Mean
import Common.Tools.Prog
import Graupel.Adaptive.Keys.Witness.Limit
import Graupel.Moves.Witness.Spec
/-! # Paths of a program under rules on its calls -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Paths
open Classical Finset Function Common Common.Threshold
open scoped ENNReal
variable {Q Q' Z α β σ τ ρ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- A test on each call, and the answers and next states that can follow it. -/
structure Rule (R : Q → Type) (σ : Type) where (pre : Q → σ → Prop) (rel : (x : Q) → σ → R x → σ → Prop)
/-- Each call meets its test, and each result meets P, on all paths that the rule allows. -/
def Walk (u : Rule R σ) : Prog Q R α → σ → (α × σ → Prop) → Prop
  | .ret a, s, P => P (a, s)
  | .draw _ k, s, P => ∀ b, Walk u (k b) s P
  | .ask x k, s, P => u.pre x s ∧ ∀ r s', u.rel x s r s' → Walk u (k r) s' P
variable {u : Rule R σ} {u' : Rule R' ρ} {p : Prog Q R α} {s : σ} {P P' : α × σ → Prop}
theorem Walk.mono (h : Walk u p s P) (l : ∀ y, P y → P' y) : Walk u p s P' := by
  induction p generalizing s with
  | ret a => exact l _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r s' e => ih r (h.2 r s' e)⟩
theorem walk_bind {f : α → Prog Q R β} {P : β × σ → Prop} : Walk u (p >>= f) s P ↔ Walk u p s fun y => Walk u (f y.1) y.2 P := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact and_congr_right fun _ => forall₃_congr fun r _ _ => ih r
theorem Walk.bind {f : α → Prog Q R β} {P' : β × σ → Prop} (h : Walk u p s P) (h' : ∀ y, P y → Walk u (f y.1) y.2 P') :
    Walk u (p >>= f) s P' := walk_bind.2 (h.mono h')
theorem Walk.map {f : α → β} {P : β × σ → Prop} (h : Walk u p s fun y => P (f y.1, y.2)) : Walk u (f <$> p) s P := walk_bind.2 h
theorem walk_pure {a : α} (h : P (a, s)) : Walk u (pure a) s P := h
theorem walk_ask {x : Q} {k : R x → Prog Q R α} (a : u.pre x s) (b : ∀ r s', u.rel x s r s' → Walk u (k r) s' P) : Walk u (call x >>= k) s P := ⟨a, b⟩
theorem walk_ite {c : Prop} [Decidable c] {p p' : Prog Q R α} (a : c → Walk u p s P) (b : ¬ c → Walk u p' s P) : Walk u (if c then p else p') s P := by
  split_ifs with h
  exacts [a h, b h]
theorem walk_sample {d : PMF β} {k : β → Prog Q R α} (h : ∀ b, Walk u (k b) s P) : Walk u (sample d >>= k) s P := h
theorem walk_drawn {d : PMF α} (h : ∀ b, P (b, s)) : Walk u (sample d) s P := h
theorem walk_call {x : Q} {P : R x × σ → Prop} (a : u.pre x s) (b : ∀ r s', u.rel x s r s' → P (r, s')) : Walk u (call x) s P := ⟨a, b⟩
theorem Walk.leaves {G : α → Prop} (h : Walk u p s P) (h' : Leaves G p) : Walk u p s fun y => P y ∧ G y.1 := by
  induction p generalizing s with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact ⟨h.1, fun r s' e => ih r (h.2 r s' e) (h' r)⟩
/-- Each call of the program meets c. -/
def Only (c : Q → Prop) (p : Prog Q R α) : Prop := Walk ⟨fun x _ => c x, fun _ _ _ _ => True⟩ p () fun _ => True
theorem Only.bind {c : Q → Prop} {f : α → Prog Q R β} (h : Only c p) (h' : ∀ a, Only c (f a)) : Only c (p >>= f) := Walk.bind h fun y _ => h' y.1
theorem Only.map {c : Q → Prop} {f : α → β} (h : Only c p) : Only c (f <$> p) := Walk.map h
theorem only_pure {c : Q → Prop} {a : α} : Only c (pure a : Prog Q R α) := trivial
theorem only_call {c : Q → Prop} {x : Q} (h : c x) : Only c (call x : Prog Q R _) := ⟨h, fun _ _ _ => trivial⟩
theorem only_each {c : Q → Prop} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ k, Only c (f k)) : Only c (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun k => h k.succ).bind fun _ => trivial
theorem Only.keeps {c : Q → Prop} {I : σ → Prop} (o : Only c p) (h : ∀ x s, c x → I s → u.pre x s ∧ ∀ r s', u.rel x s r s' → I s') (i : I s) :
    Walk u p s fun y => I y.2 := by
  induction p generalizing s with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b (o b) i
  | ask x k ih => exact ⟨(h x s o.1 i).1, fun r s' e => ih r (o.2 r () trivial) ((h x s o.1 i).2 r s' e)⟩
theorem only_via {c : Q' → Prop} {r : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Only c (r x)) (p : Prog Q R α) : Only c (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact (h x).bind ih
/-- What each call keeps holds at the end. -/
theorem walk_keeps {I : σ → Prop} (h : ∀ x s, I s → u.pre x s ∧ ∀ r s', u.rel x s r s' → I s') (p : Prog Q R α) (i : I s) :
    Walk u p s fun y => I y.2 := by
  induction p generalizing s with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b i
  | ask x k ih => exact ⟨(h x s i).1, fun r s' e => ih r ((h x s i).2 r s' e)⟩
theorem walk_each {n : ℕ} {f : Fin n → Prog Q R α} {I : ℕ → σ → Prop} {G : Fin n → α → Prop} {m : ℕ}
    (h : ∀ k m s, I (m + 1) s → Walk u (f k) s fun y => I m y.2 ∧ G k y.1) (i : I (m + n) s) :
    Walk u (each n f) s fun y => I m y.2 ∧ ∀ k, G k (y.1 k) := by
  induction n generalizing s with
  | zero => exact ⟨i, fun k => k.elim0⟩
  | succ n ih => exact (h 0 _ s i).bind fun y a => (ih (fun k => h k.succ) a.1).bind fun z b => ⟨b.1, fun k => Fin.cases a.2 b.2 k⟩
theorem Walk.fed (string : Seed) (h : Walk u p s P) : Walk u (fed string p) s P := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => unfold Moves.fed; split_ifs; exacts [ih _ (h _), fun b => ih b (h b)]
  | ask x k ih => exact ⟨h.1, fun r s' e => ih r (h.2 r s' e)⟩
theorem Walk.via {r : (x : Q) → Prog Q' R' (R x)} {Sim : σ → ρ → Prop} {t : ρ}
    (step : ∀ x s t, Sim s t → u.pre x s → Walk u' (r x) t fun y => ∃ s', u.rel x s y.1 s' ∧ Sim s' y.2) (h : Walk u p s P) (i : Sim s t) :
    Walk u' (p.via r) t fun y => ∃ s', P (y.1, s') ∧ Sim s' y.2 := by
  induction p generalizing s t with
  | ret a => exact ⟨s, h, i⟩
  | draw q k ih => exact fun b => ih b (h b) i
  | ask x k ih => exact (step x s t i h.1).bind fun y ⟨s', a, b⟩ => ih _ (h.2 _ s' a) b
/-- A host follows the rule u, unless it reaches a state from which nothing moves. -/
theorem Walk.serve {g : (x : Q) → τ → Prog Q' R' (R x × τ)} {Sim : σ → τ → ρ → Prop} {Safe : τ → ρ → Prop} {t : τ} {v : ρ}
    (safe : ∀ x t v, Safe t v → Walk u' (g x t) v fun y => Safe y.1.2 y.2)
    (step : ∀ x s t v, Sim s t v → u.pre x s → Walk u' (g x t) v fun y => Safe y.1.2 y.2 ∨ ∃ s', u.rel x s y.1.1 s' ∧ Sim s' y.1.2 y.2)
    (h : Walk u p s P) (i : Sim s t v) :
    Walk u' (p.serve g t) v fun y => Safe y.1.2 y.2 ∨ ∃ s', P (y.1.1, s') ∧ Sim s' y.1.2 y.2 := by
  have stay (p : Prog Q R α) (t v) (h : Safe t v) : Walk u' (p.serve g t) v fun y => Safe y.1.2 y.2 := by
    induction p generalizing t v with
    | ret a => exact h
    | draw q k ih => exact fun b => ih b t v h
    | ask x k ih => exact (safe x t v h).bind fun y => ih _ _ _
  induction p generalizing s t v with
  | ret a => exact .inr ⟨s, h, i⟩
  | draw q k ih => exact fun b => ih b (h b) i
  | ask x k ih => exact (step x s t v i h.1).bind fun y e => e.elim (fun e => (stay _ _ _ e).mono fun _ => .inl) fun ⟨s', a, b⟩ => ih _ (h.2 _ s' a) b
theorem Walk.serve' {g : (x : Q) → τ → Prog Q' R' (R x × τ)} {Sim : σ → τ → ρ → Prop} {t : τ} {v : ρ}
    (step : ∀ x s t v, Sim s t v → u.pre x s → Walk u' (g x t) v fun y => ∃ s', u.rel x s y.1.1 s' ∧ Sim s' y.1.2 y.2)
    (h : Walk u p s P) (i : Sim s t v) : Walk u' (p.serve g t) v fun y => ∃ s', P (y.1.1, s') ∧ Sim s' y.1.2 y.2 :=
  (Walk.serve (Safe := fun _ _ => False) nofun (fun x s t v a b => (step x s t v a b).mono fun _ => .inr) h i).mono fun _ e => e.resolve_left id
theorem walk_serve_bind {g : (x : Q) → τ → Prog Q' R' (R x × τ)} {f : α → Prog Q R β} {t : τ} {v : ρ} {P : (β × τ) × ρ → Prop} :
    Walk u' ((p >>= f).serve g t) v P ↔ Walk u' (p.serve g t) v fun y => Walk u' ((f y.1.1).serve g y.1.2) y.2 P := by
  rw [serve_seq]; exact walk_bind
/-- The rule u, beside oracles that give any answer. -/
def Rule.beside (u : Rule R σ) (V : Z → Type) : Rule (Two R V) σ :=
  ⟨fun | .inl x => u.pre x | .inr _ => fun _ => True, fun | .inl x => u.rel x | .inr _ => fun s _ s' => s' = s⟩
theorem Walk.aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (h : Walk (u.beside V) p s P) : Walk u (aside ν p) s P := by
  refine Walk.map ((Walk.serve' (Sim := fun s _ v => v = s) (g := keeps ν) ?_ h rfl).mono fun y ⟨_, a, b⟩ => b ▸ a)
  rintro (x | z) s T _ rfl a
  · exact ⟨a, fun r s' e => ⟨s', e, rfl⟩⟩
  · cases e : T z <;> simp only [keeps, e]
    exacts [fun _ => ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩]
theorem walk_right {p : Prog (Q ⊕ Z) (Two R V) α} (h : Only (·.isRight) p) : Walk (u.beside V) p s fun y => y.2 = s :=
  h.keeps (I := (· = s)) (by rintro (_ | _) _ c rfl; exacts [(nomatch c), ⟨trivial, fun _ _ => id⟩]) rfl
/-- The rule with no test and no state. -/
def free (R : Q → Type) : Rule R Unit := ⟨fun _ _ => True, fun _ _ _ _ => True⟩
theorem walk_leaves {P : α → Prop} {u : Rule R Unit} (all : ∀ x r, u.rel x () r ()) (h : Walk u p () fun y => P y.1) : Leaves P p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h.2 r () (all x r))
theorem leaves_walk {P : α → Prop} {u : Rule R Unit} (all : ∀ x, u.pre x ()) (h : Leaves P p) : Walk u p () fun y => P y.1 := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨all x, fun r _ _ => ih r (h r)⟩
/-- The rule that counts the calls which o marks. -/
def counting (R : Q → Type) (o : Q → Bool) : Rule R ℕ := ⟨fun x n => (o x).toNat ≤ n, fun x n _ n' => n' = n - (o x).toNat⟩

/-! ## Rare answers -/
/-- While the budget lasts, each call that mark names spends one and gets no answer in W. -/
def sparing (R : Q → Type) (mark : Z → Prop) (W : (z : Z) → V z → Prop) : Rule (Two R V) ℕ :=
  ⟨fun _ _ => True, fun | .inl _ => fun n _ n' => n' = n | .inr z => fun n v n' => if mark z then n' = n - 1 ∧ (0 < n → ¬ W z v) else n' = n⟩
theorem mean_bind_apply (p : PMF α) (f : α → PMF β) (b : β) : p.bind f b = mean p fun a => f a b := PMF.bind_apply ..
theorem odds_sample (d : PMF α) (P : α → Prop) [DecidablePred P] :
    odds ((fun u => decide (P u)) <$> sample d) = (mean d fun u => ind (P u)).toReal := by
  refine congrArg ENNReal.toReal ((mean_bind_apply d (fun u => .pure (decide (P u))) true).trans (mean_congr _ fun u _ => ?_))
  by_cases e : P u <;> simp [ind, e]
theorem unif_key (c : Key) : unif Key c = 1 / 2 ^ 256 := by
  rw [unif_apply, one_div, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem rare {ν : (z : Z) → PMF (V z)} {mark : Z → Prop} {W : (z : Z) → V z → Prop} {ε : ℝ≥0∞}
    (hw : ∀ z, mark z → mean (ν z) (fun v => ind (W z v)) ≤ ε) (r : (x : Q) → Prog Empty Nothing (R x))
    {p : Prog (Q ⊕ Z) (Two R V) Bool} {n : ℕ} (h : Walk (sparing R mark W) p n fun y => y.1 = false) :
    fixed (fun _ => ()) ((aside ν p).via r) true ≤ n * ε := by
  have closed {γ : Type} (q : Prog Empty Nothing γ) (f : γ → Prog Empty Nothing Bool) {b} (l : ∀ a, fixed (fun _ => ()) (f a) true ≤ b) :
      fixed (fun _ => ()) (q >>= f) true ≤ b := by
    induction q with
    | ret a => exact l a
    | draw d k ih => exact (mean_bind_apply ..).trans_le (mean_le _ fun a _ => ih a)
    | ask e => exact e.elim
  suffices ∀ T : (z : Z) → Option (V z), (0 < n → ∀ z, mark z → ∀ v ∈ T z, ¬ W z v) →
    fixed (fun _ => ()) ((Prod.fst <$> p.serve (keeps ν) T).via r) true ≤ n * ε from this _ fun _ _ _ => nofun
  induction p generalizing n with
  | ret a => intro T _; obtain rfl : a = false := h; exact (PMF.pure_apply_of_ne false true nofun).trans_le zero_le
  | draw d k ih => exact fun T c => (mean_bind_apply ..).trans_le (mean_le _ fun a _ => ih a (h a) T c)
  | ask x k ih =>
    intro T c
    rcases x with x | z
    · exact closed (r x) _ fun a => ih a (h.2 a n rfl) T c
    have less : ((n - 1 : ℕ) : ℝ≥0∞) * ε ≤ n * ε := by gcongr; omega
    have known (v) (T' : (z : Z) → Option (V z)) (good : mark z → 0 < n → ¬ W z v) (c' : 0 < n → ∀ z, mark z → ∀ v ∈ T' z, ¬ W z v) :
        fixed (fun _ => ()) ((Prod.fst <$> (k v).serve (keeps ν) T').via r) true ≤ (if mark z then n - 1 else n : ℕ) * ε := by
      refine ih v (h.2 v _ ?_) T' fun pos => c' (by split_ifs at pos <;> omega)
      show ite _ _ _
      split_ifs with m
      exacts [⟨rfl, good m⟩, rfl]
    cases e : T z with
    | some v =>
      have : (Prog.ask (.inr z) k).serve (keeps ν) T = (k v).serve (keeps ν) T := by simp only [Prog.serve, keeps, e]; rfl
      rw [this]
      exact (known v T (fun m pos => c pos z m v e) c).trans (by split_ifs; exacts [less, le_rfl])
    | none =>
      have : (Prog.ask (.inr z) k).serve (keeps ν) T = .draw (ν z) fun v => (k v).serve (keeps ν) (update T z (some v)) := by
        simp only [Prog.serve, keeps, e]; rfl
      rw [this]
      have fresh (v) (good : mark z → 0 < n → ¬ W z v) := known v (update T z (some v)) good fun pos z' m v' i => by
        by_cases e : z' = z
        · subst e; rw [update_self] at i; cases i; exact good m pos
        · exact c pos z' m v' (by rwa [update_of_ne e] at i)
      refine (mean_bind_apply ..).trans_le ?_
      by_cases m : mark z ∧ 0 < n
      · refine (mean_mono (g' := fun v => (n - 1 : ℕ) * ε + ind (W z v)) _ fun v _ => ?_).trans ?_
        · by_cases w : W z v
          · rw [ind_pos w]; exact (PMF.coe_le_one ..).trans le_add_self
          · exact ((fresh v fun _ _ => w).trans (by rw [if_pos m.1])).trans le_self_add
        · rw [mean_add, mean_const]
          refine (add_le_add_right (hw z m.1) _).trans_eq ?_
          rw [show n = n - 1 + 1 by omega, Nat.add_sub_cancel, Nat.cast_succ, add_one_mul]
      · exact mean_le _ fun v _ => (fresh v fun a b => (m ⟨a, b⟩).elim).trans (by split_ifs; exacts [less, le_rfl])

/-! ## A layer in three stages, around a fixed choice and change -/
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source}
theorem walk_around {I' α' σ' : Type} {ν : (z : Z) → PMF (V z)} {host last} {lost : α'} {first : I' → Prog (Q' ⊕ Z) (Two R' V) (Given L kem × τ)}
    {early choose} {move : Change → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ')} {C c d} {p : Given L kem → Player F α} {i v P}
    {J : Given L kem → τ → ρ → Prop} (start : Walk (u'.beside V) (first i) v fun y => J y.1.1 y.1.2 y.2)
    (falls : ∀ y t v, ∀ s ∈ C, J y t v → Walk (u'.beside V) (early (.corrupt s) t) v fun r => J y r.1.2 r.2)
    (rest : ∀ y t v, J y t v → Walk (u'.beside V) (choose c t) v fun r => Walk (u'.beside V) (move d r.1.2) r.2 fun w =>
      Walk (u'.beside V) ((p (d.table (fill r.1.1 y.1), y.2)).serve host w.1.2) w.2 fun x =>
        P (lost, x.2) ∧ Walk (u'.beside V) (last x.1.1 x.1.2) x.2 P) :
    Walk u' ((Adaptive.After.staged ν host last lost first early choose move).run (around F S C c d p) i) v P := by
  let Λ := Adaptive.After.staged (C := S.Choice) ν host last lost first early choose move
  have take (y) (l : List (Seat L)) (sub : ∀ s ∈ l, s ∈ C) (z t v) (j : J y t v) : Walk (u'.beside V)
      ((moves F S (takes F l z)).serve Λ.host (.inl (false, t))) v fun r => ∃ t, r.1.2 = .inl (false, t) ∧ J y t r.2 := by
    induction l generalizing z t v with
    | nil => exact ⟨t, rfl, j⟩
    | cons s l ih => exact Walk.bind (Walk.map (P := fun r => ∃ t, r.1.2 = .inl (false, t) ∧ J y t r.2)
        ((falls y t v s (sub s (.head _)) j).mono fun r j => ⟨_, rfl, j⟩)) fun r ⟨t, e, j⟩ => e ▸ ih (fun s m => sub s (.tail _ m)) _ t _ j
  have late (q : Player F α) (b w) : (moves F S q).serve Λ.host (.inr (b, w)) = (fun r => (r.1, .inr (b, r.2))) <$> q.serve host w := by
    induction q generalizing w with
    | ret a => rfl
    | draw q f ih => exact congrArg _ (funext fun a => ih a w)
    | ask x f ih => exact (Tamper.bm ..).trans ((bind_congr fun r => ih _ _).trans (Tamper.mb ..).symm)
  refine Walk.aside ν (Walk.bind (Walk.map (P := fun y => ∃ t, y.1.2 = .inl (false, t) ∧ J y.1.1 t y.2) (start.mono fun _ j => ⟨_, rfl, j⟩)) ?_)
  rintro ⟨⟨y, _⟩, v⟩ ⟨t, rfl, j⟩
  refine walk_bind.2 (walk_serve_bind.2 ((take y _ (fun _ => mem_toList.1) _ t v j).mono ?_))
  rintro ⟨⟨_, _⟩, v⟩ ⟨t, rfl, j⟩
  refine walk_bind.2 (Walk.map ((rest y t v j).mono fun r h => walk_bind.2 (Walk.map (h.mono fun w h => ?_))))
  refine (congrArg (Walk _ · _ _) (late _ w.1.1 w.1.2)).mpr (Walk.map (h.mono fun x e => ?_))
  cases w.1.1
  exacts [e.1, e.2]
end Graupel.Reshare.Moves.Control.Paths
