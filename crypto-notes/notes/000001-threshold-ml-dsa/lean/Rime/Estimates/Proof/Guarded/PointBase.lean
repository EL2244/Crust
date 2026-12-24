import Rime.Estimates.Proof.Recorded.Base
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Strict.Point
open Classical Function Shared.Games Common Rime.Estimates.Recorded
open scoped ENNReal
variable {I Q Z σ α β D : Type} {R : Q → Type} {V : Z → Type}

theorem on_draw (ν : (z : Z) → PMF (V z)) (p : PMF β) (f : β → Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) {c : ℝ} (hc : 0 ≤ c) (each : ∀ b, (Game.on ν (f b) h l).chance A ≤ c) :
    (Game.on ν (sample p >>= f) h l).chance A ≤ c := by
  rw [chance_on]
  refine ENNReal.toReal_le_of_le_ofReal hc ?_
  have e : lazy ν (play (sample p >>= f) h l A) (fun _ => none) = p.bind fun b => lazy ν (play (f b) h l A) fun _ => none := rfl
  rw [e, bind_true]
  refine (avg_le_avg fun b _ => ?_).trans (avg_const p _).le
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (lazy ν (play (f b) h l A) fun _ => none) true), ← chance_on]
  exact ENNReal.ofReal_le_ofReal (each b)
theorem ends_logger {g : (z : Z) → V z} {p : Prog Z V α} {P : α → Prop} (h : Ends g p P) (watch : Z → Bool) (L : Seen V) :
    Ends g (p.serve (logger watch) L) (P ·.1) := by
  induction p generalizing L with
  | ret a => exact ends_pure (h a ((PMF.mem_support_pure_iff ..).2 rfl))
  | draw q k ih =>
    intro a ha; obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha
    exact ih b (fun r hr => h r ((PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩)) L a ha
  | ask z k ih => exact ih (g z) h _
theorem noDraw_reads (l : List Z) : NoDraw (reads l : Prog Z V _) := by
  induction l with
  | nil => trivial
  | cons z l ih => exact fun _ => noDraw_map _ ih
theorem asked_reads (g : (z : Z) → V z) (l : List Z) : asked g (reads l : Prog Z V _) = l.reverse := by
  induction l with
  | nil => rfl
  | cons z l ih => simp [reads, asked, ih]
theorem calls_reads (c : Z → Bool) (l : List Z) : Law.Calls c (reads l : Prog Z V _) l.length := by
  induction l with
  | nil => trivial
  | cons z l ih => exact calls_le (p := call z) (calls_one z) (fun _ => Law.calls_map.2 ih) (by simp [add_comm])
theorem calls_lower {w : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls w p n) : Law.Calls (onSide w) (lower p) n :=
  Law.calls_mono (calls_via (k := 1) h fun _ => calls_call _ (Nat.one_mul _).ge) (Nat.one_mul _).le

theorem witnessed (T : Tools) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (o : Q → Bool) (watch : Z → Bool) (pts : σ → List Z) (bad : σ → Prop)
    (mark : (z : Z) → V z → D) (rare : (z : Z) → Set (V z)) {γ ε : ℝ} {u N : ℕ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (spread : ∀ z z' y', watch z → watch z' → z ≠ z' → (ν z).toOuterMeasure {y | mark z y = mark z' y'} ≤ .ofReal γ)
    (seldom : ∀ z, watch z → (ν z).toOuterMeasure (rare z) ≤ .ofReal ε)
    (one : ∀ x s, o x → ∃ (z : Z) (k : V z → R x), h x s = .ask z fun y => .ret (k y, s))
    (c₀ : Law.Calls watch f u) (c₁ : ∀ x s, ¬ o x → Law.Calls watch (h x s) u) (c₂ : ∀ s, (pts s).length ≤ u)
    (Inv : ((z : Z) → V z) → σ → Prop) (first : ∀ g, Ends g f (Inv g ·.2)) (step : ∀ g x s, Inv g s → Ends g (h x s) (Inv g ·.2))
    (names : ∀ g s, Inv g s → bad s → (∃ z ∈ pts s, watch z ∧ g z ∈ rare z) ∨
      ∃ z ∈ pts s, ∃ z' ∈ pts s, watch z ∧ watch z' ∧ z ≠ z' ∧ mark z (g z) = mark z' (g z'))
    (A : I → Prog Q R α) (v : Gains) (hv : v.Bounds o A) (hN : Sends o A N) :
    (Game.on ν f h fun _ s => pure (decide (bad s))).chance A ≤ v.collide 1 (u * (N + 2)) γ + max 0 (v.search 1 (u * (N + 2)) ε) := by
  let last (_ : α) (s : σ) : Prog Z V Bool := (fun _ => decide (bad s)) <$> reads (pts s)
  have dry (a s) : NoDraw (last a s) := noDraw_map _ (noDraw_reads _)
  have k := T.collides _ _ _ _ (Game.on ν f h last) o watch A
  have prof : (Game.on ν f h last).Profile o (fun _ => false) fun _ => 1 := fun x s hx => by
    obtain ⟨z, r, e⟩ := one x s hx
    refine ⟨.ask (.inr z) fun y => .ret (r y), ?_, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    show lower (h x s) = _
    rw [e]; rfl
  have own := (T.owns _ _ _ _ _ _ _ _ (Game.on ν f h last) o (onSide watch) A N hN).1 (fun _ => True) u
    ⟨fun _ => spends_of (calls_lower c₀) (leaves_true _), fun x s hx _ => spends_of (calls_lower (c₁ x s hx)) (leaves_true _),
      fun _ s _ => calls_lower (Law.calls_map.2 (Law.calls_mono (calls_reads watch _) (c₂ s)))⟩
  have k' := k.2 v 1 (u * (N + 2)) prof hv
  refine (last_le₂ ν (l := fun _ s => pure (decide (bad s))) (l' := last) (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (fun _ _ => trivial) dry
    (fun g a s _ e => by simpa [last] using e) A).trans ?_
  refine k.1.ge.trans (le_trans ?_ (add_le_add ((k'.1 D mark γ hγ spread).1 own) (k'.2 rare ε hε seldom own)))
  simp only [Game.logged, Game.on, raise_lower]
  refine last_le ν (fun g (s : σ × Seen V) => Inv g s.1) (fun g => ends_map (ends_logger (first g) watch []) fun _ i => i)
    (fun g x s i => ends_ite (ends_map (step g x s.1 i) fun _ i => i) (ends_map (ends_logger (step g x s.1 i) watch s.2) fun _ i => i))
    (fun g a s i => ?_) A
  have dry' := noDraw_serve (r := logger watch) (dry a s.1) (fun _ _ _ => trivial) s.2
  refine true_le (noDraw_map _ dry') (noDraw_map _ dry') (noDraw_map _ dry') fun e => ?_
  have mem {z} (m : z ∈ pts s.1) (w : watch z) : (⟨z, g z⟩ : (z : Z) × V z) ∈ (Hop.eval g ((last a s.1).serve (logger watch) s.2)).2 := by
    rw [eval_logger]
    exact List.mem_append_left _ (List.mem_map.2 ⟨z, List.mem_filter.2 ⟨by simpa [last, asked_reads] using m, w⟩, rfl⟩)
  erw [eval_map] at e
  have e' := @of_decide_eq_true _ (_) e
  rcases names g s.1 i (by simpa [eval_logger, last] using e') with ⟨z, m, w, r⟩ | ⟨z, m, z', m', w, w', ne, r⟩
  · exact .inr ((eval_map g _ _).trans (decide_eq_true ⟨_, mem m w, r⟩))
  · exact .inl ((eval_map g _ _).trans (@decide_eq_true _ (_) fun ap => ne (ap _ (mem m w) _ (mem m' w') r)))
end Rime.Estimates.Strict.Point
