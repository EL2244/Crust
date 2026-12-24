import RangeKeys.Statement.Quantum
import ShortLived.Proof.QuantumLayer
import Common.Hops.Main
/-! # A layer that keeps some of its private cells in its state -/
noncomputable section
namespace RangeKeys.Solver
open Common Common.Hop Classical Function
variable {I Q α I' Q' α' Z T β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

section Inner
variable (p : Z → Prop) (ν : (z : Z) → PMF (V z))
/-- Cells that meet `p` stay private oracles, and the others are drawn into a table. -/
def inner : (y : Q ⊕ Z) → Tab V → Prog (Q ⊕ {z // p z}) (Two R (On p V)) (Two R V y × Tab V)
  | .inl x, T => (·, T) <$> call (Sum.inl x)
  | .inr z, T => if h : p z then (·, T) <$> call (Sum.inr (Subtype.mk z h)) else match T z with
    | some v => pure (v, T)
    | none => (fun v => (v, update T z (some v))) <$> sample (ν z)
def mix (T₀ : Tab V) (T₁ : Tab (On p V)) : Tab V := fun z => if h : p z then T₁ ⟨z, h⟩ else T₀ z
theorem at_other {ι : Type} {W : ι → Type} {d : DecidableEq ι} {y z : ι} (c : y ≠ z) (T : (i : ι) → W i) (v : W z) :
    @update _ _ d T z v y = T y := update_of_ne c ..
theorem at_self {ι : Type} {W : ι → Type} {d : DecidableEq ι} (z : ι) (T : (i : ι) → W i) (v : W z) :
    @update _ _ d T z v z = v := update_self ..
theorem keeps_inner (q : Prog (Q ⊕ Z) (Two R V) β) (T₀ T₁) :
    Prod.fst <$> (Prod.fst <$> q.serve (inner p ν) T₀).serve (keeps fun z : {z // p z} => ν z.1) T₁ =
      Prod.fst <$> q.serve (keeps ν) (mix p T₀ T₁) := by
  induction q using Prog.induction_do generalizing T₀ T₁ with
  | hp a => rfl
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind] at ih ⊢
    simp only [ih]
  | hc y k ih =>
    rcases y with x | z
    · simp only [serve_seq, serve_call, inner, keeps, bind_map_left, _root_.map_bind] at ih ⊢
      simp only [ih]
    · by_cases h : p z
      · have e : mix p T₀ T₁ z = T₁ ⟨z, h⟩ := dif_pos h
        simp only [serve_seq, serve_call, inner, keeps, dif_pos h, bind_map_left, _root_.map_bind, e] at ih ⊢
        cases T₁ ⟨z, h⟩ with
        | some v => simp only [pure_bind, ih]
        | none =>
          simp only [bind_map_left, ih]
          refine congrArg _ (funext fun v => congrArg (fun T => Prod.fst <$> (k v).serve (keeps ν) T) (funext fun y => ?_))
          by_cases c : y = z
          · subst c; exact (dif_pos h).trans ((at_self ..).trans (at_self y (mix p T₀ T₁) _).symm)
          · refine Eq.trans ?_ (at_other c (mix p T₀ T₁) _).symm
            unfold mix; split
            · exact at_other (fun x => c (congrArg Subtype.val x)) ..
            · rfl
      · have e : mix p T₀ T₁ z = T₀ z := dif_neg h
        simp only [serve_seq, serve_call, inner, keeps, dif_neg h, _root_.map_bind, e] at ih ⊢
        cases T₀ z with
        | some v => simp only [serve_pure, pure_bind, ih]
        | none =>
          rw [serve_map, serve_sample]
          simp only [bind_map_left, ih]
          refine congrArg _ (funext fun v => congrArg (fun T => Prod.fst <$> (k v).serve (keeps ν) T) (funext fun y => ?_))
          by_cases c : y = z
          · subst c; exact (dif_neg h).trans ((at_self ..).trans (at_self y (mix p T₀ T₁) _).symm)
          · refine Eq.trans ?_ (at_other c (mix p T₀ T₁) _).symm
            unfold mix; split
            · rfl
            · exact at_other c ..
theorem aside_inner (q : Prog (Q ⊕ Z) (Two R V) β) :
    aside (fun z : {z // p z} => ν z.1) (Prod.fst <$> q.serve (inner p ν) fun _ => none) = aside ν q :=
  (keeps_inner p ν q _ _).trans (congrArg (fun T => Prod.fst <$> q.serve (keeps ν) T) (funext fun _ => dite_eq_ite.trans (ite_self _)))
/-- Code on the cells that meet `p`, as code on all cells. -/
def embed : (y : Q ⊕ {z // p z}) → Prog (Q ⊕ Z) (Two R V) (Two R (On p V) y)
  | .inl x => call (Sum.inl x)
  | .inr z => call (Sum.inr z.1)
theorem serve_embed (r : Prog (Q ⊕ {z // p z}) (Two R (On p V)) β) (T) :
    (r.via (embed p)).serve (inner p ν) T = (·, T) <$> r := by
  induction r using Prog.induction_do with
  | hp a => rfl
  | hs γ l k ih => simp only [Common.via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc y k ih =>
    rcases y with x | z
    · simp only [Common.via_bind, via_call, embed, serve_seq, serve_call, inner, bind_map_left, _root_.map_bind, ih]
    · simp only [Common.via_bind, via_call, embed, serve_seq, serve_call, inner, dif_pos z.2, bind_map_left, _root_.map_bind, ih]
theorem calls_inner {c : Q → Bool} {b : Bool} {q : Prog (Q ⊕ Z) (Two R V) β} {n : ℕ}
    (h : q.Calls (Sum.elim c fun z => b && decide (p z)) n) (T) : (q.serve (inner p ν) T).Calls (Sum.elim c fun _ => b) n := by
  refine (Prog.Calls.serve (k := 1) (fun y T => ?_) h T).mono (by omega)
  rcases y with x | z
  · exact .map ((Prog.Calls.call _).mono (by simp))
  · unfold inner; dsimp only; split
    · exact .map ((Prog.Calls.call _).mono (by simp [*]))
    · split
      · trivial
      · exact fun _ => trivial
end Inner

variable (L : Layer I R α I' R' α') (p : L.Z → Prop)
def inward : Layer I R α I' R' α' where
  σ := L.σ × Tab L.V
  Z := {z // p z}
  V := On p L.V
  ν z := L.ν z.1
  first i := (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first i).serve (inner p L.ν) fun _ => none
  host := Law.nest L.host (inner p L.ν)
  last a s := Prod.fst <$> (L.last a s.1).serve (inner p L.ν) s.2
theorem inward_run (A : I → Prog Q R α) : (inward L p).run A = L.run A := funext fun i => by
  refine Eq.trans (congrArg (aside _) ?_) (aside_inner p L.ν _)
  simp only [serve_seq, _root_.map_bind, serve_serve_pair, bind_map_left]
  exact (Law.map_bind ..).trans rfl
variable {L p} {o : Q → Bool} {o' : Q' → Bool}
theorem inward_reads {data : L.σ → T} {ans : T → (x : Q) → Prog (Q' ⊕ {z // p z}) (Two R' (On p L.V)) (R x)} {c : ℕ → ℕ}
    (h : ∀ s x, o x → L.host x s = (·, s) <$> (ans (data s) x).via (embed p)) (hw : ∀ t x k, o x → Weigh o' k (ans t x) (c k)) :
    (inward L p).Reads o o' (fun s => data s.1) ans c :=
  ⟨fun s x hx => by
    show (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve (inner p L.ν) s.2 = _
    rw [h s.1 x hx, serve_map, serve_embed, Functor.map_map, Functor.map_map]; rfl, hw⟩
/-- Each step of the layer makes at most `w` calls that `c` marks. -/
def Costs (L : Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (w : ℕ) : Prop :=
  (∀ i, (L.first i).Calls c w) ∧ (∀ x s, ¬ o x → (L.host x s).Calls c w) ∧ ∀ a s, (L.last a s).Calls c w
theorem inward_steps {c : Q' → Bool} {b : Bool} {w : ℕ} (h : Costs L o (Sum.elim c fun z => b && decide (p z)) w) :
    (inward L p).Steps o (Sum.elim c fun _ => b) (fun _ => True) w :=
  ⟨fun i => spends_of (P := fun _ => True) (calls_inner p L.ν (h.1 i) _).map.law (leaves_true _),
    fun x s hx _ => spends_of (P := fun _ => True) (calls_inner p L.ν (h.2.1 x s.1 hx) _).map.law (leaves_true _),
    fun a s _ => (calls_inner p L.ν (h.2.2 a s.1) _).map.law⟩
end RangeKeys.Solver
