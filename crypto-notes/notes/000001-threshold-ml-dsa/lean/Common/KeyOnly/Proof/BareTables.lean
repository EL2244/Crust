import Common.KeyOnly.Statement.Bare
import Common.KeyOnly.Proof.OneMore
import Common.Hops.Main
import Common.Ladder.Proof.Each
/-! # A forger on a bare `μ`: tables -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}

theorem lazy_congr [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true = fixed g p' true) : lazy ν p (fun _ => none) true = lazy ν p' (fun _ => none) true := by
  have le {p p' : Prog Z V Bool} (h : ∀ g, fixed g p true = fixed g p' true) := lazy_le ν p p' (.ret false) 1 0 fun g => by
    rw [h g, one_mul, add_zero]; exact le_self_add
  have zero : lazy ν (.ret false : Prog Z V Bool) (fun _ => none) true = 0 := by simp [lazy]
  exact le_antisymm (by simpa only [one_mul, add_zero, zero] using le h) (by simpa only [one_mul, add_zero, zero] using le fun g => (h g).symm)
/-- Points may be read through a one-to-one map, also from tables that already hold values. -/
theorem relabel {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {e : Z → Z'} {m : (z : Z) → V' (e z) → V z}
    (inj : Injective e) (law : ∀ z, (ν' (e z)).map (m z) = ν z) (p : Prog Z V α) (T T') (h : ∀ z, T z = (T' (e z)).map (m z)) :
    lazy ν' (p.via fun z => m z <$> call (e z)) T' = lazy ν p T := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b T T' h)
  | ask z k ih =>
    show lazy ν' (.ask (e z) fun v => (k (m z v)).via _) T' = _
    have hz := h z
    cases e' : T' (e z) with
    | some v => rw [e'] at hz; rw [lazy_ask_some _ e', lazy_ask_some _ hz]; exact ih _ T T' h
    | none =>
      rw [e'] at hz
      rw [lazy_ask_none _ e', lazy_ask_none _ hz, ← law z, PMF.bind_map]
      refine congrArg _ (funext fun v => ih _ _ _ fun y => ?_)
      by_cases q : y = z
      · subst q; rw [update_self, update_self]; rfl
      · rw [update_of_ne q, update_of_ne fun a => q (inj a), h]
def flatten {X Z₀ : Type} {R : X → Type} {V₀ : Z₀ → Type} (r : (x : X) → Prog Z V (R x)) :
    (y : X ⊕ Z₀) → Prog (Z₀ ⊕ Z) (Two V₀ V) (Two R V₀ y)
  | .inl x => second (r x)
  | .inr z => call (R := Two V₀ V) (.inl z)
/-- A caller with private oracles in a box with no state is one program on all oracles. -/
theorem chance_flat {X Z₀ : Type} {R : X → Type} {V₀ : Z₀ → Type} [∀ z, Countable (Two V₀ V z)] (ν : (z : Z) → PMF (V z))
    (ν₀ : (z : Z₀) → PMF (V₀ z)) (r : (x : X) → Prog Z V (R x)) (p : Prog (X ⊕ Z₀) (Two R V₀) Bool) :
    (Hop.box ν () (fun x u => (·, u) <$> r x) fun _ => True).chance (fun _ => aside ν₀ p) =
      (lazy (laws ν₀ ν) (p.via (flatten r)) (fun _ => none) true).toReal := by
  refine (comp_on (I := Unit) (R := Nothing) (α := Unit) ⟨Unit, Z₀, V₀, ν₀, fun _ => .ret ((), ()), fun e => e.elim, fun _ _ => p⟩
    ν _ _ _ fun _ => .ret ()).trans ((chance_on ..).trans (congrArg _ (lazy_congr _ fun g => ?_)))
  have (p : Prog (X ⊕ Z₀) (Two R V₀) Bool) : fixed g (p.serve (Hop.under V₀ fun x (u : Unit) => (·, u) <$> r x) ()) =
      (fixed g (p.via (flatten r))).map (·, ()) := by
    induction p with
    | ret a => exact (PMF.pure_map (·, ()) a).symm
    | draw p k ih => simp only [Prog.serve, Prog.via, fixed, PMF.map_bind, ih]
    | ask y k ih =>
      rw [Prog.serve, Prog.via, ← bind_eq, ← bind_eq, KeyOnly.fixed_bind, KeyOnly.fixed_bind, PMF.map_bind]
      rcases y with x | z
      · rw [Hop.under, flatten, second, second, Hop.via_map, KeyOnly.fixed_map, PMF.bind_map]
        exact congrArg _ (funext fun a => ih a)
      · exact (PMF.pure_bind ..).trans ((ih (g (.inl z))).trans (PMF.pure_bind (g (.inl z)) fun a =>
          (fixed g ((k a).via (flatten r))).map (·, ())).symm)
  refine (congrArg (· true) (KeyOnly.fixed_bind g (p.serve (Hop.under V₀ fun x (u : Unit) => (·, u) <$> r x) ())
    fun y => second (pure (y.1 && @decide True (propDecidable _))))).trans ?_
  refine (congrArg (fun q => PMF.bind q _ true) (this p)).trans ?_
  rw [PMF.bind_map]
  refine congrArg (· true) (Eq.trans (congrArg _ (funext fun b => ?_)) (PMF.bind_pure _))
  cases b <;> simp [second, Prog.via, fixed, pure]

/-! ## The parts of a point -/
abbrev Tail := Fin 768 → Fin 256
def head (x : Bytes) : Dig := fun i => x.getD i 0
def tail (x : Bytes) : Tail := fun i => x.getD (64 + i) 0
theorem ofFn_head {x : Bytes} (h : x.length = 832) : List.ofFn (head x) = x.take 64 :=
  List.ext_getElem (by simp [h]) fun i h1 h2 => by
    rw [List.getElem_ofFn, List.getElem_take, head, List.getD_eq_getElem]
theorem ofFn_tail {x : Bytes} (h : x.length = 832) : List.ofFn (tail x) = x.drop 64 :=
  List.ext_getElem (by rw [List.length_ofFn, List.length_drop, h]) fun i h1 h2 => by
    rw [List.getElem_ofFn, List.getElem_drop, tail, List.getD_eq_getElem]
def digOf (o : Out) : Dig := fun i => o (i.castLE (by norm_num))
theorem ofFn_digOf (o : Out) : List.ofFn (digOf o) = take 64 o := by
  rw [take, ← Fin.ofFn_take_eq_take_ofFn (by norm_num)]; rfl
theorem law_digOf : (unif Out).map digOf = unif Dig := by
  let e : Dig × (Fin 192 → Fin 256) ≃ Out := Fin.appendEquiv 64 192
  have h (x) : digOf (e x) = x.1 := funext fun i => Fin.append_left x.1 x.2 i
  refine ext_mean fun g => ?_
  rw [KeyOnly.mean_map', ← mean_unif_congr e, mean_unif_prod]
  simp only [h, mean_const]
theorem move_length {n : ℕ} (hn : n < 832) (x : Bytes) : (move n x).length ≠ n ∧ (move n x).length ≠ 832 := by
  unfold move; split_ifs with h
  · rw [List.length_append, List.length_replicate]; omega
  · omega
theorem move_inj (n : ℕ) : Injective (move n) := fun x y h => by
  unfold move at h
  have len := congrArg List.length h
  split_ifs at h len with a b b
  · exact List.append_cancel_right h
  · rw [List.length_append, List.length_replicate] at len; omega
  · rw [List.length_append, List.length_replicate] at len; omega
  · exact h
/-- Points of 832 bytes as pairs, and the other strings. -/
abbrev Paired (O : Type) := O ⊕ (_ : Dig) × Tail
def cut (x : Bytes) : Paired Bytes := if x.length = 832 then .inr ⟨head x, tail x⟩ else .inl x
theorem cut_inj : Injective cut := fun x y h => by
  unfold cut at h
  split_ifs at h with a b
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr.inj h)
    rw [← List.take_append_drop 64 x, ← List.take_append_drop 64 y, ← ofFn_head a, ← ofFn_tail a, ← ofFn_head b, ← ofFn_tail b,
      h1, eq_of_heq h2]
  · exact Sum.inl.inj h
/-- Where the cells of the second world lie in the hash. -/
def place (pre tr : Bytes) : Paired (Bytes ⊕ Dig) → Bytes
  | .inl (.inl x) => move (128 + pre.length) x
  | .inl (.inr a) => tr ++ (pre ++ List.ofFn a)
  | .inr c => List.ofFn c.1 ++ List.ofFn c.2
theorem place_inj {pre tr : Bytes} (hp : pre.length < 704) (ht : tr.length = 64) : Injective (place pre tr) := by
  have m := move_length (n := 128 + pre.length) (by omega)
  rintro ((x | a) | ⟨y, w⟩) ((x' | a') | ⟨y', w'⟩) h <;> have len := congrArg List.length h <;>
    simp only [place, List.length_append, List.length_ofFn, ht] at h len
  · rw [move_inj _ h]
  · exact absurd (by omega) (m x).1
  · exact absurd len (m x).2
  · exact absurd (by omega) (m x').1
  · rw [List.ofFn_injective (List.append_cancel_left (List.append_cancel_left h))]
  · omega
  · exact absurd len.symm (m x').2
  · omega
  · obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [List.ofFn_injective h1, List.ofFn_injective h2]
end Common.KeyOnly
