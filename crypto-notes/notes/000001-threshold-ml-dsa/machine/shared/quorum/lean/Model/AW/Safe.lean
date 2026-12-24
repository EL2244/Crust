import Model.AW.Rare
/-! Each call of eta names a rare event, and shows only what the shifts keep. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW PW.Al PW.Fm
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab key10 Hit Rare keyO
set_option exponentiation.threshold 600
variable {N : Nat} {s : SE} {L : List (Lt N → Ob2)}

def Kept (s : SE) (L : List (Lt N → Ob2)) : Prop := ∀ o ∈ L, ∀ t t', Same s t t' → o t' = o t
/-- A closed string of a party that is not corrupted. -/
def Closed (s : SE) (σ : Str) : Prop := ∃ r y, s.rd σ.1 = some r ∧ look s.dat (σ.1, σ.2.1) = some y ∧ (σ.2.2.1 ∈ r.B.H ∧ σ.2.2.1 ∉ s.C r.m) ∧
  σ.2.2.2 < 8 ∧ ¬ y.Open σ.2.2.2
theorem Rare.imp {U A : Type} {D : Dist U} {L : List (U → A)} {h h' : U → Bool} {x y : Rat} (a : Rare D L h x) (i : ∀ u, h' u = true → h u = true)
    (l : x ≤ y) : Rare D L h' y := by
  unfold Rare at a ⊢; intro w h0 hw
  refine Rat.le_trans (E_mono _ fun u => Rat.mul_le_mul_of_nonneg_left ?_ (h0 u)) (Rat.le_trans (a w h0 hw)
    (Rat.mul_le_mul_of_nonneg_right l (E_nonneg _ h0)))
  have := i u
  cases e : h' u <;> cases e' : h u <;> simp_all [ind] <;> decide
theorem rare_none {U A : Type} (D : Dist U) (L : List (U → A)) {x : Rat} (h : 0 ≤ x) : Rare D L (fun _ => false) x := by
  unfold Rare; intro w h0 _
  simp only [ind, Bool.false_eq_true, if_false, Rat.mul_zero, E_zero]; exact Rat.mul_nonneg h (E_nonneg _ h0)
theorem e0 : (0 : Rat) ≤ 1 / 2 ^ 339 := by decide +kernel
section
variable (g : Good N s) (hL : Kept s L) (hs : ∀ e ∈ s.shut, Closed s e.1)
include g hL hs
theorem rare_own (x : Bytes) : Rare (unifT (Lt N)) L (fun t => decide (∃ e ∈ s.shut, Hit s t x e.1)) (s.shut.length * (1 / 2 ^ 339)) :=
  (Rare.any _ (l := s.shut) (h := fun e t => Hit s t x e.1) fun e m => by
    obtain ⟨_, _, a, b, c, d, f⟩ := hs e m; exact rare_hit g a b c d f hL x).imp
    (fun _ z => _root_.decide_eq_true (_root_.of_decide_eq_true z)) Rat.le_refl
theorem rare_new {σ : Str} (c : Closed s σ) (n : look s.shut σ = none) : Rare (unifT (Lt N)) L
    (fun t => decide ((∃ e ∈ s.tb, Hit s t e.1 σ) ∨ ∃ e ∈ s.shut, e.1.2.2.2 = σ.2.2.2 ∧ s.key t e.1 = s.key t σ))
    ((s.tb.length + s.shut.length : Nat) * (1 / 2 ^ 339)) := by
  obtain ⟨r, y, a, b, c, d, f⟩ := c
  have h1 := Rare.any (unifT (Lt N)) (l := s.tb) (h := fun e t => Hit s t e.1 σ) fun e _ => rare_hit g a b c d f hL e.1
  have h2 := Rare.any (unifT (Lt N)) (l := s.shut) (L := L) (x := 1 / 2 ^ 339)
    (h := fun e t => e.1.2.2.2 = σ.2.2.2 ∧ s.key t e.1 = s.key t σ) fun e m => by
      by_cases q : e.1.2.2.2 = σ.2.2.2
      · obtain ⟨_, _, _, b', _⟩ := hs e m
        refine (rare_meet g a b c d f hL b' (l' := e.1.2.2.1) fun z => ?_).imp (fun t z => _root_.decide_eq_true ?_) Rat.le_refl
        · have : e.1 = σ := by
            obtain ⟨⟨e1, e2, e3, e4⟩, _⟩ := e; obtain ⟨s1, s2, s3, s4⟩ := σ
            simp only [Prod.mk.injEq] at z q ⊢; exact ⟨z.1, z.2.1, z.2.2, q⟩
          have w : ∀ T : Table Str (List Y), e ∈ T → look T e.1 ≠ none := fun T => by
            induction T with
            | nil => nofun
            | cons x T ih => intro m; unfold look; split; nofun; next v => exact ih ((List.mem_cons.1 m).resolve_left fun k => v (k ▸ rfl))
          exact w _ m (this ▸ n)
        · have := (@_root_.of_decide_eq_true _ (propDecidable _) z).2
          rw [← q]; rw [show σ = (σ.1, σ.2.1, σ.2.2.1, e.1.2.2.2) by rw [q]] at this; exact this
      · exact (rare_none _ _ e0).imp (fun t z => absurd (@_root_.of_decide_eq_true _ (propDecidable _) z).1 q) Rat.le_refl
  refine (h1.or _ h2).imp (fun t z => ?_) (le_of_eq' (by rw [Rat.natCast_add, Rat.add_mul]))
  simpa using z
omit hs in
theorem rare_test {σ : Str} (c : Closed s σ) (x : List FP) : Rare (unifT (Lt N)) L (fun t => decide (x = s.key t σ)) ((1 : Nat) * (1 / 2 ^ 339)) :=
  let ⟨_, _, a, b, c, d, f⟩ := c
  (rare_key g a b c d f hL (fun t => x = s.key t σ) (fun _ => six x) (fun _ q => congrArg six q.symm) fun _ _ _ _ _ => rfl).imp (fun _ z => z)
    (le_of_eq' (Rat.one_mul _).symm)
end
/-- Later states ask more of two tables. -/
theorem Same.mono {s' : SE} {t t' : Lt N} (h : Same s' t t') (rd : ∀ b r, s.rd b = some r → s'.rd b = some r ∧ s.C r.m ⊆ s'.C r.m)
    (dat : ∀ x y, look s.dat x = some y → look s'.dat x = some y) : Same s t t' := fun b r e => by
  obtain ⟨e', c⟩ := rd b r e
  have p : ∀ (u : Lt N) i, s.prv u b i = s'.prv u b i := fun u i => by simp only [SE.prv, e, e']
  refine ⟨fun z hz => (h b r e').1 z (c hz), fun I y q i hi => ?_⟩
  have w := (h b r e').2 I y (dat _ _ q) i hi
  simp only [SE.key, p] at w ⊢
  exact ⟨w.1, w.2.1, fun j hj k hk z o => w.2.2 j hj k hk z (o.imp_left fun m => c m)⟩
/-- Fresh points of the lazy oracle are coins. -/
theorem ask_fresh : ∀ (l : List Bytes) (τ : Table Bytes Y), l.Nodup → (∀ x ∈ l, look τ x = none) → ∀ G : List Y × Table Bytes Y → Rat,
    ((askAll l).run (lazy (univ Y)) τ).E G = (iid (unifT Y) l.length).E fun c => G (c, (l.zip c).reverse ++ τ)
  | [], τ, _, _, G => by simp only [askAll, run, E_pure, iid, List.length_nil, List.zip_nil_left, List.reverse_nil, List.nil_append]
  | x :: l, τ, n, h, G => by
    simp only [askAll, askH, E_run_bind, E_run_map, run, E_bind, E_pure, lazy, h x List.mem_cons_self, E_map, iid, List.length_cons]
    unfold unifT
    refine E_congr _ fun y => ?_
    rw [ask_fresh l _ (List.nodup_cons.1 n).2 fun z m => by
      unfold look; rw [if_neg fun e : x = z => (List.nodup_cons.1 n).1 (e ▸ m)]; exact h z (List.mem_cons_of_mem _ m)]
    unfold unifT
    simp only [List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

end E2E.AW
