import NistP.SmallBase.Trace.Sound
import NistP.SmallBase.Check.ModelMap
/-! # From the comparison to the meaning of the expected tree -/
namespace NistP.SmallBase.Trace
variable {p : ℕ}

/-- The meaning of an expected tree. -/
def real (p : ℕ) (D : Ideal) (ι : ℕ → List ℕ) : Sig (ZMod p) (List ℕ) where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  cast d := (d.headD 0 : ℕ)
  get a := [a.val]
  call f j l := (D.fn f l).getD j []
  num n := [n]
  inp := ι

structure SigHom {α δ β ε : Type} (S : Sig α δ) (T : Sig β ε) (f : α → β) (g : δ → ε) : Prop extends Hom S.toOps T.toOps f where
  cast : ∀ d, f (S.cast d) = T.cast (g d)
  get : ∀ a, g (S.get a) = T.get (f a)
  call : ∀ n j l, g (S.call n j l) = T.call n j (l.map g)
  num : ∀ n, g (S.num n) = T.num n
  inp : ∀ n, g (S.inp n) = T.inp n

abbrev Expected := ∀ {α δ : Type}, Sig α δ → RTree δ
def Expected.Natural (E : Expected) : Prop := ∀ {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {f g}, SigHom S T f g → (E S).map g = E T

variable {D : Ideal} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod p} {A : Atoms}

abbrev Both (ρ : ℕ → ZMod p) := {x : Option Poly × ZMod p // ∀ q, x.1 = some q → q.eval ρ = x.2}
abbrev BothD (D : Ideal) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod p) := {x : Option DT × List ℕ // ∀ d, x.1 = some d → d.eval D ι ρ = x.2}

theorem each_both : ∀ (l : List (BothD D ι ρ)) {r}, each id (l.map (·.1.1)) = some r → r.map (·.eval D ι ρ) = l.map (·.1.2)
  | [], _, e => by cases e; rfl
  | a :: l, _, e => by
    simp only [List.map_cons, each, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, id] at e
    obtain ⟨b, h, r, h', rfl⟩ := e
    simp [a.2 b h, each_both l h']

def pairs [NeZero p] (H : Agrees D ι ρ A) (B : D.Basic) : Sig (Both ρ) (BothD D ι ρ) where
  zero := ⟨(A.sig.zero, 0), by rintro _ ⟨⟩; rfl⟩
  one := ⟨(A.sig.one, 1), by rintro _ ⟨⟩; simp [Poly.eval, Mono.eval]⟩
  add a b := ⟨(A.sig.add a.1.1 b.1.1, a.1.2 + b.1.2), fun q e => by
    simp only [Atoms.sig, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨x, hx, y, hy, rfl⟩ := e; rw [Poly.eval_add, a.2 x hx, b.2 y hy]⟩
  sub a b := ⟨(A.sig.sub a.1.1 b.1.1, a.1.2 - b.1.2), fun q e => by
    simp only [Atoms.sig, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨x, hx, y, hy, rfl⟩ := e; rw [Poly.eval_sub, a.2 x hx, b.2 y hy]⟩
  mul a b := ⟨(A.sig.mul a.1.1 b.1.1, a.1.2 * b.1.2), fun q e => by
    simp only [Atoms.sig, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, hx, y, hy, e⟩ := e; rw [mul_eval H e, a.2 x hx, b.2 y hy]⟩
  cast d := ⟨(A.sig.cast d.1.1, (d.1.2.headD 0 : ℕ)), fun q e => by
    simp only [Atoms.sig, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, hx, e⟩ := e; rw [castOf_eval H B e, d.2 x hx]⟩
  get a := ⟨(A.sig.get a.1.1, [a.1.2.val]), fun q e => by
    simp only [Atoms.sig, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨x, hx, e⟩ := e; rw [getOf_eval H e, a.2 x hx]⟩
  call f j l := ⟨(A.sig.call f j (l.map (·.1.1)), (D.fn f (l.map (·.1.2))).getD j []), fun q e => by
    simp only [Atoms.sig, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨x, hx, rfl⟩ := e; rw [DT.eval, DT.evals_list, each_both l hx]⟩
  num n := ⟨(some (.num n), [n]), by rintro _ ⟨⟩; rfl⟩
  inp h := ⟨(some (.inp h), ι h), by rintro _ ⟨⟩; rfl⟩

theorem both_list : ∀ {l : List (BothD D ι ρ)} {r : List DT}, l.map (·.1.1) = r.map some → r.map (·.eval D ι ρ) = l.map (·.1.2)
  | [], [], _ => rfl
  | a :: _, b :: _, e => by simp only [List.map_cons, List.cons.injEq] at e ⊢; exact ⟨a.2 b e.1, both_list e.2⟩

theorem fits_sound {free : String → Bool} (F : ∀ f, free f → ∀ a, D.pre f a) {r} : ∀ (T : RTree (BothD D ι ρ)) (R : RTree DT)
    (known : List (String × List (BothD D ι ρ))), (∀ x ∈ known, D.pre x.1 (x.2.map (·.1.2))) →
    fits free (known.map fun x => (x.1, x.2.map (·.1.1))) (T.map (·.1.1)) R → (T.map (·.1.2)).Holds D r → (R.map (·.eval D ι ρ)).Holds D r := by
  have need {known : List (String × List (BothD D ι ρ))} (K : ∀ x ∈ known, D.pre x.1 (x.2.map (·.1.2))) {n : List (String × List DT)}
      (h : n.all fun x => free x.1 || (known.map fun x => (x.1, x.2.map (·.1.1))).contains (x.1, x.2.map some)) :
      ∀ x ∈ n.map fun x => (x.1, x.2.map (·.eval D ι ρ)), D.pre x.1 x.2 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.1 h y hy with c | c
    · exact F _ c _
    · obtain ⟨z, hz, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 c)
      simp only [Prod.mk.injEq] at e
      simp only [both_list e.2, ← e.1]; exact K z hz
  have more {known n : List (String × List (BothD D ι ρ))} (K : ∀ x ∈ known, D.pre x.1 (x.2.map (·.1.2)))
      (N : ∀ x ∈ n.map fun x => (x.1, x.2.map (·.1.2)), D.pre x.1 x.2) : ∀ x ∈ n ++ known, D.pre x.1 (x.2.map (·.1.2)) :=
    fun x hx => (List.mem_append.1 hx).elim (fun c => N _ (List.mem_map_of_mem c)) (K x)
  intro T
  induction T with
  | more => intro _ _ _ _ h; exact h.elim
  | ret n v =>
    rintro (_ | _ | _) known K f h <;> simp only [RTree.map, fits, Bool.and_eq_true, beq_iff_eq, ← List.map_append, Bool.false_eq_true] at f
    exact ⟨need (more K h.1) f.1, (both_list f.2).trans h.2⟩
  | fork n c a b iha ihb =>
    rintro (_ | _ | _) known K f h <;> simp only [RTree.map, fits, Bool.and_eq_true, beq_iff_eq, ← List.map_append, Bool.false_eq_true] at f
    obtain ⟨N, k, hk, h⟩ := h
    refine ⟨need (more K N) f.1.1.1, k, (c.2 _ f.1.1.2).trans hk, ?_⟩
    split <;> rename_i z
    · exact iha _ _ (more K N) f.1.2 (by simpa [z] using h)
    · exact ihb _ _ (more K N) f.2 (by simpa [z] using h)

end NistP.SmallBase.Trace
