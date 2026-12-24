import MoulinTables.Witness.Engine.Opened
import MoulinTables.Witness.Engine.Always

/-! # The set-ups of the witnesses are toys, and other set-ups serve in their place -/
noncomputable section
namespace MoulinTables.Opened.Witness
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified
open scoped ENNReal

/-- **The dealer of the witnesses is a toy.** It gives one key under all labels of a deal. -/
theorem one_key (G : Setting) [G.Chosen] (n : ℕ) (join : (reach 1 n).Pages Page ≃ G.Tail) [Nonempty G.H] :
    ∃ D, origin G n join false = .dealer D ∧ ∀ k a b, D.derive k a = D.derive k b := ⟨_, rfl, fun _ _ _ => rfl⟩

section Rehash
variable {G : Setting} [G.Chosen] (V : Build G) (h₁ : V.P.Terms × (V.P.H → Option V.P.Dg) → V.P.Dg) (h₂ : V.P.K × V.P.Dg × V.P.S → V.P.Dg)
  (h₃ : List V.P.Dg → V.P.Dg)
/-- The set-up with other hashes for names, keys and lists. -/
@[reducible] def rehash : Setup.Setting := { V.P with hashName := h₁, hashKey := h₂, hashList := h₃ }
/-- The build with these hashes, and with another KEM or dealer. -/
@[reducible] def rebuilt (O : Origin (rehash V h₁ h₂ h₃)) : Build G :=
  ⟨V.Y, V.S, rehash V h₁ h₂ h₃, ⟨V.T.same, V.T.corrupt, V.T.fits, V.T.all, V.T.set, V.T.has, V.T.key, V.T.label, V.T.answer⟩, V.I, V.beside, O⟩
/-- With its own hashes and its own KEM or dealer, a build stays as it is. -/
theorem rebuilt_self : rebuilt V V.P.hashName V.P.hashKey V.P.hashList V.O = V := rfl
variable {V} in
/-- **The premises on a build do not read the three hashes of the set-up either.** Any hashes, with any KEM or dealer and any `F` under pair keys, serve in place of the toys. -/
theorem any_hashes {X z b} (h : V.Ok X z b) (O : Origin (rehash V h₁ h₂ h₃)) : (rebuilt V h₁ h₂ h₃ O).Ok X z b :=
  ⟨h.setup, h.reads, h.timed, h.suffices', h.most, h.pages⟩
end Rehash

theorem prf_zero {K L : Type} [Fintype K] [Nonempty K] {Y : L → Type} [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] (F : K → (l : L) → Y l)
    {D : Prog (Empty ⊕ L) (Two (fun _ => Unit) Y) Prop} {y} (a : Always D y) : Keyed.prf Env.closed F D = 0 := by
  have b := (Always.sample (unif K) fun k => a.via (Keyed.answering (F k))).pr Env.closed
  have c := (a.serve (keeps fun l => unif (Y l)) fun _ => none).pr Env.closed
  exact sub_eq_zero.2 (b.trans c.symm)
/-- **The terms of the set-up are not large by their form.** On each build from a dealer, a game whose chance no host changes pays no term of a solver. -/
theorem no_solver_term {G : Setting} [G.Chosen] (V : Build G) (X : G.Profile) {A : V.Game Prop} {y} (a : Always A y) (D) (h : V.O = .dealer D) (d e : ℕ) :
    V.terms X A d e = dealtCost D d e := by
  obtain ⟨Y, S, P, T, I, z, O⟩ := V
  dsimp only at h D
  subst h
  have one (f) : Origin.terms (.dealer D) (above T X I f (A.at f)) d e = dealtCost D d e := by
    have b : Always (above T X I f (A.at f)) y := ((((a.via _).serve _ _).serve _ _).serve _ _)
    have m : Always (masters D (above T X I f (A.at f))) y := by
      unfold masters dealing aside
      exact (b.serve _ _).serve _ _
    have n : Always (Setup.Setting.dealt Dealing.Post.opens (dealtSimulator D) id (above T X I f (A.at f))) y := by
      refine Always.sample _ fun s => fun _ _ _ => ?_
      rw [mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_serve]; exact b ..
    simp only [Origin.terms, dealtTerms, Setup.prfTerms, Setup.solver]
    rw [sum_eq_zero, sum_eq_zero]
    · simp
    · exact fun i _ => prf_zero _ (n.serve _ _)
    · exact fun i _ => prf_zero _ (m.serve _ _)
  simp only [Build.terms, overF, one, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

/-- **Agreement on the set-up is built into the game.** The code between the levels keeps one state for all honest holders. After a name is admitted, an admission reads the stored run,
and changes nothing if this run has another name. -/
theorem second_name_refused {G : Setting} [G.Chosen] (V : Build G) (i : G.H) (m : V.P.Id) (t : Setup.Setting.Gate G V.P) (n : V.P.Dg) (ht : t.name = some n) :
    ∃ k, Specified.gate (RB := V.O.Ans) V.T (.inr (.admit i m)) t = .ask (.inl (.inr (.result m))) k ∧
      ∀ a : V.P.Result, a.name ≠ n → k (some a) = .ret ((), t) := by
  refine ⟨_, rfl, fun a ne => ?_⟩
  change (if _ then _ else _) = _
  rw [if_neg (by simp [ht, ne.symm])]
  rfl

end MoulinTables.Opened.Witness
