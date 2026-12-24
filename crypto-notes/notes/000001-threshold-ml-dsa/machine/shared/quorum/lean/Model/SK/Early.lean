import Model.SK.EarlyA
import Model.SK.EarlyB
/-! Tags that are tested before they are made. -/
namespace E2E.RO
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.SK ISt
variable {K : Kem1}

theorem early_of (bx : ISt K → BQ K → KP K (BA K × ISt K)) (S : Sys (KemQ K.toKem) (KemA K.toKem))
    (h1 : ∀ s e q, bx (s.setE e) q = (bx s q).map fun r => (r.1, r.2.setE e))
    (h2 : ∀ s h c n t, s.Unmade h c → bx s (.check h c n t) = .ret (.bit false, s))
    (h3 : ∀ s h c, s.Unmade h c → bx s (.eval h c) = s.under (s.name h) c fun s x => .ret (.big x, s)) :
    StmtEarly K (over bx {} S) (over (early bx) {} S) := by
  intro nc T hT
  have u : unif (univ Big) = unifT Big := by unfold unifT; rfl
  have k : ∀ (s : ISt K × S.σ) q, Ea.Three (univ Big) (·.take 32) BQ.isCheck (fun (s : ISt K × S.σ) e => (s.1.setE e, s.2))
      (Prog.wrap bx S.step) (Prog.wrap (early bx) S.step) s q := fun s q => by
    have same : (∀ e, early bx (s.1.setE e) q = bx (s.1.setE e) q) → Ea.Three (univ Big) (·.take 32) BQ.isCheck
        (fun (s : ISt K × S.σ) e => (s.1.setE e, s.2)) (Prog.wrap bx S.step) (Prog.wrap (early bx) S.step) s q := fun a =>
      .inl fun e g => by simp only [Prog.wrap, E_map, a, h1, E_run_map]
    cases q with
    | check h c n t =>
      by_cases a : s.1.Unmade h c ∧ n = 32
      · refine .inr (.inl ⟨Nat.le_refl _, (s.1.name h, c), t, .bit false, fun g => by simp only [Prog.wrap, E_map, h2 _ _ _ _ _ a.1, run, E_pure],
          fun e g => ?_⟩)
        rw [Prog.wrap, E_map, RO.early, if_pos (show (s.1.setE e).Unmade h c ∧ n = 32 from a), run, E_bind]
        exact E_congr _ fun r => by split; exact E_run_fail ..; exact E_pure ..
      · exact same fun e => if_neg a
    | eval h c =>
      by_cases a : s.1.Unmade h c
      · refine .inr (.inr ⟨(s.1.name h, c), .big, fun v => ({ s.1 with priv := ((s.1.name h, c), v) :: s.1.priv }, s.2), fun g => ?_,
          fun e g => ?_⟩)
        · simp only [Prog.wrap, E_map, h3 _ _ _ a, under, run, E_bind, E_pure]
          rw [E_lazy_none a.2.2]
        · rw [Prog.wrap, E_map, RO.early, if_pos (show (s.1.setE e).Unmade h c from a), run, E_bind]
          exact E_congr _ fun r => E_pure ..
      · exact same fun e => if_neg a
    | _ => exact same fun _ => rfl
  have w := SB.w_nonneg 256
  simp only [out, Dist.Pr, E_map, E_bind, over, id]
  refine Ea.le_add _ (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide))) fun v _ => ?_
  have r := Ea.run_le (u ▸ SB.big_mass) (fun t => u ▸ SB.take_point 32 (by decide) t) w k T nc hT ({}, v) []
  rw [Ea.miss, E_pure] at r
  refine Rat.le_trans r (Rat.add_le_add_left.2 (le_of_eq' ?_))
  simp only [List.length_nil, Rat.div_def, Rat.one_mul]
  grind
theorem echo_of {c : KCall K} (h : c.isEcho = true) : ∃ nm i j th x, c = .echo nm i j th x := by
  cases c <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases h
theorem hopEarly (K : Kem1) (cd : Codec) (nk cm : Nat) : StmtEarly K (boxISys K cd nk cm true false) (boxESys K cd nk cm) :=
  early_of _ _ (boxI_e cd true)
    (fun s h c n t a => by
      simp only [boxI]
      split
      · exact absurd ‹_› (a.2.1 _)
      · rw [a.2.2])
    fun s h c a => by
      obtain ⟨nm, i, j, th, x, rfl⟩ := echo_of a.1
      have := a.2.1
      simp only [boxI]

end E2E.RO
