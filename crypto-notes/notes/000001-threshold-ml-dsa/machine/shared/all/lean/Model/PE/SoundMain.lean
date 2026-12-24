import Model.PE.SoundE
set_option linter.unusedSectionVars false
namespace E2E.PE.Snd
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.rounds Par.plc Par.zp Par.log

theorem inv_aft (R : Par) (m : Nat) (adv : Skel.Hist RunIn RunOut → RunIn) (N : Nat) (ω : Om) : Inv R ω (aft R m adv N ω) :=
  inv_st R ω _

section
variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) (adv : Skel.Hist RunIn RunOut → RunIn) {N t0 : Nat} (ht : t0 < N) {ω : Om}
  {o : Sec} {cs : List Common} {first : Vec}
  (e : (R.step ω ((mach R).st ω ((mach R).exec adv ω t0)) (adv ((mach R).exec adv ω t0))).1 = .pass o cs first)
include h hk ht e
theorem aft_facts {m : Nat} (h0 : 0 < m) (hm : m ≤ R.k + 6) :
    Le (aft R m adv N ω) ((mach R).st ω ((mach R).exec adv ω (t0 + 1))) ∧ (∃ j, ((aft R m adv N ω).tr j).length = m) ∧
    csAt m (aft R m adv N ω).tr = (cs.take (R.k + 6)).take m := by
  have fp := (first_pass h hk (inv_st R ω _) e).1
  have s0 : Stop R m ω _ _ := .inr ⟨_, by rw [pass_len hk e]; omega⟩
  rcases fz_exec (R := R) (m := m) adv ω N with ⟨-, b⟩ | ⟨τ, a, b, c⟩
  · exact absurd s0 (b t0 ht)
  have hτ : τ ≤ t0 := Nat.le_of_not_lt fun x => c t0 x s0
  have eu : aft R m adv N ω = (mach R).st ω ((mach R).exec adv ω (τ + 1)) := by unfold aft; rw [a]; rfl
  obtain ⟨l, el⟩ := exec_suffix (R := R) adv ω (show τ + 1 ≤ t0 + 1 by omega)
  have le : Le (aft R m adv N ω) ((mach R).st ω ((mach R).exec adv ω (t0 + 1))) := by rw [eu, el]; exact st_le R ω l _
  have ex : ∃ j, ((aft R m adv N ω).tr j).length = m := by
    rcases b with ⟨v, b⟩ | ⟨j, b⟩
    · rw [eu] at le
      exact absurd b (no_disclose h hk (inv_st R ω _) fp (.inl le) v)
    · refine ⟨j, Nat.le_antisymm ?_ (by rw [eu]; exact b)⟩
      have x := fz_len (R := R) adv h0 ω N j
      have y := step_len R ω ((mach R).st ω (fz R m adv ω N)) (adv (fz R m adv ω N)) j
      exact Nat.le_trans y x
  refine ⟨le, ex, ?_⟩
  unfold csAt; rw [dif_pos ex]
  have sp := choose_spec ex
  generalize choose ex = j at sp
  have hj := (Inv.tr_hon h hk (inv_aft R m adv N ω) (j := j) fun x => by rw [x] at sp; simp at sp; omega).1
  have := fp.coms j hj
  have p := take_prefix (le.tr j) (Nat.le_of_eq sp.symm)
  rw [← this, List.take_take, Nat.min_eq_left hm, ← List.map_take]
  exact congrArg _ ((List.take_of_length_le (Nat.le_of_eq sp)).symm.trans p.symm)
theorem sh_final {j : Id} (hj : j ∈ R.hon R.S) :
    shAtP R ω (aft R R.k adv N ω) j = shAtP R ω ((mach R).st ω ((mach R).exec adv ω (t0 + 1))) j ∧
    shAtQ R ω (aft R R.k adv N ω) j = shAtQ R ω ((mach R).st ω ((mach R).exec adv ω (t0 + 1))) j := by
  have z := (sz h hk).k_ge
  obtain ⟨le, ⟨i, hi⟩, -⟩ := aft_facts h hk adv ht e (m := R.k) (by omega) (by omega)
  have d := Inv.dealt_all h hk (inv_aft R R.k adv N ω) (j := i) (by omega) j hj
  obtain ⟨J, eJ⟩ := Option.isSome_iff_exists.1 d.1
  unfold shAtP shAtQ
  rw [viewAt_eq eJ, viewAt_eq (le.join j J eJ)]
  exact shP_head _ j (le.tr j) d.2
end

theorem rcvH_sub {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) (v : Val) : rcvH R v ⊆ R.hon R.S := by
  cases v
  · exact HD_HS h hk
  · exact fun _ x => x

theorem sound {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) : StSound R := fun adv N => by
  refine (check_bound h hk adv N).mono fun ω ⟨t0, ht, o, cs, first, e, _, ng⟩ => ?_
  have z := (sz h hk).k_ge
  obtain ⟨st, ow, -⟩ := first_pass h hk (inv_st R ω _) e
  have sf := fun j hj => sh_final h hk adv ht e (j := j) hj
  have c0 := (aft_facts h hk adv ht e (m := R.k) (by omega) (by omega)).2.2
  have c2 := (aft_facts h hk adv ht e (m := R.k + 2) (by omega) (by omega)).2.2
  have c4 := (aft_facts h hk adv ht e (m := R.k + 4) (by omega) (by omega)).2.2
  have eT : (mach R).st ω ((mach R).exec adv ω (t0 + 1)) =
    (R.step ω ((mach R).st ω ((mach R).exec adv ω t0)) (adv ((mach R).exec adv ω t0))).2 := rfl
  rw [eT] at sf
  generalize (R.step ω ((mach R).st ω ((mach R).exec adv ω t0)) (adv ((mach R).exec adv ω t0))).2 = t at st ow sf ng
  generalize cs.take (R.k + 6) = c at st ow c0 c2 c4 ng
  have sP : ∀ j ∈ R.hon R.S, ∀ v, (KP h hk adv N).sh ω v j = shAtP R ω t j v.1 := fun j hj v => congrFun (sf j hj).1 v.1
  have sQ : ∀ j ∈ R.hon R.S, ∀ v, (KQ h hk adv N).sh ω v j = shAtQ R ω t j v.1 := fun j hj v => congrFun (sf j hj).2 v.1
  have lg : (KP h hk adv N).lg ω = logS R (c.take R.k) := congrArg (logS R) c0
  refine ⟨byContradiction fun nb => ng ⟨fun v hv => ?_, fun v hv => ?_, fun t' x hx => ?_⟩, ?_, passQ h hk st ow adv N sQ⟩
  · exact byContradiction fun n => nb (.inl (.inl ⟨⟨v, hv⟩, fun y =>
      n (Cons.congr y fun j hj => (sP j (rcvH_sub h hk v hj) ⟨v, hv⟩).symm)⟩))
  · exact byContradiction fun n => nb (.inr ⟨⟨v, hv⟩, fun y =>
      n (Cons.congr y fun j hj => (sQ j (rcvH_sub h hk v hj) ⟨v, hv⟩).symm)⟩)
  · obtain ⟨b1, b2, b3, -⟩ := log_take (R := R) (by omega) c (Nat.le_refl R.k)
    refine byContradiction fun n => nb (.inl (.inr ⟨t', ?_, fun y => n ?_⟩))
    · rw [lg]; unfold logS; rw [b3]; exact (List.getElem?_eq_some_iff.1 hx).1
    · rw [lg] at y; unfold logS at y
      rw [b1, b2, b3, toLog_rel _ _ hx, mapR_eval] at y
      rw [Nat.zero_add]
      refine .trans (Rel.eval_congr _ fun p hp => ?_) y
      have l := low_in ((log_facts h hk c).2.2 x (List.mem_of_getElem? hx) p hp)
      have : clamp R (R.plc c p) = ⟨_, l⟩ := Subtype.ext (clamp_val l)
      rw [this]; unfold secP; rw [if_pos l]
      exact interp_congr (fun j hj => (sP j (rcvH_sub h hk _ hj) ⟨_, l⟩).symm) 0
  · have e2 : (KP h hk adv N).s2 ω = R.s2 c := (congrArg R.s2 c2).trans (by
      funext x; unfold Par.s2; rw [getD_take' _ (by omega)])
    have e4 : (KP h hk adv N).s4 ω = R.s4 c := (congrArg R.s4 c4).trans (by
      funext x; unfold Par.s4; rw [getD_take' _ (by omega)])
    unfold CheckP.Pass
    rw [lg, e2, e4]
    exact passP h hk st ow _ sP

end E2E.PE.Snd

theorem E2E.PE.sound {R : E2E.Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) : E2E.PE.StSound R := E2E.PE.Snd.sound h hk
