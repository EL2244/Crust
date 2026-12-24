import Sylvanite.Proof.Math.Uc.RareCost
/-! A simulated request rarely repeats a prefix. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α β : Type} {H : Q → A}
  {cKey cLoad cBlind cEval cFin cVal cExt : ℕ} {qH u qU qE qV qL qS qF : ℕ}

/-- The prefixes of the sessions and of the answered requests. -/
def Fn.prefixes (pre : Bytes → Bytes) (f : Fn) : List Bytes :=
  f.sessions.map (fun s => pre (s.elim [] (·.req))) ++ f.answers.map fun a => pre a.1.2.2

theorem Fn.mem_prefixes {pre : Bytes → Bytes} {f : Fn} {r t req} (h : ¬ f.fresh pre r t req) :
    pre req ∈ f.prefixes pre := by
  by_contra hn
  simp only [Fn.prefixes, List.mem_append, List.mem_map, not_or, not_exists, not_and] at hn
  refine h ?_
  simp only [Fn.fresh, Fn.started, Fn.served, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    Option.any_eq_false]
  refine ⟨fun s hs => ?_, fun i _ a ha => ?_⟩
  · cases s with
    | none => simp
    | some s => simpa using fun _ _ => hn.1 _ hs
  · simpa using fun _ _ => hn.2 _ ha

variable [Fintype O] [Nonempty O]

theorem reused_le {Z : Env (Rom Q A) free Leak α} {ε ε'} (he : EntropyCore S C ε ε')
    (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (hybA U bytes v lim Z) (fun x => x.1.1.2.flags.reused) ≤ qS * ((qS + qE : ℕ) * ε + ε') := by
  have hS : Z.Cost wStart qS := Cost.mono_weight (by
    rintro (q | q); · rfl
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl) hZ.start
  have hE : Z.Cost wEval qE := Cost.mono_weight (by
    rintro (q | q); · rfl
    cases q <;> rfl) hZ.eval
  refine rom_le_const fun H => ?_
  rw [eval_closed, Pr_map]
  refine run_hazard (σ := Hyb C × Low P)
    (fun m s => s.1.f.sessions.length + s.1.f.answers.length + m ≤ qS + qE)
    (fun s => s.1.flags.reused) (fun q m s hs _ o ho => .inr ?_) (fun q m s hs hb => ?_) hS (hS.add hE) _
    (by simp) id
  · replace ho := mem_under ho
    rcases wStart_cases q with e | ⟨k, t, xs, rfl⟩
    · have := (leaves_low (frame q e s.1) ho).1
      have a := congrArg List.length this.inputs
      have b := this.answers
      simp only [List.length_map] at a b; omega
    · have : Leaves (fun o => o.2.f.sessions.length = s.1.f.sessions.length + 1 ∧
          o.2.f.answers = s.1.f.answers)
          (hybStep U bytes v lim (.inr (.cli (.start k t xs)) : EQ Q A free) s.1) := by
        simp only [hybStep, hybCall]; split
        exacts [.pure ⟨by simp, rfl⟩, .map _ fun _ => ⟨by simp, rfl⟩]
      have := leaves_low this ho
      simp only [wStart, wEval] at hs this; rw [this.1, this.2]; omega
  · rcases wStart_cases q with e | ⟨k, t, xs, rfl⟩
    · exact (pr_eq_zero fun o ho => mt (leaves_low (frame q e s.1) (mem_under ho)).2.1 hb).le.trans zero_le
    simp only [under, hybStep, hybCall, wStart, Nat.cast_one, one_mul, Pr_map]
    split
    · exact (pr_eq_zero fun o ho => by rw [may_pure.1 ho]; exact hb).le.trans zero_le
    · rename_i ck _
      have := he H ck t (xs.map List.length) (s.1.f.prefixes S.reqId).toFinset
      rw [← eval_plain (U := U) _ s.2, Pr_map] at this
      rw [low_map, eval_map, Pr_map]
      refine (Pr_mono _ fun o _ e => ?_).trans (this.trans ?_)
      · obtain ⟨r, a, b⟩ := e.resolve_left hb
        exact ⟨r, a, List.mem_toFinset.2 (Fn.mem_prefixes b)⟩
      · gcongr
        refine (List.toFinset_card_le _).trans ?_
        simp only [Fn.prefixes, List.length_append, List.length_map]; omega

end Sylvanite.Final.Uc
