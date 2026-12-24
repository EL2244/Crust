import Sylvanite.Proof.Math.Uc.RefuseT9Fin
import Sylvanite.Proof.Math.Uc.RefuseBase
import Sylvanite.Proof.Math.Uc.RefuseT9Clash
/-! A missing ticket in the first hybrid is a missing ticket of the bookkeeper. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {n m : ℕ} {α β γ δ : Type} {H : Q → A}

namespace T9
variable (hs : Static U bytes free) (ha : Apart U) (hl : Laws U bytes H)

theorem off_stays (q : ((Rom Q A).E ⊕ Q) ⊕ Call free) {s : Hyb C} (z : Off m s) :
    (hybStep U bytes v lim q s).Leaves fun o => Off m o.2 := by
  have hv : ∀ {β} sk i t x (f : _ → HProg P (β × Hyb C)),
      (∀ a (s' : Hyb C), Off m s' → (f (a, s')).Leaves fun o => Off m o.2) →
      (hybValue bytes sk i t x s >>= f).Leaves fun o => Off m o.2 := fun sk i t x f hf => by
    simp only [hybValue, bind_assoc, pure_def, pure_bind']
    exact .bind _ fun _ => .bind _ fun _ => hf _ _ (z.imp_right (.imp_right (.imp_right (.imp_left .inl))))
  rcases q with (e | q) | q
  · exact e.elim
  · simp only [hybStep, hybHash]
    split
    swap
    · exact .map _ fun _ => z
    refine .bind _ ?_
    rintro ⟨i, _ | κ⟩
    · exact .map _ fun _ => z
    refine .bind _ ?_
    rintro (_ | c)
    · exact .map _ fun _ => z
    dsimp only
    split
    · refine .map _ fun _ => ?_
      dsimp only
      split_ifs
      · exact z
      · split <;> exact z
    · exact .map _ fun _ => z
  rcases q with _ | _ | _ | _ | _ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | (_ | ⟨j, t, xs⟩ | ⟨j, r⟩)
  · exact .map _ fun _ => z
  · exact .map _ fun _ => z.imp_left .inl
  · exact .map _ fun _ => by dsimp only; split_ifs <;> exact z
  · exact .map _ fun _ => z
  · exact .map _ fun ⟨_, a⟩ => by cases a <;> exact z
  · refine .bind _ fun ks => ?_
    split
    · exact hv _ _ _ _ _ fun _ _ z => .pure z
    · exact .pure z
  · refine .bind _ fun ks => ?_
    split
    · exact hv _ _ _ _ _ fun _ _ z => .map _ fun _ => z
    · exact .pure z
  · exact .map _ fun _ => z.imp_left .inl
  · simp only [hybStep, hybCall]
    split
    · exact .pure z
    · exact .map _ fun _ => z.imp_right (.imp_left .inl)
  · simp only [hybStep, hybCall]
    split
    · split_ifs
      · exact .pure z
      refine .bind _ ?_
      rintro ⟨⟨l, _ | d⟩, st⟩
      · exact .pure (z.imp_left .inl)
      · exact .bind _ fun _ => .pure (z.imp .inl (.imp_right (.imp .inl (.imp .inl
          (·.trans_le (Nat.le_add_right ..))))))
    · exact .pure z

theorem leaves_eval {p : α → Prop} {c : Comp Q (fun _ => A) α} (h : c.Leaves p) {a} (x : May H c a) : p a := by
  induction h with
  | pure e => exact of_pure x ▸ e
  | query _ ih => exact ih _ x
  | sample _ ih =>
    obtain ⟨b, -, x⟩ := (PMF.mem_support_bind_iff ..).1 x
    exact ih b x

include hs ha hl in
theorem step (hm : m = 0 ∨ S.nOut = 1) (q : ((Rom Q A).E ⊕ Q) ⊕ Call free) {s k b g}
    (hi : HybInv U H (s, k)) (nb : ¬ k.1.1.Bad) (h : Rel P H s k.1.1 b g) : Lift (Good P m H) 0
    ((low U (hybStep U bytes v lim q s) k).eval H)
    ((glow U bytes (bookStep P bytes lim n m q b) g).eval H) := by
  have : ¬ b.over := by simp [Books.over, h.dead, h.short]
  rcases q with (e | q) | q
  · exact e.elim
  all_goals rw [bookStep, if_neg this]
  · exact .of_forall fun _ x _ y => hash_step ha hl hi h x y
  rcases q with _ | _ | _ | _ | _ | _ | _ | (_ | _ | _)
  · exact .of_forall fun _ x _ y => free_step (v := v) hs h x y
  · exact key_step (v := v) ha hl hi h
  · exact corrupt_step (v := v) hi h
  · exact upkeep_step (v := v) ha h
  · exact eval_step (v := v) ha h
  · exact .of_forall fun _ x _ y => value_call (v := v) hs ha hl hi h x y
  · exact .of_forall fun _ x _ y => check_call (v := v) hs ha hl hi h x y
  · exact .of_forall fun _ x _ y => load_step (v := v) ha hl hi h x y
  · exact start_step (v := v) ha hi nb h
  · exact finish_step hs ha hl hm hi nb h

include hs ha hl in
theorem refused_end (hm : m = 0 ∨ S.nOut = 1) (Z : Env (Rom Q A) free Leak α) :
    Pr (((closed U bytes v lim Z).subst RQ.semA).eval H) (Run.Refused m) ≤
      Pr (Z.run (gunder U bytes lim n m H) ({}, {}, [])) fun o => End P H o.2.1 o.2.2 := by
  have := run_until_bad (h := under U (hybStep U bytes v lim) H) (h' := gunder U bytes lim n m H)
    (fun s t => HybInv U H s ∧ Rel P H s.1 s.2.1.1 t.1 t.2)
    (fun s => HybInv U H s ∧ (Off m s.1 ∨ s.2.1.1.Bad)) (fun t => End P H t.1 t.2) ?_ ?_ ?_ Z
    (s := ({}, ({}, []), [])) (t := ({}, {}, [])) ⟨inv_init, by constructor <;> simp [strip, filed]⟩
  · rw [eval_closed, Pr_map]
    simpa using this.pr_le (E' := fun o => End P H o.2.1 o.2.2) fun a b x ⟨r, y1, y2, y3, y4, y5, y6⟩ =>
      x.elim (fun x => (x.2.elim (fun z => z.elim y1 (·.elim y2 (·.elim y3 (·.elim y4 (not_lt.2 y6))))) y5).elim)
        (·.resolve_right fun x => x.2.2.ok r)
  · rintro q s ⟨hi, z⟩ o ho
    refine ⟨inv_step hs hl ha q s hi o ho, z.imp (fun z => ?_) fun z => ?_⟩
    · exact leaves_eval ((off_stays q z).of_sim _ _) (mem_under ho)
    · rcases q with (e | q) | q
      exacts [e.elim, (inv_hash hl ha hi (mem_under ho)).2.1.bad z,
        (step_call hs hl ha hi (mem_under ho)).2.1.bad z]
  · intro q t z o ho
    rwa [gunder_over (by simp [Books.over, z.1]) ho]
  · rintro q ⟨s, k⟩ ⟨b, g⟩ ⟨hi, h⟩ nb -
    refine Lift.mono_support (Φ := fun o o' => Good P m H ((o.1, o.2.1), o.2.2) ((o'.1, o'.2.1), o'.2.2))
      (Lift.map_iff (step hs ha hl hm q hi (fun z => nb ⟨hi, .inr z⟩) h)) fun a x b _ y => ?_
    have := inv_step hs hl ha q _ hi a x
    exact y.imp (⟨this, ·⟩) (.imp_right fun y => ⟨y.1, this, y.2⟩)

end T9

theorem refused_g2 {cKey cLoad cBlind cEval cFin cVal cExt qH u qU qE qV qL qS qF : ℕ}
    (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt) {Z : Env (Rom Q A) free Leak α}
    (hm : m = 0 ∨ S.nOut = 1) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (hybA U bytes v lim Z) (Run.Refused m) ≤
      Pr ((Rom Q A).run (hon ((traced (g2 U bytes lim qH m Z)).subst RQ.semA)))
        fun x => x.1.1.short.isSome ∧ ¬ Clash x.2 := by
  refine rom_le fun H => (T9.refused_end (n := qH) h.static h.apart (h.laws H) hm Z).trans ?_
  rw [eval_g2, Pr_map]
  exact Pr_mono _ fun o ho e => ⟨e.1, g2_clash h.static (h.laws H) h.apart hZ.hash o ho e.1 e.2.1 e.2.2⟩

end Sylvanite.Final.Uc
