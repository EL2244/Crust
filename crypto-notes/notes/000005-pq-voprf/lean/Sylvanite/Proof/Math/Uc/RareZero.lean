import Sylvanite.Proof.Math.Uc.RareInv
import Sylvanite.Proof.Math.Uc.RareSlim
/-! An honest party's input rarely has no value. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp Privacy
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α β : Type} {H : Q → A}

abbrev Cand := (Bytes × Bytes) × List (Bytes × Bytes)

open Classical in
variable (U bytes v lim) in
/-- The hybrid, with the key and points of the call that first found no value. -/
noncomputable def zeroStep (q : EQ Q A free) (s : (Hyb C × Low P) × Option Cand) : Comp Q (fun _ => A)
    (SumR (SumR (Rom Q A).RE fun _ => A) (Call.Ans (fun _ => A) Leak) q × (Hyb C × Low P) × Option Cand) :=
  (fun o => (o.1.1, (o.1.2, o.2), if s.1.1.flags.zero then s.2 else
    q.elim (fun _ => none) (suspect P s.1.1 s.1.2.1.1))) <$> low U (guardStep U bytes v lim q s.1.1) s.1.2

open Classical in
variable (U bytes v lim) in
/-- The same without probes. -/
noncomputable def slimZero (q : EQ Q A free) (s : (Hyb C × S.Servers × S.Clients) × Option Cand) :
    Comp Q (fun _ => A) (SumR (SumR (Rom Q A).RE fun _ => A) (Call.Ans (fun _ => A) Leak) q ×
      (Hyb C × S.Servers × S.Clients) × Option Cand) :=
  (fun o => (o.1.1, (o.1.2, o.2), if s.1.1.flags.zero then s.2 else q.elim (fun _ => none)
    (suspect P s.1.1 { servers := s.1.2.1, clients := s.1.2.2 }))) <$>
    (guardStep U bytes v lim q s.1.1).sim (slimStep P) s.1.2

theorem zero_flag_le [Fintype O] [Nonempty O] {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
    (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt) {Z : Env (Rom Q A) free Leak α}
    {qH u qU qE qV qL qS qF : ℕ} {ε} (hz : S.ZeroCore (Rom Q A) P.toLast ε)
    (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (hybA U bytes v lim Z) (fun x => x.1.1.2.flags.zero ∧ ¬ x.1.2.1.Bad) ≤
      ε (tAll S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) 1 (S.nOut + 1) := by
  set c := Z.sim (zeroStep U bytes v lim) (({}, ({}, []), []), none) with hc
  set c' := Z.sim (slimZero U bytes v lim) (({}, {}, {}), none) with hc'
  refine le_trans ?_ (hz (alone (hon ((·.2.2.toList) <$> c'))) _ 1 (S.nOut + 1) (.hon (.map
    (Cost.sim (fun q s => (slim_cost h q _ _).map _) (hZ.all S.nOut) _) _)))
  let judge (cs : List Cand) : Comp Q (fun _ => A) Bool :=
    if cs.length ≤ 1 ∧ (cs.map (·.2.length)).sum ≤ S.nOut + 1 then
      every (cs.map fun c => (!·) <$> S.undefined P.toLast c) else .pure true
  refine le_trans (rom_le (c' := c' >>= fun o => judge o.2.2.toList) (E' := (· = false)) fun H => ?_)
    (le_of_eq (congrArg (fun p => Pr ((Rom Q A).run p) _) ?_))
  swap
  · simp only [serve_alone, hon_bind, hon_map, bind_map_left, Functor.map_map, judge]
    congr 1; funext o; split_ifs <;> rfl
  have hl := h.laws H
  have slim : (c.eval H).map (fun o => (o.1, (o.2.1.1, core o.2.1.2), o.2.2)) = c'.eval H := by
    rw [hc, hc', eval_sim, eval_sim]
    refine run_map_state' (fun s : (Hyb C × Low P) × Option Cand => ((s.1.1, core s.1.2), s.2))
      (fun q s => ?_) Z _
    rw [zeroStep, slimZero, eval_map, eval_map, ← slim_guard h, PMF.map_comp, PMF.map_comp]
    rfl
  have e : (c.eval H).map (fun o => (o.1, o.2.1)) =
      Z.run (under U (hybStep U bytes v lim) H) ({}, ({}, []), []) := by
    rw [← guard_eq hl, hc, eval_sim]
    exact run_map_state' Prod.fst (fun q s => by rw [zeroStep, eval_map, PMF.map_comp]; rfl) Z _
  have inv : ∀ o ∈ (c.eval H).support, HybInv U H o.2.1 ∧ Short o.2.1.1 ∧
      (o.2.1.1.flags.zero → o.2.1.2.1.1.Bad ∨ ∃ a ∈ o.2.2, Undef P H a) := by
    rw [hc, eval_sim]
    refine run_inv _ (fun s : (Hyb C × Low P) × Option Cand => HybInv U H s.1 ∧ Short s.1.1 ∧
      (s.1.1.flags.zero → s.1.2.1.1.Bad ∨ ∃ a ∈ s.2, Undef P H a)) ?_ Z _ ⟨inv_init, by simp [Short], by simp⟩
    rintro q ⟨⟨s, k⟩, r⟩ ⟨hi, hs, z⟩ o ho
    rw [zeroStep, guard_of_short hs] at ho
    obtain ⟨⟨⟨a, s'⟩, k'⟩, ho', rfl⟩ := may_map.1 ho
    have mu : (a, s', k') ∈ (under U (hybStep U bytes v lim) H q (s, k)).support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨_, ho', rfl⟩
    refine ⟨inv_step h.static hl h.apart q _ hi _ mu, short_step hl q _ hs _ mu, fun z' => ?_⟩
    have : Later k.1.1 k'.1.1 ∧ (s.flags.zero ∨ k'.1.1.Bad ∨
        ∃ a ∈ q.elim (fun _ => none) (suspect P s k.1.1), Undef P H a) := by
      rcases q with (e | q) | q
      · exact e.elim
      · have := inv_hash hl h.apart hi ho'
        exact ⟨this.2.1, .inl (this.2.2 ▸ z')⟩
      · exact (step_call h.static hl h.apart hi ho').2.imp_right (· z')
    dsimp only
    split_ifs with b
    · exact (z b).imp_left this.1.bad
    · exact this.2.resolve_left b
  rw [eval_closed, Pr_map, ← e, Pr_map, eval_bind, ← slim, PMF.bind_map, pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun o ho => ?_
  split_ifs with b
  · obtain ⟨a, m, g, n⟩ := ((inv o ho).2.2 b.1).resolve_left b.2
    rw [Function.comp_apply, Option.mem_def.1 m]
    simp [judge, n, every_cons, show _ = _ from g, PMF.pure_map]
  · exact zero_le

end Sylvanite.Final.Uc
