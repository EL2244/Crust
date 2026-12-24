import ExactSeeds.Proof.RoundsViewsRuns
/-! # The claims on honest runs with batches in rounds -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.Batch
open Common hiding law
open Completes (toAll Session Outcome Fits expected)
open LowerBounds.Exact (law fixedHash)
open Runs (batched approvedBy laid Wired again)
open Loop (LowClear)

variable {H : Bytes → Out} {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {cap : ℕ} {a : Rho × Mat} {s : Pair}
  {x : Session Γ Δ.rule} {e e' : Entering Δ}
theorem fits_other (F : Fits C s x) (z : Δ.rule.Z) : Fits C s { x with z := z } := ⟨F.1, F.2, F.3, F.4, F.5⟩
/-- What the coordinator does after the first batch, if the kept part may be carried. -/
def afterFirst (H : Bytes → Out) (C : Finset (Fin Γ.N)) (pk : Online.Key) (x : Session Γ Δ.rule) (e' : Entering Δ) :
    Driver Δ (Option Sig) := do
  let (o, v) ← outer (Completes.run H Γ Δ.rule C pk (x.request 1 1) 0)
  if v.length = 3 then
    let _ ← outer (toAll Γ Δ.rule C (x.prep \ x.O) (.closeAttempt · (0, 0)))
    batch C 1 (second x) 1 e' (Prod.fst <$> outer (Completes.run H Γ Δ.rule C pk ⟨x.msg, x.O, x.S, [(1, 0)], [(0, 0)], Γ.approval⟩ 1))
  else pure o
theorem same_afterFirst (F : Fits C s x) (hf : G.f = Γ.f) (ties : e'.True (second x)) (carry : Γ.carry = true) (hc : 2 ≤ cap)
    {d : Desk Δ} (hd : Open d 1 (second x)) (os kp f m ω ζ p) : let E := scene H Δ C cap a s
    ((fun r => seenOf r.1.1 r.2) <$> ((afterFirst H C E.pk x e').serve (simSteps H a.2) (d, os)).serve E.host
      (batched (approvedBy x.S x.msg (State.start (Held.empty E.ρ))) (x.first 1 1)
        (laid E (x.first 1 1) 0 x.named (Held.empty E.ρ) kp f m ω ζ) p)).Same (do
      let o' ← sample (openings G (second x))
      let f' ← several 1 (nonce 2) 0
      (fun o => (o, {y | ∃ σ ∈ o, y = (x.msg, σ)}, {x.msg})) <$> honest (fixedHash H) Γ.σ Γ.setting.B a.2 s (E.mu x.msg)
        (join (kp 0) (if ¬ o'.UpTo G 1 (second x) 1 ∨ LowClear H Γ.σ a.2 s (E.mu x.msg) (join (kp 0) (f 0)) then f 0 else f' 0))
        fun p => (m 0 p).val + x.named 0 p) := by
  intro E
  set h := laid E (x.first 1 1) 0 x.named (Held.empty E.ρ) kp f m ω ζ
  obtain ⟨w, en⟩ : Wired _ _ h (0, 0) ∧ h.nonce (0, 0) = _ := Runs.values_first one_pos
  obtain ⟨⟨o, v⟩, s₁, e₁, R⟩ := Runs.ends_run (Runs.ready_request (E := E) F one_pos one_pos h p)
  have out := Runs.output_one (E := E) marks F (r := x.request 1 1) ⟨rfl, rfl⟩ w (Loop.gate_range (F.named 0) (m 0))
  have given := fun y => (R.given y).trans (or_iff_right List.not_mem_nil)
  have only := fun m hm => (R.settles.only m hm).resolve_left List.not_mem_nil
  have signed := R.settles.new (0, 0) rfl (R.settled _ List.mem_cons_self)
  have three := R.three.trans (Runs.three_iff marks (r := x.request 1 1) rfl w)
  erw [← R.out, en] at out
  erw [en] at three
  rw [afterFirst, sim_outer_seq H a.2 (quiet_run ..), serve_seq, e₁, pure_bind]
  by_cases c : LowClear H Γ.σ a.2 s (E.mu x.msg) (join (kp 0) (f 0))
  · simp only [if_neg fun d => three.1 d c, c, or_true, if_true]
    erw [out]
    rw [serve_pure, serve_pure, map_pure, map_pure, seenOf, Runs.outcome_eq given only signed]
    exact ((Prog.Same.sample_const _ _).trans (same_const _ _)).symm
  obtain rfl : o = none := Prog.ret.inj (out.symm.trans (Loop.honest_marked (fun d => c d.1) _))
  obtain ⟨_, s', e₂, free, ev, eg, es⟩ := Runs.ends_close F.sets.2.1 carry R (three.2 c)
  obtain ⟨p', eb⟩ := free.batches
  simp only [if_pos (three.2 c), c, or_false]
  rw [sim_outer_seq H a.2 (quiet_toAll _ fun _ => rfl), serve_seq, e₂, pure_bind]
  have e1 : s'.batches.length = 1 := by rw [eb]; rfl
  have may : Runs.MayBatch s' (second x) (Δ.known e'.pieces).named := { free.mayBatch F hc with
    named := fun g k => let r := named_range (Δ.known e'.pieces) g k; ⟨r.1, r.2.trans_eq (by rw [hf])⟩ }
  have := same_batch may (e1 ▸ hd) ties 1 os (Prod.fst <$> outer (Completes.run H Γ Δ.rule C E.pk (again (E := E) x) 1))
  rw [e1] at this
  refine this.trans (.right _ fun o' => ?_)
  split_ifs with all
  · have := Runs.law_batch (z := (ended a.2 1 (second x) e' o', o')) may
      ((Prod.fst <$> outer (Completes.run H Γ Δ.rule C E.pk (again (E := E) x) 1)).serve (simSteps H a.2)
        (later a.2 d os 1 (second x) e' o' .done)) (fun r => seenOf r.1.1 r.2)
      fun _ f' _ => (fun o => (o, {y | ∃ σ ∈ o, y = (x.msg, σ)}, {x.msg})) <$> honest (fixedHash H) Γ.σ Γ.setting.B a.2 s
        (E.mu x.msg) (join (kp 0) (f' 0)) fun p => (m 0 p).val + x.named 0 p
    rw [e1, ev] at this
    refine (this fun k' f' m' ω' ζ' p => ?_).trans (.of_eq (by simp only [several, second, each_zero, map_pure, pure_bind]; rfl))
    set h' := laid E (second x) 1 (Δ.known e'.pieces).named h k' f' m' ω' ζ'
    obtain ⟨w', en'⟩ : Wired _ _ h' (1, 0) ∧ h'.nonce (1, 0) = _ :=
      Runs.wired_laid (y := (0, 0)) (j := 0) one_pos rfl (Runs.keptLaid_old (by simp) Runs.keptLaid_new)
    obtain ⟨⟨o, v'⟩, s'', e'', R'⟩ := Runs.ends_run (free.ready F h' p)
    have out' := Runs.output_one (E := E) marks F (r := again (E := E) x) ⟨rfl, rfl⟩ w' (Loop.gate_range (F.named 0) (m 0))
    erw [← R'.out, en'] at out'
    rw [serve_map, sim_outer H a.2 (quiet_run ..), Functor.map_map]
    erw [serve_map, e'', out']
    simp only [map_pure]
    refine .of_eq (congrArg pure (Runs.outcome_eq (fun y => (R'.given y).trans (or_iff_right fun d => ?_)) (fun m hm => ?_)
      (R'.settles.more (es ▸ signed))))
    · simpa using (given y).1 (eg ▸ d)
    · exact (R'.settles.only m hm).elim (fun d => only m (es ▸ d)) id
  · erw [out]
    rw [map_pure, seenOf, eg, es, Runs.outcome_eq given only signed]
    exact (same_const _ _).symm
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Batch Batch
theorem goesOn : GoesOn := fun H Γ G Δ C cap a s x k g e h hc => by
  have F := h.fits
  obtain ⟨s₂, e₁, -⟩ := serve_prepare (H := H) (a := a) (h.named ▸ Runs.mayBatch_first (E := scene H Δ C cap a s) (g := g)
    Runs.Blank.start F.sets.1 ⟨F.sets.2.1, F.sets.2.2.1⟩ F.named hc) open_first h.ties fun _ => none
  rw [view_eq h.suits, ← LowerBounds.Exact.law_map]
  erw [e₁]
  simp only [map_bind, map_pure, later, if_true]
  refine ((Prog.Same.right _ fun o => same_const _ _).env_law _).trans ?_
  simp only [bind_pure_comp, Env.law_map, Env.law_sample]
  exact congrArg (PMF.map · _) (funext fun o => Prod.ext rfl (Prod.ext rfl (congrArg some (ended_gives a.2 0 _ e o))))
theorem roundsSigns_of (loop : Completes.StockLoop) : Batch.Signs := fun H Γ G Δ C cap a s x k m g e h hm mk hg hc => by
  refine ⟨outcome_sign h hm mk hg hc, fun mg stock => ?_⟩
  rw [outcome_sign h hm mk hg hc, loop H Γ _ C cap a s x m g h.fits hm mg (mk.trans hc)]
  exact statDist_unlessShort h.suits.2.1 names_first stock _ _
theorem roundsCanSign_of (can : Completes.CanSign) : Batch.CanSign := fun H Γ G Δ C cap a s x k m g e h hσ stock hm mk hg hc => by
  have pos := can H Γ _ C cap a s x m g h.fits hσ hm hg (mk.trans hc)
  rw [outcome_sign h hm mk hg hc]
  rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff] at pos ⊢
  obtain ⟨y, hy, c⟩ := pos
  obtain ⟨o, ho, all⟩ : ∃ o ∈ (openings G (x.first k g)).support, o.UpTo G 0 (x.first k g) m := by
    by_contra d
    push Not at d
    have := Batch.short_le h.suits.2.1 names_first stock
    rw [short, (PMF.toOuterMeasure_apply_eq_one_iff _ {o | ¬ Opened.UpTo G o 0 (x.first k g) m}).2 d,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)] at this
    norm_num at this
  exact ⟨y, (PMF.mem_support_bind_iff _ _ _).2 ⟨o, ho, by rwa [if_pos all]⟩, c⟩
theorem roundsCarried_of (one : Completes.OneAttempt) (two : Completes.Carried) : Batch.Carried :=
    fun H Γ G Δ C cap a s x e e' h ties carry hc => by
  intro got full
  suffices eq : got = _ from ⟨eq, fun stock stock' => eq ▸ (statDist_triangle ..).trans ((add_le_add
    (statDist_unlessShort h.suits.2.1 names_first stock _ _) (statDist_unlessShort h.suits.2.1 names_second stock' _ _)).trans_eq
      (by norm_num))⟩
  rw [show full = _ from two H Γ _ C cap a s x h.fits carry hc, one H Γ _ C cap a s x h.fits (by omega),
    show got = _ from outcome_eq h.suits _, show (pure (none, ∅, ∅) : PMF Completes.Outcome) = LowerBounds.Exact.law (pure _) from
    (LowerBounds.Exact.law_pure _).symm]
  refine ((same_opening h (by omega) (afterFirst H C _ x e')).env_law _).trans (law_short _ _ _ _ _ fun o => ?_)
  refine ((Runs.same_first (E := scene H Δ C cap a s) (k := 1) (g := 1) (fits_other h.fits (ended a.2 0 (x.first 1 1) e o, o))
    (by show 1 ≤ cap; omega) _ _ _ (same_afterFirst h.fits h.suits.2.2.2 ties carry hc
      ⟨rfl, rfl, by simp [firstSim], fun i y hy c => ?_⟩ _)).env_law Env.closed).trans (ext_mean fun φ => ?_)
  · cases i <;> simp [Protocol.partsOf, second] at hy <;> subst hy
    exacts [by simp, (c rfl).elim]
  · change mean (LowerBounds.Exact.law _) φ = _
    rw [Loop.expected_eq, Loop.expected_eq, Loop.carried_eq, unlessShort]
    simp only [Loop.law_bind, Loop.law_map, ← Loop.many.eq_1, Loop.many_succ, Loop.many_zero, mean_bind, mean_map, mean_pure, Loop.cons,
      LowerBounds.Exact.law_sample, mean_comm _ (openings G (second x))]
    refine congrArg _ (funext fun o' => ?_)
    by_cases all : o'.UpTo G 1 (second x) 1
    · simp only [all, not_true, false_or, if_true, mean_bind, mean_map]
      rw [show (scene H Δ C cap a s).mu x.msg = muOf H (.of a (image a.2 s)) x.msg from rfl]
    · simp only [all, not_false_eq_true, true_or, if_true, if_false, mean_bind, mean_map, mean_const, mean_nonce_join]
      rfl
theorem roundsAccepted_of (ok : Completes.Accepted) (carried : Batch.Carried) : Batch.Accepted :=
    fun H Γ G Δ C cap a s x k m g e e' o σ ho c => by
  have stop (h : o ∈ (pure (none, ∅, ∅) : PMF Completes.Outcome).support) : False := by
    rw [(PMF.mem_support_pure_iff _ _).1 h] at ho; cases ho
  rcases c with ⟨h, hm, mk, hg, hc, mem⟩ | ⟨h, ties, carry, hc, mem⟩
  · rw [outcome_sign h hm mk hg hc] at mem
    exact ok H Γ _ C cap a s x m g o σ h.fits ho (.inl ⟨hm, hg, mk.trans hc, (mem_unlessShort mem).resolve_right stop⟩)
  · rw [(carried H Γ G Δ C cap a s x e e' h ties carry hc).1] at mem
    exact ok H Γ _ C cap a s x 1 1 o σ h.fits ho ((mem_unlessShort ((mem_unlessShort mem).resolve_right stop)).symm.imp
      (fun m => ⟨one_pos, one_pos, by omega, m⟩) fun m => ⟨carry, hc, m⟩)
end ExactSeeds.Proof
