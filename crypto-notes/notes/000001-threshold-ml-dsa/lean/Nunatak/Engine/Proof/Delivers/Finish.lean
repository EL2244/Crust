import Nunatak.Engine.Proof.Delivers.Records
/-! # The last two relays of an honest batch

At relay `T + 10` the first signer is delivered and the batch joins signing; at relay `T + 11` the second signer is delivered. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000

theorem turn_succ (T k : ℕ) : turn T (k + 1) = ((turn T k).2, Cnt.next T (turn T k).1 (turn T k).2) := rfl
theorem tr_zero {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x) (e : Ex F M) : e.tr o 0 = ([], []) := rfl
attribute [local irreducible] Ex.tr turn Ex.T

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

namespace Ex
variable (e : Ex F M)
/-- The last exchange of each signer. -/
def last (j : Signer) : RunState F M :=
  ![e.at' 0 (e.tr o (e.T + 12)).2 (e.tr o (e.T + 12)).1, e.at' 1 (e.tr o (e.T + 12)).1 (e.tr o (e.T + 12)).2] j
theorem stAt_last : e.stAt o (e.T + 11) 0 = e.last o 0 := by
  have := e.stAt_sender o (e.T + 11)
  rwa [e.who_eleven] at this
theorem runs_eleven (g : Option (Fin 6 → B64)) :
    e.runs o g (e.T + 11) = fun j => e.run j (e.stAt o (e.T + 11) j) (![true, false] j) g := by
  funext j
  rcases signer_cases j with rfl | rfl <;> simp [runs]
theorem mem_tr (k : ℕ) : ∀ b, b ∈ (e.tr o k).1 ∨ b ∈ (e.tr o k).2 → ∃ k' < k, b = e.body o k' := by
  induction k with
  | zero => simp [tr_zero]
  | succ k ih =>
    intro b hb
    rw [tr_succ, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb | rfl
    · exact (ih b (.inr hb)).imp fun k' h => ⟨by omega, h.2⟩
    · exact (ih b (.inl hb)).imp fun k' h => ⟨by omega, h.2⟩
    · exact ⟨k, by omega, rfl⟩
theorem last_lengths : (e.tr o (e.T + 12)).2.length = (if 0 < e.rq.plan.fresh then 22 else 14) ∧
    (e.tr o (e.T + 12)).1.length = (if 0 < e.rq.plan.fresh then 21 else 13) := by
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2⟩ := e.turn_at (k := e.T + 11) le_rfl
  rw [← e.cnt_tr₁ o] at h1
  rw [← e.cnt_tr₂ o] at h2
  have hT : e.T = if 0 < e.rq.plan.fresh then 31 else 15 := (e.total_eq 0).symm.trans (total_cases (e.I 0))
  change (e.tr o (e.T + 11)).1.length = _ at h1
  change (e.tr o (e.T + 11)).2.length = _ at h2
  rw [show e.T + 12 = e.T + 11 + 1 from rfl, tr_succ, List.length_append, h1, h2, List.length_singleton]
  split_ifs at hT ⊢ <;> omega
variable {e o}
theorem last_halves (K : Known) (H : e.Honest o) (j : Signer) :
    Inputs.halvesOf (e.last o j) true = e.hs e.T j ∧ Inputs.halvesOf (e.last o j) false = e.hs e.T (1 - j) := by
  obtain ⟨g1, g0⟩ := good_tr K H (k := e.T + 12) le_rfl
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := e.turn_at (k := e.T + 11) le_rfl
  obtain ⟨h1, h2, h3⟩ := h (by omega)
  have a1 := g1.halves
  have a0 := g0.halves
  have b1 : (turn e.T (e.T + 12)).1.h = e.T := by rw [show e.T + 12 = e.T + 11 + 1 from rfl, turn_succ]; exact h2
  have b0 : (turn e.T (e.T + 12)).2.h = e.T := by
    rw [show e.T + 12 = e.T + 11 + 1 from rfl, turn_succ]
    show (turn e.T (e.T + 11)).1.h + _ = _
    rw [h3, h1, add_zero]
  rw [cnt_tr₁, e.who_twelve, b1] at a1
  rw [cnt_tr₂, e.who_twelve, sub_self, b0] at a0
  rcases signer_cases j with rfl | rfl
  exacts [⟨a0, a1⟩, ⟨a1, a0⟩]
end Ex

namespace Ctx
variable {G : Ctx F M} {e : Ex F M} {pre : List (Run F M)}
theorem falseDealer_iff (K : Known) (fit : Fit G e pre) {z : RState F M} {s : Signer → RunState F M} {d : Signer → Bool}
    {gs : Option (Fin 6 → B64)} (hz : z.runs = pair pre fun j => e.run j (s j) (d j) gs) (hs : ∀ j, (s j).part = some (e.P j))
    (i : Signer) (s' : RunState F M) (d' : Bool) :
    falseDealerAt G.c G.a.2 z (G.seeds e.rq e.sd) e.rq e.sd (e.run i s' d' gs) (e.P i) ↔ G.c.At e.rq.plan.roles 0 ∧
      FalseRel ((e.I 0).dealerTables (e.P 0) blank) ((e.I 1).dealerTables (e.P 1) blank) := by
  have hT (j : Signer) (x : RunState F M) : (e.I j).dealerTables (e.P j) x = (e.I j).dealerTables (e.P j) blank :=
    (K.causal.2.2 F M _ _ _ _).2.2
  have key : (if i = 0 then FalseRel ((e.I i).dealerTables (e.P i) s') ((e.I (1 - i)).dealerTables (e.P (1 - i)) (s (1 - i)))
      else FalseRel ((e.I (1 - i)).dealerTables (e.P (1 - i)) (s (1 - i))) ((e.I i).dealerTables (e.P i) s')) ↔
      FalseRel ((e.I 0).dealerTables (e.P 0) blank) ((e.I 1).dealerTables (e.P 1) blank) := by
    rw [hT i, hT (1 - i)]
    rcases signer_cases i with rfl | rfl
    · rw [if_pos rfl, sub_zero]
    · rw [if_neg one_ne_zero, sub_self]
  unfold falseDealerAt
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨r', hr', hne, hsd, P', hP', h⟩
    rw [hz, pair_mem] at hr'
    rcases hr' with hr' | ⟨j, rfl⟩
    · exact absurd hsd (fit.fresh r' hr')
    obtain rfl : j = 1 - i := by
      have : j ≠ i := hne
      clear hne hsd hP' h key
      revert i j; decide
    obtain rfl : P' = e.P (1 - i) := (Option.some.inj ((hs _).symm.trans hP')).symm
    rw [inputs_eq fit, inputs_eq fit] at h
    exact key.1 h
  · refine ⟨e.run (1 - i) (s (1 - i)) (d (1 - i)) gs, by rw [hz, pair_mem]; exact .inr ⟨_, rfl⟩, other_ne i, rfl,
      e.P (1 - i), hs _, ?_⟩
    rw [inputs_eq fit, inputs_eq fit]
    exact key.2 h
theorem not_falseSigner (fit : Fit G e pre) (r : Run F M) : ¬ falseSignerAt G.c G.a.2 (G.seeds e.rq e.sd) e.rq e.sd r :=
  fun h => fit.honest _ h.1

/-- The nonces that signer `i` keeps, with their true roundings. -/
def keepList (G : Ctx F M) (rq : Request) (sd : Sid) (i : Signer) : List Kept := (List.range rq.plan.fresh).map fun k =>
  (rq.plan.roles (roleOf i), sd, k, rq.plan.roles, gOf fun K => (G.prf rq K sd).nonce (toCap k))
/-- The states after the relays of an honest batch. -/
structure Final (G : Ctx F M) (e : Ex F M) (pre : List (Run F M)) (g : Option (Fin 6 → B64)) (z : RState F M)
    (st : Protocol.State M) (z' : RState F M) (st' : Protocol.State M) : Prop where
  runs : z'.runs = pair pre fun j => e.run j (e.last o j) true g
  kept : z'.kept = z.kept ++ G.keepList e.rq e.sd 0 ++ G.keepList e.rq e.sd 1
  dropped : z'.dropped = z.dropped
  index : z'.index = z.index ++ (List.range e.rq.plan.fresh).map fun k => ((e.sd, k), st.nonces.length + k)
  settled : z'.settled = z.settled ++ [e.sd]
  quiet : Quiet z z'
  st : st' = joined G.a.2 G.piece G.Fpr G.key e.rq e.sd z st

variable [EarlyRule] (W : World) {rq : Request} {sd : Sid} {g : Signer → ℕ → Vec 5 (ZMod 8)}
theorem on_last (K : Known) (ok : rq.plan.Ok) (old : TrueOld G rq sd g) (fit : Fit G (G.exOf o 0 rq sd g) pre)
    {gs : Option (Fin 6 → B64)} {z : RState F M}
    (hz : z.runs = pair pre ((G.exOf o 0 rq sd g).runs o gs ((G.exOf o 0 rq sd g).T + 10))) (hsd : sd ∉ z.settled)
    (st : Protocol.State M) (n : ℕ) :
    On o (fun x => x.1 = true ∧ Final o G (G.exOf o 0 rq sd g) pre gs z st x.2.1 x.2.2)
      ((relays (W := W) (n + 2) (pre.length + (who ((G.exOf o 0 rq sd g).T + 10 + 1)).val)
        (pre.length + (who ((G.exOf o 0 rq sd g).T + 10)).val) false).serve (G.eng W) (z, st)) := by
  have H := honest_ex o K ok old
  have hround := fun i => rounds_at o K ok old i (Ex.last_halves K H i).1 (Ex.last_halves K H i).2
  have hrec := fun z z₀ s done gs => records_eq o K ok old fit (z := z) (z₀ := z₀) (s := s) (done := done) (gs := gs)
  have hnf : ¬ FalseRel (((G.exOf o 0 rq sd g).I 0).dealerTables ((G.exOf o 0 rq sd g).P 0) blank)
      (((G.exOf o 0 rq sd g).I 1).dealerTables ((G.exOf o 0 rq sd g).P 1) blank) := by
    rw [exOf, Deal.tables_one o _ _ K (Deal.onPlan_zero _), Deal.tables_two o _ _ K (Deal.onPlan_zero _), K.lanes.2.2.1, not_not]
    exact Deal.holds_zero K rfl
  have hrq : (G.exOf o 0 rq sd g).rq = rq := rfl
  have hsd' : (G.exOf o 0 rq sd g).sd = sd := rfl
  generalize G.exOf o 0 rq sd g = e at *
  subst hrq hsd'
  have t10 : e.Taken o (e.T + 10) := Ex.takes_body K H (by omega)
  have t11 : e.Taken o (e.T + 11) := Ex.takes_body K H le_rfl
  have w11 : who (e.T + 10 + 1) = 0 := e.who_eleven
  have w12 : who (e.T + 11 + 1) = 1 := e.who_twelve
  have keep (i : Signer) (d : Bool) (z₁ : RState F M) (r : Run F M) :
      (z₁.keep (e.run i (e.last o i) d gs) (e.I i)).kept = z₁.kept ++ G.keepList e.rq e.sd i := by
    refine congrArg (z₁.kept ++ ·) (List.map_congr_left fun k hk => ?_)
    rw [List.mem_range] at hk
    rw [← (hround i).1 _ (by rw [toCap_val (hk.trans_le ok.1)]; exact hk)]
    rfl
  -- The first delivery.
  have r10 := Ex.result_answer le_rfl t10
  rw [w11, show e.T + 10 + 1 = e.T + 11 from rfl, Ex.stAt_last] at r10
  have d0 : (e.last o 0).delivered := e.stAt_last o ▸ Ex.delivered_one
  have ran10 : ran (e.runs o gs (e.T + 10) 0) (e.result o (e.T + 10)) = e.run 0 (e.last o 0) true gs := by
    rw [r10]
    exact congrArg (fun b => e.run 0 (e.last o 0) b gs) (decide_eq_true ⟨d0, Bool.false_ne_true⟩)
  obtain ⟨zA, hA⟩ : ∃ zA, zA = G.keptBy z (pre.length + (0 : Signer).val) (e.runs o gs (e.T + 10) 0) e.rq e.sd (e.P 0)
    (e.body o (e.T + 10)) (e.result o (e.T + 10)) := ⟨_, rfl⟩
  have mk := G.marked_keeps z (pre.length + (0 : Signer).val) (e.runs o gs (e.T + 10) 0) e.rq e.sd (e.P 0)
    (e.body o (e.T + 10)) (e.result o (e.T + 10))
  have runsA : zA.runs = pair pre (e.runs o gs (e.T + 11)) := by
    rw [hA, ← Ex.runs_step gs le_rfl t10, w11, ← pair_set, ← hz]
    exact G.marked_runs ..
  have keptA : zA.kept = z.kept ++ G.keepList e.rq e.sd 0 := by
    rw [hA, keptBy, ran10, Ex.runs, inputs_eq fit, keep 0 true _ (e.run 0 blank true gs), ← mk.kept]
    rfl
  have quietA : Quiet z zA := by
    have := G.marked_quiet z (pre.length + (0 : Signer).val) (e.runs o gs (e.T + 10) 0) e.rq e.sd (e.P 0)
      (e.body o (e.T + 10)) (e.result o (e.T + 10)) (w11 ▸ trueCoin o fit gs (e.T + 10))
      (fun h => hnf ((falseDealer_iff K fit (z := G.kn e.rq e.sd z) hz (e.stAt_part o _) 0 _ _).1 h.2).2)
      fun h => not_falseSigner fit _ h.2
    rw [hA]; exact ⟨this.1, this.2, this.3⟩
  have readyA : zA.ready G.c e.rq e.sd := by
    refine ⟨by rw [hA]; exact mk.settled ▸ hsd, ⟨e.runs o gs (e.T + 11) 0, by rw [runsA, pair_mem]; exact .inr ⟨0, rfl⟩, rfl,
      decide_eq_true ⟨rfl, rfl⟩⟩, fun i _ => ⟨e.runs o gs (e.T + 11) i, by rw [runsA, pair_mem]; exact .inr ⟨i, rfl⟩, rfl, rfl,
      rfl, by rw [show (e.runs o gs (e.T + 11) i).st.part = _ from e.stAt_part o _ i]; rfl, ?_⟩⟩
    rcases signer_cases i with rfl | rfl
    · exact (Ex.delivered_one (e := e) (o := o)).1
    · show (e.stAt o (e.T + 11) 1).mine.filterMap (·.fin) ≠ []
      rw [← w12, Ex.stAt_receiver]
      exact fun e0 => absurd ((e.fin_snd o le_rfl).1 e0) (by omega)
  have recA := hrec zA z (e.stAt o (e.T + 11)) false gs (runsA.trans (congrArg (pair pre) (e.runs_eleven o gs)))
    (e.stAt_part o _) (by rw [hA]; exact mk.index) (by rw [Ex.stAt_last]; exact (Ex.last_halves K H 0).1)
    (by rw [Ex.stAt_last]; exact (Ex.last_halves K H 0).2) st
  have stepA : afterRelay o G e pre gs (e.T + 10) z st = (some true,
      zA.join e.rq e.sd ((List.range e.rq.plan.fresh).map (st.nonces.length + ·)),
      joined G.a.2 G.piece G.Fpr G.key e.rq e.sd z st) := by
    rw [afterRelay, w11, G.after_join _ _ _ _ _ _ _ _ _ (congrArg Prod.fst r10) (by rw [r10]; exact d0) (hA ▸ readyA), ← hA,
      recA, decide_eq_true d0]
  refine on_relays_succ o W (Q := (· = _)) (stepA ▸ on_relay o W fit hz st) (fun u' hu => absurd (congrArg Prod.fst hu) (by simp))
    fun done u' hu => ?_
  obtain ⟨e5, rfl⟩ := Prod.mk.inj hu
  obtain rfl := Option.some.inj e5
  rw [if_neg (by simp), e.who_ten, ← w12]
  -- The second delivery.
  generalize hB : zA.join e.rq e.sd ((List.range e.rq.plan.fresh).map (st.nonces.length + ·)) = zB
  generalize hst : joined G.a.2 G.piece G.Fpr G.key e.rq e.sd z st = stB
  have runsB : zB.runs = pair pre (e.runs o gs (e.T + 11)) := by rw [← hB]; exact runsA
  have r11 := Ex.result_last t11
  have d1 : (e.last o 1).delivered := Ex.delivered_two
  have ran11 : ran (e.runs o gs (e.T + 11) 1) (e.result o (e.T + 11)) = e.run 1 (e.last o 1) true gs := by
    rw [r11]
    exact congrArg (fun b => e.run 1 (e.last o 1) b gs) (decide_eq_true ⟨d1, Bool.false_ne_true⟩)
  obtain ⟨zC, hC⟩ : ∃ zC, zC = G.keptBy zB (pre.length + (1 : Signer).val) (e.runs o gs (e.T + 11) 1) e.rq e.sd (e.P 1)
    (e.body o (e.T + 11)) (e.result o (e.T + 11)) := ⟨_, rfl⟩
  have mk' := G.marked_keeps zB (pre.length + (1 : Signer).val) (e.runs o gs (e.T + 11) 1) e.rq e.sd (e.P 1)
    (e.body o (e.T + 11)) (e.result o (e.T + 11))
  have setC : zC.settled = z.settled ++ [e.sd] := by
    rw [hC]
    refine mk'.settled.trans ?_
    rw [← hB, hA, ← mk.settled]
    rfl
  have stepC : afterRelay o G e pre gs (e.T + 11) zB stB = (some true, zC, stB) := by
    rw [afterRelay, w12, G.after_keep _ _ _ _ _ _ _ _ _ (congrArg Prod.fst r11) (by rw [r11]; exact d1)
      (fun h => h.1 (by rw [← hC, setC]; simp)), ← hC, decide_eq_true (by exact d1)]
  refine on_relays_succ o W (Q := (· = _)) (stepC ▸ on_relay o W fit runsB stB)
    (fun u' hu => absurd (congrArg Prod.fst hu) (by simp)) fun done u' hu => ?_
  obtain ⟨e5, rfl⟩ := Prod.mk.inj hu
  obtain rfl := Option.some.inj e5
  rw [if_pos ⟨rfl, rfl⟩]
  refine ⟨rfl, ?_, ?_, ?_, ?_, setC, ?_, hst.symm⟩
  · show zC.runs = _
    rw [hC]
    refine (G.marked_runs ..).trans ?_
    rw [runsB, pair_set, ran11, e.runs_eleven o gs]
    refine congrArg (pair pre) (funext fun j => ?_)
    rcases signer_cases j with rfl | rfl
    · rw [update_of_ne zero_ne_one, Ex.stAt_last]; rfl
    · rw [update_self]
  · show zC.kept = _
    rw [hC, keptBy, ran11, Ex.runs, inputs_eq fit, keep 1 true _ (e.run 0 blank true gs), ← keptA,
      show zA.kept = zB.kept by rw [← hB]; rfl, ← mk'.kept]
    rfl
  · show zC.dropped = _
    rw [hC]
    refine mk'.dropped.trans ?_
    rw [← hB, hA]
    exact mk.dropped
  · show zC.index = _
    rw [hC]
    refine mk'.index.trans ?_
    rw [← hB, RState.join, List.zipWith_map_right, List.zipWith_self, hA]
    exact congrArg (· ++ _) mk.index
  · have := G.marked_quiet zB (pre.length + (1 : Signer).val) (e.runs o gs (e.T + 11) 1) e.rq e.sd (e.P 1)
      (e.body o (e.T + 11)) (e.result o (e.T + 11)) (w12 ▸ trueCoin o fit gs (e.T + 11))
      (fun h => hnf ((falseDealer_iff K fit (z := G.kn e.rq e.sd zB) runsB (e.stAt_part o _) 1 _ _).1 h.2).2)
      fun h => not_falseSigner fit _ h.2
    have qB : Quiet zA zB := by rw [← hB]; exact ⟨rfl, rfl, rfl⟩
    refine quietA.trans (qB.trans ?_)
    show Quiet zB zC
    rw [hC]; exact ⟨this.1, this.2, this.3⟩

/-- The relays of an honest batch end with both runs delivered. -/
theorem on_relays_honest (K : Known) (ok : rq.plan.Ok) (old : TrueOld G rq sd g) (fit : Fit G (G.exOf o 0 rq sd g) pre)
    {gs : Option (Fin 6 → B64)} {z : RState F M} (hz : z.runs = pair pre ((G.exOf o 0 rq sd g).runs o gs 0))
    (hsd : sd ∉ z.settled) (st : Protocol.State M) :
    On o (fun x => x.1 = true ∧ ∃ z₁, Keeps z z₁ ∧ Quiet z z₁ ∧ Final o G (G.exOf o 0 rq sd g) pre gs z₁ st x.2.1 x.2.2)
      ((relays (W := W) 43 (pre.length + 1) pre.length false).serve (G.eng W) (z, st)) := by
  obtain ⟨n, hn⟩ : ∃ n, 43 = n + 2 + ((G.exOf o 0 rq sd g).T + 10) := by
    rcases (G.exOf o 0 rq sd g).T_cases with h | h <;> rw [h]
    exacts [⟨0, rfl⟩, ⟨16, rfl⟩]
  rw [hn]
  refine on_loop W fit _ 0 (n + 2) z (zero_add _) hz (fun k hk ht => absurd ?_ ht) fun z' h1 h2 h3 => ?_
  · exact Ex.takes_body K (honest_ex o K ok old) (by omega)
  · exact on_mono o (on_last o W K ok old fit h1 (h2.settled ▸ hsd) st n) fun x hx => ⟨hx.1, z', h2, h3, hx.2⟩
end Ctx
end Nunatak.Engine.Delivery
