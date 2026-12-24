import Aggregate.Circuit.Proof.Fidelity.RowsCellsAlg
import Aggregate.Circuit.Proof.Fidelity.RowsOver
import Aggregate.Circuit.Proof.Fidelity.RowsParts
import Aggregate.Circuit.Proof.Fidelity.WalkLaws
open Aggregate.Iop.Inner

open Finset hiding val
open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree
open Aggregate.Iop.Inner (hor root2 Rm machRounds)
open Aggregate.Iop.Inner.Trees (overCoords)

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E] [Fintype E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

section Runs
variable (H : Steps X σ)
include H

theorem ok_eqTurn (d : ℕ) : RoundOk X φ σ (eqTurn X.O d) (Trees.eqRound d)
    (roundS X φ d (vec d)) := fun q claim => by
  refine monoT (bindT (t_readEs H d) fun l => bindT (t_chal H) fun r =>
    bindT (liftT (v_eqClaim (φ := φ) claim q r l)) fun c => pureT (c, r)) ?_
  rintro - m _ _ ⟨l, m₁, ⟨hl, h0⟩, r, m₂, hr, c, _, ⟨hc, rfl⟩, rfl, rfl⟩
  refine runs_round h0 hl hr (runs_ret ?_)
  subst hl
  simp only [vec, hc, Prod.mk.injEq, and_true]
  rw [Fin.sum_univ_eq_sum_range (pv φ σ (ofList l)),
    Fin.sum_univ_eq_sum_range fun i => pv φ σ (ofList l) i * val φ σ r ^ (i + 1)]
  rfl

theorem ok_plainTurn (claim : Lc R) : SpecT X σ (plainTurn X.O claim) fun m o m' =>
    Runs X (Trees.plainRound (val φ σ claim)) (roundS X φ 2 pair) m
      (val φ σ o.1, val φ σ o.2) m' := by
  refine monoT (bindT (t_readEs H 2) fun l => bindT (t_chal H) fun r =>
    bindT (liftT (V.mul φ r _)) fun a => bindT (liftT (V.mul φ r _)) fun b => pureT _) ?_
  rintro - m _ _ ⟨l, m₁, ⟨hl, h0⟩, r, m₂, hr, a, _, ⟨ha, rfl⟩, b, _, ⟨hb, rfl⟩, rfl, rfl⟩
  refine runs_round h0 hl hr (runs_ret ?_)
  simp only [pair, pv, V.val_add, ha, hb, Prod.mk.injEq, and_true]
  ring

theorem ok_cellLayer (nr np : ℕ) {la : ℕ} (hla : la = 1 ∨ la = 2) (st : Lc R × Pt R) :
    SpecT X σ (cellLayer X.O nr np la st) fun m o m' =>
      Runs X (Inner.cellLayer nr np la (sv φ σ st)) (cellSteps X φ nr np la) m (sv φ σ o) m' := by
  refine monoT (bindT (closed_over_runs _ _ (ok_eqTurn (φ := φ) H (2 ^ la)) _ st) fun o =>
    bindT (t_readEs H _) fun l => bindT (liftT (v_products (φ := φ) o.1 la l)) fun _ =>
    bindT (t_chals H la) fun s => bindT (liftT (v_halves (φ := φ) s l)) fun w => pureT _) ?_
  rintro - m _ _ ⟨o, m₁, h1, l, m₂, ⟨hl, h2⟩, _, _, ⟨hp, rfl⟩, s, m₃, ⟨hs, h3⟩, w, _, ⟨hw, rfl⟩, rfl, rfl⟩
  rw [List.length_reverse, List.length_range] at h1
  refine Runs.bind h1 (h2.runs hl (chk ?_ (h3.runs hs (runs_ret ?_))))
  · rw [hl] at hp
    exact (Fin.prod_univ_eq_prod_range (vals φ σ l) _).trans hp
  · rw [point_vec hs]
    refine Prod.ext ?_ ?_
    · exact ((congrFun hw 0).trans (halves_eq hla hs _)).symm
    · exact (pv_cat _ _ _).symm

theorem ok_cellTree (nr : ℕ) (st : Lc R × Pt R) : SpecT X σ (cellTree X.O nr st) fun m o m' =>
    ∀ {S : Type} {k : E × (ℕ → E) → Prot S} {ss s m''}, Runs X (k (sv φ σ o)) ss m' s m'' →
      Runs X ((Inner.cellLayer nr 0 1 (sv φ σ st)).bind fun s₁ =>
        (Inner.cellLayer nr 1 2 s₁).bind fun s₂ => (Inner.cellLayer nr 3 2 s₂).bind fun s₃ =>
        (Inner.cellLayer nr 5 2 s₃).bind fun s₄ => (Inner.cellLayer nr 7 2 s₄).bind k)
        (cellSteps X φ nr 0 1 ++ (cellSteps X φ nr 1 2 ++ (cellSteps X φ nr 3 2 ++
          (cellSteps X φ nr 5 2 ++ (cellSteps X φ nr 7 2 ++ ss))))) m s m'' := by
  refine monoT (bindT (ok_cellLayer (φ := φ) H nr 0 (.inl rfl) st) fun a =>
    bindT (ok_cellLayer (φ := φ) H nr 1 (.inr rfl) a) fun b =>
    bindT (ok_cellLayer (φ := φ) H nr 3 (.inr rfl) b) fun c =>
    bindT (ok_cellLayer (φ := φ) H nr 5 (.inr rfl) c) fun d => ok_cellLayer (φ := φ) H nr 7 (.inr rfl) d) ?_
  rintro - m o m' ⟨a, _, h1, b, _, h2, c, _, h3, d, _, h4, h5⟩ S k ss s m'' hk
  exact h1.bind (h2.bind (h3.bind (h4.bind (h5.bind hk))))

end Runs

variable [Algebra (ZMod 2) K] {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)}

omit [Fintype E] in
theorem r3Steps_eq : r3Steps X φ M =
    cellSteps X φ (M.lc + 1) 0 1 ++ (cellSteps X φ (M.lc + 1) 1 2 ++ (cellSteps X φ (M.lc + 1) 3 2 ++
      (cellSteps X φ (M.lc + 1) 5 2 ++ (cellSteps X φ (M.lc + 1) 7 2 ++
      (times (List.range (M.lc + 1 + 4)).reverse.length (roundS X φ 2 (vec 2)) ++
      msgE X φ 46 false (fun v => ((fun k => if k < 23 then v k else 0),
        fun k => if k < 23 then v (23 + k) else 0)) :: drawE X φ 1 first ::
      (times (List.range (M.lc + 1 + 4)).reverse.length (roundS X φ 2 pair) ++
      msgE X φ 1 false first :: drawE X φ 1 first ::
      (times (List.range (M.l3 + 2)).reverse.length (roundS X φ 2 pair) ++
      [msgE X φ 65 false fun v => (v 0, vec 64 fun k => v (k + 1))]))))))) := by
  simp only [r3Steps, List.length_reverse, List.length_range, List.append_assoc, List.cons_append,
    List.nil_append]

theorem cells_ok (H : Steps X σ) : CellsOk X φ σ M kw0 kw1 := fun pc u => by
  refine scopeT_spec (monoT (bindT (ok_cellTree (φ := φ) H _ _) fun s =>
    bindT (closed_over_runs _ _ (ok_eqTurn (φ := φ) H 2) _ _) fun o =>
    bindT (t_readEs H 23) fun b => bindT (t_readEs H 23) fun us =>
    bindT (liftT (v_leaves (φ := φ) _ _ b us)) fun _ => bindT (t_chal H) fun g =>
    bindT (liftT (v_hornerSq (φ := φ) g _)) fun c =>
    bindT (rounds_runs _ _ (ok_plainTurn (φ := φ) H) _ c) fun r => bindT (t_readE H) fun v =>
    bindT (liftT (v_twistEnd (φ := φ) g v _ _ _)) fun xp => bindT (t_chal H) fun ml =>
    bindT (liftT (v_horner (φ := φ) ml b)) fun c' =>
    bindT (rounds_runs _ _ (ok_plainTurn (φ := φ) H) _ c') fun l => bindT (t_readE H) fun va =>
    bindT (t_readEs H 64) fun d => bindT (liftT (v_limbsEnd (φ := φ) ml va _ _ _ _ d)) fun _ =>
    pureT _) ?_)
  rintro h1 m _ _ ⟨s, m₁, hs, o, m₂, ho, b, m₃, ⟨hb, rb⟩, us, m₄, ⟨hu, ru⟩, _, _, ⟨e1, rfl⟩, g, m₅, dg,
    c, _, ⟨hc, rfl⟩, r, m₆, hr, v, m₇, rv, xp, _, ⟨e2, rfl⟩, ml, m₈, dm, c', _, ⟨hc', rfl⟩, l, m₉, hl,
    va, m₁₀, ra, d, m₁₁, ⟨hd, rd⟩, _, _, ⟨e3, rfl⟩, rfl, rfl⟩
  obtain ⟨e2, hx⟩ := e2 _ (V.length_toList _ _) (V.length_toList _ _)
  have fb : ∀ k < 23, (if k < 23 then pv φ σ (ofList (b ++ us)) k else 0) = vals φ σ b k := fun k hk => by
    rw [if_pos hk, ← V.vals_eq_pv, V.vals_append, if_pos (by omega)]
  have fu : ∀ k < 23, (if k < 23 then pv φ σ (ofList (b ++ us)) (23 + k) else 0) = vals φ σ us k :=
    fun k hk => by rw [if_pos hk, ← V.vals_eq_pv, V.vals_append, if_neg (by omega), hb, add_tsub_cancel_left]
  have fd : (vec 64 fun k => pv φ σ (ofList ([va] ++ d)) (k + 1)) = vec 64 (pv φ σ (ofList d)) := rfl
  refine ⟨⟨val φ σ v, val φ σ va, fun k => root2^[22] (pv φ σ r.2 k + 1) + 1, pv φ σ o.2, pv φ σ l.2,
    vec 64 (pv φ σ (ofList d))⟩, ?_, rfl, rfl, fun k hk => ?_, rfl, rfl, hd, rfl⟩
  · rw [r3Steps_eq]
    have s0 : (val φ σ u + 1, pv φ σ pc) = sv φ σ (add X.O u (one X.O), pc) := by
      simp [sv, V.val_one φ h1]
    have s1 : ((sv φ σ s).1 + 1, (sv φ σ s).2) = sv φ σ (add X.O s.1 (one X.O), s.2) := by
      simp [sv, V.val_one φ h1]
    have c0 : hor (val φ σ g) ((List.range 23).map fun i =>
        if 22 - i < 23 then pv φ σ (ofList (b ++ us)) (23 + (22 - i)) else 0) = val φ σ c := by
      rw [hc]; congr 1
      refine List.ext_getElem (by simp [hu]) fun i hi hi' => ?_
      have hi : i < 23 := by simpa using hi
      rw [List.getElem_map, List.getElem_range, fu _ (by omega), List.getElem_map,
        ← V.vals_getElem φ, V.vals_reverse φ us i (by omega), hu]
    have c1 : ∑ k ∈ range 23, val φ σ ml ^ k * (if k < 23 then pv φ σ (ofList (b ++ us)) k else 0) =
        val φ σ c' := by
      rw [hc', hb]; exact sum_congr rfl fun k hk => by rw [fb k (mem_range.1 hk)]
    rw [← s1] at ho
    rw [← c0] at hr
    rw [← c1] at hl
    unfold Rm.r3
    rw [s0]
    refine hs (Runs.bind ho ?_)
    refine (rb.append ru).runs (by simp [hb, hu]) (chk ?_ ?_)
    · exact (sum_congr rfl fun k hk => by rw [← fb k (mem_range.1 hk), ← fu k (mem_range.1 hk)]; rfl).trans e1
    refine dg.runs rfl ?_
    refine Runs.bind hr ?_
    refine rv.runs rfl (chk ?_ ?_)
    · refine Eq.trans ?_ e2
      refine congrArg₂ (· * ·) (congrArg _ ?_) rfl
      exact List.map_congr_left fun i _ => prod_congr rfl fun k hk => by
        rw [V.vals_toList φ _ (mem_range.1 hk), V.vals_toList φ _ (mem_range.1 hk)]; rfl
    refine dm.runs rfl ?_
    refine Runs.bind hl ?_
    refine (ra.append rd).runs (by simp [hd]) (chk ?_ (runs_ret rfl))
    dsimp only
    rw [fd, point_vec hd]; exact e3
  · have hk' : k < (shapeOf M kw0 kw1).lc + 1 + 4 := hk
    have := hx k hk'
    rw [V.vals_toList φ _ hk'] at this
    exact this.symm

variable [Fintype K] [Nonempty K]

omit [Field K] [Algebra (ZMod 2) K] in
theorem fchk {S : Type} {b : Prop} {_ : Decidable b} {p : Prot S} {ss : List (Step K)} (h : Follows p ss) :
    Follows (check b p) ss := Follows.check b fun _ => h

omit [Algebra (ZMod 2) K] in
theorem eqRound_follows (N : Named X φ) (d : ℕ) (q c : E) :
    Follows (Trees.eqRound d q c) (roundS X φ d (vec d)) :=
  Follows.msgE fun _ => Follows.drawE N.lawU_first fun _ => .ret _

omit [Algebra (ZMod 2) K] in
theorem plainRound_follows (N : Named X φ) (c : E) :
    Follows (Trees.plainRound c) (roundS X φ 2 pair) :=
  Follows.msgE fun _ => Follows.drawE N.lawU_first fun _ => .ret _

omit [Algebra (ZMod 2) K] in
theorem cellLayer_follows (N : Named X φ) (nr np la : ℕ) (st : E × (ℕ → E)) :
    Follows (Inner.cellLayer nr np la st) (cellSteps X φ nr np la) := by
  have h := overCoords_follows _ (eqRound_follows N (2 ^ la)) (List.range (nr + np)).reverse st
  rw [List.length_reverse, List.length_range] at h
  exact h.bind fun _ => Follows.msgE fun _ => fchk <|
    Follows.drawE (N.lawU_vec la) fun _ => .ret _

theorem cells_follow (N : Named X φ) (pc : ℕ → E) (u : E) : Follows (M.r3 pc u) (r3Steps X φ M) := by
  rw [r3Steps_eq]
  exact (cellLayer_follows N _ _ _ _).bind fun _ => (cellLayer_follows N _ _ _ _).bind fun _ =>
    (cellLayer_follows N _ _ _ _).bind fun _ => (cellLayer_follows N _ _ _ _).bind fun _ =>
    (cellLayer_follows N _ _ _ _).bind fun _ =>
    (overCoords_follows _ (eqRound_follows N 2) _ _).bind fun _ =>
    Follows.msgE fun _ => fchk <| Follows.drawE N.lawU_first fun _ =>
    (machRounds_follows _ (plainRound_follows N) _ _).bind fun _ =>
    Follows.msgE fun _ => fchk <| Follows.drawE N.lawU_first fun _ =>
    (machRounds_follows _ (plainRound_follows N) _ _).bind fun _ =>
    Follows.msgE fun _ => fchk <| .ret _

end Aggregate.Iop.Fidelity.Rows
