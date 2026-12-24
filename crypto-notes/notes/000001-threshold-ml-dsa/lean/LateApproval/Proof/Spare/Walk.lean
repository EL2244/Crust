import LateApproval.Proof.Spare.Unfold
import MoulinTables.Proof.Swap.Walk

/-! # The response first, for flagged attempts: the walk along one list -/
noncomputable section
namespace LateApproval.Flagged
open Common Common.KeyOnly Function Classical MoulinTables MoulinTables.Swap
open MoulinCores (Chal redraw redraw_redraw redraw_comm)
open scoped ENNReal
variable {F : Form} {p : Profile} {flag : F.Cover → Bool} {ball : Seed → Out} {k : Public}

/-- A plan with a pass belongs to a flagged attempt. -/
def Marked (flag : F.Cover → Bool) (s : Seen F p) (plans : Plans F) : Prop :=
  ∀ κ π, plans κ = some π → π.2.2.2 ≠ none → flag (s.cover π.1) = true
theorem Marked.update {s : Seen F p} {plans : Plans F} (h : Marked flag s plans) (κ a c D z) (e : z ≠ none → flag (s.cover a) = true) :
    Marked flag s (update plans κ (some (a, c, D, z))) := fun κ' π hπ => by
  by_cases t : κ' = κ
  · subst t; rw [update_self] at hπ; obtain rfl := Option.some.inj hπ; exact e
  · exact h κ' π (by rwa [update_of_ne t] at hπ)
theorem pos_of_true {x : ℝ} (h : true ∈ (biased (.ofReal x)).support) : 0 < x := by
  by_contra z
  simp [biased, ENNReal.ofReal_of_nonpos (not_lt.1 z)] at h

theorem spareWalk_mk (u : Early F p) (m T P) (A : Mat) (l : Listing p) (κ : Toss) (x : Position) (rest : List Position) (i : ℕ) (live : Bool) :
    spareWalk flag ball A l κ (x :: rest) i live (mk ball u m T P) = (unif Plus).bind fun y =>
      (if live && flag (u.seen.cover x.attempt) then PMF.pure (u.values x.attempt) else unif (Fin 16 → Out)).bind fun o => (unif F.M).bind fun D =>
      (biased (.ofReal (F.rate (u.seen.cover x.attempt) (u.seen.face x.kit) ((pickOf ball o).getD 0) D))).bind fun b =>
      (spareWalk flag ball A l κ rest (i + 1) (live && (pickOf ball o).isSome && !b) (mk ball u m (update T (κ, l, i) (some y))
        (if live && (pickOf ball o).isSome then update P x.kit (some (x.attempt, (pickOf ball o).getD 0, D, b)) else P))).map fun w =>
      (opened A l x y o :: w.1, (if live && flag (u.seen.cover x.attempt) then List.ofFn fun j => (l.msg, p.candidate A x.commit y j) else []) ++ w.2.1,
        w.2.2) := spareWalk_cons ..

theorem walk_le (zero : ∀ r φ c D, flag r = false → F.rate r φ c D ≤ 0) (u : Early F p) (l : Listing p) (κ : Toss) (W : ℝ≥0∞)
    (R : (Name → Vec 5 Fq) → Name → Vec 5 Fq) : ∀ (rest : List Position) (i : ℕ) (live : Bool) (plans : Plans F) (T : Shifts p)
    (μ : PMF (Name → Vec 5 Fq)), (rest.map (·.attempt)).Nodup → (rest.map (·.kit)).Nodup → Marked flag u.seen plans →
    (∀ x ∈ rest, u.seen.commits x.attempt ≠ none ∧ plans x.kit = none ∧
      ∀ c, chal ball u x.attempt = some c → redraw x.attempt (mix k u.seen x.attempt c) μ = μ) →
    ∀ (f : Writes × Drawn × Plans F → ℝ≥0∞) (G : Writes × Armed × Blind F p → ℝ≥0∞),
    (∀ w μ' arm, Walked k u rest live plans μ w.2.1 w.2.2 μ' → Marked flag u.seen w.2.2 →
      f w ≤ W * mean μ' fun m => G (w.1, arm, mk ball u (R m) (fill κ l T i w.2.1) (forget w.2.2))) →
    mean (aheadWalk flag ball k (coinTest F) u l rest live plans) f ≤
      W * mean μ fun m => mean (spareWalk flag ball k.1.2 l κ rest i live (mk ball u (R m) T (forget plans))) G
  | [], i, live, plans, T, μ, _, _, mk₀, _, f, G, h => by
    simp only [aheadWalk, spareWalk, pure, mean_pure]
    exact h ([], [], plans) μ [] ⟨fun _ _ => rfl, by simp, fun _ _ _ e => e⟩ mk₀
  | x :: rest, i, live, plans, T, μ, na, nk, mk₀, hx, f, G, h => by
    simp only [List.map_cons, List.nodup_cons] at na nk
    obtain ⟨xc, xp, xm⟩ := hx x (.head _)
    have hc : chal ball u x.attempt = pickOf ball (u.values x.attempt) := if_neg xc
    have next (y : Plus) (o : Fin 16 → Out) (a₀ : Armed) (live' : Bool) (plans' : Plans F) (μ' : PMF (Name → Vec 5 Fq))
        (hp : ∀ z ∈ rest, plans' z.kit = none) (mk₁ : Marked flag u.seen plans') (hm : ∀ a P, a ≠ x.attempt → redraw a P μ = μ → redraw a P μ' = μ')
        (lv : ∀ (w : Writes × Drawn × Plans F) μ'', Walked k u rest live' plans' μ' w.2.1 w.2.2 μ'' →
          Walked k u (x :: rest) live plans μ ((y, pickOf ball o) :: w.2.1) w.2.2 μ'') :
        mean (aheadWalk flag ball k (coinTest F) u l rest live' plans') (fun w => f (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2)) ≤
          W * mean μ' fun m => mean (spareWalk flag ball k.1.2 l κ rest (i + 1) live' (mk ball u (R m) (update T (κ, l, i) (some y)) (forget plans')))
            fun w => G (opened k.1.2 l x y o :: w.1, a₀ ++ w.2.1, w.2.2) :=
      walk_le zero u l κ W R rest (i + 1) live' plans' _ μ' na.2 nk.2 mk₁ (fun z hz => ⟨(hx z (.tail _ hz)).1, hp z hz, fun c e =>
        hm _ _ (fun e => na.1 (e ▸ List.mem_map_of_mem hz)) ((hx z (.tail _ hz)).2.2 c e)⟩) _ _ fun w μ'' arm lw mk₂ =>
          h (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2) μ'' (a₀ ++ arm) (lv w μ'' lw) mk₂
    have dead (y : Plus) (o : Fin 16 → Out) (a₀ : Armed) := next y o a₀ false plans μ (fun z hz => (hx z (.tail _ hz)).2.1) mk₀ (fun _ _ _ e => e)
      fun w μ'' lw => ⟨fun κ' hκ => lw.off κ' fun m => hκ (.tail _ m), fun j z π hz hπ => by
        cases j with
        | zero => obtain rfl : x = z := Option.some.inj hz; rw [lw.off _ nk.1, xp] at hπ; cases hπ
        | succ j => exact absurd (lw.inside j z π hz hπ).1 (by simp), fun a P ha => lw.keeps a P fun z hz => ha z (.tail _ hz)⟩
    simp only [aheadWalk_cons, spareWalk_mk, mean_bind, mean_map]
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun y _ => ?_
    rw [mean_comm μ, ← mean_mul]
    refine mean_mono _ fun o ho => ?_
    cases live
    · simpa only [Bool.false_eq_true, if_false, Option.elim, Bool.false_and, mean_const, mean_map] using dead y o []
    cases e' : pickOf ball o with
    | none =>
      have := dead y o (if true && flag (u.seen.cover x.attempt) then List.ofFn fun j => (l.msg, p.candidate k.1.2 x.commit y j) else [])
      simpa only [e', if_true, Option.elim, Option.isSome_none, Bool.false_eq_true, if_false, Bool.false_and, Bool.and_false, mean_const, mean_map]
        using this
    | some c =>
      generalize (if true && flag (u.seen.cover x.attempt) then List.ofFn fun j => (l.msg, p.candidate k.1.2 x.commit y j) else []) = a₀
      simp only [Option.elim, Option.isSome_some, if_true, Option.getD_some, Bool.true_and, mean_bind, mean_map, coinTest, bind]
      rw [mean_comm μ, ← mean_mul]
      refine mean_mono _ fun D _ => ?_
      rw [mean_comm μ, ← mean_mul]
      refine mean_mono _ fun b hb => ?_
      have lv (z : Option Pair) (μ' : PMF (Name → Vec 5 Fq)) (hm : ∀ a P, a ≠ x.attempt → redraw a P μ = μ → redraw a P μ' = μ')
          (hz : ∀ z', z = some z' → redraw x.attempt (cell k u.seen x.attempt c z') μ' = μ') (w : Writes × Drawn × Plans F) μ''
          (lw : Walked k u rest z.isNone (update plans x.kit (some (x.attempt, c, D, z))) μ' w.2.1 w.2.2 μ'') :
          Walked k u (x :: rest) true plans μ ((y, pickOf ball o) :: w.2.1) w.2.2 μ'' := by
        have hd : w.2.2 x.kit = some (x.attempt, c, D, z) := by rw [lw.off _ nk.1, update_self]
        refine ⟨fun κ' hκ => ?_, fun j v π hv hπ => ?_, fun a P ha e => lw.keeps a P (fun v hv => ha v (.tail _ hv))
          (hm a P (ha x (.head _) (by simp [hd])).symm e)⟩
        · rw [lw.off κ' fun m => hκ (.tail _ m), update_of_ne fun e : κ' = x.kit => hκ (by simp [e])]
        · cases j with
          | zero =>
            obtain rfl : x = v := Option.some.inj hv
            obtain rfl := Option.some.inj (hd.symm.trans hπ)
            exact ⟨rfl, rfl, by simp [e'], by simp, fun z' e =>
              lw.keeps _ _ (fun v hv _ (e : v.attempt = x.attempt) => na.1 (e ▸ List.mem_map_of_mem hv)) (hz z' e)⟩
          | succ j =>
            obtain ⟨a1, a2, a3, a4, a5⟩ := lw.inside j v π hv hπ
            refine ⟨rfl, a2, by simpa using a3, fun j' hj t ht => ?_, a5⟩
            cases j' with
            | zero => obtain rfl : x = t := Option.some.inj ht; simpa [outcome, hd] using a1
            | succ j' => exact a4 j' (by omega) t ht
      have hp (z) (v) (hv : v ∈ rest) : update plans x.kit (some (x.attempt, c, D, z)) v.kit = none := by
        rw [update_of_ne fun e : v.kit = x.kit => nk.1 (e ▸ List.mem_map_of_mem hv)]; exact (hx v (.tail _ hv)).2.1
      cases b
      · simp only [Bool.false_eq_true, if_false, pure, mean_pure]
        have := next y _ a₀ true _ μ (hp none) (mk₀.update _ _ _ _ _ fun e => (e rfl).elim) (fun _ _ _ e => e) (lv none μ (fun _ _ _ e => e) nofun)
        simpa only [forget_update, e', Option.isNone_none, Option.isSome_none, Bool.not_false] using this
      · have fl : flag (u.seen.cover x.attempt) = true := by
          by_contra z
          exact (zero _ _ _ _ (by simpa using z)).not_gt (pos_of_true hb)
        obtain rfl : o = u.values x.attempt := by simpa [fl] using ho
        have := fun z => next y _ a₀ false _ (redraw x.attempt (cell k u.seen x.attempt c z) μ) (hp (some z)) (mk₀.update _ _ _ _ _ fun _ => fl)
          (fun a P ha e => by rw [redraw_comm ha, e]) (lv (some z) _ (fun a P ha e => by rw [redraw_comm ha, e])
            fun z' e => by rw [← Option.some.inj e, redraw_redraw])
        have s := mean_mono (prior F.row (u.seen.commit x.attempt).1) fun z _ => this z
        simp only [forget_update, Option.isSome_some] at s
        rw [mean_mul, mean_redraw_bind, ← mix, xm c (hc.trans e')] at s
        simpa only [prior, e', if_true, mean_bind, PMF.monad_map_eq_map, mean_map, Option.isNone_some, Bool.not_true] using s

end LateApproval.Flagged
