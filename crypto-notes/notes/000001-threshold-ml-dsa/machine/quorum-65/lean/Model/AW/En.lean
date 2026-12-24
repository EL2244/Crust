import Model.AW.EnC
import Model.AW.EnLate
/-! Step En. -/
namespace E2E.AW.En
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT tab batchDraw form FKey.kr wsOf pickSeed muProg shut partAt keyO usePts textOf stored
variable {N : Nat} {E : Env} {k : FKey} {n : Nat} {u : Us N} {lt : Lt N} {α : Type}

theorem step_late (b i w) (hw : (∀ I M, w ≠ .psi I M) ∧ ∀ I cs, w ≠ .test I cs) : StepAt E k n u lt (.job b i w) := fun τ s r ρ h f g c => by
  rcases job_left (τ := τ) (r := r) b i w f with e | ⟨x, sh, q, e⟩ <;> rw [e]
  · exact rv_nonneg c.nn _
  by_cases o : w.Late ∧ ∃ cs, (r.h.at b w.codes).bind (·.1.y) = some cs
  · obtain ⟨l, cs, t⟩ := o
    obtain ⟨y, a, p⟩ := Option.bind_eq_some_iff.1 t
    obtain ⟨x', -, -, d1, d2, -⟩ := h.dat b _ y.1 y.2 cs a p
    cases q.1.symm.trans d1
    have z : eta (N := N) s (.job b i w) = late s x.bat b (x.data k w.codes cs) i w := by
      have j : i ∈ x.bat.B.H ∧ i ∉ s.C x.bat.m ∧ w.Late := ⟨q.2.2.1, h.C.1 ▸ q.2.2.2, l⟩
      cases w <;> first | exact l.elim | simp only [eta, (h.vok q.1).2.2, d2, if_pos j]
    rw [z]
    exact late_at w τ s r ρ h f g c b x sh i cs q.1 q.2.1 q.2.2.1 q.2.2.2 t ((at_get a).2.2 ▸ h.shape _ (List.mem_of_getElem? (at_get a).1)) l d2
  · refine Rat.le_trans (le_of_eq' ?_) (rv_nonneg c.nn _)
    cases w with
    | psi I M => exact absurd rfl (hw.1 I M)
    | test I cs => exact absurd rfl (hw.2 I cs)
    | _ =>
      simp only [work, show (lift lt r).h.at = r.h.at from rfl]
      split
      · next cs t => first | (split; exact absurd ⟨by assumption, cs, t⟩ o; exact E_run_fail ..) | exact absurd ⟨trivial, cs, t⟩ o
      · exact E_run_fail ..
theorem low_onT (V : Views) (B : HBat) (t i) : low (V.out k (onT B t) i) = low (V.out k B i) :=
  PB.Alg.sec_ext (fun m => ite_congr rfl ((out_lo V B t i).1 m) fun _ => rfl) fun m => congrFun (out_lo V B t i).2 m
theorem b_low (o : Sec) {L : List (Nat × FP)} (h : ∀ x ∈ L, x.1 < 200) : L.map (bShare (low o)) = L.map (bShare o) := List.map_congr_left fun x m => by
  unfold bShare
  refine Sig.sumTo_congr fun j hj => ite_congr rfl (fun _ => if_pos ?_) fun _ => rfl
  have := h x m; unfold side base pv; omega
theorem step_corruption (m i) : StepAt E k n u lt (.corruption m i) := fun τ s r ρ h f g c => by
  simp only [eta]; rw [rv_down]; simp only [funS, funL, funG, show (lift lt r).shs = r.shs from rfl]
  cases r.shs[m]? with
  | none => simp only [E_run_fail]; exact Rat.le_refl
  | some F =>
  dsimp only; split
  · rw [E_run_fail]; exact E_nonneg _ fun _ => rv_nonneg c.nn _
  next q =>
  rw [if_neg (show ¬ ¬ (_ ∧ i ∉ r.C m ∧ (r.C m).length < F.f ∧ ∀ b, b < r.h.bats.length → r.rd b ≠ none) from (lift_K (lt := lt) r).2 ▸ q)]
  simp only [run, E_pure, rv_spy, if_false, rv_ret]
  generalize hl : (fun b => match r.h.bats[b]?, r.rd b with
    | some B, some (m', d, V) => if m' = m then low ((r.full k u B.f b m d V).out k B i) else Sec.zero
    | _, _ => Sec.zero) = l
  generalize ht : (tab s.bats.length fun b => if (s.rd b).map (·.m) = some m then slice i (ltAt lt b) else fun _ => 0) = t
  have len : s.bats.length = r.h.bats.length := by rw [h.bats, List.length_map]
  refine Rat.le_trans (le_of_eq' (congrArg (fun a => f ((a, _), τ)) (congr (congrArg _ ?_) ?_))) (c.le _ τ _ _ _ ?_)
  · rw [← hl]; funext b
    rw [lift_get, show (lift lt r).rd = r.rd from rfl]
    cases r.h.bats[b]? <;> cases r.rd b <;> simp only [Option.map_some, Option.map_none]
    exact ite_congr rfl (fun _ => low_onT ..) fun _ => rfl
  · rw [← ht]; unfold tab
    refine List.ext_getElem? fun b => ?_
    simp only [List.getElem?_map, List.getElem?_zipIdx, lift_get, h.rd, cx_bat, len, Nat.zero_add, show (lift lt r).rd = r.rd from rfl]
    by_cases a : b < r.h.bats.length
    · simp only [List.getElem?_range a, List.getElem?_eq_getElem a, Option.map_some, Option.bind_some, Option.map_map]; rfl
    · rw [List.getElem?_eq_none (l := r.h.bats) (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
  · rw [List.partition_eq_filter_filter]
    refine ⟨h.off, ?_, h.bats, h.rd, h.ok, h.w, ⟨by simp only [h.C.1], h.C.2⟩, h.shape, h.new, h.dat, fun e a => h.shut e (List.mem_filter.1 a).1, h.f1⟩
    dsimp only
    rw [Al.flatE (f := written s (r.tru k u m i) l t) (g := pairs k u lt s r) fun e a => ?_]
    · refine h.on.corruption (w2 := List.flatMap (pairs k u lt s r) _) ?_
      rw [← List.flatMap_append]
      exact (List.perm_append_comm.trans (List.filter_append_perm _ _)).symm.flatMap_right _
    · obtain ⟨a, p⟩ := List.mem_filter.1 a
      obtain ⟨-, x, y, d1, d2, d3, -⟩ := h.shut e a
      have p := _root_.of_decide_eq_true p
      have rd := (h.vok d1).2.2
      obtain ⟨b1, b2, b3⟩ := cx_some.1 d1
      obtain rfl : x.m = m := by have := p.1; rw [rd] at this; exact Option.some.inj this
      have e1 : l e.1.1 = low (x.W.out k x.B i) := by rw [← hl, b3]; simp only [b1, b2, if_true]
      have e2 : t.getD e.1.1 (fun _ => 0) = slice i (ltAt lt e.1.1) := by rw [← ht, Al.getT _ _ _ (len ▸ (h.bnd d1).2), if_pos p.1]
      have e3 : x.W.key k i = (stored (kindOf x.m) (r.tru k u x.m i) x.d).sec := by rw [b3, key_full]
      simp only [written, pairs, rd, d1, d2, e1, e2, p.2, prv_slice, SE.key, SE.prv, Cx.txt, e3, b_low _ d3, Option.map_some, Option.getD_some]
      rfl
theorem step_all (q) : StepAt E k n u lt q := by
  cases q with
  | hash x => exact step_hash x
  | kg q => exact step_kg q
  | share f C a => exact step_share f C a
  | sample f H xk => exact step_sample f H xk
  | ready b m d V => exact step_ready b m d V
  | lin b i w => exact step_lin b i w
  | corruption m i => exact step_corruption m i
  | job b i w => cases w with
    | psi I M => exact step_psi b i I M
    | test I cs => exact step_test b i I cs
    | _ => exact step_late b i _ ⟨nofun, nofun⟩
theorem sim (F : (α × StS) × Tb → Rat) (G : (α × SE) × StS × Tb → Rat) (one : ∀ x, F x ≤ 1) (nn : ∀ x, 0 ≤ G x)
    (le : ∀ a τ s r ρ, Rel E k u lt τ s r ρ → F ((a, lift lt r), τ) ≤ G ((a, s), r, ρ)) (A : AdvS Job α) : ∀ τ s r ρ, Rel E k u lt τ s r ρ →
    ((A.via (funS E k n u lt) (lift lt r)).run lz τ).E F ≤ rv E k n u lt (A.via eta s) (r, ρ) G := by
  induction A with
  | ret a => intro τ s r ρ h; simp only [via, run, E_pure, rv_ret]; exact le _ _ _ _ _ h
  | coin d c ih => intro τ s r ρ h; simp only [via, run, E_bind, rv_coin]; exact E_mono _ fun b => ih b _ _ _ _ h
  | ask q c ih =>
    intro τ s r ρ h
    simp only [via, E_run_bind, rv_bind]
    exact step_all q τ s r ρ h _ _ ⟨fun _ => E_le_const _ (by decide) fun _ _ => one _, fun _ => rv_nonneg nn _, fun a _ _ _ _ p => ih a _ _ _ _ p⟩
theorem flat (T : EP N α) (G : α × StS × Tb → Rat) : ∀ z, ((T.via (below E k n u) z).run (fun (_ : Unit) q => .pure (q.2 lt, ())) ()).E (fun r => G r.1) =
    (((T.via (table lt) ()).via (funL E k n u) z.1).run lz z.2).E fun x => G (x.1.1.1, x.1.2, x.2) := by
  induction T with
  | ret a => intro z; simp only [via, run, E_pure]
  | coin d c ih => intro z; simp only [via, run, E_bind, ih]
  | ask q c ih =>
    intro z
    cases q with
    | inl q => simp only [via, below, table, Prog.bind, run, E_bind, E_run_bind, ih]
    | inr q => simp only [via, below, table, Prog.bind, run, E_bind, E_pure, ih]
theorem map_via {Q A σ β : Type} (T : Prog Q A α) (f : α → β) (impl : σ → Q → Prog Bytes Y (A × σ)) (G : (β × σ) × Tb → Rat) : ∀ t τ,
    (((T.map f).via impl t).run lz τ).E G = ((T.via impl t).run lz τ).E fun x => G ((f x.1.1, x.1.2), x.2) := by
  unfold Prog.map
  induction T with
  | ret a => intro t τ; simp only [Prog.bind, via, run, E_pure]
  | coin d c ih => intro t τ; simp only [Prog.bind, via, run, E_bind, ih]
  | ask q c ih => intro t τ; simp only [Prog.bind, via, E_run_bind, ih]
theorem _root_.E2E.AW.en : StEn := fun N α E k n fin u lt A off => by
  have nn : ∀ x : (α × SE) × StS × Tb, 0 ≤ ((fin x.2.1.h.kr x.1.1 x.2.1.h.msgs).run lz x.2.2).E fun r => ind r.1 := fun _ => E_nonneg _ fun _ => ind_nonneg _
  have a := sim (n := n) (fun x => ((fin x.1.2.h.kr x.1.1 x.1.2.h.msgs).run lz x.2).E fun r => ind r.1) _
    (fun _ => E_le_const _ (by decide) fun _ _ => ind_le_one _) nn
    (fun a τ s r ρ (h : Rel E k u lt τ s r ρ) => (off ..).le _ _ τ ρ h.off fun _ _ _ _ _ => Rat.le_refl) A [] {} {} []
    ⟨fun _ _ => rfl, ⟨.nil, fun _ _ => rfl⟩, rfl, fun _ => rfl, nofun, fun z => absurd rfl z, ⟨rfl, rfl⟩, nofun, fun _ _ _ => rfl, nofun, nofun, nofun⟩
  have b := Rat.le_trans a (upto_le lt _ nn _)
  rw [flat _ fun x : (α × SE) × StS × Tb => ((fin x.2.1.h.kr x.1.1 x.2.1.h.msgs).run lz x.2.2).E fun r => ind r.1] at b
  simp only [win, gameS, gameL, etaOf, E_run_bind, map_via]
  exact b

end E2E.AW.En
