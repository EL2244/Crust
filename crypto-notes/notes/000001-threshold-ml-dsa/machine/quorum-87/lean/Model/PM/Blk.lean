import Model.PM.BlkA
import Model.PF2.Blk
import Model.QL.OutC
/-! From the true pool of seeds to the functionality with phases. -/
set_option exponentiation.threshold 600
namespace E2E.PM.Bl
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PF2.Bk
open Lighter (CallS AnsS StS Ext Coll)
open Lighter.Layer.Sc (costH)
attribute [local irreducible] unifT draws keyLaw moveT tOf shiftOf tab

theorem free_of {α : Type} {L u : List α} (p : α → Bool) (hp : ∀ x, p x = true ↔ x ∉ u) (nd : L.Nodup) (h : u.length < L.length) (d : α) :
    (L.find? p).getD d ∉ u := by
  cases e : L.find? p with
  | some y => exact (hp y).1 (List.find?_some e)
  | none =>
    have a := nd.length_le_of_subset (l₂ := u) fun y m => Classical.byContradiction fun c => List.find?_eq_none.1 e y m ((hp y).2 c)
    omega
theorem free_ok {u : List Y} (h : u.length ≤ 2 ^ 255) (t b) : (sol0 t (b, u)).μ ∉ u := by
  have c : card Y = 2 ^ 512 := by rw [card_fun, card_fin, card_fin]
  unfold card at c
  have nd := nodup_univ (α := Y)
  unfold sol0
  dsimp only
  generalize univ Y = L at c nd ⊢
  exact free_of _ (fun _ => decide_eq_true_iff) nd (by omega) _
variable (l : Nat) (E : Env) (k : FKey) (w : Nat → Int) (n : Nat)
theorem fin_bit (b : Bool) (σ : Lighter.St) (h : σ.used.length ≤ 2 ^ 255) :
    ind b ≤ KL.finS E.sib (cutA (E.xa k.rho)) (keyC k w) 769537 (sol0 (KL.abar (cutA (E.xa k.rho)) k.s) (b, σ.used)) σ := by
  cases b with
  | false => exact QM.Out.fin0 ..
  | true =>
    unfold Lighter.Layer.finS Lighter.Layer.fin
    rw [if_neg (free_ok h _ _)]
    simp only [Dist.Pr, Lighter.Level.check, E_run_map, PF.E_askH]
    refine Rat.le_trans (le_of_eq' (QM.Out.lazy_one σ.tbl _).symm) (E_mono _ fun r => le_of_eq' ?_)
    exact (congrArg ind (decide_eq_true (QM.Out.zero_solves ..))).symm
noncomputable def valL (z : Sg × S3 × PSt × Tb) : Rat :=
  ((liftP (finishN (many l) E k z.2.1.2.1 z.1 z.2.1.2.2)).run (stI n) z.2.2).E fun a => ind a.1
noncomputable def valR (z : Sg × SW × StS) : Rat :=
  ((upH (judge l E k.rho (tOf (E.xa k.rho) k.s) (z.1, z.2.1.2.2.2.e) z.2.2.low.used)).run (stF E k w) z.2.2).E fun r =>
    endS E k w (sol0 (KL.abar (cutA (E.xa k.rho)) k.s) (r.1, z.2.2.low.used), r.2)
theorem valR_nonneg (z) : 0 ≤ valR l E k w z := E_nonneg _ fun _ => endS_nonneg ..
theorem valL_le (z) : valL l E k n z ≤ 1 := E_le_const _ zero_le_one' fun _ _ => ind_le_one _
theorem end_many (o : Sg) {s s'} (h : Rel E k w n s s') (j : Tied E k s.1.2.2 s') (hl : s.1.2.2.length ≤ 2 ^ 255) :
    valL l E k n (o, s) ≤ valR l E k w (o, s') := by
  have z := valR_nonneg l E k w (o, s')
  unfold valL
  rw [run_liftP _ (finishN_asks (many_ok l) ..).1 _ h.len52]
  unfold finishN
  cases he : s.1.2.1.e with
  | none => simp only [run, E_pure, ind_false]; exact z
  | some e =>
    dsimp only
    split
    · simp only [run, E_pure, ind_false]; exact z
    rename_i c
    by_cases sh : Shaped l o.2
    case neg => simp only [many, if_neg sh, run, E_pure, ind_false]; exact z
    have lt : s.1.2.2.count o.1 < (cutS o.2).length := by
      have := List.length_pos_iff.2 sh.2.2.1
      exact Nat.lt_of_not_le fun g => c ⟨this, g⟩
    refine Rat.le_trans (lazy_le_of_under univY_ne _ ((muProg (k.key E e) o.1).bind fun _ => (many l).ver E (k.key E e) o.1 o.2) _ ind ind
      fun O _ => le_of_eq' ((under_ask ..).trans (under_ask ..)).symm) ?_
    unfold valR
    simp only [judge, h.kr.e, he, run_upH, E_run_bind, muProg, PF.E_askH, h.tbl]
    refine E_mono_supp fun r hr => E_mono_supp fun u hu => ?_
    have a := lazy_facts hr
    have b := lazy_facts hu
    split
    · exact E_mono _ fun y => le_add_of (fin_bit E k w y.1 { s'.2.low with tbl := y.2 } (j.len ▸ hl)) (ind_nonneg _)
    · next ge =>
      have cl : Coll u.2 := Classical.byContradiction fun nc => ge (Nat.lt_of_le_of_lt (Along.count (fun M ⟨e', tr, x1, x3, x4⟩ => by
        rw [h.kr.e, he] at x1; cases x1
        rw [h.tbl] at x3 x4
        have t' : tr = r.1 := Option.some.inj ((a.2 _ _ x3).symm.trans a.1)
        exact Classical.byContradiction fun ne =>
          nc ⟨_, _, u.1, fun x => ne (List.append_cancel_left x).symm, b.1, t' ▸ b.2 _ _ (a.2 _ _ x4)⟩) j) lt)
      refine Rat.le_trans (E_le_const (c := 1) _ zero_le_one' fun _ _ => ind_le_one _) ?_
      simp only [run, E_pure, endS]
      rw [decide_eq_true cl, ind_true, Rat.add_comm]; exact le_add_of Rat.le_refl (QM.Out.fin0 ..)
theorem step_at : ∀ q, StepAt E k w n q
  | .hash x => step_hash E k w n x
  | .kg q => step_kg E k w n q
  | .sample f K H xk => step_sample E k w n f K H xk
  | .psi b I M kn ts => step_psi E k w n b I M kn ts
  | .chalIx b I => step_chalIx E k w n b I
  | .key b I g => step_key E k w n b I g
theorem run_many (A : Adv2) : ∀ m s s', Budget Q2.isMsg A m → Rel E k w n s s' → Tied E k s.1.2.2 s' → s.1.2.2.length + m ≤ 2 ^ 255 →
    (A.run (wrap (fun3W E k w n) (stI n)) s).E (valL l E k n) ≤ (A.run (wrap (funK E k n) (stF E k w)) s').E (valR l E k w) := by
  induction A with
  | ret o => intro m s s' _ h j c; simp only [run, E_pure]; exact end_many l E k w n o h j (by omega)
  | coin d f ih => intro m s s' b h j c; simp only [run, E_bind]; exact E_mono_supp fun x hx => ih x m s s' (b x hx) h j c
  | ask q f ih =>
    intro m s s' b h j c
    simp only [run, E_bind]
    have p : ∀ a t, 0 ≤ ((f a).run (wrap (funK E k n) (stF E k w)) t).E (valR l E k w) := fun _ _ => E_nonneg _ (valR_nonneg l E k w)
    have key := step_at E k w n q s s' h
      (fun r => if r.2.1.2.2 = nxt q s.1.2.2 then ((f r.1).run (wrap (fun3W E k w n) (stI n)) r.2).E (valL l E k n) else 0)
      (fun r => if Tied E k (nxt q s.1.2.2) r.2 then ((f r.1).run (wrap (funK E k n) (stF E k w)) r.2).E (valR l E k w) else 1)
      (fun a t t' g => by
        dsimp only
        split <;> split
        · next x y =>
          refine ih a _ t t' (b.2 a) g (x ▸ y) ?_
          have := b.1
          rw [x]; cases q <;> simp only [nxt, Q2.isMsg, List.length_cons] at this ⊢ <;> omega
        · exact E_le_const _ zero_le_one' fun _ _ => valL_le ..
        · exact p ..
        · exact zero_le_one')
      (fun r => by
        split
        · exact p ..
        · exact zero_le_one')
    exact Rat.le_trans (le_of_eq' (E_congr_supp fun r hr => (if_pos (left_step s q hr)).symm))
      (Rat.le_trans key (le_of_eq' (E_congr_supp fun r hr => if_pos (right_step h.low j q hr))))
theorem blocks_many {A : Adv2} {qH qM : Nat} (a : Budget Q2.isHash A qH) (b : Budget Q2.isMsg A qM) (c : qM ≤ 2 ^ 255) :
    win ((pool n).idealGame (univ Y) (prog3N (many l) E k n A)) [] ≤
      valS E k (evM l E k n A) + (((qH + 3 * l : Nat) : Rat) + 1024 * qM + 4) ^ 2 / 2 ^ 512 := by
  have L0 := Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg Lighter.p512) (coll_num (qH + 3 * l) qM)
  have e1 : win ((pool n).idealGame (univ Y) (prog3N (many l) E k n A)) [] =
      (A.run (wrap (fun3 E k n) (stI n)) (({}, {}, []), ({}, []))).E (valL l E k n) := by
    unfold win Pool.idealGame prog3N
    rw [E_run_map]
    refine (E_run_via ((pool n).ideal (univ Y)) (lazy (univ Y)) _ {} [] fun r => ind r.1).trans ?_
    rw [E_run_bind]
    exact E_run_via (fun3 E k n) (stI n) A ({}, {}, []) ({}, []) (valL l E k n)
  have bd : Budget costH ((evM l E k n A).map (sol0 (KL.abar (cutA (E.xa k.rho)) k.s))) (qH + 3 * l + 642 * qM + 2) :=
    (bud_map (judged_bud (bud_map (Budget.via (Bk.funW_bud _ _ _ n) (a.add (b.scale 642)) _) _) fun _ _ => Bk.upH_bud (judge_bud ..)) _).mono (by omega)
  rw [e1, ← eager]
  refine AG.plus_const _ L0 fun w => ?_
  refine Rat.le_trans (run_many l E k w n A qM _ _ b (rel_init E k w n) trivial (by simpa using c)) ?_
  have e2 : (((evM l E k n A).map (sol0 (KL.abar (cutA (E.xa k.rho)) k.s))).run (stF E k w) ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩).E (endS E k w) =
      (A.run (wrap (funK E k n) (stF E k w)) (sW0, ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩)).E (valR l E k w) := by
    unfold evM judged
    rw [E_run_map, E_run_bind]
    refine (note_run _ _ ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩ rfl).trans ?_
    unfold coreW
    rw [E_run_map, ← E_run_via]
    exact E_congr _ fun r => E_run_map ..
  rw [← e2]
  unfold endS
  rw [E_add]
  exact Rat.add_le_add_left.2 (Rat.le_trans (Lighter.Layer.Sc.coll_le LF.KL_fit bd) (coll_num _ qM))
theorem loss_mono (n a b m : Nat) : poolLoss n a m ≤ poolLoss n (a + b) m :=
  Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (cast_le (by omega)
    (div_nonneg' (Rat.add_nonneg Rat.natCast_nonneg zero_le_one') (Rat.pow_nonneg (by decide)))))
theorem ar_sub {a x d p p' : Rat} (h : a ≤ x + (d - p')) (g : p ≤ p') : a ≤ x + (d - p) := by grind
end E2E.PM.Bl
namespace E2E.PM
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
theorem stBlk : StBlk := fun l E n A qH qM a b c => by
  refine Bl.ar_sub (AG.plus_const _ (AG.rest_nonneg n (qH + 3 * l) qM) fun k => ?_) (Bl.loss_mono n qH (3 * l) qM)
  split
  · have bd : ∀ {c a t N}, CostP c a t → Budget (cost3 a t) A N → Budget c (prog3N (many l) E k n A) (N + a * (3 * l)) := fun C h =>
      (Budget.via (fun3_bud C E k n) h _).bind fun _ => liftP_bud C (finishN_asks (many_ok l) ..).2
    have c1 := bd (c := isOracle) (a := 1) (t := 0) ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
      (bud_le (fun q => by cases q <;> simp [cost3, Q2.isHash, Q2.isMsg]) (a.add (b.scale 98)))
    have c2 := bd (c := isTest) (a := 0) (t := 1) ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
      (bud_le (fun q => by cases q <;> simp [cost3, Q2.isMsg]) b)
    have s4 := Skel.hopPool _ _ _ _ _ (pool n) (univ Y) _ _ _ nodup_univ mem_univ ⟨[]⟩ ⟨fun _ => 0⟩ (good n) (prog3N (many l) E k n A)
      (qH + 3 * l + 101 * qM + 3) (128 * qM) (c1.mono (by omega)) (c2.mono (by omega)) [] ind fun x => ⟨ind_nonneg x, ind_le_one x⟩
    rw [List.length_nil, Nat.add_zero] at s4
    exact AG.ar3 s4 (Bl.blocks_many l E k n a b c) (pool_le n (qH + 3 * l) qM)
  · rw [Rat.zero_add]; exact AG.rest_nonneg ..

end E2E.PM
