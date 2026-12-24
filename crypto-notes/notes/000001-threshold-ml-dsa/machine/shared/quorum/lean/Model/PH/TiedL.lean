import Model.PH.ReadyI
import Model.SKC.Label
import Model.SKC.Top
set_option exponentiation.threshold 400
/-! The keys of a batch in the vault share the secret of the public key. -/
namespace E2E
open MM Fields
def FitTied (U : Setup) (E : Env) (s : World) (v : VSt) : Prop := ∀ n R P k, UpI U s n R P → P.key = some k →
  R.Ok ∧ ∃ y, Short y ∧ FitS R.f (R.hon R.S) (fun i => (v.key n i).sec) (keySec y) ∧ tOf (E.xa k.ρ) y = k.t
end E2E
namespace E2E.SKC.W
open Skel Skel.Dist Skel.Prog Classical MM Fields E2E.PB E2E.PB.Tr E2E.PC

theorem keys_move {E cap k j h g} (hB : Base E cap k j h g) {n m : Nat} {R R' k' d i cs fam a} (e : h.pars[n]? = some R) (kb : R.kind = .batch)
    (ps : h.Passed n i cs) (pa : h.Parent n m k' d) (e' : h.pars[m]? = some R') (fa : FitS (sideDeg R') (PC.side R') fam a)
    (al : ∀ i p k, h.Stored m i p k d → (g.s.v.disk p).sec = fam i) : FitS R.f (R.hon R.S) (fun i => (g.s.v.key n i).sec) a := by
  obtain ⟨ω, t, fx, r⟩ := run_of_par hB e
  obtain ⟨ω', t', fx', r'⟩ := run_of_par hB e'
  have src : ∀ i ∈ R.hon R.S, ∃ p u, h.Joined n i (some p) ∧ h.Stored m u p k' d ∧ Follows R R' ∧ down R' u = i := fun i hi => by
    obtain ⟨src, ji⟩ := (hB.join n R ω t _ r i).1.1 (passed_all hB r ps i (hon_S_places hi)).1
    obtain ⟨R2, e2, -, -, sr⟩ := joined_facts hB.legal ji
    rw [e] at e2; cases e2
    rw [if_neg (by simp [kb, (Tr.mem_hon.1 hi).1])] at sr
    obtain ⟨p, m2, j2, k2, d2, R'', rfl, s2, e2, fo, dn⟩ := sr
    obtain ⟨rfl, rfl, rfl⟩ := parent_unique hB.legal pa ⟨i, p, j2, ji, s2⟩
    rw [e'] at e2; cases e2
    exact ⟨p, j2, ji, s2, fo, dn⟩
  obtain ⟨i0, hi0⟩ := hon_ne (ok_of_run hB r)
  obtain ⟨_, _, -, -, fo, -⟩ := src i0 hi0
  rw [fo.2.1]
  refine FitS.move fa fun i hi => ?_
  obtain ⟨p, u, ji, s2, -, dn⟩ := src i hi
  obtain ⟨_, _, -, q, -⟩ := stored_facts hB.legal s2
  have mem := passed_hon hB r' q
  refine ⟨u, mem, ?_, by rw [(hB.key n i).1 p ji, al u p _ s2]⟩
  rw [← dn]; unfold down
  split
  · rename_i c
    rw [if_pos c] at mem
    have := ((ok_of_run hB r').N_ok c).2.2.1 u (Tr.mem_hon.1 mem).1
    have h2 := u.isLt
    rw [Fin.sub_val_of_le (by exact this)]
    show u.val % 128 = (u.val - 128) % 128
    omega
  · rfl
variable {U : Setup} {E : Env} {cap : Caps}
theorem fit_tied {s : World} {x : XS} (I : PA.Inv U E s x.h cap) (W : PubL U s x.h fun n => (x.frz n).map fun y => (y.1, y.2.1)) {lb : Lb}
    (tied : Tied U s lb x.tab) (lab : ∀ n r d a, x.frz n = some (r, d, a) → r = encO (lb n)) (T : Truth E x.h x.g) (X : XI x)
    (good : ∀ j, j < cap.kg → ¬ BadX j x) {j} (B : Base E cap k0 j x.h x.g) : FitTied U E s x.g.s.v := fun n R P k u hk => by
  obtain ⟨pr, kb, -, ⟨m, k', d, pa, e⟩, -, _, _, -, ps, -⟩ := up_facts I u
  cases e.symm.trans hk
  obtain ⟨_, p, i, -, st⟩ := id pa
  obtain ⟨_, rm, _, -, -, c2, -, -, -, -, n0, r, -, hr, rt, kg, -⟩ := I.1.diskFact st
  obtain ⟨a, i0, p0, d0, fam, f1, f2, f3, f4⟩ := T.disk m n0 _ i p k d rt (I.1.par c2) st
  obtain ⟨y, hy, key⟩ := line_key I W tied lab T X good hr kg f1
  obtain ⟨k1, -, k3⟩ := key i0 p0 k d0 f2
  exact ⟨B.ok R (List.mem_of_getElem? pr), y, hy, k1 ▸ keys_move B pr kb ps pa (I.1.par c2) f3 f4, k3⟩

attribute [local irreducible] ctrl BadX Tied FitTied FitReady
abbrev OutL := (Unit × ((World × Lb) × TieTab)) × VSt
theorem tie_le (A : AY) (q : Nat) (hA : Budget isR A q) (G : OutL → Bool)
    (hG : ∀ r, G r = true → Tied U r.1.2.1.1 r.1.2.1.2 r.1.2.2 ∧ ¬ FitTied U E r.1.2.1.1 r.2) :
    ((runL U cap E A).out (low engI cap.run)).Pr G ≤ cap.kg * (1 / 2 ^ 258 + q / 2 ^ 407) := by
  obtain ⟨I, I0, hK, hB, hS⟩ := partV E cap
  have r0 : RelL U cap E I ((({}, fun _ => none), []), (([], .init), ([], List.replicate cap.run none))) (({}, fun _ => none), {}) :=
    ⟨rfl, rfl, ⟨⟨rfl, fun _ _ c => (nomatch c), fun _ _ _ ⟨_, _, _, c⟩ => (nomatch c), fun _ _ c => (nomatch c)⟩,
      ⟨rfl, rfl, rfl, ⟨cap.run, rfl⟩, rfl, rfl⟩, I0, fun _ _ _ _ c => (nomatch c), fun _ _ _ c => (nomatch c)⟩, PA.inv_init,
      ⟨wi_init, Wr.init⟩, fun _ _ _ _ c => nomatch c⟩
  have i0 : ∀ G : LS → Rat, (low engI cap.run).init.E G = G ([], List.replicate cap.run none) := fun G =>
    ((E_bind _ _ _).trans (E_pure _ _)).trans ((E_map _ _ _).trans (E_iid_det (d := engI.init) (x := none) (fun G => E_pure _ G) _ _))
  have d := drop_hist E (lowR cap.run) (A.via (ctrlL U cap E) (({}, fun _ => none), [])) [] .init ([], List.replicate cap.run none) fun r => ind (G r.1)
  have a := E_run_via (vaultH E) (lowR cap.run) (A.via (ctrlL U cap E) (({}, fun _ => none), [])) ([], .init)
    ([], List.replicate cap.run none) fun r : (Unit × ((World × Lb) × TieTab)) × TS => ind (G (r.1, r.2.1.2))
  have b := E_run_via (ctrlL U cap E) (trS E cap) A (({}, fun _ => none), []) (([], .init), ([], List.replicate cap.run none))
    fun r : Unit × SL => ind (G ((r.1, r.2.1), r.2.2.1.2))
  refine Rat.le_trans (le_of_eq' (((E_map _ _ _).trans ((E_bind _ _ _).trans (i0 _))).trans (d.trans (a.trans b)))) (Rat.le_trans
    (run_sim1 (RelL U cap E I) (step_L hB hK hS) A _ _ r0 _ (badY cap) (fun _ ⟨⟨s, tab⟩, t⟩ ⟨s', x⟩ ⟨r1, r2, r3, r4, r5, r6⟩ => ?_)
      (fun _ => ind_le_one _) fun _ => Skel.lsum_nonneg fun _ _ => ind_nonneg _) (le_boundY U cap E A q hA))
  dsimp only at r1 r2 r3 r4 r5 r6 ⊢
  subst r1 r2
  by_cases c : ∀ j, j < cap.kg → ¬ BadX j x
  · rw [show t.1.2 = x.g.s.v from r3.2.1.v, Bool.eq_false_iff.2 fun z => (hG _ z).2
      (fit_tied r4 (r5.1.pub r4) (hG _ z).1 r6 (hB _ r3.2.2.1).2.2.2 r3.2.2.2 c (hB _ r3.2.2.1).1)]
    exact Skel.lsum_nonneg fun _ _ => ind_nonneg _
  · obtain ⟨j, hj⟩ := Classical.not_forall.1 c
    obtain ⟨hj, hb⟩ := Classical.not_imp.1 hj
    have := le_lsum_of_mem (u := List.range cap.kg) (f := fun j => ind (decide (BadX j x))) (fun _ _ => ind_nonneg _) (List.mem_range.2 hj)
    simp only [decide_eq_true (Classical.not_not.1 hb)] at this
    exact Rat.le_trans (ind_le_one _) this
def Both (U : Setup) (E : Env) (s : World) (v : VSt) : Prop := FitReady U (RO.Commits <| E.xa ·) s v ∧ FitTied U E s v
theorem both_le (A : AY) (q : Nat) (hA : Budget isR A q) (G : OutL → Bool)
    (hG : ∀ r, G r = true → Tied U r.1.2.1.1 r.1.2.1.2 r.1.2.2 ∧ ¬ Both U E r.1.2.1.1 r.2) :
    ((runL U cap E A).out (low eng cap.run)).Pr G ≤ cap.run * (1 / 2 ^ 384) + cap.kg * (1 / 2 ^ 258 + q / 2 ^ 407) := by
  have a := off_zero (cap := cap) (OffR E) offR_never (A.via (ctrlL U cap E) (({}, fun _ => none), []))
    (PA.Safe.via (I := fun (s : (World × Lb) × TieTab) h => PA.Inv U E s.1.1 h cap) (fun s h c I => by
      rcases c with (c | e) | c
      · exact PA.Safe.map (PA.Safe.map (PA.safe_ctrl false I c))
      · refine PA.Safe.map ?_
        simp only [ctrlB]
        split
        · exact PA.safe_fail
        · exact I
      · exact fun _ _ => I) A _ [] PA.inv_init) (fun r => G r && decide (FitTied U E r.1.2.1.1 r.2))
    fun r _ I y => offR_of I fun f => (hG r (Bool.and_eq_true_iff.1 y).1).2 ⟨f, of_decide_eq_true (Bool.and_eq_true_iff.1 y).2⟩
  have b := tie_le (cap := cap) A q hA (fun r => G r && !decide (FitTied U E r.1.2.1.1 r.2)) fun r y =>
    ⟨(hG r (Bool.and_eq_true_iff.1 y).1).1, fun f => by rw [decide_eq_true f, Bool.not_true, Bool.and_false] at y; cases y⟩
  refine Rat.le_trans (low_close _ _ _ _ (test_ind _)) ?_
  rw [Rat.add_comm]
  refine Rat.add_le_add_left.2 (Rat.le_trans ?_ (Rat.le_trans (Rat.add_le_add_right.2 a) (Rat.le_trans (le_of_eq' (Rat.zero_add _)) b)))
  unfold Dist.Pr runL
  rw [← E_add]
  refine E_mono _ fun r => ?_
  dsimp only
  generalize decide (FitTied U E r.1.2.1.1 r.2) = c
  cases G r <;> cases c <;> decide +kernel
end E2E.SKC.W
