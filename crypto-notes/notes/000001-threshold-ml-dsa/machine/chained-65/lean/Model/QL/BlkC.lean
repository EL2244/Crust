import Model.QL.BlkA
/-! The simulation with the signed messages noted, and the pair that collides. -/
namespace E2E.QM.Bq
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.PF2 E2E.PF2.Bk
open Lighter (CallS AnsS StS Vq)
attribute [local irreducible] unifT draws keyLaw

theorem add_le_add2 {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind
def nt (q : Q2) (l : List Bytes) : List Bytes := match q with | .psi _ _ M _ _ => M :: l | _ => l
noncomputable def scan (tr : Y) (M₀ : Bytes) (μ : Y) : List Bytes → Prog Bytes Y (Bytes × Bytes)
  | [] => .ret ([], [])
  | M :: l => .ask (bytesOf tr ++ M) fun y => if y = μ ∧ M ≠ M₀ then .ret (bytesOf tr ++ M, bytesOf tr ++ M₀) else scan tr M₀ μ l
theorem lazy_one (τ : Tb) (x : Bytes) (f : Y × Tb → Rat) (h : ∀ r, (lazy (univ Y) τ x).Supp r → 1 ≤ f r) : 1 ≤ (lazy (univ Y) τ x).E f := by
  refine Rat.le_trans (le_of_eq' ?_) (E_mono_supp h)
  cases e : look τ x <;> simp only [lazy, e, E_map, E_pure]
  exact (PF.E_one Lighter.Layer.Pl.uY_mass _).symm
theorem scan_one (tr : Y) (M₀ : Bytes) (μ : Y) (l : List Bytes) (τ : Tb) (h0 : look τ (bytesOf tr ++ M₀) = some μ)
    (h : ∃ M ∈ l, M ≠ M₀ ∧ look τ (bytesOf tr ++ M) = some μ) :
    1 ≤ (((scan tr M₀ μ l).bind collP).run (lazy (univ Y)) τ).E fun r => ind r.1 := by
  induction l generalizing τ with
  | nil => obtain ⟨_, c, _⟩ := h; cases c
  | cons M l ih =>
    simp only [scan, Prog.bind, run, E_bind]
    refine lazy_one _ _ _ fun r hr => ?_
    have a := lazy_facts hr
    by_cases c : r.1 = μ ∧ M ≠ M₀
    · rw [if_pos c]
      have b := a.2 _ _ h0
      simp only [Prog.bind, collP, run, E_bind, E_pure, lazy, a.1, b]
      rw [decide_eq_true ⟨fun x => c.2 (List.append_cancel_left x), c.1⟩, ind_true]; exact Rat.le_refl
    · rw [if_neg c]
      refine ih _ (a.2 _ _ h0) ?_
      obtain ⟨M', h1, h2, h3⟩ := h
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact (c ⟨Option.some.inj (a.1.symm.trans (a.2 _ _ h3)), h2⟩).elim
      · exact ⟨M', h1, h2, a.2 _ _ h3⟩
variable (E : Env) (k : FKey) (w : Nat → Int) (n : Nat)
noncomputable def finder (kr : KSt) (o : Sg) (l : List Bytes) : Prog Bytes Y (Bytes × Bytes) :=
  match kr.e with
  | some e => (askH (k.key E e).pk).bind fun tr => (askH (bytesOf tr ++ o.1)).bind fun μ => scan tr o.1 μ l
  | none => .ret ([], [])
abbrev SN := SW × List Bytes
noncomputable def funN (s : SN) (q : Q2) : FS (A2 × SN) := (funK E k n s.1 q).map fun r => (r.1, r.2, nt q s.2)
noncomputable def end1 (o : Sg) (kr : KSt) (σ : StS) : Rat := ((finW E k.rho (tOf (E.xa k.rho) k.s) kr o).run (stF E k w) σ).E fun r =>
  KL.finS E.sib (cutA (E.xa k.rho)) (keyC k w) 724481 r.1 r.2.low
noncomputable def end2 (o : Sg) (kr : KSt) (l : List Bytes) (τ : Tb) : Rat := (((finder E k kr o l).bind collP).run (lazy (univ Y)) τ).E fun r => ind r.1
theorem end1_nonneg (o kr σ) : 0 ≤ end1 E k w o kr σ := E_nonneg _ fun _ => (KL.fin_test ..).1
theorem end2_nonneg (o kr l τ) : 0 ≤ end2 E k o kr l τ := E_nonneg _ fun _ => ind_nonneg _
attribute [local irreducible] moveT tOf shiftOf tab
theorem end_le (o : Sg) {s s'} (h : Rel E k w n s s') (l : List Bytes) (hl : ∀ M ∈ s.1.2.2, M ∈ l) :
    ((liftP (finish E k s.1.2.1 o s.1.2.2)).run (stI n) s.2).E (fun a => ind a.1) ≤
      end1 E k w o s'.1.2.2.2 s'.2 + end2 E k o s'.1.2.2.2 l s'.2.low.tbl := by
  have z := Rat.add_nonneg (end1_nonneg E k w o s'.1.2.2.2 s'.2) (end2_nonneg E k o s'.1.2.2.2 l s'.2.low.tbl)
  unfold finish
  cases he : s.1.2.1.e with
  | none => simp only [liftP, run, E_pure, ind_false]; exact z
  | some e =>
    by_cases hM : o.1 ∈ s.1.2.2
    · simp only [hM, if_true, liftP, run, E_pure, ind_false]; exact z
    simp only [hM, if_false]
    rw [run_liftP _ (verify_asks ..) _ h.len52]
    unfold verifyProg
    cases hw : sigW1 E (k.key E e) o.2 with
    | none => simp only [run, E_pure, ind_false]; exact z
    | some w1 =>
      have hw' : sigW1 E ⟨k.rho, moveT (E.xa k.rho) (tOf (E.xa k.rho) k.s) e⟩ o.2 = some w1 := hw
      have pk : (⟨k.rho, moveT (E.xa k.rho) (tOf (E.xa k.rho) k.s) e⟩ : Key).pk = (k.key E e).pk := rfl
      simp only [end1, end2, finder, finW, h.kr.e, he, hw', E_run_map, run_upH, prog_bind_assoc, E_run_bind, muProg, PF.E_askH, h.tbl, pk]
      rw [← E_add]
      refine E_mono_supp fun r hr => ?_
      rw [← E_add]
      refine E_mono_supp fun u hu => ?_
      have a := lazy_facts hr
      have b := lazy_facts hu
      by_cases c : u.1 ∈ s'.2.low.used
      · obtain ⟨e', x1, M, x2, tr, x3, x4⟩ := h.listed _ c
        rw [he] at x1; cases x1
        have t' : tr = r.1 := Option.some.inj ((a.2 _ _ x3).symm.trans a.1)
        have o1 := scan_one r.1 o.1 u.1 l u.2 b.1 ⟨M, hl M x2, fun x => hM (x ▸ x2), t' ▸ b.2 _ _ (a.2 _ _ x4)⟩
        rw [E_run_bind] at o1
        refine Rat.le_trans (E_le_const (c := 1) _ zero_le_one' fun _ _ => ind_le_one _) (Rat.le_trans o1 ?_)
        rw [Rat.add_comm]; exact le_add_of Rat.le_refl (KL.fin_test ..).1
      · refine le_add_of ?_ (E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _)
        unfold Lighter.Layer.finS Lighter.Layer.fin
        rw [if_neg c]
        have en : KL.enc (fun n => (w1 (n / 256) (n % 256)).toNat) = Sig.Encode.w1Encode w1 :=
          LF.enc_eq _ (fun m _ => by
            have : 0 ≤ w1 (m / 256) (m % 256) ∧ w1 (m / 256) (m % 256) < 16 := (PK.solOf_ok E (k.key E e) o.2 hw u.1).1 _ _
            omega) w1 fun _ _ => rfl
        simp only [Dist.Pr, Lighter.Level.check, E_run_map, PF.E_askH, en]
        refine E_mono _ fun y => ?_
        by_cases d : Sig.Encode.sigC o.2 = (bytesOf y.1).take 48
        · have ok := PK.solOf_ok E ⟨k.rho, moveT (E.xa k.rho) (tOf (E.xa k.rho) k.s) e⟩ o.2 hw' u.1
          rw [d] at ok
          have := solves (A := E.xa k.rho) (s := k.s) (e := e) ok u.1
          rw [decide_eq_true d]
          exact le_of_eq' (congrArg ind (decide_eq_true this).symm)
        · rw [decide_eq_false d]; exact ind_nonneg _
theorem fun3_notes (s : S3) (q : Q2) : AllRes (fun r : A2 × S3 => r.2.2.2 = nt q s.2.2) (fun3W E k w n s q) := by
  unfold fun3W
  split
  · rename_i h; rw [h.1]; exact allres_ret rfl
  · cases q <;> simp only [fun3, openP] <;> ends rfl
def RelN (s : S3 × (PSt × Tb)) (s' : SN × StS) : Prop := Rel E k w n s (s'.1.1, s'.2) ∧ ∀ M ∈ s.1.2.2, M ∈ s'.1.2
theorem nt_sub (q : Q2) {l l' : List Bytes} (h : ∀ M ∈ l, M ∈ l') : ∀ M ∈ nt q l, M ∈ nt q l' := by
  cases q with
  | psi b I M kn ts => exact fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ List.mem_cons_self) fun c => List.mem_cons_of_mem _ (h x c)
  | _ => exact h
theorem wrapN (s : SN × StS) (q : Q2) (f : A2 × (SN × StS) → Rat) : (wrap (funN E k n) (stF E k w) s q).E f =
    (wrap (funK E k n) (stF E k w) (s.1.1, s.2) q).E fun r => f (r.1, (r.2.1, nt q s.1.2), r.2.2) := by
  unfold wrap funN; rw [E_map, E_map, E_run_map]
theorem stepN (st : ∀ q, StepAt E k w n q) (s s' q) (h : RelN E k w n s s') (f : A2 × (S3 × (PSt × Tb)) → Rat) (f' : A2 × (SN × StS) → Rat)
    (hf : ∀ a t t', RelN E k w n t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (wrap (fun3W E k w n) (stI n) s q).E f ≤ (wrap (funN E k n) (stF E k w) s' q).E f' := by
  rw [wrapN]
  refine Rat.le_trans (E_mono_supp (g := fun r => if r.2.1.2.2 = nt q s.1.2.2 then f r else 0) fun r hr => ?_)
    (st q s _ h.1 _ _ (fun a t t' x => ?_) fun _ => h0 _)
  · obtain ⟨u, hu, rfl⟩ := supp_map hr
    exact le_of_eq' (if_pos ((fun3_notes E k w n s.1 q).run _ hu)).symm
  · dsimp only
    split
    · rename_i c
      exact hf _ _ _ ⟨x, fun M hM => nt_sub q h.2 M (c ▸ hM)⟩
    · exact h0 _
noncomputable def coll2 (A : Adv2) : FS Bool := (A.via (funN E k n) (sW0, [])).bind fun r => upH ((finder E k r.2.1.2.2.2 r.1 r.2.2).bind collP)
theorem blocks0 (st : ∀ w q, StepAt E k w n q) (A : Adv2) : win ((pool n).idealGame (univ Y) (prog3 E k n A)) [] ≤
    (draws Lighter.wideN 0 2865).E fun w => KL.winS0 E.sib (cutA (E.xa k.rho)) (keyC k w) 724481 (advW E k.rho (tOf (E.xa k.rho) k.s) n A) +
      ((coll2 E k n A).run (stF E k w) stS0).E fun r => ind r.1 := by
  have l : win ((pool n).idealGame (univ Y) (prog3 E k n A)) [] = (A.run (wrap (fun3 E k n) (stI n)) (({}, {}, []), ({}, []))).E
      fun z => ((liftP (finish E k z.2.1.2.1 z.1 z.2.1.2.2)).run (stI n) z.2.2).E fun a => ind a.1 := by
    unfold win Pool.idealGame prog3
    rw [E_run_map]
    refine (E_run_via ((pool n).ideal (univ Y)) (lazy (univ Y)) _ {} [] fun r => ind r.1).trans ?_
    rw [E_run_bind]
    exact E_run_via (fun3 E k n) (stI n) A ({}, {}, []) ({}, [])
      fun z => ((liftP (finish E k z.2.1.2.1 z.1 z.2.1.2.2)).run (stI n) z.2.2).E fun a => ind a.1
  rw [l, ← eager]
  refine E_mono _ fun w => ?_
  refine Rat.le_trans (run_sim (RelN E k w n) (stepN E k w n (st w)) A _ ((sW0, []), stS0) ⟨rel_init E k w n, fun _ h => nomatch h⟩
    (fun z => ((liftP (finish E k z.2.1.2.1 z.1 z.2.1.2.2)).run (stI n) z.2.2).E fun a => ind a.1)
    (fun z => end1 E k w z.1 z.2.1.1.2.2.2 z.2.2 + end2 E k z.1 z.2.1.1.2.2.2 z.2.1.2 z.2.2.low.tbl)
    (fun o t t' h => end_le E k w n o h.1 _ h.2) fun _ => Rat.add_nonneg (end1_nonneg ..) (end2_nonneg ..)) ?_
  rw [E_add]
  refine add_le_add2 ?_ (le_of_eq' ?_)
  · refine Rat.le_trans (run_sim (st' := wrap (funK E k n) (stF E k w)) (fun s s' => s' = (s.1.1, s.2)) (fun s s' q h f f' hf _ => ?_) A _ (sW0, stS0) rfl _
      (fun z => end1 E k w z.1 z.2.1.2.2.2 z.2.2) (fun _ _ _ h => by rw [h]; exact Rat.le_refl) fun _ => end1_nonneg ..) (le_of_eq' ?_)
    · rw [wrapN, h]; exact E_mono _ fun r => hf _ _ _ rfl
    · exact ((E_run_bind ..).trans (E_run_via (funK E k n) (stF E k w) A sW0 stS0 fun z => end1 E k w z.1 z.2.1.2.2.2 z.2.2)).symm
  · unfold coll2
    rw [E_run_bind]
    simp only [run_upH]
    exact (E_run_via (funN E k n) (stF E k w) A (sW0, []) stS0 fun z => end2 E k z.1 z.2.1.1.2.2.2 z.2.1.2 z.2.2.low.tbl).symm
end E2E.QM.Bq
