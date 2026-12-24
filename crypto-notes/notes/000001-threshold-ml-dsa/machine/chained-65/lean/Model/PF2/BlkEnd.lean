import Model.PF2.BlkColl
import Model.PK.Solution
import Model.LF.LinkB
import Model.Lighter.GaFlat
/-! The end of the games, the draw of the wide integers, and the sum of all steps. -/
namespace E2E.PF2.Bk
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog
open Sig.Assemble (ofInts toq)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT draws keyLaw

theorem tab_getD {α : Type} (n : Nat) (f : Nat → α) (z : α) {i : Nat} (h : i < n) : (tab n f).getD i z = f i := by
  simp [tab, List.getD_eq_getElem?_getD, h]
theorem t_eq (A : Mat) (s : Nat → Int) (e : Nat → Fq) {i : Nat} (hi : i < 6) :
    KL.abar (cutA A) s i + vq ((shiftOf A e).getD · 0) i = polyQ ((moveT A (tOf A s) e).getD · 0) 0 i := by
  rw [show KL.abar (cutA A) s i = abar A (polysQ s) i from (congrFun (LF.abar_cut A s) i).trans (if_pos hi)]
  refine Sig.NP.ext_coeff fun j hj => ?_
  have l : 0 + 256 * i + j < 1536 := by omega
  have a : (0 + 256 * i + j) / 256 = i := by omega
  have b : (0 + 256 * i + j) % 256 = j := by omega
  show (abar A (polysQ s) i).coeff j + (vq ((shiftOf A e).getD · 0) i).coeff j = _
  simp only [vq, hi, if_true, polyQ, Sig.NP.coeff_ofCoeffs _ hj, moveT, shiftOf, tOf, tab_getD _ _ _ l, a, b]
attribute [local irreducible] moveT tOf shiftOf tab
theorem solves {A : Mat} {s : Nat → Int} {e : Nat → Fq} {c : Sig.NP Int} {x : Sol} (h : x.Ok A (moveT A (tOf A s) e) c) (μ : Y) :
    KL.Solves 724481 (cutA A) (fun i => KL.abar (cutA A) s i + vq ((shiftOf A e).getD · 0) i) c
      ⟨μ, fun n => (x.w1 (n / 256) (n % 256)).toNat, x.z, x.e, vq ((shiftOf A e).getD · 0)⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun n hn => ⟨?_, h3 n hn⟩, h2, fun i hi => ?_⟩
  · have := h1 (n / 256) (n % 256)
    show (x.w1 (n / 256) (n % 256)).toNat < 16
    omega
  · have hi : i < 6 := hi
    show KL.mul (cutA A) (polysQ x.z) i - toq c * (KL.abar (cutA A) s i + vq ((shiftOf A e).getD · 0) i) + polysQ x.e i = _
    rw [t_eq A s e hi, show KL.mul (cutA A) (polysQ x.z) i = _ from LF.mul_cut A (polysQ x.z) hi, h4 i hi]
    refine Sig.Assemble.ofInts_congr fun j hj => ?_
    have := h1 i j
    show 523776 * x.w1 i j % 8380417 = (2 * ((261888 : Nat) : Int) * (((x.w1 ((256 * i + j) / 256) ((256 * i + j) % 256)).toNat : Nat) : Int)) % 8380417
    rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega, Int.toNat_of_nonneg this.1]; rfl

variable (E : Env) (k : FKey) (w : Nat → Int) (n : Nat)
noncomputable def endS (r : Lighter.Sol × Lighter.StS) : Rat :=
  KL.finS E.sib (cutA (E.xa k.rho)) (keyC k w) 724481 r.1 r.2.low + ind (decide (Lighter.Coll r.2.low.tbl))
theorem endS_nonneg (r) : 0 ≤ endS E k w r := Rat.add_nonneg (KL.fin_test ..).1 (ind_nonneg _)
theorem verify_asks (key : Key) (M σ : Bytes) : Asks (fun x => x.length ≠ 52) (verifyProg E key M σ) := by
  unfold verifyProg
  split
  · trivial
  · exact asks_bind (asks_mu key M) fun μ => ⟨by simp only [List.length_append, PF.bytesOf_length]; omega, fun _ => trivial⟩
theorem le_add_of {a b c : Rat} (h : a ≤ b) (k : 0 ≤ c) : a ≤ b + c := by grind
theorem end_le (o : Sg) {s s'} (h : Rel E k w n s s') :
    ((liftP (finish E k s.1.2.1 o s.1.2.2)).run (stI n) s.2).E (fun a => ind a.1) ≤
      ((finW E k.rho (tOf (E.xa k.rho) k.s) s'.1.2.2.2 o).run (stF E k w) s'.2).E (endS E k w) := by
  have z : 0 ≤ ((finW E k.rho (tOf (E.xa k.rho) k.s) s'.1.2.2.2 o).run (stF E k w) s'.2).E (endS E k w) := E_nonneg _ (endS_nonneg E k w)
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
      simp only [finW, h.kr.e, he, hw', E_run_map, run_upH, E_run_bind, muProg, PF.E_askH, h.tbl]
      refine E_mono_supp fun r hr => E_mono_supp fun u hu => ?_
      have a := lazy_facts hr
      have b := lazy_facts hu
      unfold endS
      by_cases c : u.1 ∈ s'.2.low.used
      · obtain ⟨e', x1, M, x2, tr, x3, x4⟩ := h.listed _ c
        rw [he] at x1; cases x1
        have t' : tr = r.1 := Option.some.inj ((a.2 _ _ x3).symm.trans a.1)
        have cl : Lighter.Coll u.2 := ⟨_, _, u.1, fun x => hM (by rw [List.append_cancel_left x]; exact x2), b.1, t' ▸ b.2 _ _ (a.2 _ _ x4)⟩
        rw [decide_eq_true cl]
        refine Rat.le_trans (E_le_const (c := 1) _ zero_le_one' fun _ _ => ind_le_one _) ?_
        rw [ind_true, Rat.add_comm]; exact le_add_of Rat.le_refl (KL.fin_test ..).1
      · refine le_add_of ?_ (ind_nonneg _)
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

/-- All results have P. -/
def AllRes {Q A α : Type} (P : α → Prop) : Prog Q A α → Prop
  | .ret x => P x
  | .ask _ c => ∀ a, AllRes P (c a)
  | .coin d c => ∀ b, d.Supp b → AllRes P (c b)
theorem AllRes.run {Q A α σ : Type} {P : α → Prop} {st : Step σ Q A} {T : Prog Q A α} (h : AllRes P T) (s : σ) {r} (hr : (T.run st s).Supp r) : P r.1 := by
  induction T generalizing s with
  | ret x => rw [supp_pure hr]; exact h
  | ask q c ih => obtain ⟨u, _, hu⟩ := supp_bind hr; exact ih _ (h _) _ hu
  | coin d c ih => obtain ⟨u, a, hu⟩ := supp_bind hr; exact ih _ (h _ a) _ hu
theorem allres_bind {Q A α β : Type} {P : β → Prop} {f : α → Prog Q A β} (h : ∀ a, AllRes P (f a)) (T : Prog Q A α) : AllRes P (T.bind f) := by
  induction T with
  | ret x => exact h x
  | ask q c ih => exact ih
  | coin d c ih => exact fun b _ => ih b
theorem allres_fail {Q A α : Type} {P : α → Prop} : AllRes P (Prog.fail : Prog Q A α) := fun b _ => b.elim
theorem supp_zero {α : Type} {x : α} (h : (Dist.zero : Dist α).Supp x) : False := by obtain ⟨_, a, _⟩ := h; cases a
theorem allres_map {Q A α β : Type} {P : β → Prop} {f : α → β} (h : ∀ a, P (f a)) (T : Prog Q A α) : AllRes P (T.map f) :=
  allres_bind (f := fun a => .ret (f a)) h T
theorem allres_ret {Q A α : Type} {P : α → Prop} {x : α} (h : P x) : AllRes P (.ret x : Prog Q A α) := h
theorem allres_coin {Q A α β : Type} {P : α → Prop} {d : Dist β} {c : β → Prog Q A α} (h : ∀ b, AllRes P (c b)) : AllRes P (.coin d c) := fun b _ => h b
theorem allres_ask {Q A α : Type} {P : α → Prop} {q : Q} {c : A → Prog Q A α} (h : ∀ b, AllRes P (c b)) : AllRes P (.ask q c) := h
macro "ends" h:term : tactic => `(tactic| repeat' first | with_reducible exact allres_fail | ((with_reducible refine allres_ret ?_); exact $h) | ((with_reducible refine allres_map (fun _ => ?_) _); exact $h) | (with_reducible refine allres_bind (fun _ => ?_) _) | (with_reducible refine allres_coin fun _ => ?_) | (with_reducible refine allres_ask fun _ => ?_) | split | dsimp only)
theorem fun3_keeps (s : S3) (hs : s.2.1.w.isSome) (q : Q2) : AllRes (fun r : A2 × S3 => r.2.2.1.w.isSome) (fun3 E k n s q) := by
  cases q with
  | kg q =>
    intro r hr
    show r.2.w.isSome
    cases q <;> simp only [FKey.kr] at hr <;> repeat' split at hr
    all_goals first | exact (supp_zero hr).elim | contradiction | (rw [supp_pure hr]; exact hs)
  | _ => simp only [fun3, openP]; ends hs
theorem eager {α : Type} (T : Prog Q2 A2 α) (s : S3 × (PSt × Tb)) (G) :
    (draws Lighter.wideN 0 2865).E (fun w => (T.run (wrap (fun3W E k w n) (stI n)) s).E G) = (T.run (wrap (fun3 E k n) (stI n)) s).E G := by
  refine Lighter.once (PF.draws_mass Lighter.wide_mass _ _) _ _ (fun s q => q = .kg .first ∧ s.1.2.1.w = none) (fun s => s.1.2.1.w.isSome)
    (fun s q h w => by unfold wrap fun3W; rw [if_neg h]) (fun s q h => ⟨fun G => ?_, fun w r hr => ?_⟩) (fun s q h => ⟨fun c => ?_, fun r hr => ?_⟩) T s G
  · obtain ⟨rfl, h⟩ := h
    simp only [wrap, fun3W, fun3, FKey.kr, h, and_self, if_true, Option.isSome_none, Bool.false_eq_true, if_false, run, E_map, E_bind, E_pure]
    rfl
  · obtain ⟨u, hu, rfl⟩ := supp_map hr
    unfold fun3W at hu
    rw [if_pos h] at hu
    rw [supp_pure hu]; rfl
  · rw [c.2] at h; cases h
  · obtain ⟨u, hu, rfl⟩ := supp_map hr
    exact (fun3_keeps E k n s.1 h q).run _ hu
theorem coll_num (qH qM : Nat) : (((qH + 642 * qM + 2) * (qH + 642 * qM + 2) : Nat) : Rat) * (1 / 2 ^ 512) ≤ ((qH : Rat) + 1024 * qM + 4) ^ 2 / 2 ^ 512 := by
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (Nat.mul_le_mul (show qH + 642 * qM + 2 ≤ qH + 1024 * qM + 4 by omega)
    (show qH + 642 * qM + 2 ≤ qH + 1024 * qM + 4 by omega))) Lighter.p512
  refine Rat.le_trans a (le_of_eq' ?_)
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
  rw [Rat.div_def (_ ^ 2), Rat.div_def 1, Rat.one_mul]
  generalize ((2 : Rat) ^ 512)⁻¹ = p
  grind
theorem blocks_of (st : ∀ E k w n q, StepAt E k w n q) : StBlocks := fun E k n A qH qM a b => by
  have L0 : (0 : Rat) ≤ ((qH : Rat) + 1024 * qM + 4) ^ 2 / 2 ^ 512 :=
    Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg Lighter.p512) (coll_num qH qM)
  have l : win ((pool n).idealGame (univ Y) (prog3 E k n A)) [] = (A.run (wrap (fun3 E k n) (stI n)) (({}, {}, []), ({}, []))).E
      fun z => ((liftP (finish E k z.2.1.2.1 z.1 z.2.1.2.2)).run (stI n) z.2.2).E fun a => ind a.1 := by
    unfold win Pool.idealGame prog3
    rw [E_run_map]
    refine (E_run_via ((pool n).ideal (univ Y)) (lazy (univ Y)) _ {} [] fun r => ind r.1).trans ?_
    rw [E_run_bind]
    exact E_run_via (fun3 E k n) (stI n) A ({}, {}, []) ({}, [])
      fun z => ((liftP (finish E k z.2.1.2.1 z.1 z.2.1.2.2)).run (stI n) z.2.2).E fun a => ind a.1
  rw [l, ← eager]
  refine Rat.le_trans (E_mono _ (g := fun w => KL.winS0 E.sib (cutA (E.xa k.rho)) (keyC k w) 724481 (advW E k.rho (tOf (E.xa k.rho) k.s) n A) +
    ((qH : Rat) + 1024 * qM + 4) ^ 2 / 2 ^ 512) fun w => ?_) ?_
  · have r := E_run_via (funK E k n) (stF E k w) A sW0 ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩
      fun z => ((finW E k.rho (tOf (E.xa k.rho) k.s) z.2.1.2.2.2 z.1).run (stF E k w) z.2.2).E (endS E k w)
    have c := Lighter.Layer.Sc.coll_le (sb := E.sib) (A := cutA (E.xa k.rho)) (k := keyC k w) LF.KL_fit (advW_bud E k.rho (tOf (E.xa k.rho) k.s) n a b)
    refine Rat.le_trans (run_sim (Rel E k w n) (fun s s' q h => st E k w n q s s' h) A _ _ (rel_init E k w n)
      (fun z => ((liftP (finish E k z.2.1.2.1 z.1 z.2.1.2.2)).run (stI n) z.2.2).E fun a => ind a.1)
      (fun z => ((finW E k.rho (tOf (E.xa k.rho) k.s) z.2.1.2.2.2 z.1).run (stF E k w) z.2.2).E (endS E k w))
      (fun o t t' h => end_le E k w n o h) fun _ => E_nonneg _ (endS_nonneg E k w)) (Rat.le_trans (le_of_eq' r.symm) ?_)
    have e : ((A.via (funK E k n) sW0).run (stF E k w) ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩).E (fun r =>
        ((finW E k.rho (tOf (E.xa k.rho) k.s) r.1.2.2.2.2 r.1.1).run (stF E k w) r.2).E (endS E k w)) =
        ((advW E k.rho (tOf (E.xa k.rho) k.s) n A).run (stF E k w) ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩).E (endS E k w) :=
      by unfold advW; rw [E_run_bind]
    refine Rat.le_trans (le_of_eq' e) ?_
    unfold endS
    rw [E_add]
    exact Rat.add_le_add_left.2 (Rat.le_trans c (coll_num qH qM))
  · rw [E_add, PF.E_one (PF.draws_mass Lighter.wide_mass _ _)]; exact Rat.le_refl

end E2E.PF2.Bk
