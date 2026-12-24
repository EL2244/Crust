import Model.PM.SingleA
/-! Two signatures with one c̃. -/
namespace E2E.PM.Sg1
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PF2.Bk
open Sig.Encode (sigC IsBytes w1Encode)
attribute [local irreducible] unifT unifNat draws prodF unif keyLaw matLaw xaLaw sisOf sigW1 Sis.Ok

/-- The table shows that σ verifies. -/
def Shows (E : Env) (k : Key) (M σ : Bytes) (τ : Table Bytes Y) : Prop := ∃ w1 tr μ y, sigW1 E k σ = some w1 ∧ look τ k.pk = some tr ∧
  look τ (bytesOf tr ++ M) = some μ ∧ look τ (bytesOf μ ++ w1Encode w1) = some y ∧ sigC σ = hd y
theorem verify_on (E : Env) (k : Key) (M σ : Bytes) (τ : Table Bytes Y) (G G' : Bool × Table Bytes Y → Rat)
    (h : ∀ r, Lighter.Ext τ r.2 → (r.1 = true → Shows E k M σ r.2) → G r ≤ G' r) :
    ((verifyProg E k M σ).run (lazy (univ Y)) τ).E G ≤ ((verifyProg E k M σ).run (lazy (univ Y)) τ).E G' := by
  unfold verifyProg
  cases hw : sigW1 E k σ with
  | none => simp only [run, E_pure]; exact h _ (fun _ _ z => z) nofun
  | some w1 =>
    simp only [E_run_map, E_run_bind, muProg, PF.E_askH]
    refine E_mono_supp fun r hr => E_mono_supp fun u hu => E_mono_supp fun v hv => ?_
    have a := lazy_facts hr
    have b := lazy_facts hu
    have c := lazy_facts hv
    exact h _ (fun _ _ z => c.2 _ _ (b.2 _ _ (a.2 _ _ z))) fun e =>
      ⟨w1, r.1, u.1, v.1, hw, c.2 _ _ (b.2 _ _ a.1), c.2 _ _ b.1, c.1, of_decide_eq_true e⟩
theorem cut_bytes {σ a : Bytes} (h : IsBytes σ) (m : a ∈ cutS σ) : IsBytes a := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
  exact fun b hb => h b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
noncomputable def outS (E : Env) (k : FKey) (o : Sg) : Sis := sisOf E ⟨k.rho, []⟩ ((cutS o.2).getD 0 []) ((cutS o.2).getD 1 []) 0 0
theorem end_one (hA : StAlg) (E : Env) (k : FKey) (t : List Fq) (kr : KSt) (o : Sg) (msgs : List Bytes) (τ : Table Bytes Y) :
    ((finishN single E k kr o msgs).run (lazy (univ Y)) τ).E (fun r => ind r.1) ≤ ind (decide ((outS E k o).Ok sisStd (E.xa k.rho) t)) +
      ((finishN single E k kr o msgs).run (lazy (univ Y)) τ).E fun r => ind (decide (Meets r.2)) := by
  by_cases ok : (outS E k o).Ok sisStd (E.xa k.rho) t
  · rw [decide_eq_true ok, ind_true]
    exact le_add_of (E_le_const _ zero_le_one' fun _ _ => ind_le_one _) (E_nonneg _ fun _ => ind_nonneg _)
  rw [decide_eq_false ok, ind_false, Rat.zero_add]
  have z : ((Prog.ret false : Prog Bytes Y Bool).run (lazy (univ Y)) τ).E (fun r => ind r.1) ≤
      ((Prog.ret false : Prog Bytes Y Bool).run (lazy (univ Y)) τ).E fun r => ind (decide (Meets r.2)) := by
    simp only [run, E_pure, ind_false]; exact ind_nonneg _
  unfold finishN
  split
  case h_2 => exact z
  rename_i e _
  split
  · exact z
  simp only [single]
  split
  case isFalse => exact z
  rename_i c
  obtain ⟨⟨by1, nd, -, -⟩, a, b, cu, ce⟩ := c
  have ba := cut_bytes (a := a) by1 (by simp [cu])
  have bb := cut_bytes (a := b) by1 (by simp [cu])
  have ne : a ≠ b := by rw [cu] at nd; simpa using nd
  simp only [cu, allV, E_run_bind, E_run_map, run, E_pure]
  refine verify_on _ _ _ _ _ _ _ fun r _ h1 => verify_on _ _ _ _ _ _ _ fun u x2 h2 => ?_
  cases e1 : r.1
  · simp only [Bool.false_and, ind_false]; exact ind_nonneg _
  cases e2 : u.1
  · simp only [Bool.false_and, Bool.and_false, ind_false]; exact ind_nonneg _
  obtain ⟨w, tr, μ, y, a1, a2, a3, a4, a5⟩ := h1 e1
  obtain ⟨w', tr', μ', y', b1, b2, b3, b4, b5⟩ := h2 e2
  cases (x2 _ _ a2).symm.trans b2
  cases (x2 _ _ a3).symm.trans b3
  have m : Meets u.2 := ⟨_, _, y, y', fun q => ok (by
    have := (hA E (k.key E e) a b w w' ba bb ne a1 b1).2 (List.append_cancel_left q) ce t
    unfold outS; rw [cu]; exact this), x2 _ _ a4, b4, a5.symm.trans (ce.trans b5)⟩
  rw [decide_eq_true m, ind_true]; exact ind_le_one _

def cR : Bytes ⊕ PQ Ix2 (List FP) → Nat | .inl _ => 1 | _ => 3
theorem real_bud (n : Nat) (κ q) : Budget (fun _ => 1) ((pool n).real (Y := Y) κ q) (cR q) := by
  have l : ∀ l : List Bytes, Budget (fun _ => 1) (askList (Y := Y) l) l.length := fun l => by
    induction l with
    | nil => trivial
    | cons x l ih => exact ⟨Nat.succ_le_succ (Nat.zero_le _), fun _ => bud_map ih _⟩
  cases q with
  | inl x => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | inr q =>
    simp only [Pool.real]; split
    · exact budget_fail _ _
    · cases q with
      | test => trivial
      | _ => exact bud_map (l _) _
theorem liftP_cR {α : Type} {T : Prog Bytes Y α} {n : Nat} (h : Budget (fun _ => 1) T n) : Budget cR (liftP T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask x k ih => simp only [liftP]; exact ⟨h.1, fun a => by cases a with | inl y => exact ih y (h.2 y) | inr _ => exact budget_fail _ _⟩
  | coin d k ih => exact fun x hx => ih x (h x hx)
theorem fun3_cR (E : Env) (k : FKey) (n : Nat) (s : S3) (q : Q2) : Budget cR (fun3 E k n s q) (q.isHash + 101 * q.isMsg) := by
  cases q with
  | hash x => exact bud_map (liftP_cR (askH_bud x)) _
  | kg q => exact fun _ _ => trivial
  | sample f K H xk =>
    simp only [fun3]; split
    · exact budget_fail _ _
    · exact fun _ _ => trivial
  | psi b I M kn ts =>
    simp only [fun3]; split
    · split
      · exact budget_fail _ _
      · rename_i ok
        have l4 := nonces_le (Classical.not_not.1 ok)
        refine bud_ask (a := 3) (n := 98) (Nat.le_refl 3) fun r => ?_
        split
        · refine fun er _ => bud_map (liftP_cR ?_) _
          refine ((PF2.mu_bud ..).bind (m := 96) fun μ => (picks_bud ..).mono ?_).mono (by omega)
          simp only [List.length_zip, List.length_map]; omega
        · exact budget_fail _ _
    · exact budget_fail _ _
  | chalIx b I =>
    simp only [fun3]; split
    · trivial
    · exact budget_fail _ _
  | key b I g =>
    simp only [fun3]; split
    · trivial
    · exact budget_fail _ _
theorem fin_bud (E k kr o msgs) : Budget (fun _ => 1) (finishN single E k kr o msgs) 6 := by
  unfold finishN
  split
  · split
    · trivial
    · simp only [single]
      split
      · rename_i c
        obtain ⟨-, a, b, cu, -⟩ := c
        rw [cu]
        simp only [allV]
        exact (End.one_ok.bud ..).bind (m := 3) fun _ => bud_map ((End.one_ok.bud ..).bind (m := 0) fun _ => bud_map PF2.Bk.b_ret _) _
      · trivial
  · trivial
theorem liftP_real {α : Type} (n : Nat) (κ) (T : Prog Bytes Y α) (τ : Table Bytes Y) (G : α → Rat) :
    (((liftP T).via (pool n).real κ).run (lazy (univ Y)) τ).E (fun r => G r.1.1) = (T.run (lazy (univ Y)) τ).E fun r => G r.1 := by
  induction T generalizing τ with
  | ret x => simp only [liftP, via, run, E_pure]
  | ask x k ih => simp only [liftP, via, Pool.real, Prog.bind, run, E_bind, ih]
  | coin d k ih => simp only [liftP, via, run, E_bind, ih]
theorem via_bind' {Q A Q' A' τ α β σ : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → Prog Q A β) (st : Step σ Q' A')
    (g : (β × τ) × σ → Rat) : ∀ t s, (((T.bind f).via impl t).run st s).E g =
      ((T.via impl t).run st s).E fun r => (((f r.1.1).via impl r.1.2).run st r.2).E g := by
  induction T with
  | ret x => intro t s; simp only [Prog.bind, via, run, E_pure]
  | coin d k ih => intro t s; simp only [Prog.bind, via, run, E_bind]; exact E_congr _ fun b => ih b t s
  | ask q k ih => intro t s; simp only [Prog.bind, via, E_run_bind]; exact E_congr _ fun r => ih _ _ _
noncomputable def solS (E : Env) (k : FKey) (n : Nat) (A : Adv2) : Dist Sis :=
  ((pool n).realGame ((A.via (fun3 E k n) ({}, {}, [])).map fun r => outS E k r.1)).out sysH
theorem num_one (qH qM : Nat) : (((qH + 101 * qM + 6) * (qH + 101 * qM + 6) : Nat) : Rat) * (1 / 2 ^ 384) = ((qH : Rat) + 101 * qM + 6) ^ 2 / 2 ^ 384 := by
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
  rw [Rat.div_def (_ ^ 2), Rat.div_def 1, Rat.one_mul]
  generalize ((2 : Rat) ^ 384)⁻¹ = p
  grind
theorem loss0 (qH qM : Nat) : (0 : Rat) ≤ ((qH : Rat) + 101 * qM + 6) ^ 2 / 2 ^ 384 := num_one qH qM ▸ Rat.mul_nonneg Rat.natCast_nonneg p384
theorem one_le (hA : StAlg) (E : Env) (k : FKey) (t : List Fq) {n qH qM : Nat} {A : Adv2} (a : Budget Q2.isHash A qH) (b : Budget Q2.isMsg A qM) :
    win ((pool n).realGame (prog3N single E k n A)) [] ≤
      (solS E k n A).Pr (fun x => decide (x.Ok sisStd (E.xa k.rho) t)) + ((qH : Rat) + 101 * qM + 6) ^ 2 / 2 ^ 384 := by
  unfold solS
  rw [PK.out_sysH]
  simp only [win, Pool.realGame, run, E_bind, E_run_map]
  refine AG.plus_const _ (loss0 qH qM) fun κ => ?_
  have c := meets_le ((Budget.via (real_bud n) (Budget.via (fun3_cR E k n) (a.add (b.scale 101)) ({}, {}, [])) κ).bind
    fun r => fin_bud E k r.1.2.2.1 r.1.1 r.1.2.2.2)
  rw [num_one, E_run_bind] at c
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 c)
  unfold prog3N Prog.map
  rw [via_bind', via_bind', ← E_add]
  refine E_mono _ fun r => ?_
  rw [liftP_real n _ _ _ ind]
  simp only [via, run, E_pure]
  exact end_one hA ..
theorem env_plant (G : Env → FKey → Rat) :
    (envLaw.E fun E => fkey.E fun k => G E k) = matLaw.E fun M => envLaw.E fun E => fkey.E fun k => G (E.plant k.rho M) k := by
  have e : ∀ k, envLaw.E (fun E => G E k) = matLaw.E fun M => envLaw.E fun E => G (E.plant k.rho M) k := fun k => by
    simp only [envLaw, E_bind, E_map]
    exact PK.plant k.rho fun xa => (unifT Sb).E fun sb => G ⟨xa, sb⟩ k
  rw [E_comm, E_congr _ e, E_comm]
  exact E_congr _ fun M => E_comm ..
theorem flat_mass : flatT.mass = 1 := by
  unfold flatT; rw [PF.mass_map]; exact PF.draws_mass (PF.unifNat_mass (by decide)) _ _
end E2E.PM.Sg1
namespace E2E.PM
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 Sg1
attribute [local irreducible] unifT unifNat draws prodF unif keyLaw matLaw xaLaw envLaw fkey flatT Sis.Ok win
theorem stSingle : StSingle := fun hA n Q qH qM T hb => by
  have z := loss0 qH qM
  rw [lsum_eq_length_mul_unif, List.length_range]
  refine Rat.mul_le_mul_of_nonneg_left ?_ Rat.natCast_nonneg
  have e : succSIS sisStd (sisOne n Q T) = (unif (List.range Q)).E fun j => matLaw.E fun M => flatT.E fun t => envLaw.E fun E => fkey.E fun k =>
      (solS (E.plant k.rho M) k n (T j (E.plant k.rho M))).Pr fun x => decide (x.Ok sisStd M t) := by
    unfold succSIS
    rw [E_comm (unif (List.range Q))]
    refine E_congr _ fun M => ?_
    rw [E_comm (unif (List.range Q))]
    refine E_congr _ fun t => ?_
    unfold sisOne Dist.Pr
    rw [E_bind]
    refine E_congr _ fun j => ?_
    rw [E_bind]
    refine E_congr _ fun E => ?_
    rw [E_bind]
    rfl
  rw [e]
  refine AG.plus_const _ z fun j => ?_
  unfold succ3
  rw [env_plant fun E k => if k.pass then win ((pool n).realGame (prog3N single E k n (T j E))) [] else 0]
  refine AG.plus_const _ z fun M => ?_
  rw [← PF.E_one flat_mass (envLaw.E _)]
  refine AG.plus_const _ z fun t => AG.plus_const _ z fun E => AG.plus_const _ z fun k => ?_
  split
  · have h := one_le hA (E.plant k.rho M) k t (n := n) (hb j (E.plant k.rho M)).1 (hb j _).2
    rwa [show (E.plant k.rho M).xa k.rho = M from if_pos rfl] at h
  · exact Rat.add_nonneg (E_nonneg _ fun _ => ind_nonneg _) z
end E2E.PM
