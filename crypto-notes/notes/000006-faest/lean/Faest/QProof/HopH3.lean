import Faest.QProof.HopH3D
import Faest.QProof.FinDefs
import Faest.QProof.Run
import Faest.QProof.QCount
import Faest.Proof.Correct
/-! The `H₃` step. -/
namespace Faest.H3
open Ctx Prog
variable {C : Ctx}

theorem am_grind (ch2 a fuel ctr) : AtMost (S := C.O) (hasTag .H3) (C.grind ch2 a fuel ctr) 0 := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ n ih =>
    unfold grind
    refine AtMost.bind0 ((atMost_hash ..).mono (by simp [tg])) fun _ => ?_
    split
    · trivial
    · exact ih _

theorem am_signRest (k pk mu x) : AtMost (S := C.O) (hasTag .H3) (C.signRest k pk mu x) 0 := by
  unfold signRest
  simp only [bind_eq, pure_eq]
  refine AtMost.bind0 ((atMost_hash ..).mono (by simp [tg])) fun _ =>
    AtMost.bind0 ((atMost_uhash ..).mono (by simp [tg])) fun _ =>
    AtMost.bind0 ((atMost_hashComs ..).mono (by simp [tg])) fun _ =>
    AtMost.bind0 ((atMost_mapList (n := 0) fun _ _ => ?_).mono (by simp)) fun _ =>
    AtMost.bind0 ((atMost_hash ..).mono (by simp [tg])) fun _ =>
    AtMost.bind0 ((atMost_hash ..).mono (by simp [tg])) fun _ =>
    AtMost.bind0 (am_grind ..) fun _ => ?_
  · exact AtMost.bind0 ((atMost_hash ..).mono (by simp [tg])) fun _ =>
      ((atMost_hash ..).mono (by simp [tg])).map _
  · split <;> trivial

theorem nc_hash (t i n) : NoCoin (C.hash t i n) := fun _ => trivial
theorem nc_signRest (k pk mu x) : NoCoin (C.signRest k pk mu x) := by
  unfold signRest
  simp only [bind_eq, pure_eq]
  refine (nc_hash _ _ _).bind fun _ => NoCoin.bind ?_ fun _ => NoCoin.bind ?_ fun _ =>
    (noCoin_mapList (fun _ => ?_) _).bind fun _ => (nc_hash _ _ _).bind fun _ => (nc_hash _ _ _).bind fun _ =>
    (noCoin_grind ..).bind fun _ => ?_
  · unfold uhash; split
    · trivial
    · exact nc_hash _ _ _
  · exact (noCoin_mapList (fun _ => nc_hash _ _ _) _).bind fun _ => nc_hash _ _ _
  · exact (nc_hash _ _ _).bind fun _ => (nc_hash _ _ _).bind fun _ => trivial
  · split <;> trivial

theorem off_tag {H G : Fn C.P.M} (h : Off3 H G) (q : Query) (e : hasTag .H3 q = false) : H q = G q :=
  h q (by simpa [hasTag] using e)

variable (k : C.Key) (pk : PK C.P)
def base (H : Fn C.P.M) : Base C :=
  ⟨fun msg => (H ⟨.H20, C.z0 pk msg⟩).setWidth _, fun mu t => val H (C.signRest k pk mu t)⟩
variable {α : Type} {d : Nat}
noncomputable def KK (d : Nat) (fin : α → C.View → Prog C.O Bool) (strict : Bool) (H : Fn C.P.M) (a : α) (s : C.Log)
    (ψ : QState d) : Rat :=
  ((fin a (s.map (·.2))).bind fun ok => .pure (ok && (!strict || C.noClash s))).ev H b2r * qnorm ψ

theorem KK_qf (fin : α → C.View → Prog C.O Bool) (strict H a s) : QF (KK d fin strict H a s) :=
  QF.mul (ev_nonneg _ _ fun b => (b2r_range b).1) (ev_le _ _ fun b => (b2r_range b).2)
theorem base3 (H G : Fn C.P.M) (h : Off3 H G) : base k pk H = base k pk G := by
  simp only [base]
  congr 1
  · funext msg; rw [h _ (by simp)]
  · funext mu t
    have := ev_agree (am_signRest k pk mu t) (off_tag h) fun a => ind (a = val G (C.signRest k pk mu t))
    rw [ev_noCoin (nc_signRest _ _ _ _), ev_noCoin (nc_signRest _ _ _ _), ind_true rfl] at this
    exact Classical.byContradiction fun n => by rw [ind_false n] at this; exact absurd this (by decide)

theorem set0 (hC : C.OK) {fin : α → C.View → Prog C.O Bool} (h3 : NoH3 fin) (hs : SetFin fin) {L : List Query}
    (hL : Covers L (C.P.nx + 4 * C.P.lam)) : Set0 pk.x k L (base k pk) (KK d fin true) (KK d fin false) where
  hM := by have := hC.params.lam_ge; unfold Params.M; omega
  hL μ ρ := hL _ (by simp only [p3, zH3_length]; split <;> omega)
  fr H G h := ⟨base3 k pk H G h, by
    funext a s ψ
    simp only [KK, ev_bind]
    rw [ev_agree (h3 a _) fun q e => h q (by simpa using e)]; rfl⟩
  qf := KK_qf fin true
  ok H := qf_ok (KK_qf fin false H)
  le H a s ψ := by
    refine Rat.mul_le_mul_of_nonneg_right ?_ (qn_nonneg ψ)
    simp only [ev_bind, ev_pure]
    refine ev_mono _ _ fun ok => ?_
    cases ok <;> cases C.noClash s <;> simp [b2r] <;> decide
  clash H a s ψ h := by simp [KK, ev_bind, h, b2r]
  set H a s s' ψ e := by
    unfold KK
    rw [hs a (s.map (·.2)) (s'.map (·.2)) fun y => by simp only [List.mem_map, e]]; rfl

theorem run_sim {X : Type} [Enum X] {H : Fn C.P.M} {getT : C.Mu → Prog C.O (Tv C)} {t : X → C.Mu → Tv C}
    (h : ∀ mu f, (getT mu).ev H f = avg fun x => f (t x mu)) (p : QProg C.WSig C.P.M d α) (s ψ)
    (K : α × C.Log → QState d → Rat) :
    (p.simulate (C.logOracles getT k pk) (fun _ _ => none) s).runK H ψ K =
      V H (sgT (base k pk H) t) p s ψ fun a s => K (a, s) := by
  induction p generalizing s ψ with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i s ψ
  | query q k ih =>
    simp only [QProg.simulate, runK_bind, runK_ofProg, ih, V]
    cases q with
    | ro x => rfl
    | sign msg =>
      simp only [logOracles, ev_bind, ev_hash, h, ev_pure, ev_noCoin (nc_signRest _ _ _ _)]
      rfl
  | gate U _ k ih => exact ih s _
  | measure b k ih => simp only [QProg.simulate, QProg.runK, ih, V]
  | qquery x put hk k ih => exact ih s _

theorem run_log {X : Type} [Enum X] {H : Fn C.P.M} {getT : C.Mu → Prog C.O (Tv C)} {t : X → C.Mu → Tv C}
    (h : ∀ mu f, (getT mu).ev H f = avg fun x => f (t x mu)) (strict) (B : QProg C.WSig C.P.M d α) (fin) :
    (C.logGame getT strict k pk B fin).run H (qinit d) b2r =
      V H (sgT (base k pk H) t) B [] (qinit d) (KK d fin strict H) := by
  unfold logGame QProg.run
  rw [runK_bind, run_sim k pk h]
  congr 1
  funext a s ψ
  rw [runK_ofProg, ev_mul_right]; rfl

theorem prob_G0 {X : Type} [Enum X] (ρf : X → C.Key) {rho : Prog C.O C.Key} (hr : ∀ H f, rho.ev H f = avg fun x => f (ρf x))
    {B : QProg C.WSig C.P.M d α} {fin L} (w : (C.G0c rho k pk B fin).Within L) :
    probQROM (C.G0c rho k pk B fin) =
      E0 L fun H => V H (sgT (base k pk H) fun y μ => h3 pk.x k H μ (ρf y)) B [] (qinit d) (KK d fin true H) := by
  rw [probQROM_eq w]
  exact Es_congr fun H => run_log k pk (fun mu f => by rw [realT, ev_bind, hr]; rfl) true B fin

theorem prob_G1 {B : QProg C.WSig C.P.M d α} {fin L} (w : (C.G1 k pk B fin).Within L) :
    probQROM (C.G1 k pk B fin) =
      E0 L fun H => V H (sgT (base k pk H) fun (t : Tv C) _ => t) B [] (qinit d) (KK d fin false H) := by
  rw [probQROM_eq w]
  exact Es_congr fun H => run_log k pk (fun mu f => ev_bits ..) false B fin

theorem KK_bit (H : Fn C.P.M) : KK d (C.finBit pk) false H = Kb := by
  funext b s ψ; cases b <;> rfl

theorem sign_of {B : QProg C.WSig C.P.M d α} {n} (h : B.AtMost WQ.isSign (fun _ => false) n) (msg) :
    B.AtMost (WQ.isSignOf msg) (fun _ => false) n := by
  induction B generalizing n with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih =>
    rw [QProg.atMost_query] at h ⊢
    cases q with
    | ro x => exact ⟨nofun, fun r => ih r (h.2 r)⟩
    | sign m =>
      refine ⟨fun _ => h.1 rfl, fun r => (ih r (h.2 r)).mono ?_⟩
      simp only [WQ.isSign, ite_true]; split <;> omega
  | gate U _ k ih => exact ih h
  | measure b k ih => exact fun r => ih r (h r)
  | qquery x put hk k ih => exact (ite_eq_right (by simp)).mpr (ih ((ite_eq_right (by simp)).mp h))

theorem fin_arith {a A e r : Rat} (h : a * a * A * e ≤ a * a * A * (r * r)) :
    2 * 2 * (a * (e * (a * A))) ≤ 2 * a * r * (2 * a * r) * A := by grind

theorem lsum_avg (n : Nat) (f : Nat → Rat) (_h : ∀ i, 0 ≤ f i) :
    lsum (List.range n) f ≤ n * avg fun i : Fin (n - 1 + 1) => f i.val := by
  cases n with
  | zero => simp
  | succ n =>
    have e : lsum (List.range (n + 1)) f = lsum (List.finRange (n + 1)) fun i => f i.val := by
      rw [← lsum_map (List.finRange (n + 1)) (fun i => i.val) f]
      congr 1
      exact List.ext_getElem (by simp) fun i _ _ => by simp
    have p : (0 : Rat) < (n + 1 : Nat) := Rat.natCast_pos.2 (Nat.succ_pos n)
    show _ ≤ ((n + 1 : Nat) : Rat) * (lsum (List.finRange (n + 1)) (fun i => f i.val) / card (Fin (n + 1)))
    rw [e, card_fin, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt p)]; exact Rat.le_refl

end Faest.H3

namespace Faest
open Prog Ctx H3
variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {α : Type} {rt : Rat → Rat}
  {B : QProg C.WSig C.P.M d α} {fin : α → C.View → Prog C.O Bool}

theorem hop_h3 (hC : C.OK) (hB : C.QBnd B q qs) (hrt : IsRoot rt) {qrep : Nat}
    (hq : ∀ msg, B.AtMost (WQ.isSignOf msg) (fun _ => false) qrep) (h3 : NoH3 fin) (hs : SetFin fin) (k pk) :
    Tri (probQROM (C.G0c (bits _) k pk B fin)) (probQROM (C.G1 k pk (C.memo (bits _) B) fin))
      (2 * q .H3 * rt (qrep / 2 ^ C.P.lam))
      (probQROM (C.G1 k pk (.unif (q .H3 - 1) fun i => C.pick (· == k) (C.memo (bits _) B) i) (C.finBit pk))) := by
  obtain ⟨N, hN⟩ := exists_within
    (C.G1 k pk (.unif (q .H3 - 1) fun i => C.pick (· == k) (C.memo (bits _) B) i) (C.finBit pk))
  obtain ⟨L, _, hL, w0, w1⟩ := exists_list (C.G0c (bits _) k pk B fin) (C.G1 k pk (C.memo (bits _) B) fin)
    (max N (C.P.nx + 4 * C.P.lam))
  have c := core_rand (set0 (d := d) k pk hC h3 hs (hL.mono (Nat.le_max_right ..))) B (hB.1 .H3) hq (qinit d)
  rw [prob_G0 k pk (fun y : C.Key => y) (fun H f => ev_bits ..) w0, prob_G1 k pk w1,
    prob_G1 k pk (hN L (hL.mono (Nat.le_max_left ..)))]
  simp only [KK_bit, V, V_memo rho_bits, V_memo_pick rho_bits]
  refine c.scale ?_
  have l := lsum_avg (q .H3) (fun i => E0 L fun G => V G (fresh (fun y : C.Key => y) (base k pk G))
    (C.pick (· == k) B i) ([], []) (qinit d) Kb) fun i => Es_nonneg fun _ => (V_range (sgM_ok _ (sgT_ok _ _)) Kb_ok ..).1
  have a0 : 0 ≤ avg fun i : Fin (q .H3 - 1 + 1) => E0 L fun G => V G (fresh (fun y : C.Key => y) (base k pk G))
    (C.pick (· == k) B i) ([], []) (qinit d) Kb :=
      avg_nonneg fun i => Es_nonneg fun _ => (V_range (sgM_ok _ (sgT_ok _ _)) Kb_ok ..).1
  unfold E0 at l a0 ⊢
  rw [Es_avg]
  have h0 := dnn qrep C.P.lam
  have r := (hrt _ h0).2
  have n0 := Rat.natCast_nonneg (a := q .H3)
  have s1 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left l h0) n0
  have s2 := Rat.mul_le_mul_of_nonneg_left r (Rat.mul_nonneg (Rat.mul_nonneg n0 n0) a0)
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left s1 (sq_pos 2)) ?_
  exact fin_arith s2

theorem hop_h3_det (hC : C.OK) (hB : C.QBnd B q qs) (hrt : IsRoot rt) (h3 : NoH3 fin) (hs : SetFin fin) (ρ k pk)
    (a0 : α) :
    Tri (probQROM (C.G0c (.pure ρ) k pk B fin))
      (probQROM (C.G1 k pk ((C.punct (· == k) (C.memo (.pure 0) B)).bind fun r => .pure (r.getD a0)) fin))
      (rt (q .H3))
      (probQROM (C.G1 k pk ((C.punct (· == k) (C.memo (.pure 0) B)).bind fun r => .pure r.isNone) (C.finBit pk))) := by
  obtain ⟨N, hN⟩ := exists_within
    (C.G1 k pk ((C.punct (· == k) (C.memo (.pure 0) B)).bind fun r => .pure r.isNone) (C.finBit pk))
  obtain ⟨L, _, hL, w0, w1⟩ := exists_list (C.G0c (.pure ρ) k pk B fin)
    (C.G1 k pk ((C.punct (· == k) (C.memo (.pure 0) B)).bind fun r => .pure (r.getD a0)) fin) (max N (C.P.nx + 4 * C.P.lam))
  have c := core_det (set0 (d := d) k pk hC h3 hs (hL.mono (Nat.le_max_right ..))) B ρ a0 (hB.1 .H3) (sign_of hB.2) (qinit d)
  rw [prob_G0 k pk (fun _ : Unit => ρ) (fun H f => (avg_const _).symm) w0, prob_G1 k pk w1,
    prob_G1 k pk (hN L (hL.mono (Nat.le_max_left ..)))]
  simp only [KK_bit, V_bind, V, V_memo_punct rho_zero]
  refine c.scale ?_
  have a0 : 0 ≤ E0 L fun G => V G (fresh (fun _ : Unit => 0) (base k pk G)) (C.punct (· == k) B) ([], []) (qinit d) Kf :=
    Es_nonneg fun _ => (V_range (sgM_ok _ (sgT_ok _ _)) Kf_ok ..).1
  have := Rat.mul_le_mul_of_nonneg_right (hrt _ (Rat.natCast_nonneg (a := q .H3))).2 a0
  rw [Rat.one_mul, Rat.one_mul]; exact this

theorem hop_h3_secret (hC : C.OK) (hB : C.QBnd B q qs) (hrt : IsRoot rt) (h3 : NoH3 fin) (hs : SetFin fin) (k pk) :
    Tri (avg fun ρ : C.Key => probQROM (C.G0c (.pure ρ) k pk B fin))
      (probQROM (C.G1 k pk (C.memo (.pure 0) B) fin)) (2 * q .H3 * rt (1 / 2 ^ C.P.lam)) 1 := by
  obtain ⟨N, hN⟩ := exists_bound (P := fun (ρ : C.Key) N => ∀ L, Covers L N → (C.G0c (.pure ρ) k pk B fin).Within L)
    fun ρ => let ⟨N, h⟩ := exists_within (C.G0c (.pure ρ) k pk B fin); ⟨N, fun _ e L c => h L (c.mono e)⟩
  obtain ⟨L, _, hL, _, w1⟩ := exists_list (C.G1 k pk (C.memo (.pure 0) B) fin) (C.G1 k pk (C.memo (.pure 0) B) fin)
    (max N (C.P.nx + 4 * C.P.lam))
  have c := core_secret (set0 (d := d) k pk hC h3 hs (hL.mono (Nat.le_max_right ..))) B (hB.1 .H3) (sign_of hB.2)
  rw [avg_congr fun ρ => prob_G0 k pk (fun _ : Unit => ρ) (fun H f => (avg_const _).symm)
    (hN N (Nat.le_refl _) ρ L (hL.mono (Nat.le_max_left ..))), prob_G1 k pk w1]
  simp only [V_memo rho_zero]
  refine c.scale ?_
  have h0 := dnn 1 C.P.lam
  rw [show ((1 : Nat) : Rat) = 1 from rfl] at h0 ⊢
  have := Rat.mul_le_mul_of_nonneg_left (hrt _ h0).2 (sq_pos (2 * (q .H3 : Rat)))
  generalize rt (1 / 2 ^ C.P.lam) = r at *
  generalize (1 / 2 ^ C.P.lam : Rat) = e at *
  clear c
  grind

end Faest
