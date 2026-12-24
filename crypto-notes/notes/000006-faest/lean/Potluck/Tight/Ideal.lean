import Potluck.Tight.Pairs
import Potluck.Tight.Silent
import Potluck.Tight.IdealHiding
/-! With ideal trees, the decoy is not found. -/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
open Single (openingOf lastOf)
variable {C : Ctx} {d : Nat} {α : Type}

namespace Ideal
open Quantum.Sim (ev_congr' lift_back lift_vecs qlift_back run_first ev_label)
variable {β : Type} (H : Fn C.P.M)

def setDecoy (c : Card C) (a : Vector C.K 7) : Card C := { c with decoy := c.decoy.map fun _ => a }
def plain (c : Card C) : Card C := setDecoy c c.ses.a

theorem plain_has (c : Card C) (b q) : (plain c).has b q = c.has false q := by
  obtain ⟨s, f, _ | a⟩ := c <;> cases b <;> rfl

theorem plain_set (c : Card C) (a) : plain (setDecoy c a) = plain c := by obtain ⟨s, f, _ | a⟩ := c <;> rfl

theorem pending_plain (cs : List (Card C)) (u b q) :
    (pending C (cs.map plain) u).any (·.has b q) = (pending C cs u).any (·.has false q) := by
  simp [pending, List.zipIdx_map, List.any_filter, List.any_map, Function.comp_def, plain_has]

/-- The routing that ignores decoys. -/
def blind (od : Bool) (cs : List (Card C)) : Route := fun u c q =>
  let t := (pending C cs u).any (·.has false q)
  prefixed t (t && !od && c) q

theorem divert_blind (od) {cs : List (Card C)} {q} (h : ¬ cs.any (·.has true q) = true) (u c) :
    divert C od (pending C cs u) c q = blind od (cs.map plain) u c q := by
  have : (pending C cs u).any (·.has true q) = false := Bool.eq_false_iff.2 fun k => h <| by
    obtain ⟨c, hc, k⟩ := List.any_eq_true.1 k
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    exact List.any_eq_true.2 ⟨_, List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hx).1, k⟩
  cases od <;> simp only [divert, blind, pending_plain, Bool.not_false, Bool.not_true, this] <;>
    cases (pending C cs u).any (·.has false q) <;> rfl

noncomputable def value (A : C.QPreForger) (pk : PK C.P) (cs : List (Card C)) (rt : Route) : Rat :=
  if clash C (cs.map (·.ses.pub)) then 0
  else V H pk (cs.map (·.ses)) rt (A.run pk) { prog := cs.flatMap (·.first) } (applyGate reflect (qinit _))

theorem acc_runOn (od) (A : C.QPreForger) (pk cs) :
    acc (runOn C od A pk cs) H = value H A pk (cs.map plain) fun u => divert C od (pending C cs u) := by
  have e (rt) : value H A pk (cs.map plain) rt = value H A pk cs rt := by
    simp only [value, List.map_map, List.flatMap_map]; rfl
  rw [e, runOn, value, watch_eq]; split
  · exact Rat.zero_mul _
  · rfl

theorem acc_plain (A : C.QPreForger) (pk) (cs : List (Card C)) :
    acc (runOn C false A pk (cs.map plain)) H = value H A pk (cs.map plain) (blind false (cs.map plain)) := by
  rw [acc_runOn, List.map_map, show plain ∘ plain = plain (C := C) from funext fun c => plain_set c _]
  congr 1; funext u c q
  simp only [divert, blind, pending_plain]; cases (pending C cs u).any (·.has false q) <;> rfl

theorem value_idle (A : C.QPreForger) (pk cs) : value H A pk cs (blind true cs) = 0 := by
  unfold value; split
  · rfl
  refine V_idle _ _ _ (fun u q => by simp [blind]) _ _ (funext fun v => ?_)
  simp [half, reflect_join, qinit_join]; grind

theorem near_blind (od) {A : C.QPreForger} {q pk} (hA : (A.run pk).AtMost (Ctx.PreQ.isRO .H23) (·.tag = .H23) q) {Ω : Prog C.O (List (Card C))} {cs0}
    (hΩ : All (fun cs => cs.map plain = cs0) Ω) {ε} (h0 : 0 ≤ ε)
    (rare : ¬ clash C (cs0.map (·.ses.pub)) = true → ∀ x, Ω.ev H (fun cs => ind (cs.any (·.has true x) = true)) ≤ ε) :
    Near (Ω.ev H fun cs => acc (runOn C od A pk cs) H) (value H A pk cs0 (blind od cs0)) (2 * q + 1) ε := by
  classical
  let rt (cs : List (Card C)) : Route := if cs.map plain = cs0 then fun u => divert C od (pending C cs u) else blind od cs0
  rw [ev_congr_on hΩ (g := fun cs => value H A pk cs0 (rt cs)) fun cs e => by simp only [rt, acc_runOn, e, ite_true]]
  unfold value; split
  · rw [ev_const]; exact ⟨.refl Rat.le_refl h0, .refl Rat.le_refl h0⟩
  refine (hides H pk _ Ω h0 (fun cs x h u c => ?_) (fun cs x h => ?_) (rare ‹_›) hA _ _).mono ?_
  · simp only [rt]; split
    · rename_i e; rw [← e]; exact divert_blind od h u c
    · rfl
  · obtain ⟨⟨s, f, _ | a⟩, -, h⟩ := List.any_eq_true.1 h
    · cases h
    · exact block_tag h
  · have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (reflect_short _) (qnorm_init_le (A.d + A.d))) h0
    rwa [Rat.mul_one] at this

/-! ### The offset can be drawn last -/

/-- A card, its first challenge and the sum of its two last challenges. -/
abbrev Base (C : Ctx) := Card C × C.Ans × C.Chal

def redraw (b : Base C) : Prog C.O (Card C) :=
  (bits _).bind fun x => .pure (setDecoy b.1 (decoyOf C b.2.2 (silent C b.2.1 b.2.2 x) b.1.ses.a))

noncomputable def risk (b : Base C) : Rat := ind (far C b.2.2 = false)

/-- `q` begins with the second challenge of the card. -/
def Names (b : Base C) (q : Query) : Prop := ∃ a, block C b.1.ses.pub.ch2 a q = true

theorem inv_pow_nonneg (n : Nat) : (0 : Rat) ≤ 1 / 2 ^ n := Rat.le_of_lt (one_div_pos (Rat.pow_pos (by decide)))

theorem redraw_rare (G : Good C) (b : Base C) (q) : (redraw b).ev H (fun c => ind (c.has true q = true)) ≤
    ind (Names b q) * (1 / 2 ^ (2 * C.P.lam)) + risk b := by
  have z := Rat.mul_nonneg (ind_nonneg (Names b q)) (inv_pow_nonneg (2 * C.P.lam))
  unfold risk
  cases hf : far C b.2.2
  · rw [ind_true (p := false = false) rfl]; exact Rat.le_trans (ev_le _ _ fun _ => ind_le_one _) (by grind)
  rw [ind_false (p := true = false) nofun, Rat.add_zero]
  have has : ∀ a, (setDecoy b.1 a).has true q = true → block C b.1.ses.pub.ch2 a q = true := fun a h => by
    obtain ⟨⟨s, f, _ | _⟩, _⟩ := b
    · cases h
    · exact h
  simp only [redraw, ev_bind, ev_bits, ev_pure]
  by_cases h : Names b q
  · obtain ⟨a0, ha⟩ := h
    rw [ind_true (p := Names b q) ⟨a0, ha⟩, Rat.one_mul]
    exact Rat.le_trans (avg_mono fun x => ind_mono fun h => (block_inj (has _ h) ha).2) (decoy_rare G b.2.1 hf b.1.ses.a a0)
  · exact avg_le fun x => by rw [ind_false fun k => h ⟨_, has _ k⟩]; exact z

theorem list_rare (G : Good C) (bs : List (Base C)) (q) :
    (mapList redraw bs).ev H (fun cs => ind (cs.any (·.has true q) = true)) ≤
      lsum bs fun b => ind (Names b q) * (1 / 2 ^ (2 * C.P.lam)) + risk b := by
  induction bs with
  | nil => simp only [mapList, ev_pure]; rw [ind_false (by simp)]; exact Rat.le_refl
  | cons b bs ih =>
    simp only [mapList, ev_bind, ev_pure, List.any_cons, Bool.or_eq_true, lsum_cons]
    refine Rat.le_trans (ev_mono _ _ fun _ => ev_mono _ _ fun _ => ind_or_le _ _) ?_
    simp only [ev_add, ev_const]
    exact Rat.le_trans (Rat.add_le_add_right.2 (redraw_rare H G b q)) (Rat.add_le_add_left.2 ih)

theorem names_once {bs : List (Base C)} (h : (bs.map (·.1.ses.pub.ch2)).Nodup) (q) : lsum bs (fun b => ind (Names b q)) ≤ 1 := by
  induction bs with
  | nil => exact (by decide : (0 : Rat) ≤ 1)
  | cons b bs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [lsum_cons]
    by_cases e : Names b q
    · obtain ⟨a, e⟩ := e
      rw [lsum_congr fun c hc => ind_false fun ⟨_, k⟩ => h.1 (List.mem_map.2 ⟨c, hc, (block_inj k e).1⟩), lsum_zero, Rat.add_zero]
      exact ind_le_one _
    · rw [ind_false e, Rat.zero_add]; exact ih h.2

theorem apart_rare (G : Good C) (bs : List (Base C)) (h : ¬ clash C (((bs.map (·.1)).map plain).map (·.ses.pub)) = true) (q) :
    (mapList redraw bs).ev H (fun cs => ind (cs.any (·.has true q) = true)) ≤ 1 / 2 ^ (2 * C.P.lam) + lsum bs risk := by
  refine Rat.le_trans (list_rare H G bs q) ?_
  rw [lsum_add, lsum_mul_right]
  have := Rat.mul_le_mul_of_nonneg_right (names_once (bs := bs) (by
    simp only [clash, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.map_map] at h
    exact h.2) q) (inv_pow_nonneg (2 * C.P.lam))
  rw [Rat.one_mul] at this
  exact Rat.add_le_add_right.2 this

theorem list_plain (bs : List (Base C)) : All (fun cs => cs.map plain = (bs.map (·.1)).map plain) (mapList redraw bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [mapList, redraw]; simp only [all_bind, all_pure]
    exact all_of_forall (fun x => ih.mono fun cs e => by simp only [List.map_cons, plain_set, e]) _

def base (w : Bool) (l : Nat) (k : C.Key) (pk : PK C.P) : Prog C.O (Base C) :=
  (bits C.P.M).bind fun ch1 => (bits l).bind fun coin => (C.sampleUntil (2 ^ 32)).bind fun ans => (partner C ans).bind fun δ' =>
    (if coin = 0 then (chosen C k pk ch1 ans id id).lift C.treeIdeal
      else (early C ch1 (C.freshPresig k pk)).bind fun r => .pure ⟨session C w r.1, r.2, none⟩).bind fun c =>
    .pure (c, ch1, openingOf C ans ^^^ δ')

theorem ro_back (q) : (treeRO C q).lift C.treeIdeal = ask (S := C.O) q := rfl

theorem partner_lift {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (ans) : (partner C ans).lift g = partner C ans := by
  unfold partner; generalize 2 ^ 32 = n; split
  · induction n with
    | zero => rfl
    | succ n ih => simp only [second, lift_bind, lift_bits, apply_ite (Prog.lift g), ih, lift_pure]
  · rfl

theorem ev_offset (lbl δ ξ) (f : C.TreeOut → Rat) :
    Prog.ev (α := C.TreeOut) H (C.treeIdeal (.tree lbl δ)) (fun o => f (addOffset C ξ o)) =
      Prog.ev (α := C.TreeOut) H (C.treeIdeal (.tree lbl δ)) f := by
  simp only [Ctx.treeIdeal, bind_eq, pure_eq, ev_bind, ev_pure]
  refine ev_congr' fun iv => ev_congr' fun nodes => ev_congr' fun uhi => ev_congr' fun coms => ?_
  rw [ev_vec_bits, ev_vec_bits]
  refine avg_inj (fun hid => (addOffset C ξ ⟨iv, nodes.toList, uhi, coms, hid⟩).hid) (fun a b h => ?_)
    fun hid => f ⟨iv, nodes.toList, uhi, coms, hid⟩
  refine Vector.ext fun i hi => ?_
  simpa [addOffset] using congrArg (·[i]) h

theorem ev_chosen (k pk ch1 ans off dec) (f : Card C → Rat) : ((chosen C k pk ch1 ans off dec).lift C.treeIdeal).ev H f =
    Prog.ev (α := C.TreeOut) H (C.treeIdeal (.tree (Sim.lblV H pk) (openingOf C ans))) fun o =>
      (early C ch1 (treeDraft C k pk (Sim.lblV H pk) (openingOf C ans) (off o))).ev H fun r =>
        f ⟨fixed C (r.1, ans), r.2, some (dec r.1.a)⟩ := by
  simp only [chosen, lift_bind, lift_pure, lift_back (S := C.O) ro_back, lift_ask (S := C.TreeSig) C.treeIdeal (.tree _ _),
    ev_bind, ev_pure, ev_label]

theorem card_plain (w l k pk) (f : Card C → Rat) :
    ((card C w l false k pk).lift C.treeIdeal).ev H f = (base w l k pk).ev H fun b => f (plain b.1) := by
  unfold card base; generalize 2 ^ 32 = n
  simp only [lift_bind, lift_bits, ev_bind, ev_pure, ev_const, Bool.false_eq_true, ite_false]
  refine ev_congr' fun ch1 => ev_congr' fun coin => ?_
  split
  · simp only [lift_bind, Ctx.sampleUntil_lift, ev_bind, ev_chosen]; rfl
  · simp only [lift_bind, lift_pure, lift_back (S := C.O) ro_back, ev_bind, ev_pure, ev_const]; rfl

theorem card_redraw (w l k pk) (f : Card C → Rat) :
    ((card C w l true k pk).lift C.treeIdeal).ev H f = (base w l k pk).ev H fun b => (redraw b).ev H f := by
  unfold card base; generalize 2 ^ 32 = n
  simp only [lift_bind, lift_bits, ev_bind, ev_pure, ite_true, redraw]
  refine ev_congr' fun ch1 => ev_congr' fun coin => ?_
  split
  · simp only [lift_bind, lift_bits, Ctx.sampleUntil_lift, partner_lift, ev_bind]
    refine ev_congr' fun ans => ev_congr' fun δ' => ?_
    rw [ev_comm]
    refine ev_congr' fun x => ?_
    rw [ev_chosen, ev_chosen]
    exact ev_offset H _ _ _ fun o => (early C ch1 (treeDraft C k pk (Sim.lblV H pk) (openingOf C ans) o)).ev H fun r =>
      f ⟨fixed C (r.1, ans), r.2, some (decoyOf C _ _ r.1.a)⟩
  · simp only [lift_bind, lift_pure, lift_back (S := C.O) ro_back, ev_bind, ev_pure, setDecoy, Option.map_none, ev_const]

theorem base_risk (G : Good C) (w l k pk) : (base w l k pk).ev H risk ≤ 1 / 2 ^ (3 * C.P.lam) := by
  have h := pair_far G H
  unfold base; generalize 2 ^ 32 = n at h ⊢
  simpa only [ev_bind, ev_pure, risk, ev_const] using h

theorem many_risk (G : Good C) {n : Nat} (hn : n ≤ 2 ^ 64) : (n : Rat) * (1 / 2 ^ (3 * C.P.lam)) ≤ 1 / 2 ^ (2 * C.P.lam) := by
  have l := G.ok.params.lam_ge
  have a : (n : Rat) ≤ 2 ^ C.P.lam := by
    have := Rat.natCast_le_natCast.2 (Nat.le_trans hn (Nat.pow_le_pow_right (by decide) (show 64 ≤ C.P.lam by omega)))
    rwa [Rat.natCast_pow] at this
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (inv_pow_nonneg _)) ?_
  have ha : (2 : Rat) ^ (2 * C.P.lam) ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  have hb : (2 : Rat) ^ C.P.lam ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
  rw [show 3 * C.P.lam = 2 * C.P.lam + C.P.lam by omega, Lean.Grind.Semiring.pow_add]
  generalize (2 : Rat) ^ (2 * C.P.lam) = x at *; generalize (2 : Rat) ^ C.P.lam = y at *
  have : y * (1 / (x * y)) = 1 / x := by clear a l hn G; grind
  rw [this]; exact Rat.le_refl

/-! ### All sessions -/

theorem draws_bind {P : Prog C.O α} {Q : Prog C.O β} {g : β → Prog C.O α} (h : ∀ f, P.ev H f = Q.ev H fun b => (g b).ev H f) (n f) :
    draws H P n f = draws H Q n fun bs => (mapList g bs).ev H f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draws, h, ih, mapList, ev_bind, ev_pure]
    refine ev_congr' fun b => ?_
    simp only [← ev_vec_draws]; exact ev_comm ..

theorem draws_lsum (P : Prog C.O α) (f : α → Rat) (n : Nat) : draws H P n (lsum · f) = n * P.ev H f := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    rw [← ev_vec_draws] at ih
    rw [draws]; simp only [← ev_vec_draws, lsum_cons, ev_add, ev_const, ih, Rat.natCast_add]; grind

theorem acc_tester (A : Family C d) (qp w l dc od) : acc ((testing C A qp w l dc od).lift C.treeIdeal) H =
    (C.keyGen (S := C.O)).ev H fun kp => draws H ((card C w l dc kp.1 kp.2).lift C.treeIdeal) qp fun cs =>
      acc (runAt C od A kp.1 kp.2 cs) H := by
  simp only [testing, QProg.lift_bind, QProg.lift_ofProg, Ctx.keyGen_lift, lift_vecs, qlift_back (S := C.O) ro_back, acc, run_first,
    ← ev_vec_draws]

theorem near_tester (G : Good C) {A : Family C d} {q qp} (hA : ∀ k pk, (A k pk).AtMost (Ctx.PreQ.isRO .H23) (·.tag = .H23) q)
    (hp : qp ≤ 2 ^ 64) (w l od) :
    Near (acc ((testing C A qp w l true od).lift C.treeIdeal) H)
      (if od then 0 else acc ((testing C A qp w l false false).lift C.treeIdeal) H) (2 * q + 1) (2 * (1 / 2 ^ (2 * C.P.lam))) := by
  have h := Near.ev H (C.keyGen (S := C.O)) fun kp => (Near.ev H (vec (base w l kp.1 kp.2) qp) fun bs =>
    near_blind H od (A := A.at kp.1) (hA kp.1 kp.2) (list_plain bs.toList)
      (Rat.add_nonneg (inv_pow_nonneg _) (lsum_nonneg fun _ _ => ind_nonneg _)) (apart_rare H G bs.toList)).mono
    (e' := 2 * (1 / 2 ^ (2 * C.P.lam))) (by
      rw [ev_add, ev_const]; erw [ev_vec_draws H _ _ (lsum · risk)]; rw [draws_lsum]
      have two : ∀ {x y : Rat}, x ≤ y → y + x ≤ 2 * y := by clear hA; grind
      exact two (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (base_risk H G ..) Rat.natCast_nonneg) (many_risk G hp)))
  rw [ev_const] at h
  rw [acc_tester, acc_tester]
  simp only [fun k pk => draws_bind H (card_redraw H w l k pk),
    fun k pk => draws_bind H (g := fun b : Base C => .pure (plain b.1)) (card_plain H w l k pk)]
  simp only [← ev_vec_draws]
  cases od
  · have e (bs : List (Base C)) (f) : (mapList (S := C.O) (fun b : Base C => .pure (plain b.1)) bs).ev H f = f ((bs.map (·.1)).map plain) := by
      rw [List.map_map]; exact ev_mapList (fun _ _ _ => rfl) f
    have e' (k pk cs) := acc_plain H (A.at k) pk cs
    simp only [e, runAt] at e' ⊢; simp only [e']; exact h
  · simp only [value_idle, ev_const] at h; exact h

theorem arith {q u : Rat} (hq : 0 ≤ q) (hu : 0 ≤ u) {a b}
    (h : Tri a b (2 * q + 1) (2 * u)) : a ≤ 11 / 10 * b + 2 ^ 7 * (q + 1) ^ 2 * u := by
  have h := h (1 / 10) (by decide +kernel)
  have s : (2 * q + 1) * (2 * q + 1) ≤ 4 * (q + 1) ^ 2 := by grind
  have := Rat.mul_le_mul_of_nonneg_right s hu
  have := Rat.mul_nonneg (pow_two_nonneg (q + 1)) hu
  grind

end Ideal

theorem ideal_le (G : Good C) {A : Family C d} {q qp} (hA : ∀ k pk, (A k pk).AtMost (Ctx.PreQ.isRO .H23) (·.tag = .H23) q)
    (hp : qp ≤ 2 ^ 64) (w l) :
    let ζ : Rat := 2 ^ 7 * ((q : Rat) + 1) ^ 2 / 2 ^ (2 * C.P.lam)
    ideal C A qp w l false false ≤ 11 / 10 * ideal C A qp w l true false + ζ ∧ ideal C A qp w l true true ≤ ζ := by
  intro ζ
  have e : ζ = 2 ^ 7 * ((q : Rat) + 1) ^ 2 * (1 / 2 ^ (2 * C.P.lam)) := by simp only [ζ, Rat.div_def, Rat.one_mul]
  have ar := @Ideal.arith q _ Rat.natCast_nonneg (Ideal.inv_pow_nonneg (2 * C.P.lam))
  rw [← e] at ar
  unfold ideal
  constructor
  · obtain ⟨L, -, -, a, b⟩ := exists_list ((testing C A qp w l false false).lift C.treeIdeal) ((testing C A qp w l true false).lift C.treeIdeal) 0
    rw [probQROM_eq a, probQROM_eq b]
    refine Rat.le_trans (Es_mono fun H => ar (Ideal.near_tester H G hA hp w l false).2) ?_
    rw [Es_add, Es_mul_left, Es_const]; exact Rat.le_refl
  · obtain ⟨L, -, -, a, -⟩ := exists_list ((testing C A qp w l true true).lift C.treeIdeal) ((testing C A qp w l true true).lift C.treeIdeal) 0
    rw [probQROM_eq a]
    refine Es_le fun H => ?_
    have := ar (Ideal.near_tester H G hA hp w l true).1
    rwa [ite_eq_left rfl, Rat.mul_zero, Rat.zero_add] at this

end Faest.Tight
