import Faest.QProof.Games
import Faest.Proof.SimCount
import Faest.QProof.QAtMost
import Faest.QProof.RecDefs
/-! Program-level facts for `hop_coll`: the signer splits at `μ` and `t`; query counts. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}

theorem hc_sign_eq (k pk msg ρ) :
    ((C.sign k pk msg ρ).bind fun σ => .pure (σ.map Signature.toBits)) =
    ((C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)).bind fun mu =>
      (C.hash .H3 (C.zH3 pk.x k mu ρ) (C.P.lam + 128)).bind fun t =>
      (C.signRest k pk mu t).bind fun r => .pure r.1) := by
  unfold sign signRest
  simp only [bind_eq, pure_eq, bind_assoc']
  repeat (first | (apply congrArg; funext _) )
  split <;> rfl

def collTag (t : Tag) : Prop := t = .H20 ∨ t = .H21 ∨ t = .H22

theorem hc_grind {t : Tag} (ht : collTag t) (ch2 a fuel ctr) :
    AtMost (S := C.O) (hasTag t) (C.grind ch2 a fuel ctr) 0 := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ n ih =>
    unfold grind
    refine AtMost.bind0 ((atMost_hash ..).mono ?_) fun _ => ?_
    · rcases ht with rfl | rfl | rfl <;> simp [tg]
    · split
      · trivial
      · exact ih _

theorem hc_signRest {t : Tag} (ht : collTag t) (k pk mu x) :
    AtMost (S := C.O) (hasTag t) (C.signRest k pk mu x) (tg .H21 t + tg .H22 t) := by
  have z4 : tg .H4 t = 0 := by rcases ht with rfl | rfl | rfl <;> simp [tg]
  have z0 : tg .H0 t = 0 := by rcases ht with rfl | rfl | rfl <;> simp [tg]
  have z1 : tg .H1 t = 0 := by rcases ht with rfl | rfl | rfl <;> simp [tg]
  have z5 : tg .H5 t = 0 := by rcases ht with rfl | rfl | rfl <;> simp [tg]
  unfold signRest
  simp only [bind_eq, pure_eq]
  refine AtMost.bind0 ((atMost_hash ..).mono (by omega)) fun _ =>
    AtMost.bind0 ((atMost_uhash ..).mono (by omega)) fun _ =>
    AtMost.bind0 ((atMost_hashComs ..).mono (by simp [z1])) fun _ =>
    AtMost.bind0 ((atMost_mapList (n := 0) fun _ _ => ?_).mono (by simp)) fun _ =>
    (atMost_hash ..).bind fun _ => ((atMost_hash ..).bind (m := 0) fun _ =>
      AtMost.bind0 (hc_grind ht ..) fun _ => ?_).mono (by omega)
  · exact AtMost.bind0 ((atMost_hash ..).mono (by omega)) fun _ =>
      ((atMost_hash ..).mono (by omega)).map _
  · split <;> trivial

theorem hc_chals {t : Tag} (ht : collTag t) (pk msg σ) :
    AtMost (S := C.O) (hasTag t) (C.chals pk msg σ) 1 := by
  have z4 : tg .H4 t = 0 := by rcases ht with rfl | rfl | rfl <;> simp [tg]
  have z0 : tg .H0 t = 0 := by rcases ht with rfl | rfl | rfl <;> simp [tg]
  have zr : C.costRec t = 0 := by rcases ht with rfl | rfl | rfl <;> simp [tg, costRec]
  have z : tg .H20 t + (tg .H21 t + tg .H22 t) = 1 := by rcases ht with rfl | rfl | rfl <;> simp [tg]
  unfold chals
  simp only [bind_eq, pure_eq]
  rw [← z]
  exact (atMost_hash ..).bind fun _ => AtMost.bind0 ((atMost_hash ..).mono (by omega)) fun _ =>
    AtMost.bind0 ((atMost_uhash ..).mono (by omega)) fun _ =>
    AtMost.bind0 ((atMost_reconstruct ..).mono (by omega)) fun _ =>
    (atMost_hash ..).bind fun _ => (atMost_hash ..).map _

theorem hc_verifyBits {t : Tag} (ht : collTag t) (pk msg s) :
    AtMost (S := C.O) (hasTag t) (C.verifyBits pk msg s) 1 := by
  unfold verifyBits; split
  · trivial
  · refine (atMost_verify ..).mono ?_
    rcases ht with rfl | rfl | rfl <;> simp [tg, costRec, costVerify, costBody]

theorem hc_mono_pred {S : Sig} {α : Type} {p : S.Q → Bool} {a : Prog S α} (h : a.AtMost (fun _ => true) 0) :
    a.AtMost p 0 := by
  induction a with
  | pure a => trivial
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => simp [AtMost] at h

theorem hc_logOracles {t : Tag} (ht : collTag t) {rho : Prog C.O C.Key} (hr : rho.AtMost (fun _ => true) 0)
    (k pk) (x : WQ) (s) : (C.logOracles (C.realT rho k pk) k pk x s).AtMost (hasTag t)
      ((if WQ.isRO t x then 1 else 0) + (if WQ.isSign x then 1 else 0)) := by
  cases x with
  | ro q => simpa [logOracles, WQ.isRO, WQ.isSign, hasTag] using (atMost_ask_tag (C := C) (t := t) q).map _
  | sign msg =>
    have z3 : tg .H3 t = 0 := by rcases ht with rfl | rfl | rfl <;> simp [tg]
    have z : tg .H20 t + (tg .H21 t + tg .H22 t) = 1 := by rcases ht with rfl | rfl | rfl <;> simp [tg]
    simp only [logOracles, WQ.isRO, WQ.isSign]
    refine AtMost.mono (n := tg .H20 t + (tg .H21 t + tg .H22 t)) ?_ (by simp [z])
    exact (atMost_hash ..).bind fun _ => AtMost.bind0
      (AtMost.bind0 (hc_mono_pred hr) fun _ => (atMost_hash ..).mono (by omega)) fun _ =>
      (hc_signRest ht ..).map _

end Ctx

namespace HC
variable {m d : Nat} {α β : Type}

theorem ev_bind (H : Fn m) (p : Prog (RO m) α) (g : α → Prog (RO m) β) (f) :
    (p.bind g).ev H f = p.ev H fun a => (g a).ev H f := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i
  | query q k ih => exact ih _

theorem ev_coins (H : Fn m) (p : Prog (RO m) α) (c : Rat) : p.ev H (fun _ => c) = c := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.ev, ih, avg_const]
  | query q k ih => exact ih _

theorem ev_mono (H : Fn m) (p : Prog (RO m) α) {f g : α → Rat} (h : ∀ a, f a ≤ g a) : p.ev H f ≤ p.ev H g := by
  induction p with
  | pure a => exact h a
  | unif n k ih => exact avg_mono fun i => ih i
  | query q k ih => exact ih _

theorem ev_add (H : Fn m) (p : Prog (RO m) α) (f g : α → Rat) :
    p.ev H (fun a => f a + g a) = p.ev H f + p.ev H g := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.ev, ih, avg_add]
  | query q k ih => exact ih _

theorem runK_bind (H : Fn m) (p : QProg (RO m) m d α) (g : α → QProg (RO m) m d β) (ψ K) :
    (p.bind g).runK H ψ K = p.runK H ψ fun a χ => (g a).runK H χ K := by
  induction p generalizing ψ with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i ψ
  | query q k ih => exact ih _ ψ
  | gate U h k ih => exact ih _
  | measure b k ih => simp only [QProg.bind, QProg.runK, ih]
  | qquery x put h k ih => exact ih _

theorem runK_ofProg (H : Fn m) (p : Prog (RO m) α) (ψ : QState d) (K) :
    (QProg.ofProg p : QProg (RO m) m d α).runK H ψ K = p.ev H fun a => K a ψ := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i
  | query q k ih => exact ih _

theorem runK_le_add (H : Fn m) (p : QProg (RO m) m d α) (ψ) {K K1 K2 : α → QState d → Rat}
    (h : ∀ a χ, K a χ ≤ K1 a χ + K2 a χ) : p.runK H ψ K ≤ p.runK H ψ K1 + p.runK H ψ K2 := by
  induction p generalizing ψ with
  | pure a => exact h a ψ
  | unif n k ih => simp only [QProg.runK]; rw [← avg_add]; exact avg_mono fun i => ih i ψ
  | query q k ih => exact ih _ ψ
  | gate U h k ih => exact ih _
  | measure b k ih =>
    have := ih true (cut b true ψ); have := ih false (cut b false ψ)
    simp only [QProg.runK]; grind
  | qquery x put h k ih => exact ih _

theorem qnorm_nn (ψ : QState d) : 0 ≤ qnorm ψ := by
  unfold qnorm; rw [Prog.sumFin_eq]
  refine lsum_nonneg fun w _ => ?_
  rcases Rat.le_total (a := 0) (b := ψ w) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -ψ w) (b := -ψ w) (by grind) (by grind); grind

def AL (H : Fn m) : Prog (RO m) α → Cache m → (α → Cache m → Prop) → Prop
  | .pure a, c, Q => Q a c
  | .unif _ k, c, Q => ∀ i, AL H (k i) c Q
  | .query q k, c, Q => AL H (k (H q)) ((q, H q) :: c) Q

theorem allLog_ofProg (H : Fn m) (p : Prog (RO m) α) (c Q) :
    (QProg.ofProg p : QProg (RO m) m d α).AllLog H c Q ↔ AL H p c Q := by
  induction p generalizing c with
  | pure a => exact Iff.rfl
  | unif n k ih => exact forall_congr' fun i => ih i c
  | query q k ih => exact ih _ _

theorem AL.skip {H : Fn m} (p : Prog (RO m) α) {g : α → Prog (RO m) β} {c Q}
    (h : ∀ a c', c ⊆ c' → AL H (g a) c' Q) : AL H (p.bind g) c Q := by
  induction p generalizing c with
  | pure a => exact h a c fun _ x => x
  | unif n k ih => exact fun i => ih i h
  | query q k ih => exact ih _ fun a c' s => h a c' fun _ x => s (List.mem_cons_of_mem _ x)

theorem AL.bind {H : Fn m} {p : Prog (RO m) α} {g : α → Prog (RO m) β} {c Q}
    (h : AL H p c fun a c' => AL H (g a) c' Q) : AL H (p.bind g) c Q := by
  induction p generalizing c with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih _ h

theorem AL.mono_ext {H : Fn m} {p : Prog (RO m) α} {c} {Q Q' : α → Cache m → Prop} (h : AL H p c Q)
    (hq : ∀ a c', c ⊆ c' → Q a c' → Q' a c') : AL H p c Q' := by
  induction p generalizing c with
  | pure a => exact hq a c (fun _ x => x) h
  | unif n k ih => exact fun i => ih i (h i) hq
  | query q k ih => exact ih _ h fun a c' s => hq a c' fun _ x => s (List.mem_cons_of_mem _ x)

end HC
end Faest
