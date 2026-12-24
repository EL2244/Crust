import Faest.QProof.HopSim
import Faest.QProof.QAtMost
import Faest.Proof.MultSim
/-! Capping the number of records that share an IV. -/
namespace Faest
open Prog
namespace Cap
open Ctx SimBad
variable {C : Ctx}

def ivs (s : QSt C) : List (BitVec 128) := s.recs.map (·.masks.iv)
def Many (s : QSt C) : Prop := ∃ v, 7 ≤ (ivs s).count v
def NoH4 (s : QSt C) : Prop := ∀ e ∈ s.prog, e.1.tag ≠ .H4

theorem findSome_filter {α β : Type} (p : α → Bool) (f : α → Option β) (h : ∀ a, p a = false → f a = none)
    (l : List α) : (l.filter p).findSome? f = l.findSome? f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : p a
    · rw [List.filter_cons_of_neg (by simp [e]), List.findSome?_cons, h a e, ih]
    · rw [List.filter_cons_of_pos e, List.findSome?_cons, List.findSome?_cons, ih]

theorem cap_eq (sel) {s : QSt C} (h : ¬ Many s) : C.overrideCap sel s = C.override sel s := by
  funext q
  have hl : (s.recs.filter (·.masks.iv == ofBits 128 q.inp)).length ≤ 6 := by
    have : ¬ 7 ≤ (ivs s).count (ofBits 128 q.inp) := fun k => h ⟨_, k⟩
    rw [ivs, List.count, List.countP_map, List.countP_eq_length_filter] at this
    simp only [Function.comp_def] at this
    omega
  simp only [overrideCap, override, List.take_of_length_le hl]
  rw [findSome_filter]
  intro r hr
  have : r.masks.iv ≠ ofBits 128 q.inp := by simpa using hr
  simp [this]

theorem ov_H4 (sel) {s : QSt C} (h : NoH4 s) (H : Fn C.P.M) (i : Bits) :
    ovr (C.override sel s) H ⟨.H4, i⟩ = H ⟨.H4, i⟩ := by
  have : s.prog.lookup (⟨.H4, i⟩ : Query) = none := by
    rw [List.lookup_eq_none_iff]
    intro e he; simpa using fun z : (⟨.H4, i⟩ : Query) = e.1 => h e he (z ▸ rfl)
  simp [ovr, override, this]

theorem post_noH4 {s : QSt C} (h : NoH4 s) (mu a1 a2 a3 t g) : NoH4 (C.simPost mu a1 a2 a3 s t g).2 := by
  intro e he
  simp only [simPost, List.mem_cons, List.mem_append, List.mem_map] at he
  rcases he with (rfl | rfl | ⟨_, _, rfl⟩) | he
  · simp
  · simp
  · simp
  · exact h e he

theorem body_iv (H : Fn C.P.M) (pk mu δ ch1 ch2) (f : BitVec 128 → Rat) :
    (C.qSimBody pk mu δ ch1 ch2).ev H (fun r => f r.1.iv) =
      avg fun p : BitVec 128 => f ((H ⟨.H4, C.zH4 p mu⟩).setWidth 128) := by
  simp only [qSimBody, bind_eq, pure_eq, SimQ.ev_bind, SimQ.ev_pure, ev_bits, sev_hash, ev_const]

theorem step_le {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
theorem ar1 {a n b c : Rat} (h1 : a ≤ n) (h2 : 0 ≤ b) (h3 : 1 * n ≤ c) : a ≤ b + c := by grind
theorem ar2 {a a' b b' g x y : Rat} (h1 : a ≤ b + g * x) (h2 : a' ≤ b' + g * y) :
    a + a' ≤ b + b' + g * (x + y) := by grind
theorem ar3 {a c : Rat} (h : 0 ≤ c) : a ≤ a + c := by grind
theorem ar4 {a n b c : Rat} (h1 : a ≤ n) (h : n ≤ 1) (h2 : 0 ≤ b) (h3 : 0 ≤ c) : a ≤ 1 + c + b := by grind
theorem ar5 {b c n : Rat} (h : c * n ≤ c * 1) : b + c * n ≤ 0 + c + b := by grind
theorem ar6 {f e c b : Rat} (h : f ≤ e) : f + c + b ≤ c + e + b := by grind

abbrev bd (C : Ctx) (pk : PK C.P) : C.QBody C.O := fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2)

theorem runK_cap (sel) (pk : PK C.P) {H : Fn C.P.M} (hH : ¬ Fat fun x => H (enc4 C x)) {α : Type} {d : Nat}
    (K K' : α × QSt C → QState d → Rat) (h1 : ∀ r ψ, K r ψ ≤ qnorm ψ) (h0 : ∀ r ψ, 0 ≤ K' r ψ)
    (hK : ∀ r, ¬ Many r.2 → K r = K' r) (B : QProg C.WSig C.P.M d α) :
    ∀ (n : Nat) (s : QSt C) (ψ : QState d), B.AtMost WQ.isSign (fun _ => false) n → NoH4 s →
    (B.simulate (C.qSimOracles (ask (S := C.O)) (C.override sel) pk (bd C pk)) (C.override sel) s).runK H ψ K ≤
    (B.simulate (C.qSimOracles (ask (S := C.O)) (C.overrideCap sel) pk (bd C pk)) (C.overrideCap sel) s).runK H ψ K'
      + Mult.G (Mult.rho C) 6 (ivs s) n * qnorm ψ := by
  have many : ∀ (B : QProg C.WSig C.P.M d α) n s ψ, Many s →
      (B.simulate (C.qSimOracles (ask (S := C.O)) (C.override sel) pk (bd C pk)) (C.override sel) s).runK H ψ K ≤
      (B.simulate (C.qSimOracles (ask (S := C.O)) (C.overrideCap sel) pk (bd C pk)) (C.overrideCap sel) s).runK H ψ K'
        + Mult.G (Mult.rho C) 6 (ivs s) n * qnorm ψ := by
    rintro B n s ψ ⟨v, hv⟩
    have a := Rat.le_trans (runK_mono H (B.simulate (C.qSimOracles (ask (S := C.O)) (C.override sel) pk (bd C pk))
      (C.override sel) s) h1 ψ) (runK_norm H _ ψ)
    have b := runK_nonneg H (B.simulate (C.qSimOracles (ask (S := C.O)) (C.overrideCap sel) pk (bd C pk))
      (C.overrideCap sel) s) h0 ψ
    have c := Rat.mul_le_mul_of_nonneg_right (Mult.one_le_G (Mult.rho_nonneg (C := C)) hv n) (qnorm_nonneg ψ)
    exact ar1 a b c
  have G0 := fun l n => Mult.G_nonneg (α := BitVec 128) (Mult.rho_nonneg (C := C)) 6 l n
  induction B with
  | pure a =>
    intro n s ψ _ _
    by_cases m : Many s
    · exact many _ _ _ _ m
    · have := Rat.mul_nonneg (G0 (ivs s) n) (qnorm_nonneg ψ)
      rw [runK_sim_pure, runK_sim_pure, hK (a, s) m]; exact ar3 this
  | unif j k ih =>
    intro n s ψ hn hs
    have := avg_mono fun i => ih i n s ψ (hn i) hs
    rwa [avg_add, avg_const] at this
  | gate U hU k ih =>
    intro n s ψ hn hs
    exact Rat.le_trans (ih n s _ hn hs) (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (hU ψ) (G0 _ _)))
  | measure b k ih =>
    intro n s ψ hn hs
    have a := ih true n s (cut b true ψ) (hn true) hs
    have c := ih false n s (cut b false ψ) (hn false) hs
    rw [runK_sim_measure, runK_sim_measure, ← qnorm_cut b ψ]; exact ar2 a c
  | qquery x put hk k ih =>
    intro n s ψ hn hs
    by_cases m : Many s
    · exact many _ _ _ _ m
    · rw [runK_sim_qquery, runK_sim_qquery, cap_eq sel m, ← qnorm_put hk (ovr (C.override sel s) H) ψ]
      exact ih n s _ (by simpa [QProg.AtMost] using hn) hs
  | query q k ih =>
    intro n s ψ hn hs
    by_cases m : Many s
    · exact many _ _ _ _ m
    rw [runK_sim_query, runK_sim_query]
    cases q with
    | ro q =>
      show ((C.qrun _ _ _ _).bind _).ev H _ ≤ ((C.qrun _ _ _ _).bind _).ev H _ + _
      rw [SimQ.ev_bind, SimQ.ev_bind, sev_qrun, sev_qrun, cap_eq sel m]
      exact ih _ n s ψ (hn _) hs
    | sign msg =>
      obtain ⟨hn1, hn2⟩ : 1 ≤ n ∧ ∀ r, (k r).AtMost WQ.isSign (fun _ => false) (n - 1) := hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      show (C.qSign _ _ _ _ _ _).ev H _ ≤ (C.qSign _ _ _ _ _ _).ev H _ + _
      rw [ev_qSign_sim, ev_qSign_sim, cap_eq sel m, sev_hash, sev_hash]
      generalize (ovr (C.override sel s) H ⟨.H20, _⟩).setWidth _ = mu
      rw [← ev_const H (bits C.P.M) (_ * qnorm ψ), ← ev_add]
      refine ev_mono _ _ fun a1 => ?_
      rw [← ev_const H (bits C.P.M) (_ * qnorm ψ), ← ev_add]
      refine ev_mono _ _ fun a2 => ?_
      rw [← ev_const H (C.sampleUntil (2 ^ 32)) (_ * qnorm ψ), ← ev_add]
      refine ev_mono _ _ fun a3 => ?_
      generalize (if C.admissible ((a3.getLastD 0).setWidth _) then
        ((a3.getLastD 0).setWidth C.P.lam).setWidth _ else 0 : C.Chal) = δ
      refine Rat.le_trans (ev_mono _ _ fun r => ih _ n _ ψ (hn2 _) (post_noH4 hs mu a1 a2 a3 r.1 r.2)) ?_
      rw [ev_add]
      refine Rat.add_le_add_left.2 ?_
      rw [ev_mul_right]
      refine Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg ψ)
      have := body_iv (ovr (C.override sel s) H) pk mu δ (a1.setWidth _) (a2.setWidth _)
        fun v => Mult.G (Mult.rho C) 6 (v :: ivs s) n
      refine Rat.le_trans (b := _) (step_le this) ?_
      simp only [ov_H4 sel hs]
      exact Mult.G_step Mult.rho_nonneg (fun p : BitVec 128 => (H (enc4 C (p, mu))).setWidth 128)
        (fun v => by simpa [hH] using avg_iv (fun x => H (enc4 C x)) mu v) _ n 6

end Cap
open Ctx Cap SimBad
variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {α : Type} {pk : PK C.P}
  {B : QProg C.WSig C.P.M d α} {fin : α → C.View → Prog C.O Bool}

theorem hop_cap (hC : C.OK) (hB : C.QBnd B q qs) (sel) :
    probQROM (C.qSimGame (C.override sel) pk B fin) ≤
      C.epsMult qs + probQROM (C.qSimGame (C.overrideCap sel) pk B fin) := by
  obtain ⟨L, _, hc, w1, w2⟩ := exists_list (C.qSimGame (C.override sel) pk B fin)
    (C.qSimGame (C.overrideCap sel) pk B fin) (128 + 2 * C.P.lam)
  rw [probQROM_eq w1, probQROM_eq w2]
  have f1 : E0 L (fun H => ind (Fat fun x => H (enc4 C x))) ≤
      2 ^ (2 * C.P.lam + 128) / (Ctx.fact (C.P.lam + 1) : Rat) := by
    have := Es_enc (enc4_inj (C := C)) (L := L) (fun x => hc _ (by simp [enc4, zH4]))
      (fun H => ind (Fat H)) fun _ => 0
    have h := avg_fat hC.params
    rw [← this] at h; exact h
  have h0 : (0 : Rat) ≤ (qs : Rat) ^ 7 * Mult.rho C ^ 6 :=
    Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg Mult.rho_nonneg)
  have pt : ∀ H, (C.qSimGame (C.override sel) pk B fin).run H (qinit d) b2r ≤
      (ind (Fat fun x => H (enc4 C x)) + (qs : Rat) ^ 7 * Mult.rho C ^ 6) +
        (C.qSimGame (C.overrideCap sel) pk B fin).run H (qinit d) b2r := fun H => by
    have n1 := qnorm_init_le d
    by_cases hH : Fat fun x => H (enc4 C x)
    · have a := (run_QF H (C.qSimGame (C.override sel) pk B fin) b2r_range).le (qinit d)
      have b := (run_QF H (C.qSimGame (C.overrideCap sel) pk B fin) b2r_range).nonneg (qinit d)
      rw [ind_true hH]; exact ar4 a n1 b h0
    · unfold qSimGame qSimRun QProg.run
      rw [runK_bind, runK_bind, ind_false hH]
      refine Rat.le_trans (runK_cap sel pk hH _ _ (fun r ψ => (run_QF H
        (.ofProg (C.qrun (ask (S := C.O)) (C.override sel) r.2 (fin r.1 r.2.view))) b2r_range).le ψ)
        (fun r ψ => (run_QF H
          (.ofProg (C.qrun (ask (S := C.O)) (C.overrideCap sel) r.2 (fin r.1 r.2.view))) b2r_range).nonneg ψ) (fun r m => ?_) B qs {} _ hB.2 (fun _ h => nomatch h)) ?_
      · funext χ; simp only [QProg.run, runK_ofProg, sev_qrun, cap_eq sel m]
      · have := Rat.mul_le_mul_of_nonneg_left n1 h0
        rw [show Cap.ivs ({} : QSt C) = [] from rfl, Mult.G_nil]; exact ar5 this
  refine Rat.le_trans (Es_mono pt) ?_
  unfold E0 at *
  rw [Es_add, Es_add, Es_const]
  exact ar6 f1

end Faest
