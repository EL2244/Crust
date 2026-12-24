import Faest.QProof.IcmPermD
import Faest.QProof.IcmMuC
import Faest.QProof.IcmMuB
/-! The programmed points are not noticed. -/
namespace Faest.QI.Perm
open Prog hiding pure bind
open Ideal Ctx
open MuC hiding presample after_big until_big inner outer forget
attribute [local irreducible] permStep lazyPerm
variable {C : Ctx} {H : Fn C.P.M} {d : Nat}

theorem presample (E : C.Ciph) (B : C.QAdv C.MuSig d Bool) {n : Nat} : ∀ (j r : Nat) (pre : List C.Key) (s : Hist) (ψ),
    B.Asks C.isNew j → B.Asks (C.badNew n) 0 → C.P.tau * j ≤ r → pre.length = s.length →
    runC H (hOut C H) Cipher.answer Cipher.answer B (prog E (pre.zip s)) ψ Kb =
      (keys C.P.lam r).expect fun v => runC H (hHist C H) (G E (pre ++ v)) (G E (pre ++ v)) B s ψ Kb := by
  induction B with
  | pure a => intro j r pre s ψ _ _ _ _; exact (expect_const _ _).symm
  | unif u k ih =>
    intro j r pre s ψ h1 h2 hr hl
    simp only [runC]
    rw [expect_avg_comm]
    exact avg_congr fun i => ih i j r pre s ψ (h1 i) (h2 i) hr hl
  | gate U hU k ih => intro j r pre s ψ h1 h2 hr hl; exact ih j r pre s _ h1 h2 hr hl
  | measure b k ih =>
    intro j r pre s ψ h1 h2 hr hl
    simp only [runC]
    rw [expect_add, ih true j r pre s _ (h1 _) (h2 _) hr hl, ih false j r pre s _ (h1 _) (h2 _) hr hl]
  | qquery x put hk k ih =>
    intro j r pre s ψ h1 h2 hr hl
    simp only [QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h1 h2
    exact ih j r pre s _ h1 h2 hr hl
  | query q k ih =>
    intro j r pre s ψ h1 h2 hr hl
    have hG (v) : G E (pre ++ v) s = (prog E (pre.zip s)).answer := by simp only [G, zip_pre hl]
    cases q with
    | call c => simp only [runC, hG]; exact ih _ j r pre s ψ (h1 _) (h2 _) hr hl
    | super u => simp only [runC, hG]; exact ih _ j r pre s _ (h1 _) (h2 _) hr hl
    | ask q =>
      cases q with
      | ro q => exact ih _ j r pre s ψ (h1 _) (h2 _) hr hl
      | new mu sets =>
        have h1' : 1 ≤ j ∧ ∀ a, (k a).Asks C.isNew (j - 1) := h1
        have hb : C.badNew n (.new mu sets) = false := by
          cases e : C.badNew n (.new mu sets)
          · rfl
          · simp only [QProg.Asks, QProg.AtMost, e, ite_true] at h2; omega
        have h2' : ∀ a, (k a).Asks (C.badNew n) 0 := by
          simp only [QProg.Asks, QProg.AtMost, hb, Bool.false_eq_true, ite_false] at h2; exact h2
        have hs : sets.length ≤ C.P.tau := by
          simp only [badNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.1.1.1
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [Nat.mul_succ] at hr
        obtain ⟨r, rfl⟩ : ∃ r', r = r' + sets.length := ⟨r - sets.length, by omega⟩
        simp only [runC, hOut, hHist, expect_bind, expect_pure]
        rw [expect_comm (keys _ _)]
        congr 1; funext ivpre
        rw [← draw _ sets r fun ls v => runC H (hHist C H) (G E (pre ++ v)) (G E (pre ++ v))
          (k (ivpre, ls.map fun l => l.map (·.2))) (s ++ ls) ψ Kb]
        congr 1; funext ks
        have := ih (ivpre, ks.map fun a => a.2.map (·.2)) i r (pre ++ ks.map (·.1)) (s ++ ks.map (·.2)) ψ
          (h1'.2 _) (h2' _) (by omega) (by simp [hl])
        rw [List.zip_append hl, List.zip_map', prog, List.foldl_append, List.map_id'] at this
        simp only [List.map_map, List.append_assoc] at this ⊢
        exact this

theorem after_big {m : Nat} (g : Orc Hist C.P.lam 128) (B : C.QAdv C.MuSig d Bool) : ∀ (s : Hist) (ψ), Big m s →
    runC H (hHist C H) g g B s ψ Kb ≤ runC H (hHist C H) g g B s ψ fun _ s χ => ind (Big m s) * qnorm χ := by
  induction B with
  | pure a =>
    intro s ψ h
    simp only [runC, Kb, ind_true h]
    exact Rat.mul_le_mul_of_nonneg_right (b2r_range a).2 (qnorm_nonneg ψ)
  | unif u k ih => intro s ψ h; exact avg_mono fun i => ih i s ψ h
  | gate U hU k ih => intro s ψ h; exact ih s _ h
  | measure b k ih => intro s ψ h; have := ih true s (cut b true ψ) h; have := ih false s (cut b false ψ) h; simp only [runC]; grind
  | qquery x put hk k ih => intro s ψ h; exact ih s _ h
  | query q k ih =>
    intro s ψ h
    cases q with
    | call c => exact ih _ s _ h
    | super u => exact ih _ s _ h
    | ask q =>
      cases q with
      | ro q => exact ih _ s _ h
      | new mu sets =>
        simp only [runC, hHist, expect_bind, expect_pure]
        exact expect_mono _ fun _ => expect_mono _ fun _ => ih _ _ _ (big_append h _)

theorem until_big {m : Nat} {g g' : Orc Hist C.P.lam 128} (e : ∀ s, ¬Big m s → g' s = g s) (B : C.QAdv C.MuSig d Bool) :
    ∀ (s : Hist) (ψ), runC H (hHist C H) g g B s ψ Kb ≤ runC H (hHist C H) g' g' B s ψ Kb +
      runC H (hHist C H) g g B s ψ fun _ s χ => ind (Big m s) * qnorm χ := by
  have big (B : C.QAdv C.MuSig d Bool) (s ψ) (h : Big m s) : runC H (hHist C H) g g B s ψ Kb ≤
      runC H (hHist C H) g' g' B s ψ Kb + runC H (hHist C H) g g B s ψ fun _ s χ => ind (Big m s) * qnorm χ := by
    have := after_big (H := H) g B s ψ h
    have := runC_nonneg (H := H) (h := hHist C H) (Gc := g') (Gq := g') (fun a s => (Kb_QF a s).nonneg) B s ψ
    grind
  induction B with
  | pure a =>
    intro s ψ
    have := Rat.mul_nonneg (ind_nonneg (Big m s)) (qnorm_nonneg ψ)
    simp only [runC]; grind
  | unif u k ih => intro s ψ; simp only [runC]; rw [← avg_add]; exact avg_mono fun i => ih i s ψ
  | gate U hU k ih => intro s ψ; exact ih s _
  | measure b k ih => intro s ψ; have := ih true s (cut b true ψ); have := ih false s (cut b false ψ); simp only [runC]; grind
  | qquery x put hk k ih => intro s ψ; exact ih s _
  | query q k ih =>
    intro s ψ
    by_cases h : Big m s
    · exact big _ s ψ h
    cases q with
    | call c => simp only [runC, e s h]; exact ih _ s _
    | super u => simp only [runC, e s h]; exact ih _ s _
    | ask q => simp only [runC]; rw [← expect_add]; exact expect_mono _ fun r => ih _ _ _

theorem outer (iv : Block) (sets : List (List (Nat × Nat))) (hs : ∀ t ∈ sets, (ins iv t).Nodup)
    (f : List (List Block) → Rat) :
    (mapList (fun t => pairsP [] (ins iv t)) sets).expect (fun ls => f (ls.map fun l => l.map (·.2))) =
      (mapList (fun t => drawPerm (ins iv t)) sets).expect f := by
  induction sets generalizing f with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, mapList, expect_bind, expect_pure]
    rw [← pairs_perm (hs t List.mem_cons_self)]
    exact congrArg _ (funext fun l => ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)) fun ls => f (l.map (·.2) :: ls))

theorem ev_noOracle' {α : Type} (p : Prog Sig.empty α) (f) : (p.noOracle : Prog C.O α).ev H f = p.expect f := by
  induction p with
  | pure a => rfl
  | unif j k ih => exact (avg_congr ih).trans (expect_unif ..).symm
  | query q => exact q.elim

theorem mapList_map' {S : Sig} {α β γ : Type} (f : β → Prog S γ) (g : α → β) (l : List α) :
    mapList f (l.map g) = mapList (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, mapList, ih]

theorem ev_perm (iv : Block) (sets : List (List (Nat × Nat))) (f : List (List Block) → Rat) :
    Prog.ev H (mapList (fun s => (((mapList (fun tj => ask (S := PrpSig) (ivAdd iv tj.1 tj.2)) s).simulate
      lazyPerm []).bind fun r => .pure r.1).noOracle) sets) f = (mapList (fun t => drawPerm (ins iv t)) sets).expect f := by
  induction sets generalizing f with
  | nil => rfl
  | cons t ts ih =>
    rw [mapList, mapList, ev_bind, expect_bind, ev_noOracle', drawPerm, ins, mapList_map']
    refine congrArg _ (funext fun l => ?_)
    rw [ev_bind, expect_bind]; exact ih _

theorem forget (E : C.Ciph) {n : Nat} (B : C.QAdv C.MuSig d Bool) : ∀ (s : Hist) (ψ), B.Asks (C.badNew n) 0 →
    runC H (hHist C H) (ans E) (ans E) B s ψ Kb = runC H (flat H C.muPerm) (ans E) (ans E) B () ψ Kb := by
  induction B with
  | pure a => intro s ψ _; rfl
  | unif u k ih => intro s ψ h; exact avg_congr fun i => ih i s ψ (h i)
  | gate U hU k ih => intro s ψ h; exact ih s _ h
  | measure b k ih => intro s ψ h; simp only [runC, ih true _ _ (h _), ih false _ _ (h _)]
  | qquery x put hk k ih =>
    intro s ψ h
    simp only [QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h
    exact ih s _ h
  | query q k ih =>
    intro s ψ h
    cases q with
    | call c => exact ih _ s _ (h _)
    | super u => exact ih _ s _ (h _)
    | ask q =>
      have ⟨a1, b1⟩ := MuB.asks_ask h
      cases q with
      | ro q => exact ih _ s _ (b1 _)
      | new mu sets =>
        simp only [badNew, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a1
        have nd (iv) : ∀ t ∈ sets, (ins iv t).Nodup := fun t ht => by
          refine List.Nodup.sublist (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := ins iv) ht)) ?_
          rw [MuD.ins_flatten]
          refine List.pairwise_map.2 (a1.1.2.imp_of_mem fun ha hb ne e => ne ?_)
          have := pi_ivAdd_inj iv (a1.2 _ ha).1 (a1.2 _ ha).2 (a1.2 _ hb).1 (a1.2 _ hb).2 e
          exact Prod.ext this.1 this.2
        simp only [runC, hHist, flat, muPerm, expect_bind, expect_pure, fun r s => ih r s ψ (b1 r), bind_eq, pure_eq,
          expect_fixH, ev_bind, ev_bits, expect_bits, ev_pure, Ctx.ev_hash, ev_perm]
        exact avg_congr fun ivpre => outer _ sets (nd _) fun bl =>
          runC H (flat H C.muPerm) (ans E) (ans E) (k (ivpre, bl)) () ψ Kb

variable {B : C.QAdv C.MuSig d Bool} {p c qs n b K : Nat}

theorem permC (h : Hyp C H B p c qs n b K) (m : Nat) {E} (hE : Valid E) :
    Close (valS C H (hOut C H) B E) (valF C H C.muPerm B E) ((32 * m * p * p + 4 * m * c) / 2 ^ C.P.lam +
      2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat)) := by
  have e1 := presample (H := H) E B qs (C.P.tau * qs) [] [] (qinit d) h.new h.good (Nat.le_refl _) rfl
  have e2 := expect_mono (keys C.P.lam (C.P.tau * qs)) fun v => Rat.le_trans
    (until_big (H := H) (m := m) (g := G E v) (g' := cutG m E v) (fun s hs => by simp only [cutG, hs, ite_false]) B [] (qinit d))
    ((Rat.add_le_add_left).2 (permD h m (G E v) (G E v)))
  have e2' := expect_mono (keys C.P.lam (C.P.tau * qs)) fun v => Rat.le_trans
    (until_big (H := H) (m := m) (g' := G E v) (g := cutG m E v) (fun s hs => by simp only [cutG, hs, ite_false]) B [] (qinit d))
    ((Rat.add_le_add_left).2 (permD h m (cutG m E v) (cutG m E v)))
  rw [expect_add, expect_const] at e2 e2'
  have e3 := o2h (H := H) (h := hHist C H) (rare hE m (C.P.tau * qs)) h.calls [] (qinit d)
  rw [forget E B _ _ h.good] at e3
  obtain ⟨e3, e3'⟩ := e3
  have pos : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  have hε : (0 : Rat) ≤ 2 * m / 2 ^ C.P.lam := by
    have := div_le_div_right' (Rat.le_of_lt pos) (Rat.natCast_nonneg (a := 2 * m))
    simpa [Rat.div_def] using this
  have hp : (0 : Rat) ≤ p := Rat.natCast_nonneg
  have hc : (0 : Rat) ≤ c := Rat.natCast_nonneg
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg hε hp) hp
  have h2 := Rat.mul_nonneg hε hc
  have e4 : (32 * m * p * p + 4 * m * c : Rat) / 2 ^ C.P.lam =
      16 * (2 * m / 2 ^ C.P.lam) * p * p + 2 * (2 * m / 2 ^ C.P.lam) * c := by simp only [Rat.div_def]; grind
  generalize (2 * m / 2 ^ C.P.lam : Rat) = ε at *
  have e5 : (if c = 0 then 8 * ε * p * p else 16 * ε * p * p + 2 * ε * c) * qnorm (qinit d) ≤ 16 * ε * p * p + 2 * ε * c := by
    have a0 : 0 ≤ (if c = 0 then 8 * ε * p * p else 16 * ε * p * p + 2 * ε * c) ∧
        (if c = 0 then 8 * ε * p * p else 16 * ε * p * p + 2 * ε * c) ≤ 16 * ε * p * p + 2 * ε * c := by
      split <;> constructor <;> grind
    have := Rat.mul_le_mul_of_nonneg_left (qn_qinit (d := d)) a0.1
    grind
  unfold valS valF
  rw [e4]
  have e1' : runC H (hOut C H) Cipher.answer Cipher.answer B E (qinit d) Kb = (keys C.P.lam (C.P.tau * qs)).expect
    fun v => runC H (hHist C H) (G E v) (G E v) B [] (qinit d) Kb := e1
  rw [e1']
  constructor <;> grind

end Faest.QI.Perm
