import Faest.QProof.IcmTreeD
import Faest.QProof.IcmTreeC1
import Faest.QProof.IcmTreeLink
import Faest.QProof.IcmAvg
/-! A2*: the programmed points are not noticed. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx Swap
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {M : Nat} {φ : C.Mu × C.Chal → TreeOut C → Fin (M + 1) → List (Chal C.P.lam)}

namespace Hid

theorem presample (hφ : Cond (fun q => U (tcall C H q)) φ) (E : C.Ciph) (B : C.QAdv C.TreeSig d Bool) :
    ∀ (j r : Nat) (pre : List (Fin (M + 1))) (s : THist C) (ψ), B.Asks C.isTree j → j ≤ r → pre.length = s.length →
    runC H (hT C H) Cipher.answer Cipher.answer B (ciph E (fill φ s pre)) ψ Kb =
      (draws M r).expect fun v => runC H (hV C H) (G φ E (pre ++ v)) (G φ E (pre ++ v)) B s ψ Kb := by
  induction B with
  | pure a => intro j r pre s ψ _ _ _; exact (expect_const _ _).symm
  | unif u k ih =>
    intro j r pre s ψ h1 hr hl
    simp only [runC]
    rw [expect_avg_comm]
    exact avg_congr fun i => ih i j r pre s ψ (h1 i) hr hl
  | gate U hU k ih => intro j r pre s ψ h1 hr hl; exact ih j r pre s _ h1 hr hl
  | measure b k ih =>
    intro j r pre s ψ h1 hr hl
    simp only [runC]
    rw [expect_add, ih true j r pre s _ (h1 _) hr hl, ih false j r pre s _ (h1 _) hr hl]
  | qquery x put hk k ih =>
    intro j r pre s ψ h1 hr hl
    simp only [QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at h1
    exact ih j r pre s _ h1 hr hl
  | query q k ih =>
    intro j r pre s ψ h1 hr hl
    have hG (v) : G φ E (pre ++ v) s = (ciph E (fill φ s pre)).answer := by simp only [G, fill_pre hl]
    cases q with
    | call c => simp only [runC, hG]; exact ih _ j r pre s ψ (h1 _) hr hl
    | super u => simp only [runC, hG]; exact ih _ j r pre s _ (h1 _) hr hl
    | ask q =>
      cases q with
      | ro q => exact ih _ j r pre s ψ (h1 _) hr hl
      | tree mu δ =>
        have h1' : 1 ≤ j ∧ ∀ a, (k a).Asks C.isTree (j - 1) := h1
        obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [runC, hT, hV, expect_bind, expect_pure]
        rw [expect_comm (draws _ _), hφ (mu, δ)]
        congr 1; funext x
        rw [draws_succ]
        refine avg_congr fun w => ?_
        have := ih x.1 (j - 1) r (pre ++ [w]) (s ++ [((mu, δ), x.1)]) ψ (h1'.2 _) (by omega) (by simp [hl])
        rw [fill_snoc hl, ciph, List.foldl_append] at this
        simp only [List.append_assoc, List.cons_append, List.nil_append] at this
        exact this

theorem after_big {m r : Nat} (g : Orc (THist C) C.P.lam 128) (B : C.QAdv C.TreeSig d Bool) : ∀ (s : THist C) (ψ), Big φ m r s →
    runC H (hV C H) g g B s ψ Kb ≤ runC H (hV C H) g g B s ψ fun _ s χ => ind (Big φ m r s) * qnorm χ := by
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
      | tree mu δ =>
        simp only [runC, hV, expect_bind, expect_pure]
        exact expect_mono _ fun _ => ih _ _ _ (big_append h _)

theorem asks_zero {α : Type} {P : TreeQ C → Bool} {q} {k : C.TreeSig.R q → C.QAdv C.TreeSig d α}
    (h : QProg.Asks (.query (.ask q) k : C.QAdv C.TreeSig d α) P 0) : P q = false ∧ ∀ r, (k r).Asks P 0 := by
  unfold QProg.Asks QProg.AtMost at h
  cases e : P q <;> simp only [e, ite_true, Bool.false_eq_true, ite_false] at h
  · exact ⟨rfl, h⟩
  · omega

theorem until_big {m r : Nat} {g g' : Orc (THist C) C.P.lam 128}
    (ok : ∀ mu δ, C.isWideTree (.tree mu δ) = false → All (fun x => Ok φ ((mu, δ), x.1)) (U (tcall C H (mu, δ))))
    (e : ∀ s, ¬Big φ m r s → (∀ a ∈ s, Ok φ a) → g' s = g s) (B : C.QAdv C.TreeSig d Bool) :
    ∀ (s : THist C) (ψ), B.Asks C.isWideTree 0 → (∀ a ∈ s, Ok φ a) →
      runC H (hV C H) g g B s ψ Kb ≤ runC H (hV C H) g' g' B s ψ Kb +
        runC H (hV C H) g g B s ψ fun _ s χ => ind (Big φ m r s) * qnorm χ := by
  induction B with
  | pure a =>
    intro s ψ _ _
    have := Rat.mul_nonneg (ind_nonneg (Big φ m r s)) (qnorm_nonneg ψ)
    simp only [runC]; grind
  | unif u k ih => intro s ψ w o; simp only [runC]; rw [← avg_add]; exact avg_mono fun i => ih i s ψ (w i) o
  | gate U hU k ih => intro s ψ w o; exact ih s _ w o
  | measure b k ih =>
    intro s ψ w o
    have := ih true s (cut b true ψ) (w _) o; have := ih false s (cut b false ψ) (w _) o; simp only [runC]; grind
  | qquery x put hk k ih =>
    intro s ψ w o
    simp only [QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, ite_false] at w
    exact ih s _ w o
  | query q k ih =>
    intro s ψ w o
    by_cases h : Big φ m r s
    · have := after_big (H := H) g (.query q k) s ψ h
      have := runC_nonneg (H := H) (h := hV C H) (Gc := g') (Gq := g') (fun a s => (Kb_QF a s).nonneg) (.query q k) s ψ
      grind
    cases q with
    | call c => simp only [runC, e s h o]; exact ih _ s _ (w _) o
    | super u => simp only [runC, e s h o]; exact ih _ s _ (w _) o
    | ask q =>
      have ⟨w1, w2⟩ := asks_zero w
      cases q with
      | ro q => exact ih _ s _ (w2 _) o
      | tree mu δ =>
        simp only [runC, hV, expect_bind, expect_pure]
        rw [← expect_add]
        refine expect_mono_on (ok mu δ w1) fun x hx => ih _ _ _ (w2 _) fun a ha => ?_
        rcases List.mem_append.1 ha with ha | ha
        · exact o a ha
        · rw [List.mem_singleton.1 ha]; exact hx

theorem forget (hP : ParamsOK C.P) (E : C.Ciph) (B : C.QAdv C.TreeSig d Bool) : ∀ (s : THist C) (ψ),
    runC H (hV C H) (ans E) (ans E) B s ψ Kb = runC H (flat H C.treeIdeal) (ans E) (ans E) B () ψ Kb := by
  induction B with
  | pure a => intro s ψ; rfl
  | unif u k ih => intro s ψ; exact avg_congr fun i => ih i s ψ
  | gate U hU k ih => intro s ψ; exact ih s _
  | measure b k ih => intro s ψ; simp only [runC, ih]
  | qquery x put hk k ih => intro s ψ; exact ih s _
  | query q k ih =>
    intro s ψ
    cases q with
    | call c => exact ih _ s _
    | super u => exact ih _ s _
    | ask q =>
      cases q with
      | ro q => exact ih _ s _
      | tree mu δ =>
        simp only [runC, ih]
        have e := link_unif (H := H) hP mu δ fun o => runC H (flat H C.treeIdeal) (ans E) (ans E) (k o) () ψ Kb
        rw [hV, flat, expect_bind, expect_bind]
        simp only [expect_pure]
        rw [e]

end Hid
open Hid
variable {B : C.QAdv C.TreeSig d Bool} {p c qs b K : Nat}

theorem treeC (hP : ParamsOK C.P) (h : Hyp C H B p c qs b K) (m : Nat) (hm : 1 ≤ m) {E} (hE : Valid E) :
    valT C H B E ≤ valG C H C.treeIdeal B E + (32 * (m + 1) * p * p + 4 * (m + 1) * c) / 2 ^ C.P.lam +
      2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat) := by
  obtain ⟨M, φ, hφ⟩ := exists_cond fun q => U (tcall C H q)
  have e1 := presample hφ E B qs qs [] [] (qinit d) h.tree (Nat.le_refl _) rfl
  have e2 := expect_mono (draws M qs) fun v => Rat.le_trans
    (until_big (H := H) (m := m) (r := qs) (g := G φ E v) (g' := cutG φ m qs E v)
      (fun mu δ w => all_ok hφ (h.ok mu δ w))
      (fun s hs o => by simp only [cutG]; rw [ite_eq_right fun k => k.elim hs fun k => k o]) B [] (qinit d) h.narrow (by simp))
    ((Rat.add_le_add_left).2 (treeD h hφ m hm (G φ E v) (G φ E v)))
  rw [expect_add, expect_const] at e2
  have e3 := (o2h (H := H) (h := hV C H) (rare (φ := φ) hE m qs) h.calls [] (qinit d)).1
  rw [forget hP] at e3
  have pos : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  have m0 : (0 : Rat) ≤ m := Rat.natCast_nonneg
  have hε : (0 : Rat) ≤ 2 * (m + 1) / 2 ^ C.P.lam := by
    rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.2 pos))
  have hp : (0 : Rat) ≤ p := Rat.natCast_nonneg
  have hc : (0 : Rat) ≤ c := Rat.natCast_nonneg
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg hε hp) hp
  have h2 := Rat.mul_nonneg hε hc
  have e4 : (32 * (m + 1) * p * p + 4 * (m + 1) * c : Rat) / 2 ^ C.P.lam =
      16 * (2 * (m + 1) / 2 ^ C.P.lam) * p * p + 2 * (2 * (m + 1) / 2 ^ C.P.lam) * c := by simp only [Rat.div_def]; grind
  generalize (2 * (m + 1) / 2 ^ C.P.lam : Rat) = ε at *
  have e5 : (if c = 0 then 8 * ε * p * p else 16 * ε * p * p + 2 * ε * c) * qnorm (qinit d) ≤ 16 * ε * p * p + 2 * ε * c := by
    have a0 : 0 ≤ (if c = 0 then 8 * ε * p * p else 16 * ε * p * p + 2 * ε * c) ∧
        (if c = 0 then 8 * ε * p * p else 16 * ε * p * p + 2 * ε * c) ≤ 16 * ε * p * p + 2 * ε * c := by
      split <;> constructor <;> grind
    have := Rat.mul_le_mul_of_nonneg_left (qn_qinit (d := d)) a0.1
    grind
  unfold valT valG
  rw [e4]
  have e1' : runC H (hT C H) Cipher.answer Cipher.answer B E (qinit d) Kb = (draws M qs).expect
    fun v => runC H (hV C H) (G φ E v) (G φ E v) B [] (qinit d) Kb := e1
  rw [e1']
  grind

end Faest.QI.Tr
