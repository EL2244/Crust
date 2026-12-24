import Faest.QProof.IcmMuD
import Faest.QProof.IcmAvg
/-! A2: the programmed points are not noticed. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal Ctx

namespace MuC
variable {κ : Nat}

def keys (κ : Nat) : Nat → Prog Sig.empty (List (BitVec κ))
  | 0 => .pure []
  | r + 1 => (bits κ).bind fun k => (keys κ r).bind fun v => .pure (k :: v)

def prog (E : Cipher κ 128) (l : List (BitVec κ × List (Block × Block))) : Cipher κ 128 :=
  l.foldl (fun E a => program E a.1 a.2) E

/-- The cipher after the history `s`, with the keys `v`. -/
def G (E : Cipher κ 128) (v : List (BitVec κ)) : Orc Hist κ 128 := fun s => (prog E (v.zip s)).answer

theorem zip_pre {pre : List (BitVec κ)} {s : Hist} (h : pre.length = s.length) (v) : (pre ++ v).zip s = pre.zip s := by
  have := List.zip_append (r₁ := v) (r₂ := ([] : Hist)) h
  simpa using this

/-- The keys of one call are the next keys of the list. -/
theorem draw {τ : Type} (D : τ → Prog Sig.empty (List (Block × Block))) (ts : List τ) (r : Nat)
    (F : Hist → List (BitVec κ) → Rat) :
    (mapList (fun t => (bits κ).bind fun k => (D t).bind fun l => .pure (k, l)) ts).expect
      (fun ks => (keys κ r).expect fun v => F (ks.map (·.2)) (ks.map (·.1) ++ v)) =
    (keys κ (r + ts.length)).expect fun v => (mapList D ts).expect fun ls => F ls v := by
  induction ts generalizing F with
  | nil => rfl
  | cons t ts ih =>
    show _ = (keys κ (r + ts.length + 1)).expect _
    simp only [mapList, keys, expect_bind, expect_pure, List.map_cons, List.cons_append]
    congr 1; funext k
    rw [expect_comm (keys κ (r + ts.length))]
    congr 1; funext l
    exact ih fun ls v => F (l :: ls) (k :: v)

theorem ptct {E E' : Cipher κ 128} {c} (h : E'.answer c = E.answer c) : pt E' c = pt E c ∧ ct E' c = ct E c := by
  unfold pt ct; unfold Cipher.answer at h
  cases hf : c.fwd <;> simp_all

def Touch (E : Cipher κ 128) (c : CipherQ κ 128) (l : List (Block × Block)) : Bool :=
  l.any fun xy => xy.1 == pt E c || xy.2 == ct E c

theorem prog_answer {E : Cipher κ 128} (hE : Valid E) {c} (l : List (BitVec κ × List (Block × Block)))
    (h : ∀ a ∈ l, a.1 = c.key → Touch E c a.2 = false) : (prog E l).answer c = E.answer c := by
  induction l generalizing E with
  | nil => rfl
  | cons a l ih =>
    have e : (program E a.1 a.2).answer c = E.answer c := program_answer hE fun hk xy hxy => by
      have := h a (List.mem_cons_self ..) hk.symm
      simp only [Touch, List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or] at this
      exact ⟨fun e => (this xy hxy).1 e.symm, fun e => (this xy hxy).2 e.symm⟩
    have := ih (valid_program hE a.1 a.2) fun b hb hk => by
      have := h b (List.mem_cons_of_mem _ hb) hk
      simpa only [Touch, (ptct e).1, (ptct e).2] using this
    exact this.trans e

theorem keys_hit (k : BitVec κ) (P : List (Block × Block) → Bool) (r : Nat) (s : Hist) :
    (keys κ r).expect (fun v => ind (∃ a ∈ v.zip s, a.1 = k ∧ P a.2 = true)) ≤ (s.countP P : Nat) / 2 ^ κ := by
  have pos : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have nn (j : Nat) : (0 : Rat) ≤ (j : Nat) / 2 ^ κ := by
    have := div_le_div_right' (Rat.le_of_lt pos) (Rat.natCast_nonneg (a := j)); simpa [Rat.div_def] using this
  induction r generalizing s with
  | zero => simp only [keys, expect_pure]; rw [ind_false (by simp)]; exact nn _
  | succ r ih =>
    cases s with
    | nil => exact expect_le _ fun v => by rw [ind_false (by simp)]; exact nn _
    | cons l s =>
      simp only [keys, expect_bind, expect_pure, expect_bits]
      refine Rat.le_trans (avg_mono (g := fun k' => ind (P l = true) * ind (k' = k) + (s.countP P : Nat) / 2 ^ κ)
        fun k' => ?_) ?_
      · refine Rat.le_trans (expect_mono _ (g := fun v => ind (P l = true) * ind (k' = k) +
          ind (∃ a ∈ v.zip s, a.1 = k ∧ P a.2 = true)) fun v => ?_) ?_
        · rw [← ind_and]
          refine Rat.le_trans (ind_mono ?_) (ind_or_le _ _)
          rintro ⟨a, ha, h⟩
          rcases List.mem_cons.1 ha with rfl | ha
          · exact .inl ⟨h.2, h.1⟩
          · exact .inr ⟨a, ha, h⟩
        · rw [expect_add, expect_const]
          have := ih s; grind
      · rw [avg_add, avg_const, avg_mul_left, avg_ind_eq, card_bitVec, List.countP_cons]
        cases h : P l
        · rw [ind_false (by simp)]; simp
        · rw [ind_true rfl]; simp only [ite_true, Rat.natCast_add, Rat.natCast_pow, Rat.div_def]
          refine Std.le_of_eq ?_
          simp only [Rat.natCast_ofNat]; grind

theorem count_touch (E : Cipher κ 128) (c) (s : Hist) :
    s.countP (Touch E c) ≤ s.flatten.countP (·.1 = pt E c) + s.flatten.countP (·.2 = ct E c) := by
  induction s with
  | nil => simp
  | cons l s ih =>
    rw [List.countP_cons, List.flatten_cons, List.countP_append, List.countP_append]
    split
    · rename_i h
      simp only [Touch, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨xy, hxy, h⟩ := h
      rcases h with h | h
      · have : 0 < l.countP (·.1 = pt E c) := List.countP_pos_iff.2 ⟨xy, hxy, by simpa using h⟩
        omega
      · have : 0 < l.countP (·.2 = ct E c) := List.countP_pos_iff.2 ⟨xy, hxy, by simpa using h⟩
        omega
    · omega

open Classical in
/-- No programming once too many slots share a block. -/
noncomputable def cutG (m : Nat) (E : Cipher κ 128) (v : List (BitVec κ)) : Orc Hist κ 128 :=
  fun s => if Big m s then E.answer else G E v s

theorem rare {E : Cipher κ 128} (hE : Valid E) (m r : Nat) :
    Rare (keys κ r) (cutG m E) (ans E) (2 * m / 2 ^ κ) := fun s c => by
  have pos : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  by_cases hb : Big m s
  · refine expect_le _ fun v => ?_
    rw [ind_false (by simp [cutG, hb, ans])]
    have := div_le_div_right' (Rat.le_of_lt pos) (Rat.natCast_nonneg (a := 2 * m))
    simpa [Rat.div_def] using this
  · refine Rat.le_trans (expect_mono _ fun v => ind_mono fun h => ?_)
      (Rat.le_trans (keys_hit c.key (Touch E c) r s) (div_le_div_right' (Rat.le_of_lt pos) ?_))
    · refine Classical.byContradiction fun hn => h ?_
      simp only [cutG, hb, ite_false, G, ans]
      exact prog_answer hE _ fun a ha hk => by
        cases e : Touch E c a.2
        · rfl
        · exact absurd ⟨a, ha, hk, e⟩ hn
    · have h1 : ¬ m < s.flatten.countP (·.1 = pt E c) := fun h => hb ⟨_, .inl h⟩
      have h2 : ¬ m < s.flatten.countP (·.2 = ct E c) := fun h => hb ⟨_, .inr h⟩
      have := count_touch E c s
      have : s.countP (Touch E c) ≤ 2 * m := by omega
      exact_mod_cast this

theorem big_append {m : Nat} {s : Hist} (h : Big m s) (t) : Big m (s ++ t) := by
  obtain ⟨z, h⟩ := h
  refine ⟨z, ?_⟩
  simp only [List.flatten_append, List.countP_append]
  omega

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

theorem inner {α : Type} (g : α → Block) (t : List α) (f : List Block → Rat) :
    (mapList (fun x => (bits 128).bind fun y => .pure (x, y)) (t.map g)).expect (fun l => f (l.map (·.2))) =
      (mapList (fun _ => bits 128) t).expect f := by
  induction t generalizing f with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, mapList, expect_bind, expect_pure]
    congr 1; funext y; exact ih fun l => f (y :: l)

theorem outer (iv : Block) (sets : List (List (Nat × Nat))) (f : List (List Block) → Rat) :
    (mapList (fun t => mapList (fun x => (bits 128).bind fun y => .pure (x, y)) (ins iv t)) sets).expect
      (fun ls => f (ls.map fun l => l.map (·.2))) = (mapList (fun t => unifSet t) sets).expect f := by
  induction sets generalizing f with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, mapList, expect_bind, expect_pure]
    rw [unifSet, ← inner (fun tj => ivAdd iv tj.1 tj.2) t]
    congr 1; funext l; exact ih fun ls => f (l.map (·.2) :: ls)

theorem forget (E : C.Ciph) (B : C.QAdv C.MuSig d Bool) : ∀ (s : Hist) (ψ),
    runC H (hHist C H) (ans E) (ans E) B s ψ Kb = runC H (flat H (C.muOracle false)) (ans E) (ans E) B () ψ Kb := by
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
      | new mu sets =>
        simp only [runC, hHist, flat, fixH, muOracle, Ctx.hash, unifSet, expect_bind, expect_pure, ih, bind_eq, pure_eq,
          lift_bind, lift_bits, lift_pure, lift_mapList, Bool.false_eq_true, ite_false]
        congr 1; funext ivpre
        exact outer _ sets fun bl => runC H (flat H (C.muOracle false)) (ans E) (ans E) (k (ivpre, bl)) () ψ Kb

end MuC
open MuC
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {B : C.QAdv C.MuSig d Bool} {p c qs n b K : Nat}

theorem muC (h : MuHyp C H B p c qs n b K) (m : Nat) (hm : 1 ≤ m) {E} (hE : Valid E) :
    valS C H (hOut C H) B E ≤ valF C H (C.muOracle false) B E + (32 * m * p * p + 4 * m * c) / 2 ^ C.P.lam +
      2 * qs * b * (K * qs * b / 2 ^ 128 : Rat) ^ m / (fact (m + 1) : Rat) := by
  have e1 := presample (H := H) E B qs (C.P.tau * qs) [] [] (qinit d) h.new h.good (Nat.le_refl _) rfl
  have e2 := expect_mono (keys C.P.lam (C.P.tau * qs)) fun v => Rat.le_trans
    (until_big (H := H) (m := m) (g := G E v) (g' := cutG m E v) (fun s hs => by simp only [cutG, hs, ite_false]) B [] (qinit d))
    ((Rat.add_le_add_left).2 (muD h m hm (G E v) (G E v)))
  rw [expect_add, expect_const] at e2
  have e3 := (o2h (H := H) (h := hHist C H) (rare hE m (C.P.tau * qs)) h.calls [] (qinit d)).1
  rw [forget] at e3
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
  grind

end Faest.QI
