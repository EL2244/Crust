import Model.Skel.FSHop1
import Model.Skel.FSHop3
import Model.Skel.Compose
namespace Skel
open Dist Prog
set_option linter.unusedSectionVars false

theorem Prog.Budget.add {Q A α : Type} {c₁ c₂ : Q → Nat} {T : Prog Q A α} {n m : Nat}
    (h₁ : Budget c₁ T n) (h₂ : Budget c₂ T m) : Budget (fun q => c₁ q + c₂ q) T (n + m) := by
  induction T generalizing n m with
  | ret x => trivial
  | ask q k ih =>
    have a := h₁.1; have b := h₂.1
    exact ⟨by show c₁ q + c₂ q ≤ n + m; omega,
      fun r => (ih r (h₁.2 r) (h₂.2 r)).mono (by show _ ≤ n + m - (c₁ q + c₂ q); omega)⟩
  | coin d k ih => exact fun b hb => ih b (h₁ b hb) (h₂ b hb)

variable {Msg X Y W1 J I O KQ B F σ : Type}
  [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J]

namespace Pubs
variable (P : Pubs Msg X Y W1 I B F)

theorem forgerKO_budget (S : Sys (LQ J I O KQ) (B × Y)) (A : Prog (AQ Msg X J I O KQ) (Y ⊕ B) F)
    {qH qS : Nat} (hH : Budget AQ.isHash A qH) (hS : Budget AQ.isOpen A qS) :
    Budget (fun _ => 1) (P.forgerKO S A) (qH + qS) := by
  intro ls _
  refine (Budget.bind (m := 0) (Budget.via (fun t q => ?_) (hH.add hS) _) (fun _ => trivial))
  cases q with
  | kg q => exact fun _ _ => trivial
  | oth i o => exact fun _ _ => trivial
  | hash x =>
    simp only [implKO, askH]; split
    · trivial
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | opn i j m inp =>
    simp only [implKO, askH]; split
    · exact fun _ _ => trivial
    · exact ⟨Nat.le_refl _, fun _ _ _ => trivial⟩

theorem hop1Loss_mono {L : Nat} {p pY : Rat} (hp0 : 0 ≤ p) (hY0 : 0 ≤ pY) {t t' : Nat}
    (h : t ≤ t') (n m : Nat) : hop1Loss L p pY t n m ≤ hop1Loss L p pY t' n m :=
  loss_key hp0 hY0 _ _ _ _ (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem real_le_outer {p pY : Rat} {L : Nat} (hne : P.uY.filter P.pass ≠ []) (hp0 : 0 ≤ p)
    (hY : ∀ y, (unif P.uY).Pr (fun y' => decide (y' = y)) ≤ pY)
    (hL : ∀ inp b, (P.cands inp b).length ≤ L)
    (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat)
    (hp : ∀ s j inp μ x, (Bk.opn s j inp).Pr (fun w => decide (x ∈ P.pts μ inp w.1)) ≤ p)
    (A : Prog (AQ Msg X J I O KQ) (Y ⊕ B) F) (qH qS : Nat)
    (hH : Budget AQ.isHash A qH) (hS : Budget AQ.isOpen A qS) :
    P.realWin KR Bk n A ≤ ((P.outer A).out (par (P.liftK KR) (vec (P.inner (P.told Bk)) n))).E P.lateWin
      + hop1Loss L p pY P.tbl0.length (qH + 1) qS := by
  have hY0 : 0 ≤ pY := Rat.le_trans (E_nonneg _ (fun _ => ind_nonneg _)) (hY P.tr)
  have b1 : Budget AQ.isHash (P.withMu A) (qH + 1) :=
    hH.bind (fun f => ⟨Nat.le_refl _, fun _ => trivial⟩)
  have b2 : Budget AQ.isOpen (P.withMu A) qS :=
    hS.bind (m := 0) (fun f => ⟨Nat.le_refl _, fun _ => trivial⟩)
  have hl := loss_nonneg hp0 hY0 L P.tbl0.length (qH + 1) qS
  have step : ∀ ls, (A.run (P.realStep KR Bk) ((P.tbl0, []), ls)).E (fun r =>
        if P.msg r.1 ∈ r.2.1.2 then 0 else P.verify r.2.1.1 r.1)
      ≤ ((P.outer A).run (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)).step ls).E (fun r => P.lateWin r.1)
        + hop1Loss L p pY P.tbl0.length (qH + 1) qS := by
    intro ls
    have h := P.hop1 hne hp0 hY hL KR Bk n hp (P.withMu A) (qH + 1) qS b1 b2 ((P.tbl0, []), ls)
      (fun z => P.lateWin (z.1, z.2.1)) (fun z => P.lateWin_test _)
    rw [← E_run_via] at h
    refine Rat.le_trans (le_of_eq' ?_) h
    rw [withMu, E_run_bind]
    apply E_congr; intro r
    simp only [run, realStep, E_bind, E_map, E_pure, lateWin, verify]
    split
    · exact (E_zero _).symm
    · rfl
  unfold realWin
  refine Rat.le_trans (E_mono _ step) ?_
  rw [E_add, E_const]
  have := Rat.mul_le_mul_of_nonneg_right (par KR (vec (P.told Bk) n)).init.mass_le_one hl
  simp only [Prog.out, E_map, E_bind] at *
  grind

end Pubs

/-- Everything that the theorem assumes about one key k with public part `pub k`. -/
structure KeyHyp [DecidableEq B] (P : Pubs Msg X Y W1 I B F) (KR : Sys KQ B)
    (KC KS : Sys KQ (B × Y)) (Bk : Block J I O Y B σ) (CC SC : Sys (DQ J I O) (B × Y))
    (b L t₀ : Nat) (p pY δk δb Rk R : Rat) : Prop where
  enc : P.Enc
  filter : P.uY.filter P.pass ≠ []
  out : ∀ y, (unif P.uY).Pr (fun y' => decide (y' = y)) ≤ pY
  len : ∀ inp w, (P.cands inp w).length ≤ L
  tbl : P.tbl0.length ≤ t₀
  ent : ∀ s j inp μ x, (Bk.opn s j inp).Pr (fun w => decide (x ∈ P.pts μ inp w.1)) ≤ p
  kgClose : SysClose δk (P.liftK KR) KC
  kgRenyi : HistRenyi b KC KS Rk
  blClose : SysClose δb (P.inner (P.told Bk)) CC
  blRenyi : HistRenyi b CC SC R

/-- **Forgery bound in the classical random-oracle model** (end to end, one key).

specs/moulin-signing.md, section 8: A forger against F_sign gives a key-only forger against stock ML-DSA-65 with t0 known;
proofs/moulin-majority.md, section 2: the MLWE term of the bound reads the key's distribution with no conditioning on the key
test; specs/moulin-signing.md, section 2, condition 5: for all but a 2^-202 share of matrices.

The key k is drawn from KD.  A key that fails `test` is never used.  `good` fails with chance at
most δA.  The adversary A makes at most qH hash calls and qS calls of Open on n interleaved
blocks.  The simulators KS and SC read the public part alone.  Then, with
δ = δA + hop1Loss + δk + n δb, the success ε of A and the success ε_KO of the explicit key-only
forger on the unconditioned key law satisfy (ε - δ)^(b+1) ≤ Rk · R^n · ε_KO^b whenever δ ≤ ε.
Since t fixes s, this condition restricts only efficient simulators, and cost is
not modelled.  KR must carry its own cap on calls of Convert.

Left out: quantum access to H; the step from the protocol to the functionality (MPC errors are
one more additive term); the per-block and key-generation bounds, which are hypotheses; running
time; several keys. -/
theorem fs_bound {K Pub : Type} [DecidableEq B] (KD : Dist K) (test good : K → Bool)
    (pub : K → Pub) (PP : Pub → Pubs Msg X Y W1 I B F)
    (KR : K → Sys KQ B) (KC : K → Sys KQ (B × Y)) (KS : Pub → Sys KQ (B × Y))
    (Bk : K → Block J I O Y B σ)
    (CC : K → Sys (DQ J I O) (B × Y)) (SC : Pub → Sys (DQ J I O) (B × Y))
    {uK : List KQ} {uC : List (DQ J I O)} {uB : List (B × Y)}
    (hK : ∀ q, q ∈ uK) (hC : ∀ q, q ∈ uC) (hn : uB.Nodup) (hB : ∀ a, a ∈ uB)
    {b L t₀ n qH qS : Nat} {p pY δA δk δb Rk R : Rat}
    (hp0 : 0 ≤ p) (hY0 : 0 ≤ pY) (hk0 : 0 ≤ δk) (hb0 : 0 ≤ δb) (hRk : 0 ≤ Rk) (hR : 0 ≤ R)
    (hgood : KD.Pr (fun k => !good k) ≤ δA)
    (H : ∀ k, test k = true → good k = true →
      KeyHyp (PP (pub k)) (KR k) (KC k) (KS (pub k)) (Bk k) (CC k) (SC (pub k))
        b L t₀ p pY δk δb Rk R)
    (A : Prog (AQ Msg X J I O KQ) (Y ⊕ B) F)
    (hH : Budget AQ.isHash A qH) (hS : Budget AQ.isOpen A qS) :
    let ε := KD.E (fun k => if test k then (PP (pub k)).realWin (KR k) (Bk k) n A else 0)
    let εKO := KD.E (fun k => (PP (pub k)).koWin
      ((PP (pub k)).forgerKO (par (KS (pub k)) (vec (SC (pub k)) n)) A))
    let δ := δA + (Pubs.hop1Loss L p pY t₀ (qH + 1) qS + (δk + n * δb))
    δ ≤ ε → (ε - δ) ^ (b+1) ≤ Rk * R ^ n * εKO ^ b := by
  intro ε εKO δ hδ
  let G (S : K → Sys (Pubs.LQ J I O KQ) (B × Y)) := KD.bind (fun k =>
    if test k && good k then (((PP (pub k)).outer A).out (S k)).map (fun r => (k, r)) else Dist.zero)
  let win : K × ((F × (Y ⊕ B)) × Pubs.Top Msg X Y) → Rat := fun z => (PP (pub z.1)).lateWin z.2
  have hw : Test win := fun z => (PP (pub z.1)).lateWin_test _
  have hC0 : 0 ≤ Rk * R ^ n := Rat.mul_nonneg hRk (Rat.pow_nonneg hR)
  have hl0 := loss_nonneg hp0 hY0 L t₀ (qH + 1) qS
  have hd0 : 0 ≤ δk + n * δb := Rat.add_nonneg hk0 (Rat.mul_nonneg Rat.natCast_nonneg hb0)
  have h1 : ε ≤ (G (fun k => par (KC k) (vec (CC k) n))).E win + δ := by
    have a : ε ≤ KD.E (fun k => (if test k && good k then
        (((PP (pub k)).outer A).out (par (KC k) (vec (CC k) n))).map (fun r => (k, r))
        else Dist.zero).E win + (Pubs.hop1Loss L p pY t₀ (qH + 1) qS + (δk + n * δb))
        + ind (!good k)) := by
      apply E_mono; intro k
      cases ht : test k with
      | false =>
        have := ind_nonneg (!good k)
        simp only [Bool.false_and, Bool.false_eq_true, if_false, E_zero_dist]; grind
      | true =>
        cases hg : good k with
        | false =>
          have : (PP (pub k)).realWin (KR k) (Bk k) n A ≤ 1 :=
            E_le_const _ zero_le_one' (fun _ _ => E_le_const _ zero_le_one' (fun r _ => by
              split
              · exact zero_le_one'
              · exact E_le_const _ zero_le_one' (fun _ _ => E_test_le_one _ (test_ind _))))
          simp only [Bool.and_false, Bool.false_eq_true, if_false, if_true, E_zero_dist,
            Bool.not_false, ind_true]; grind
        | true =>
          have Hk := H k ht hg
          have r1 := (PP (pub k)).real_le_outer Hk.filter hp0 Hk.out Hk.len (KR k) (Bk k) n Hk.ent
            A qH qS hH hS
          have r2 := (Hk.kgClose.par (Hk.blClose.vec n)) _ ((PP (pub k)).outer A) _
            (PP (pub k)).lateWin_test
          have r3 := Pubs.hop1Loss_mono (L := L) hp0 hY0 Hk.tbl (qH + 1) qS
          simp only [Bool.and_self, if_true, E_map, Bool.not_true, ind_false, win]
          grind
    rw [E_add, E_add, E_const, ← E_bind] at a
    have := Rat.mul_le_mul_of_nonneg_right KD.mass_le_one (Rat.add_nonneg hl0 hd0)
    unfold Pr at hgood
    simp only [G, δ]; grind
  have h2 : RenyiLe b (G (fun k => par (KC k) (vec (CC k) n)))
      (G (fun k => par (KS (pub k)) (vec (SC (pub k)) n))) (Rk * R ^ n) := by
    apply RenyiLe.mix KD hC0
    intro k
    cases htg : test k && good k with
    | false => exact (RenyiLe.zero_left b _).mono hC0
    | true =>
      have Hk := H k (by simp at htg; exact htg.1) (by simp at htg; exact htg.2)
      exact (par_vec_renyi hK hC hn hB Hk.kgRenyi Hk.blRenyi n _ _).map _
  have h3 : (G (fun k => par (KS (pub k)) (vec (SC (pub k)) n))).E win ≤ εKO := by
    simp only [G, E_bind]
    apply E_mono; intro k
    cases htg : test k && good k with
    | false =>
      simp only [Bool.false_eq_true, if_false, E_zero_dist]
      exact E_nonneg _ (fun _ => Pubs.verify_nonneg _ _ _)
    | true =>
      have Hk := H k (by simp at htg; exact htg.1) (by simp at htg; exact htg.2)
      simp only [if_true, E_map, win]
      exact Pubs.hop3 Hk.enc _ A
  have a1 := pow_le_pow_left (a := ε - δ) (by grind)
    (b := (G (fun k => par (KC k) (vec (CC k) n))).E win) (by grind) (b+1)
  have a3 := Rat.mul_le_mul_of_nonneg_left (pow_le_pow_left (E_test_nonneg _ hw) h3 b) hC0
  exact Rat.le_trans a1 (Rat.le_trans (h2.preserve hw) a3)

end Skel
