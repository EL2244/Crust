import Faest.Proof.AuxDefs
import Faest.Proof.LazyPerm
import Faest.Proof.Bits
import Faest.Proof.ProbAtMost
import Faest.Spec.OwPrp
/-! One-wayness from PRP security. -/
namespace Faest
namespace OwPrp
open Prog Enum
attribute [local irreducible] lazyPerm avg card

theorem noOracle_lift {S : Sig} {α : Type} (p : Prog Sig.empty α) (g : (q : S.Q) → Prog Sig.empty (S.R q)) :
    (p.noOracle (S := S)).lift g = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

theorem noOracle_simulate {S : Sig} {α σ : Type} (p : Prog Sig.empty α) (h : Handler S Sig.empty σ) (s : σ) :
    (p.noOracle (S := S)).simulate h s = p.bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q => exact nomatch q

theorem noOracle_atMost {S : Sig} {α : Type} (p : Prog Sig.empty α) (P : S.Q → Bool) :
    AtMost P (p.noOracle (S := S)) 0 := atMost_lift_zero (fun q => Empty.elim q) p

theorem mapList_lift_pure (E : Block → Block) (l : List Block) :
    (mapList (ask (S := PrpSig)) l).lift (S' := Sig.empty) (fun x => .pure (E x)) = .pure (l.map E) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mapList, lift_bind, ih]; rfl

abbrev Tbl := List (Block × Block)
abbrev askAll (l : List Block) (t : Tbl) : Prog Sig.empty (List Block × Tbl) :=
  (mapList (ask (S := PrpSig)) l).simulate (S := PrpSig) lazyPerm t

theorem askAll_one (a : Block) (t : Tbl) :
    askAll [a] t = (lazyPerm a t).bind fun r => .pure ([r.1], r.2) := by
  simp [askAll, mapList, ask]
theorem askAll_two (a b : Block) (t : Tbl) :
    askAll [a, b] t = (lazyPerm a t).bind fun r => (lazyPerm b r.2).bind fun r' =>
      .pure ([r.1, r'.1], r'.2) := by
  simp [askAll, mapList, ask]

/-- `N / (N − n)` -/
def cf (n : Nat) : Rat := 2 ^ 128 / (2 ^ 128 - n)

theorem lookup_cons_ne {a b y : Block} {t : Tbl} (h : b ≠ a) (hb : t.lookup b = none) :
    List.lookup b ((a, y) :: t) = none := by
  rw [List.lookup_cons, beq_false_of_ne h]; exact hb

theorem askAll_one_le {a : Block} {t : Tbl} {n : Nat} (ha : t.lookup a = none) (hn : t.length = n)
    (h3 : n ≤ 3) {f : List Block → Rat} (hf : ∀ r, 0 ≤ f r) :
    (askAll [a] t).expect (fun r => f r.1) ≤ cf n * avg fun y => f [y] := by
  rw [askAll_one, expect_bind, ← hn]
  exact lazyPerm_fresh_le ha (by omega) (f := fun r => f [r.1]) fun _ => hf _

theorem askAll_two_le {a b : Block} {t : Tbl} {n : Nat} (hab : b ≠ a) (ha : t.lookup a = none)
    (hb : t.lookup b = none) (hn : t.length = n) (h3 : n ≤ 2) {f : List Block → Rat} (hf : ∀ r, 0 ≤ f r) :
    (askAll [a, b] t).expect (fun r => f r.1) ≤ cf n * (cf (n + 1) * avg fun p : Block × Block => f [p.1, p.2]) := by
  rw [askAll_two, expect_bind]
  refine Rat.le_trans (lazyPerm_fresh_le ha (by omega) fun _ => expect_nonneg _ fun _ => hf _) ?_
  rw [hn, avg_prod, ← avg_mul_left (cf (n + 1))]
  refine Rat.mul_le_mul_of_nonneg_left (avg_mono fun y => ?_) ?_
  · have := askAll_one_le (a := b) (t := (a, y) :: t) (n := n + 1) (lookup_cons_ne hab hb) (by simp [hn])
      (by omega) (f := fun l => f (y :: l)) fun _ => hf _
    rw [askAll_one, expect_bind] at this
    simp only [expect_bind, expect_pure] at this ⊢
    exact this
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide +kernel

theorem all_askAll_one (a : Block) : All (fun r => ∃ y, r.2 = [(a, y)]) (askAll [a] []) := by
  rw [askAll_one]
  exact (all_lazyPerm_fresh rfl (by decide)).bind fun r hr => ⟨_, hr.2⟩

theorem all_askAll_two {a b : Block} (hab : b ≠ a) :
    All (fun r => ∃ y z, r.2 = [(b, z), (a, y)]) (askAll [a, b] []) := by
  rw [askAll_two]
  refine (all_lazyPerm_fresh rfl (by decide)).bind fun r hr => ?_
  rw [hr.2]
  exact (all_lazyPerm_fresh (lookup_cons_ne hab rfl) (by simp)).bind fun r' hr' => ⟨_, _, hr'.2⟩

theorem xor_ne (x : Block) {c d : Block} (h : c ≠ d) : x ^^^ c ≠ x ^^^ d := fun e =>
  h ((BitVec.xor_right_inj x).1 e)

theorem join_inj {m : Nat} {l l' : List Block} (h : m = l.length * 128) (hl : l.length = l'.length)
    (e : ofBits m (bitsL l) = ofBits m (bitsL l')) : l = l' := by
  have := congrArg toBits e
  rw [toBits_ofBits (by simp [h]), toBits_ofBits (by simp [h, hl])] at this
  exact bitsL_inj hl this

variable (C : Ctx) (β : Nat) (I : PK C.P → Prog Sig.empty C.Key)

/-- Success probability of the inverter on `(x, y)`. -/
noncomputable def succ (x : BitVec C.P.nx) (y : BitVec C.P.ny) : Rat :=
  (I ⟨x, y⟩).expect fun k' => ind (C.validKey ⟨x, y⟩ k' = true)

noncomputable def same : Rat := avg fun x : BitVec C.P.nx => avg fun k : C.Key =>
  (I ⟨x, C.owf x k⟩).expect fun k' => ind (C.validKey ⟨x, C.owf x k⟩ k' = true ∧ k' = k)

theorem succ_nonneg (x y) : 0 ≤ succ C I x y := expect_nonneg _ fun _ => ind_nonneg _

theorem avg_succ : (avg fun x => avg fun y => succ C I x y) = 2 ^ C.P.lam / 2 ^ C.P.ny * same C I := by
  rw [same, ← avg_mul_left]
  refine avg_congr fun x => ?_
  have := avg_same_key (C.owf x) (fun y => I ⟨x, y⟩) (fun y k => C.validKey ⟨x, y⟩ k = true)
    (fun y k h => by simp [Ctx.validKey] at h; exact h.2)
  simp only [card_bitVec, Rat.natCast_pow, Rat.natCast_ofNat] at this
  exact this

variable {C β}

theorem real1 (h : C.OwfIsE β) :
    C.prpReal (C.owPrp1 β I) = avg fun x => avg fun k => succ C I x (C.owf x k) := by
  rw [avg_comm]
  simp only [Ctx.prpReal, Ctx.owPrp1, Ctx.owRun, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits,
    lift_bind, lift_bits, lift_pure, noOracle_lift, expect_pure, succ]
  refine avg_congr fun k => avg_congr fun x => ?_
  erw [mapList_lift_pure (C.E k)]
  rw [expect_pure, h.2]

theorem real2 (h : C.OwfIsE β) : same C I ≤ C.prpReal (C.owPrp2 β I) := by
  rw [same, avg_comm]
  simp only [Ctx.prpReal, Ctx.owPrp2, Ctx.owRun, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits,
    lift_bind, lift_bits, lift_pure, noOracle_lift, expect_pure]
  refine avg_mono fun k => avg_mono fun x => ?_
  erw [mapList_lift_pure (C.E k), mapList_lift_pure (C.E k)]
  simp only [expect_pure, ← h.2]
  refine expect_mono _ fun k' => ind_mono ?_
  rintro ⟨h1, rfl⟩; simp [h1]

theorem ideal1_eq : prpIdeal (C.owPrp1 β I) = avg fun x =>
    (askAll (C.owPoints β 0 x) []).expect fun r => succ C I x (ofBits _ (bitsL r.1)) := by
  simp only [prpIdeal, Ctx.owPrp1, Ctx.owRun, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits,
    simulate_bind, simulate_bits, simulate_pure, noOracle_simulate, expect_pure, succ, askAll]

theorem ideal2_eq : prpIdeal (C.owPrp2 β I) = avg fun x =>
    (askAll (C.owPoints β 0 x) []).expect fun r =>
      (I ⟨x, ofBits _ (bitsL r.1)⟩).expect fun k' =>
        (askAll (C.owPoints β β x) r.2).expect fun r' =>
          ind ((C.validKey ⟨x, ofBits _ (bitsL r.1)⟩ k' && r'.1 == (C.owPoints β β x).map (C.E k')) = true) := by
  simp only [prpIdeal, Ctx.owPrp2, Ctx.owRun, prob_eq, bind_eq, pure_eq, expect_bind, expect_bits,
    simulate_bind, simulate_bits, simulate_pure, noOracle_simulate, expect_pure, askAll]

theorem pts1 (o : Nat) (x) : C.owPoints 1 o x = [x.setWidth 128 ^^^ BitVec.ofNat 128 o] := rfl
theorem pts2 (o : Nat) (x) : C.owPoints 2 o x =
    [x.setWidth 128 ^^^ BitVec.ofNat 128 o, x.setWidth 128 ^^^ BitVec.ofNat 128 (o + 1)] := rfl

theorem ideal1_le (hβ : β = 1 ∨ β = 2) (h : C.OwfIsE β) :
    prpIdeal (C.owPrp1 β I) ≤ C.owKappa β * same C I := by
  rw [ideal1_eq]
  have hs := avg_succ C I
  have hny := h.1
  rcases hβ with rfl | rfl
  · have : C.owKappa 1 * same C I = avg fun x => cf 0 * avg fun y => succ C I x y := by
      have h0 : cf 0 = 1 := by decide +kernel
      rw [avg_mul_left, hs, h0, Rat.one_mul, hny]; rfl
    rw [this]
    refine avg_mono fun x => ?_
    rw [pts1, ← avg_inj_card (fun y : Block => ofBits C.P.ny (bitsL [y])) (by simp [hny])
      (fun a b e => by simpa using join_inj (l := [a]) (l' := [b]) (by rw [hny]; rfl) rfl e)]
    exact askAll_one_le (n := 0) rfl rfl (by omega) (f := fun l => succ C I x (ofBits _ (bitsL l)))
      fun _ => succ_nonneg ..
  · have : C.owKappa 2 * same C I = avg fun x => cf 0 * (cf (0 + 1) * avg fun y => succ C I x y) := by
      have h0 : cf 0 = 1 := by decide +kernel
      have h1 : cf (0 + 1) / 2 ^ (128 * 2) = 1 / (2 ^ 128 * (2 ^ 128 - 1)) := by decide +kernel
      have h2 : C.owKappa 2 = 2 ^ C.P.lam * (1 / (2 ^ 128 * (2 ^ 128 - 1))) := by
        simp only [Ctx.owKappa, Rat.div_def, Rat.one_mul]; rfl
      rw [avg_mul_left, avg_mul_left, hs, h0, Rat.one_mul, hny, h2, ← h1]
      generalize cf (0 + 1) = c; generalize (2 : Rat) ^ (128 * 2) = d
      simp only [Rat.div_def]; grind
    rw [this]
    refine avg_mono fun x => ?_
    rw [pts2, ← avg_inj_card (fun p : Block × Block => ofBits C.P.ny (bitsL [p.1, p.2]))
      (by simp only [card_prod, card_bitVec, hny])
      (fun a b e => by
        have := join_inj (l := [a.1, a.2]) (l' := [b.1, b.2]) (hny.trans (by show 128 * 2 = 2 * 128; omega)) rfl e
        simp only [List.cons.injEq, and_true] at this; exact Prod.ext this.1 this.2)]
    exact askAll_two_le (n := 0) (xor_ne _ (by decide)) rfl rfl rfl (by omega)
      (f := fun l => succ C I x (ofBits _ (bitsL l))) fun _ => succ_nonneg ..

theorem ideal2_le (hβ : β = 1 ∨ β = 2) : prpIdeal (C.owPrp2 β I) ≤ Ctx.owEps0 β := by
  rw [ideal2_eq]
  refine avg_le fun x => ?_
  rcases hβ with rfl | rfl
  · rw [pts1]
    refine expect_le_on (all_askAll_one _) fun r ⟨y, hr⟩ => expect_le _ fun k' => ?_
    rw [hr, pts1]
    refine Rat.le_trans (expect_mono _ fun r' => ind_mono (q := r'.1 = _) fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2) ?_
    refine Rat.le_trans (askAll_one_le (n := 1) (lookup_cons_ne (xor_ne _ (by decide)) rfl) rfl (by omega)
      (f := fun l => ind (l = _)) fun _ => ind_nonneg _) ?_
    simp only [List.map, List.cons.injEq, and_true, avg_ind_eq, card_bitVec]
    decide +kernel
  · rw [pts2]
    refine expect_le_on (all_askAll_two (xor_ne _ (by decide))) fun r ⟨y, z, hr⟩ => expect_le _ fun k' => ?_
    rw [hr, pts2]
    refine Rat.le_trans (expect_mono _ fun r' => ind_mono (q := r'.1 = _) fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2) ?_
    refine Rat.le_trans (askAll_two_le (n := 2) (xor_ne _ (by decide))
      (lookup_cons_ne (xor_ne _ (by decide)) (lookup_cons_ne (xor_ne _ (by decide)) rfl))
      (lookup_cons_ne (xor_ne _ (by decide)) (lookup_cons_ne (xor_ne _ (by decide)) rfl)) rfl (by omega)
      (f := fun l => ind (l = _)) fun _ => ind_nonneg _) ?_
    have : ∀ u v : Block, (avg fun p : Block × Block => ind ([p.1, p.2] = [u, v])) =
        1 / card (Block × Block) := fun u v => by
      rw [← avg_ind_eq (u, v)]
      exact avg_congr fun p => ind_congr (by simp [Prod.ext_iff])
    simp only [List.map, this, card_prod, card_bitVec]
    decide +kernel

theorem le_adv (η : Rat) (B : Prog PrpSig Bool) : C.prpReal B ≤ C.advPRP η B + (1 + η) * prpIdeal B := by
  unfold Ctx.advPRP; grind

end OwPrp

open OwPrp Prog in
/-- One-wayness of `x, E_k(x) [, E_k(x ⊕ 1)]` from the PRP security of `E`. -/
theorem Ctx.ow_le_prp {C : Ctx} {β : Nat} (hβ : β = 1 ∨ β = 2) (hl : 2 ≤ C.P.lam) (h : C.OwfIsE β)
    (I : PK C.P → Prog Sig.empty C.Key) {η : Rat} (hη : 0 ≤ η) : C.advOW I ≤ C.owBoundPRP β I η := by
  have h0 : C.advOW I ≤ 4 / 3 * C.prpReal (C.owPrp1 β I) := by
    rw [real1 I h]
    simp only [Ctx.advOW, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure]
    exact keyGen_le C hl (g := fun a => succ C I a.2.x a.2.y) fun _ => succ_nonneg ..
  have hκ : 0 ≤ C.owKappa β := by
    have : (0 : Rat) ≤ 2 ^ C.P.lam := Rat.le_of_lt (Rat.pow_pos (by decide))
    unfold Ctx.owKappa; split <;> rw [Rat.div_def] <;> exact Rat.mul_nonneg this (by decide +kernel)
  have h1 := le_adv η (C := C) (C.owPrp1 β I)
  have h2 := le_adv η (C := C) (C.owPrp2 β I)
  have hη' : (0 : Rat) ≤ 1 + η := by grind
  have h3 := Rat.mul_le_mul_of_nonneg_left (ideal1_le I hβ h) hη'
  have h4 := Rat.mul_le_mul_of_nonneg_left (ideal2_le (C := C) I hβ) hη'
  have h5 : same C I ≤ C.advPRP η (C.owPrp2 β I) + (1 + η) * Ctx.owEps0 β := by
    have := real2 I h; grind
  have h6 := Rat.mul_le_mul_of_nonneg_left h5 (Rat.mul_nonneg hη' hκ)
  unfold Ctx.owBoundPRP
  grind

namespace Ctx
open OwPrp Prog
variable (C : Ctx) (β : Nat) (I : PK C.P → Prog Sig.empty C.Key)

theorem owAsk_count (o : Nat) (x) :
    (mapList (ask (S := PrpSig)) (C.owPoints β o x)).AtMost (fun _ => true) β := by
  have := atMost_mapList (S := PrpSig) (p := fun _ => true) (f := ask) (n := 1) (l := C.owPoints β o x)
    fun a _ => (atMost_ask a).mono (by simp)
  simpa [owPoints] using this

theorem owRun_count : (C.owRun β I).AtMost (fun _ => true) β :=
  (AtMost.bind (atMost_bits C.P.nx 0) fun x => AtMost.bind (C.owAsk_count β 0 x)
    fun _ => AtMost.map (noOracle_atMost _ _) _).mono (by omega)

/-- `D₁` makes `β` queries. -/
theorem owPrp1_count : (C.owPrp1 β I).AtMost (fun _ => true) β :=
  AtMost.map (C.owRun_count β I) fun r => C.validKey r.1 r.2

/-- `D₂` makes `2β` queries. -/
theorem owPrp2_count : (C.owPrp2 β I).AtMost (fun _ => true) (2 * β) :=
  (AtMost.bind (C.owRun_count β I) fun r => AtMost.map (C.owAsk_count β β r.1.x) _).mono (by omega)

end Ctx
end Faest
