import Faest.Proof.SepHybridDefs
/-! Programs with a further oracle: running them under a handler that calls the cipher. -/
namespace Faest.Sep.Hybrid
open Prog hiding pure bind
open Ctx Ideal Ideal.Forge

section generic
variable {S S' X : Sig} {κ n : Nat} {α β σ : Type}

abbrev RS (S X : Sig) (κ n : Nat) := (S.plus X).cipher κ n

def worldAns (E : Cipher κ n) (x : X.Fn) : (q : (RS S X κ n).Q) → Prog S ((RS S X κ n).R q)
  | .inl (.inl q) => ask q
  | .inl (.inr q) => .pure (x q)
  | .inr c => .pure (E.answer c)

theorem inWorld_eq (B : Prog (RS S X κ n) α) (E x) : B.inWorld E x = B.lift (worldAns E x) := by
  unfold inWorld answer; rw [given_lift]; congr 1; funext q
  rcases q with (q | q) | q <;> rfl

theorem inWorld_bind (B : Prog (RS S X κ n) α) (f : α → Prog (RS S X κ n) β) (E x) :
    (B.bind f).inWorld E x = (B.inWorld E x).bind fun a => (f a).inWorld E x := by
  simp only [inWorld_eq, lift_bind]

def wideQ : (q : (S.cipher κ n).Q) → Prog (RS S X κ n) ((S.cipher κ n).R q)
  | .inl q => ask (S := RS S X κ n) (.inl (.inl q))
  | .inr c => ask (S := RS S X κ n) (.inr c)

/-- A program that does not use the further oracle. -/
def wide (p : Prog (S.cipher κ n) α) : Prog (RS S X κ n) α := p.lift wideQ

theorem inWorld_wide (p : Prog (S.cipher κ n) α) (E) (x : X.Fn) : (wide p).inWorld E x = p.given E := by
  rw [inWorld_eq, wide, lift_lift, given_eq]; congr 1; funext q
  cases q <;> exact lift_ask (S := RS S X κ n) _ _

theorem uses_wide {p : Prog (S.cipher κ n) α} {t} (h : p.Calls t) : (wide (X := X) p).Uses t :=
  AtMost.lift (S := S.cipher κ n) (fun q => by cases q <;> exact atMost_ask (S := RS S X κ n) _) h

theorem asks_wide {p : Prog (S.cipher κ n) α} {P t} (h : p.Asks P t) :
    (wide (X := X) p).Asks (Sum.elim P fun _ => false) t :=
  AtMost.lift (S := S.cipher κ n) (fun q => by cases q <;> exact atMost_ask (S := RS S X κ n) _) h

def pass (h : Handler S (S'.cipher κ n) σ) : Handler (RS S X κ n) (RS S' X κ n) σ
  | .inl (.inl q), s => wide (h q s)
  | .inl (.inr q), s => (ask (S := RS S' X κ n) (.inl (.inr q))).bind fun a => .pure (a, s)
  | .inr c, s => (ask (S := RS S' X κ n) (.inr c)).bind fun a => .pure (a, s)

theorem inWorld_pass (h : Handler S (S'.cipher κ n) σ) (B : Prog (RS S X κ n) α) (s E) (x : X.Fn) :
    (B.simulate (pass h) s).inWorld E x = (B.inWorld E x).simulate (fun q s => (h q s).given E) s := by
  rw [inWorld_eq, inWorld_eq, lift_simulate, simulate_lift]; congr 1; funext q s
  rcases q with (q | q) | q
  · exact ((inWorld_eq _ E x).symm.trans (inWorld_wide _ E x)).trans (simulate_ask (fun q s => (h q s).given E) q s).symm
  · rfl
  · rfl

theorem uses_pass {h : Handler S (S'.cipher κ n) σ} {P : S.Q → Bool} {a m t}
    (hh : ∀ q s, (h q s).Calls (if P q then a else 0)) {B : Prog (RS S X κ n) α}
    (h1 : B.Asks (Sum.elim P fun _ => false) m) (h2 : B.Uses t) (s) : (B.simulate (pass h) s).Uses (a * m + t) := by
  have := atMost_simulate₂ (S := RS S X κ n) (h := pass h) (c₁ := a) (c₂ := 1)
    (p' := Sum.elim Sum.isRight fun _ => true) (fun q s => by
      rcases q with (q | q) | q
      · exact uses_wide (hh q s)
      · exact (atMost_ask (S := RS S' X κ n) _).map _
      · exact (atMost_ask (S := RS S' X κ n) _).map _) h1 h2 s
  rwa [Nat.one_mul] at this

theorem asks_pass {h : Handler S (S'.cipher κ n) σ} {P : S.Q → Bool} {P' : S'.Q → Bool} {m}
    (hh : ∀ q s, (h q s).Asks P' (if P q then 1 else 0)) {B : Prog (RS S X κ n) α}
    (h1 : B.Asks (Sum.elim P fun _ => false) m) (s) : (B.simulate (pass h) s).Asks (Sum.elim P' fun _ => false) m := by
  have := atMost_simulate₂ (S := RS S X κ n) (h := pass h) (c₁ := 1) (c₂ := 0) (n₂ := 0) (p₂ := fun _ => false)
    (p' := Sum.elim (Sum.elim P' fun _ => false) fun _ => false) (fun q s => by
      rcases q with (q | q) | q
      · exact asks_wide (hh q s)
      · exact (atMost_ask (S := RS S' X κ n) _).map _
      · exact (atMost_ask (S := RS S' X κ n) _).map _) h1 (atMost_false _ 0) s
  rwa [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at this

theorem atMost_inWorld {B : Prog (RS S X κ n) α} {P m} (h : B.Asks (Sum.elim P fun _ => false) m) (E) (x : X.Fn) :
    (B.inWorld E x).AtMost P m := by
  rw [inWorld_eq]
  exact AtMost.lift (S := RS S X κ n) (fun q => by
    rcases q with (q | q) | q
    · exact atMost_ask _
    · trivial
    · trivial) h

theorem asks_none (B : Prog (RS S X κ n) α) : B.Asks (Sum.elim (fun _ => false) fun _ => false) 0 := by
  have : (Sum.elim (Sum.elim (fun _ => false) fun _ => false) fun _ => false : (RS S X κ n).Q → Bool) = fun _ => false := by
    funext q; rcases q with (q | q) | q <;> rfl
  unfold Asks; rw [this]; exact atMost_false _ _
end generic

variable {C : Ctx} {X : Sig} (D : C.Law X)

theorem mean_mono {f g} (h : ∀ E x, f E x ≤ g E x) : D.mean f ≤ D.mean g :=
  expect_mono _ fun E => expect_mono _ (h E)
theorem mean_add (f g) : D.mean (fun E x => f E x + g E x) = D.mean f + D.mean g := by
  simp only [Law.mean, icm, expect_add]
theorem mean_mul (c f) : D.mean (fun E x => c * f E x) = c * D.mean f := by
  simp only [Law.mean, icm, expect_mul_left]
theorem mean_const (c) : D.mean (fun _ _ => c) = c := by simp only [Law.mean, icm, expect_const]
theorem mean_nonneg {f} (h : ∀ E x, 0 ≤ f E x) : 0 ≤ D.mean f := mean_const D 0 ▸ mean_mono D h

theorem chain_tree (hP : ParamsOK C.P) (T : (E : C.Ciph) → X.Fn → Prog (C.withE E).TreeSig Bool) {qs} {η : Rat}
    (hη : 0 ≤ η) (hq : C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) (hT : ∀ E x, (T E x).AtMost (C.withE E).isTree qs) :
    let B (h J E x) := (C.withE E).prpAdv ((C.withE E).muAdv (T E x) h) J
    D.mean (fun E x => probROM ((T E x).lift (C.withE E).treeReal)) ≤ ((1 + η) ^ (C.P.tau * qs) * C.renyi qs) ^ C.nh *
      (D.mean (fun E x => probROM ((T E x).lift (C.withE E).treeIdeal)) + sumTo C.nh fun h => sumTo (C.P.tau * qs) fun J =>
        max 0 (D.mean (fun E x => (C.withE E).prpReal (B h J E x)) - (1 + η) * D.mean fun E x => prpIdeal (B h J E x))) := by
  intro B
  have hn := muBlocks_lt hP
  simp only [← hyb_zero (C := C.withE _) hP, ← hyb_last (C := C.withE _) hP]
  refine chain_le (P := fun h => D.mean fun E x => probROM ((T E x).lift ((C.withE E).hybHandler h)))
    (c := (1 + η) ^ (C.P.tau * qs) * C.renyi qs) ?_ (fun i => sumTo_nonneg (fun J => by grind) _) C.nh fun h hh => ?_
  · have h1 := one_le_pow' (c := 1 + η) (by grind) (C.P.tau * qs)
    have := Rat.mul_le_mul_of_nonneg_left (one_le_renyi hq hP) (c := (1 + η) ^ (C.P.tau * qs)) (by grind)
    grind
  have hB (E x) := muAdv_bounded (C := C.withE E) hP (hT E x) h
  have ⟨r1, r2⟩ := renyi_le (N := 2 ^ 128) (n := C.muBlocks) (Q := C.P.tau * qs) (Rat.pow_pos (by decide))
    (by exact_mod_cast hn) (by exact_mod_cast hq)
  have r3 := one_le_pow' r1 C.muBlocks
  have h1 := chain_le (P := fun J => D.mean fun E x => (C.withE E).keyProb ((C.withE E).muAdv (T E x) h) J)
    (a := fun J => max 0 (D.mean (fun E x => (C.withE E).prpReal (B h J E x)) - (1 + η) * D.mean fun E x => prpIdeal (B h J E x)))
    (c := (1 + η) * ((2 ^ 128 : Rat) / (2 ^ 128 - C.muBlocks)) ^ C.muBlocks)
    (by have := Rat.mul_le_mul_of_nonneg_left r3 (c := 1 + η) (by grind); grind) (fun J => by grind) (C.P.tau * qs)
    fun J _ => by
      simp only [← prpReal_prpAdv _ J]
      exact le_of_adv hη r3 (Rat.le_trans (mean_mono D fun E x => prpIdeal_prpAdv (hB E x).2 hn J)
        (mean_mul D _ _ ▸ Rat.le_refl))
  have e0 (E x) : (C.withE E).keyProb ((C.withE E).muAdv (T E x) h) 0 = _ :=
    (keyProb_zero _).trans (muAdv_real (C := C.withE E) hP _ hh)
  have e1 (E x) : (C.withE E).keyProb ((C.withE E).muAdv (T E x) h) (C.P.tau * qs) = _ :=
    (keyProb_last (hB E x)).trans (muAdv_ideal (C := C.withE E) hP _ h)
  simp only [e0, e1, mul_pow'] at h1
  refine Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left r2 (Rat.pow_nonneg (by grind))) (Rat.add_nonneg (mean_nonneg D fun E x => ?_)
      (sumTo_nonneg (fun J => by grind) _)))
  rw [probROM_eq]; exact wp_nonneg _ _ fun _ => ind_nonneg _

end Faest.Sep.Hybrid
