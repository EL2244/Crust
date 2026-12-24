import Faest.Proof.SepDefs
import Faest.Proof.NoCounter
import Faest.Proof.SanityWire
import Faest.Proof.IdealPrp
/-! The oracle and the relative games are the intended ones. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal Ideal.Forge Ideal.Sane

theorem prob_mod {m n : Nat} (h : n ≤ m) :
    ((bits m).bind fun r => .pure (r.toNat % 2 ^ n == 0) : Prog Sig.empty Bool).prob = 1 / 2 ^ n := by
  rw [prob_eq, expect_bind, expect_bits, ← avg_ind_setWidth_eq h 0]
  refine avg_congr fun r => ind_congr ?_
  rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth]; rfl

theorem atMost_again {S : Sig} (q : S.Q) (r : S.R q) (p : S.Q → Bool) (n m) :
    (again q n).AtMost p m ↔ (p q → n ≤ m) := by
  induction n generalizing m with
  | zero => exact ⟨fun _ _ => Nat.zero_le _, fun _ => trivial⟩
  | succ n ih =>
    show (if p q then _ else _) ↔ _
    split
    · next h => exact ⟨fun g _ => by have := (ih _).1 (g.2 r) h; omega,
        fun g => ⟨by have := g h; omega, fun _ => (ih _).2 fun _ => by have := g h; omega⟩⟩
    · next h => exact ⟨fun _ g => absurd g h, fun _ _ => (ih _).2 fun g => absurd g h⟩

variable {C : Ctx} {X S : Sig} {α : Type}

theorem mean_const (D : C.Law X) (f : C.Ciph → Rat) : D.mean (fun E _ => f E) = icm f := by
  simp only [Law.mean, expect_const]

def widen : (q : (S.cipher C.P.lam 128).Q) → C.RAdv X S ((S.cipher C.P.lam 128).R q)
  | .inl q => ask (S := (S.plus X).cipher C.P.lam 128) (.inl (.inl q))
  | .inr c => ask (S := (S.plus X).cipher C.P.lam 128) (.inr c)

theorem inWorld_widen (B : C.Adv S α) (E x) : Prog.inWorld (X := X) (B.lift widen) E x = B.given E := by
  unfold inWorld answer given
  rw [lift_lift, lift_lift]; congr 1; funext q; cases q <;> rfl

theorem widen_bounded {A : C.IForger} {Q qs t} (h : C.IBounded A Q qs t) :
    C.RBounded (X := X) (fun pk => (A pk).lift widen) Q qs t := fun pk => by
  refine ⟨fun g => AtMost.lift (fun q => ?_) ((h pk).1 g), AtMost.lift (fun q => ?_) (h pk).2.1,
    AtMost.lift (fun q => ?_) (h pk).2.2⟩
  all_goals cases q <;> exact atMost_ask (S := (C.WSig.plus X).cipher C.P.lam 128) _

theorem euf_eq (D : C.Law X) (det) (A : C.RForger X) (A' : C.IForger)
    (h : ∀ E x pk, (A pk).inWorld E x = (A' pk).given E) : D.euf det A = C.advIdeal det false A' := by
  simp only [Law.euf, h]; exact mean_const D _

namespace Pins

theorem complete (h : C.Provable) : C.CSComplete fun pk _ w => C.consAt pk w 1 := by
  have e2 (V w : Vector C.K C.P.ell) : Vector.zipWith ([·, ·]) V w = Vector.ofFn fun i => [V[i], w[i]] := by ext1 i hi; simp
  refine ⟨fun pk V w => ?_, fun pk V w Δ => ?_, fun pk _ k hk => h.2.1 pk k hk⟩
  · rw [polys, ← e2]; exact (h.2.2 pk V w).1.symm
  · have e1 : (Vector.zipWith (· + · * Δ) V w).map (·, 1) = Vector.ofFn fun i => (V[i] + w[i] * Δ, 1) := by
      ext1 i hi; simp
    have := (h.2.2 pk V w).2 Δ
    rw [e2, consAt, e1] at this
    rw [this, polys]
    congr 1
    funext p f
    simp only [low7, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    grind

theorem sim_ro {α : Type} (det k pk) (p : Prog C.O α) (s) :
    (p.lift fun q => ask (S := C.WSig) (.ro q)).simulate (C.wireOracles det k pk) s = p.bind fun o => .pure (o, s) := by
  induction p with
  | pure a => rfl
  | unif n g ih => simp only [lift_unif, simulate_unif, unif_bind, ih]
  | query q g ih =>
    show Prog.query q _ = Prog.query q _
    congr 1; funext r; exact ih r

theorem wins (hP : ParamsOK C.P) (hT : C.TablesOK) (h : C.Provable) (det) :
    1 - (1 - C.padm) ^ 2 ^ 32 ≤ C.advEUFWire det C.wireForger := by
  unfold advEUFWire
  rw [probROM_eq]
  simp only [bind_eq, pure_eq, wp_bind, wp_keyGen]
  refine le_expect_on keyGen_valid fun kp hk => ?_
  have hex : ∃ k, C.validKey kp.2 k = true := ⟨_, hk⟩
  have hv : C.validKey kp.2 (C.findKey kp.2) = true := by
    unfold findKey; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  simp only [wireForger, simulate_bind, sim_ro, simulate_pure, wp_bind, wp_pure, List.map_nil, List.contains_nil,
    Bool.not_false, Bool.and_true]
  rw [← sign_none (C.findKey kp.2) kp.2 [] 0]
  have all := run_evalIn (noCoin_sign (C.findKey kp.2) kp.2 [] 0) []
  have ok := fun c σ => sign_verify_of hP hT (complete h) hv (c := c) (msg := []) (rho := 0) (σ := σ)
  generalize C.sign (C.findKey kp.2) kp.2 [] 0 = p at all ok ⊢
  have e := Prp.expect_not (Faest.run p []) fun r => ind (r.1 = none)
  refine Rat.le_trans (Prp.le_of_eq' e.symm) (wp_mono_on all ?_)
  rintro ⟨o, c⟩ hr
  cases o with
  | none => rw [ind_true rfl, Rat.sub_self]; exact wp_nonneg _ _ fun _ => ind_nonneg _
  | some σ =>
    simp only [Option.map_some, Option.getD_some, verifyBits, Signature.parse_toBits]
    rw [wp_of_evalIn (ok c σ hr), ind_true (p := true = true) rfl, ind_false nofun]
    decide +kernel

theorem atMost_pad {S : Sig} {α} (q : S.Q) (r : S.R q) (p : S.Q → Bool) (n m) (a : α) :
    ((again q n).bind fun _ => .pure a).AtMost p m ↔ (p q → n ≤ m) := by
  rw [← atMost_again q r p n m]
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp only [again, query_bind, atMost_query, ih]

theorem prob_range (p : Prog Sig.empty Bool) : 0 ≤ p.prob ∧ p.prob ≤ 1 := by
  rw [prob_eq]; exact ⟨expect_nonneg _ fun _ => ind_nonneg _, expect_le _ fun _ => ind_le_one _⟩

theorem mean_range (D : C.Law X) {f} (h : ∀ E x, 0 ≤ f E x ∧ f E x ≤ 1) : 0 ≤ D.mean f ∧ D.mean f ≤ 1 :=
  ⟨expect_nonneg _ fun E => expect_nonneg _ fun x => (h E x).1, expect_le _ fun E => expect_le _ fun x => (h E x).2⟩

theorem prp_le_one (D : C.Law X) (B) : D.prp 0 B ≤ 1 := by
  have h1 : _ ∧ D.prpReal B ≤ 1 := mean_range D fun _ _ => prob_range _
  have h2 : 0 ≤ D.prpIdeal B ∧ _ := mean_range D fun _ _ => prob_range _
  unfold Law.prp; grind

theorem ow_le_one (D : C.Law X) (I) : D.ow I ≤ 1 := (mean_range D fun _ _ => prob_range _).2
theorem inj_le_one (D : C.Law X) (J) : D.inj J ≤ 1 := (mean_range D fun _ _ => prob_range _).2

theorem prg_le_one (D : C.Law X) (Y B) : D.prg Y 0 B ≤ 1 := by
  have h (r) := mean_range D (f := fun E x => C.prgProb Y r fun pk => (B pk).inWorld E x) fun _ _ => prob_range _
  have h1 := h true
  have h2 := h false
  simp only [Law.prg]; grind

end Pins
end Faest.Sep

namespace Faest
open Prog Ctx Faest.Sep

theorem brkShape : BrkShape := fun s T b owf ext cons a _ ha => by
  have hg : Ctx.g { faest s T b with owf := owf, ext := ext, cons := cons } =
      (if (faest s T b).P.em then 1 else 2) + if (faest s T b).P.lam = 128 then 0 else 1 := by
    show (nblk ((if s.params.em then 2 else 4) * s.params.lam) - 1).log2 + 1 =
      (if s.params.em then 1 else 2) + if s.params.lam = 128 then 0 else 1
    clear ha owf ext cons; clear T; cases s <;> decide +kernel
  change Ctx.g ?C = (if (?C).P.em then 1 else 2) + if (?C).P.lam = 128 then 0 else 1 at hg
  change a < (Ctx.P { faest s T b with owf := owf, ext := ext, cons := cons }).lam at ha
  generalize ({ faest s T b with owf := owf, ext := ext, cons := cons } : Ctx) = C at ha hg
  refine ⟨fun E s q => ?_, prob_mod (Nat.le_of_lt ha), prob_mod (by rw [hg]; split <;> split <;> decide), hg⟩
  have e : (C.withE E).aligned q.iv = C.aligned q.iv := rfl
  simp only [brk, e]
  by_cases h : q.s = s
  · rw [ite_eq_left h]
    refine ⟨by simp [h], fun r hr => ?_, fun hr r ho => ?_⟩
    · split at hr
      · have := List.find?_some (Option.some.inj hr)
        simp only [Bool.and_eq_true, beq_iff_eq, and_true] at this
        exact ⟨‹_›, this.1, this.2⟩
      · cases hr
    · rw [ite_eq_left ho.1] at hr
      refine List.find?_eq_none.1 (Option.some.inj hr) r (mem_allBits r) ?_
      simp only [Bool.and_eq_true, beq_iff_eq, and_true]
      exact ⟨ho.2.1, ho.2.2⟩
  · rw [ite_eq_right h]
    exact ⟨by simp [h], nofun, nofun⟩

theorem relativeGames : RelativeGames := fun s T b owf ext cons a _ _ => by
  have hg := (good s T b).withF owf ext cons
  have h2 : (1 - Ctx.padm { faest s T b with owf := owf, ext := ext, cons := cons }) ^ 2 ^ 32 ≤ 1 / 4 :=
    Rat.le_trans (epsNone_eq (faest s T b) ▸ epsNone_le s T b) (by decide +kernel)
  generalize ({ faest s T b with owf := owf, ext := ext, cons := cons } : Ctx) = C at hg h2
  refine ⟨fun X n Q qs t => ⟨fun x => ?_, fun m => ?_, fun x r => ?_, fun c => ?_⟩,
    fun X D => ⟨euf_eq D, fun B B' h => ?_⟩, fun hT hp R det t h => ?_⟩
  · let r : C.Ans := 0
    exact ⟨fun h => (Pins.atMost_pad _ r _ n _ _).1 ((h ⟨0, 0⟩).1 x.tag) (by simp [WQ.isRO]),
      fun h _ => ⟨fun _ => (Pins.atMost_pad _ r _ n _ _).2 fun _ => h, (Pins.atMost_pad _ r _ n _ _).2 nofun,
        (Pins.atMost_pad _ r _ n _ _).2 nofun⟩⟩
  · let r : Option Bits := none
    exact ⟨fun h => (Pins.atMost_pad _ r _ n _ _).1 (h ⟨0, 0⟩).2.1 rfl,
      fun h _ => ⟨fun _ => (Pins.atMost_pad _ r _ n _ _).2 nofun, (Pins.atMost_pad _ r _ n _ _).2 fun _ => h,
        (Pins.atMost_pad _ r _ n _ _).2 nofun⟩⟩
  · have e := Pins.atMost_pad (S := (C.WSig.plus X).cipher C.P.lam 128) (α := Bits × Bits) (.inl (.inr x)) r
    exact ⟨fun h => (e _ n _ _).1 (h ⟨0, 0⟩).2.2 rfl,
      fun h _ => ⟨fun _ => (e _ n _ _).2 nofun, (e _ n _ _).2 nofun, (e _ n _ _).2 fun _ => h⟩⟩
  · let r : Block := 0
    exact ⟨fun h => (Pins.atMost_pad _ r _ n _ _).1 (h ⟨0, 0⟩).2.2 rfl,
      fun h _ => ⟨fun _ => (Pins.atMost_pad _ r _ n _ _).2 nofun, (Pins.atMost_pad _ r _ n _ _).2 nofun,
        (Pins.atMost_pad _ r _ n _ _).2 fun _ => h⟩⟩
  · simp only [Law.prp, Law.prpReal, Law.prpIdeal, h, mean_const, implies_true, and_self]
  · have hA := Ideal.Sane.winner_bounded hg.params fun t => by
      have := hg.sizes
      cases t <;> simp only [signCost] <;> omega
    have h1 := (h Sig.empty (fun _ => .pure fun e => nomatch e) _ (widen_bounded hA)).2.2.2.2 1 1 1 1
      (by decide) (by decide) (by decide) (by decide) (fun B _ => Pins.prp_le_one _ B) (fun I _ => Pins.ow_le_one _ I)
      (fun B _ => Pins.prg_le_one _ _ B) fun _ J _ => Pins.inj_le_one _ J
    rw [euf_eq _ det _ _ fun E x pk => inWorld_widen _ E x] at h1
    have hw : 1 - (1 - C.padm) ^ 2 ^ 32 ≤ C.advIdeal det false (Ideal.Sane.winner C) :=
      le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun E _ => by
        have := Pins.wins (C := C.withE E) hg.params ⟨hT.1, hT.2, hT.3, hT.4⟩ hp det
        rwa [← Ideal.Sane.given_winner] at this
    simp only [Rat.zero_mul, ite_self, Rat.zero_add] at h1
    generalize (1 - C.padm) ^ 2 ^ 32 = z at hw h2
    generalize C.advIdeal det false _ = y at hw h1
    clear h hA
    grind

end Faest
