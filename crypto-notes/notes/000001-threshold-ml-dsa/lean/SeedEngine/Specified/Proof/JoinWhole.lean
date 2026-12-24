import SeedEngine.Specified.Proof.JoinNamed
import SeedEngine.Setup.Proof.WholeFresh
import SeedEngine.Keyed.Proof.Guess
/-! From the set-up to the functionality, with the function under seeds in parts or as an oracle. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Classical Common Streaming Dealing
open Function hiding eval
open Setup.Setting (Serves Look Draw Wire Hedging Derive idealWith hiddenSets reorder hedged unhedged freshOpens freshSimulator wiredBound)
open Setup.Proof.Stored
open Setup.Proof.Feed (ByName readM value bothNamed mix unif_tables unif_any)
open Setup.Proof.Freshly (ideal_fresh reorder_calls)
open Keyed (answering mixed)
open Keyed.Proof (planted mean_planted guess)
open Common.Prog (Calls)
open scoped ENNReal
namespace Join

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) {B α : Type} {RB : B → Type}

/-! ## The two set-ups -/

theorem from_fresh (fresh : Setup.FromFresh) (ok : P.Ok) (F : P.Dg → S.short.Fn) {W : P.Wiring} (D : Hedging W)
    {A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop} {q q' : ℕ}
    (hq : A.Calls (fun | .inl (.inl (.inl (.hash _))) => true | _ => false) q)
    (hq' : A.Calls (fun | .inl (.inl (.inr _)) => true | _ => false) q') :
    hedged D ((above T X I F A).via (reorder D)) ≤ (idealWith (freshOpens D) (freshSimulator D)).Pr (above T X I F A) +
      wiredBound (unhedged D ((above T X I F A).via (reorder D))) q + (q' + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh := by
  have a := fresh P ok W D ((above T X I F A).via (reorder D)) q q'
    (reorder_calls D (above_low T F X I (Sum.elim (fun c => Wire.isHash (.inl c)) fun _ => false)
      (hq.of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> exact h)))
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    (reorder_calls D (above_low T F X I Sum.isRight (hq'.of_le (by rintro (((_ | _) | _) | _) h <;> exact h)))
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  rwa [Env.Pr, ideal_fresh, ← Env.Pr] at a

theorem from_dealer (dealt : DealtFresh) (ok : P.Ok) (F : P.Dg → S.short.Fn) (D : Dealing P) {A : Joint S P D.Post Post.Ans Prop} {d q : ℕ}
    (hd : A.Calls (fun | .inl (.inl c) => c.deals | _ => false) d) (hq : A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) q) :
    dealtFresh D (above T X I F A) ≤ (idealWith Post.opens (dealtSimulator D)).Pr (above T X I F A) +
      dealtTerms D (above T X I F A) d + dealtCost D d q :=
  dealt P ok D _ d q (above_low T F X I _ (hd.of_le (by rintro ((_ | _) | _) h <;> exact h)))
    (above_low T F X I _ (hq.of_le (by rintro ((_ | _) | _) h <;> exact h)))

/-! ## Means over the function -/
section Over
variable {f g : (P.Dg → S.short.Fn) → ℝ}
omit [E.Chosen]
theorem overF_toReal {x : (P.Dg → S.short.Fn) → ℝ≥0∞} (h : ∀ F, x F ≠ ⊤) :
    overF S P (fun F => (x F).toReal) = (mean (unif (P.Dg → S.short.Fn)) x).toReal := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun F _ => h F, ENNReal.toReal_natCast]
  unfold overF; congr!
theorem overF_mono (h : ∀ F, f F ≤ g F) : overF S P f ≤ overF S P g :=
  div_le_div_of_nonneg_right (sum_le_sum fun F _ => h F) (Nat.cast_nonneg _)
theorem overF_add : overF S P (fun F => f F + g F) = overF S P f + overF S P g := by simp only [overF, sum_add_distrib, add_div]
theorem overF_const (c : ℝ) : overF S P (fun _ => c) = c := by
  rw [overF, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)
end Over

/-- The function with the key first. -/
def keyFirst : (S.short.Key → ByName S.short P) ≃ (P.Dg → S.short.Fn) :=
  ⟨fun G n κ l => G κ (n, l), fun F κ z => F z.1 κ z.2, fun _ => rfl, fun _ => rfl⟩

/-- The calls of the function, with the key first. -/
def turned : (c : ((B ⊕ P.Look) ⊕ Top S P) ⊕ P.Dg × S.short.Key × S.short.Label) →
    Prog (((B ⊕ P.Look) ⊕ Top S P) ⊕ S.short.Key × P.Dg × S.short.Label) (Two (Two (Two RB Look.Ans) Top.Ans) fun y => S.short.Ans y.2.2)
      (Two (Two (Two RB Look.Ans) Top.Ans) (fun y => S.short.Ans y.2.2) c)
  | .inl c => .ask (.inl c) .ret
  | .inr y => .ask (.inr (y.2.1, y.1, y.2.2)) .ret

omit [E.Chosen] in
theorem at_turned (A : Caller S P B RB α) (G : S.short.Key → ByName S.short P) :
    A.at (keyFirst G) = (A.via turned).via (answering fun y : S.short.Key × P.Dg × S.short.Label => G y.1 y.2) := by
  rw [via_via]
  exact congrArg (fun k => A.via k) (funext fun c => by rcases c with c | y <;> rfl)

variable (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) {C : Finset E.Sets}

/-- The reads depend on the function off the hidden keys of sets, and on the open answers under these keys. -/
theorem readM_congr {F F' : P.Dg → S.short.Fn} {G G' : ByName S.short P}
    (hF : ∀ n κ l, S.short.keyOf l ∉ hiddenSets C → F n κ l = F' n κ l) (hG : ∀ z, S.short.keyOf z.2 ∈ hiddenSets C → G z = G' z)
    (u : Draws P) : readM T F C G u = readM T F' C G' u := by
  funext s i m l
  unfold readM
  split_ifs with c
  · exact hG _ c
  · simp only [value, hF _ _ l c]

/-- **Hidden keys of sets are met by chance alone.** -/
theorem guessed (A : Caller S P B RB α) {n : ℕ} (hn : A.Calls Sum.isRight n) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) :
    mean (unif (P.Dg → S.short.Fn)) (fun F => mean (Y.oracle.law (mixed (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2)
      (fun z => S.short.keyOf z.2) ∅ (revealed T X I F opens Z C (A.at F)))) φ) ≤
    mean (unif (P.Dg → S.short.Fn)) (fun F => mean (Y.oracle.law (mixed (fun k (z : P.Dg × S.short.Label) => F z.1 k z.2)
      (fun z => S.short.keyOf z.2) (hiddenSets C) (revealed T X I F opens Z C (A.at F)))) φ) + n / Fintype.card S.Key := by
  let run (F : P.Dg → S.short.Fn) (g : ByName S.short P) (G : S.short.Key → ByName S.short P) (s : Z.σ) (u : Draws P) :=
    mean (lawWith (hostL T X I opens Z (readM T F C g u) u)
      ((A.via turned).via (answering fun y : S.short.Key × P.Dg × S.short.Label => G y.1 y.2)) (start Y Z s)) fun r => φ r.1
  let key (z : P.Dg × S.short.Label) := S.short.keyOf z.2
  have l (G : S.short.Key → ByName S.short P) (D) : mean (Y.oracle.law (mixed (fun k (z : P.Dg × S.short.Label) => keyFirst G z.1 k z.2)
      (fun z => S.short.keyOf z.2) D (revealed T X I (keyFirst G) opens Z C (A.at (keyFirst G))))) φ =
      mean (tables fun _ : E.KeyName => S.short.Key) fun k => mean (tables fun z : P.Dg × S.short.Label => S.short.Ans z.2) fun g =>
        mean Z.first fun s => mean (tables (Draw.Ans P)) fun u => run (keyFirst G) (mix (keyFirst G) D (k, g)) G s u := by
    simp only [mixed_drawn, mean_revealed, at_turned, bothNamed, mean_bind, mean_map, run]
  have real (G g k) : run (keyFirst (planted G key (hiddenSets C) k g)) (fun z => planted G key (hiddenSets C) k g (k (key z)) z)
      (planted G key (hiddenSets C) k g) = run (keyFirst G) g (planted G key (hiddenSets C) k g) := by
    funext s u
    simp only [run]
    rw [readM_congr T (C := C) (F := keyFirst (planted G key (hiddenSets C) k g)) (F' := keyFirst G)
      (G := fun z => planted G key (hiddenSets C) k g (k (key z)) z) (G' := g)
      (fun _ _ _ h => if_neg fun e => h (by convert e.1)) fun z h => if_pos ⟨by convert h, rfl⟩]
  have ideal (G g k) : run (keyFirst G) (mix (keyFirst G) (hiddenSets C) (k, g)) G = run (keyFirst G) g G := by
    funext s u
    simp only [run]
    rw [readM_congr T (C := C) (F := keyFirst G) (F' := keyFirst G) (G := mix (keyFirst G) (hiddenSets C) (k, g)) (G' := g)
      (fun _ _ _ _ => rfl) fun z h => if_pos h]
  have none' (G k g) : mix (keyFirst G) ∅ (k, g) = fun z => G (k (key z)) z := funext fun z => if_neg (notMem_empty _)
  have turn (ψ : (P.Dg → S.short.Fn) → ℝ≥0∞) : mean (unif (P.Dg → S.short.Fn)) ψ =
      mean (unif (S.short.Key → ByName S.short P)) fun G => ψ (keyFirst G) := by rw [← unif_map_equiv keyFirst, mean_map]
  rw [turn, turn]
  simp only [l, ideal, none', mean_const]
  rw [mean_comm]
  have plant (k : E.KeyName → S.short.Key) := mean_planted key (hiddenSets C) k fun G : S.short.Key → ByName S.short P =>
    mean Z.first fun s => mean (tables (Draw.Ans P)) fun u => run (keyFirst G) (fun z => G (k (key z)) z) G s u
  simp only [plant, real]
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun G _ => ?_
  rw [mean_comm, ← mean_add_const, unif_tables]
  refine mean_mono _ fun g _ => ?_
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun u _ => ?_
  have calls : (A.via turned).Calls Sum.isRight n :=
    Keyed.Proof.calls_via_one (fun c => by rcases c with c | y <;> exact Setup.Proof.calls_ask (k := id) _ le_rfl) hn
  have := guess G key (hiddenSets C) g (hostL T X I opens Z (readM T (keyFirst G) C g u) u) calls (start Y Z s) (φ := fun r => φ r.1)
    fun r => hφ r.1
  rwa [unif_tables] at this

/-- The claim on the ideal step of the set-up, in the mean over the function. -/
theorem over_step (engine : RealizesUnkeyed) {M z} (h : Premises S X M C z) (hC : ∀ U ∈ C, E.corrupt ⊆ U.1) {A : Caller S P B RB Prop}
    {N p m n} (hN : ∀ F, Counted (A.at F) N p m) (hn : A.Calls Sum.isRight n) :
    overF S P (fun F => (idealWith opens Z).Pr (above T X I F (A.at F))) ≤
      overF S P (fun F => goal T X I F opens Z C M (A.at F)) + price Y X z N p m + n / Fintype.card S.Key := by
  have a := overF_mono fun F => sub_le_iff_le_add'.1 (abs_le.1 (mixed_goal T X I F opens Z C engine h (hN F))).2
  have b := toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp))
    (guessed T X I opens Z (C := C) A hn (φ := ind) ind_le_one)
  simp only [mean_ind_true] at b
  rw [← overF_toReal fun _ => PMF.apply_ne_top _ _, ← overF_toReal fun _ => PMF.apply_ne_top _ _, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast] at b
  rw [overF_add, overF_const] at a
  simp only [Env.Pr, above_mixed T X I _ opens Z hC] at a ⊢
  linarith

omit [E.Chosen] in
theorem at_calls {A : Caller S P B RB α} {o : (B ⊕ P.Look) ⊕ Top S P → Bool} {o'} {n : ℕ} (h : A.Calls o' n) (e : ∀ c, o c = o' (.inl c)) (F) :
    (A.at F).Calls o n :=
  Keyed.Proof.calls_via_one (fun c => by
    rcases c with c | y
    exacts [Setup.Proof.calls_ask (k := id) _ (e c ▸ le_rfl), trivial]) h
end Join
open Join

theorem whole_of (step : OnStep) (use : ByUse) (fresh : Setup.FromFresh) (dealt : DealtFresh) : Whole := by
  intro E _ Y S P ok T X M C z h hC I L N p m n
  have join {B : Type} {RB : B → Type} (opens) (Z : P.Simulator B RB) {A : Joint S P B RB Prop} (hN : Counted A N p m)
      (hn : A.Calls (Top.mark Act.brings) n) : (idealWith opens Z).Pr (above T X I L.fn A) ≤
        goal T X I L.fn opens Z C M A + price Y X z N p m + |L.terms T X I opens Z C A n| + L.squares C n := by
    have a := (abs_le.1 (step E Y S P T X M C z h hC I L.fn B RB opens Z A N p m hN)).2
    have b := use E Y S P T X I L B RB opens Z C A n hn
    have c := abs_sub_abs_le_abs_sub (setTerms T X I L.fn opens Z C A) (L.terms T X I opens Z C A n)
    linarith
  refine ⟨fun W D A q q' hN hn hq hq' => ?_, fun D A d q hN hn hd hq => ?_⟩
  · have := from_fresh T X I fresh ok L.fn D hq hq'
    have := join (freshOpens D) (freshSimulator D) hN hn
    dsimp only
    linarith
  · have := from_dealer T X I dealt ok L.fn D hd hq
    have := join Post.opens (dealtSimulator D) hN hn
    dsimp only
    linarith

theorem wholeOracle_of (engine : RealizesUnkeyed) (fresh : Setup.FromFresh) (dealt : DealtFresh) : WholeOracle := by
  intro E _ Y S P ok T X M C z h hC I N p m n
  refine ⟨fun W D A q q' hN hn hq hq' => ?_, fun D A d q hN hn hd hq => ?_⟩
  · have a := overF_mono fun F => from_fresh T X I fresh ok F D (A := A.at F)
      (at_calls hq (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) <;> rfl) F) (at_calls hq' (by rintro (((_ | _) | _) | _) <;> rfl) F)
    have b := over_step T X I (freshOpens D) (freshSimulator D) engine h hC hN hn
    simp only [overF_add, overF_const] at a ⊢
    linarith
  · have a := overF_mono fun F => from_dealer T X I dealt ok F D (A := A.at F)
      (at_calls hd (by rintro ((_ | _) | _) <;> rfl) F) (at_calls hq (by rintro ((_ | _) | _) <;> rfl) F)
    have b := over_step T X I Post.opens (dealtSimulator D) engine h hC hN hn
    simp only [overF_add, overF_const] at a ⊢
    linarith

end SeedEngine.Specified.Proof
