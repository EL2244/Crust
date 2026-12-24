import Potluck.Spec.BlackBoxV3
import Potluck.BlackBox.Move
/-! Renaming the points of the oracle, and conditioning on `H_lbl`. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
open Single.Detach (Det)
variable {C : Ctx} {α : Type} {m : Nat}

theorem val_renamed (H : Hash m) (ρ) (p : Prog (RO m) α) (f) : val H (renamed ρ p) f = val (fun q => H (ρ q)) p f := by
  simp only [val, fix, renamed, lift_lift]; rfl

theorem wp_renamed {ρ : Query → Query} (hρ : ∀ x y, ρ x = ρ y → x = y) (p : Prog (RO m) α) (f : α → Rat) {c d : Cache m}
    (h : ∀ q, c.lookup q = d.lookup (ρ q)) : wp p c (fun r => f r.1) = wp (renamed ρ p) d fun r => f r.1 := by
  induction p generalizing c d with
  | pure a => rfl
  | unif n k ih => simp only [renamed, lift_unif, wp_unif]; exact avg_congr fun i => ih i h
  | query q k ih =>
    change wp ((ask (S := RO m) q).bind k) c _ = wp ((ask (S := RO m) (ρ q)).bind fun r => renamed ρ (k r)) d _
    rw [wp_bind, wp_bind]
    cases hq : c.lookup q with
    | some a => rw [wp_ask_hit hq, wp_ask_hit ((h q).symm.trans hq)]; exact ih a h
    | none =>
      rw [wp_ask_miss hq, wp_ask_miss ((h q).symm.trans hq)]
      refine avg_congr fun a => ih a fun x => ?_
      by_cases e : x = q
      · rw [e, lookup_cons_self, lookup_cons_self]
      · rw [lookup_cons_ne e, lookup_cons_ne fun e' => e (hρ _ _ e'), h]

theorem swap_swap (pk q) : swapLabel C pk (swapLabel C pk q) = q := by
  have (x y : Query) (f : Query → Query) (h : ∀ q, f q = if q = x then y else if q = y then x else q) : f (f q) = q := by grind
  exact this _ _ _ fun _ => rfl

theorem swap_other (pk) {q : Query} (h : q.tag ≠ .Hlbl) (h' : q.tag ≠ .H20) : swapLabel C pk q = q := by
  simp only [swapLabel]
  rw [ite_eq_right fun e => h (congrArg Query.tag e), ite_eq_right fun e => h' (congrArg Query.tag e)]

theorem swap_tag (pk q) : swapLabel C pk q = q ∨ (q.tag = .Hlbl ∧ (swapLabel C pk q).tag = .H20) ∨
    (q.tag = .H20 ∧ (swapLabel C pk q).tag = .Hlbl) := by
  simp only [swapLabel]; split
  · subst q; simp
  · split
    · subst q; simp
    · simp

theorem ex_swapped (H : Hash m) (pk) (p : Prog (RO m) α) (f) :
    ex (mixed5 H p) f = ex (mixed5 H (renamed (swapLabel C pk) p)) f := by
  rw [ex, wp_renamed (ρ := swapLabel C pk) (fun x y e => by rw [← swap_swap (C := C) pk x, e, swap_swap]) _ f (d := []) fun _ => rfl, ex]
  congr 1
  simp only [mixed5, renamed, lift_lift]
  congr 1; funext q
  refine Eq.trans ?_ (lift_ask (S := RO m) _ _).symm
  rcases swap_tag pk q with e | ⟨a, b⟩ | ⟨a, b⟩
  · rw [e]; split
    · exact (lift_ask (S := RO m) _ _).trans (congrArg (β := Prog (RO m) (BitVec m)) (ask (S := RO m)) e)
    · rfl
  all_goals rw [a, b]; rfl

theorem mean_outer (p : Prog (RO m) α) (f : α → Rat) : Mean (fun H => ex (mixed H p) f) (ex p f) := by
  suffices ∀ l (c : Cache m), (∀ q : Query, isRandom q.tag → c.lookup q = none) →
      (∀ q ∈ Transfer.queries p, isRandom q.tag ∨ q ∈ l ∨ (c.lookup q).isSome) →
      EH l (fun H => ex (mixed (fun q => (c.lookup q).getD (H q)) p) f) = wp p c fun r => f r.1 from
    ⟨Transfer.queries p, fun l h => this l [] (fun _ _ => rfl) fun q hq => .inr (.inl (h hq))⟩
  have mc {H H' : Hash m} (h : ∀ q : Query, ¬ isRandom q.tag → H q = H' q) : mixed H p = mixed H' p := by
    unfold mixed; congr 1; funext q; split
    · rfl
    · rw [h q ‹_›]
  intro l
  induction l with
  | nil =>
    refine fun c h1 h2 => (mean_mixed ..).eq (mean_wp ..) fun H => val_congr (fun q hq => ?_) f
    have := h1 q; have := h2 q hq
    simp only [merge]; cases e : c.lookup q <;> simp_all
  | cons x l ih =>
    intro c h1 h2
    by_cases hx : isRandom x.tag ∨ (c.lookup x).isSome
    · rw [← ih c h1 (by grind), EH, ← avg_const (α := BitVec m) (EH l _)]
      refine avg_congr fun b => ?_
      congr 1; funext H; refine congrArg (ex · f) (mc fun q hq => ?_)
      by_cases e : q = x
      · subst e; obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hx.resolve_left hq); simp [ha]
      · simp only [ite_eq_right e]
    · have hn : c.lookup x = none := Option.not_isSome_iff_eq_none.1 fun h => hx (.inr h)
      rw [Transfer.wp_early p f hn]
      refine avg_congr fun b => ?_
      rw [← ih ((x, b) :: c) (fun q hq => by rw [lookup_cons_ne (by rintro rfl; exact hx (.inl hq)), h1 q hq]) fun q hq => by
        by_cases e : q = x
        · subst e; simp
        · rw [lookup_cons_ne e]; grind]
      congr 1; funext H; refine congrArg (ex · f) (mc fun q _ => ?_)
      by_cases e : q = x
      · simp [e, hn]
      · simp only [lookup_cons_ne e, ite_eq_right e]

def labelled (H₀ H : Hash m) : Hash m := fun q => if q.tag = .Hlbl then H q else H₀ q

theorem mean5 (H₀ : Hash m) (p : Prog (RO m) α) (f) : Mean (fun H => ex (mixed (labelled H₀ H) p) f) (ex (mixed5 H₀ p) f) := by
  have e H : mixed H (mixed5 H₀ p) = mixed (labelled H₀ H) p := by
    simp only [mixed, mixed5, lift_lift]; congr 1; funext ⟨t, x⟩; cases t <;> rfl
  simpa only [e] using mean_outer (mixed5 H₀ p) f

theorem mean_mul {F : Hash m → Rat} {x} (c : Rat) (h : Mean F x) : Mean (fun H => c * F H) (c * x) := by
  have e l (F : Hash m → Rat) : EH l (fun H => c * F H) = c * EH l F := by
    induction l generalizing F with
    | nil => rfl
    | cons x l ih => simp only [EH, ih, avg_mul_left]
  exact h.imp fun _ h l hl => by rw [e, h l hl]

noncomputable abbrev yes (b : Bool) : Rat := ind (b = true)

theorem prob5_keyGen (H₀ : Hash C.P.M) (g : C.Key × PK C.P → Prog C.O Bool) :
    prob5 H₀ (C.keyGen.bind g) = (C.keyGen (S := Sig.empty)).expect fun kp => ex (mixed5 H₀ (g kp)) yes := by
  rw [prob5, probROM_eq, mixed5, lift_bind, wp_bind]; rfl

/-- It is enough to prove the bound for each key and each function `H_lbl`. -/
theorem by_label (H₀ : Hash C.P.M) {a b : C.Key × PK C.P → Prog C.O Bool} {M : Rat} {g q N}
    (h : ∀ k pk H, C.validKey pk k = true → ex (mixed (labelled H₀ H) (a (k, pk))) yes ≤
      M * ex (mixed (labelled H₀ H) (renamed (swapLabel C pk) (b (k, pk)))) yes
        + ((N * (q .H23 + N) : Nat) * g k pk (ev H (C.label pk)) + epsMove C q N)) :
    prob5 H₀ (C.keyGen.bind a) ≤ M * prob5 H₀ (C.keyGen.bind b) + eps0 C g q N := by
  rw [prob5_keyGen, prob5_keyGen, eps0, ← expect_const (C.keyGen (S := Sig.empty)) (epsMove C q N), ← expect_mul_left,
    ← expect_mul_left, ← expect_add, ← expect_add]
  refine expect_mono_on Ctx.keyGen_valid fun ⟨k, pk⟩ hk => ?_
  have l := mean_ex (C.label pk) (g k pk)
  have e : ex (C.label pk) (g k pk) = (bits _).expect (g k pk) := by
    rw [ex, Ctx.label, Single.Detach.wp_hash_miss rfl, expect_bits]
    exact Reg.setWidth (by unfold Params.M; omega) _
  rw [e] at l
  rw [ex_swapped H₀ pk (b _)]
  exact (mean5 ..).le ((mean_mul M (mean5 ..)).add ((mean_mul _ l).add (.const _))) fun H => h k pk H hk

end Faest.BlackBox.V3
