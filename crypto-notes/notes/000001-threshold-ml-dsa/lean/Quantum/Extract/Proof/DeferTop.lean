import Quantum.Extract.Proof.DeferRun
import Quantum.Extract.Proof.Exact
import Quantum.Proof.BaseServe
import Common.Tools.Prog
/-! # Defers and GentleAfter -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Defer
open Classical Common Matrix Function Textbook Reset Induct
open scoped ENNReal
variable {C T Q Y N B α β σ : Type} {R : Q → Type} {S : Regs}

theorem caps_placed [Inhabited B] (plan : N → Plan C T B) (soon : Bool) {c ok} {t : Schedule S C T Y N B R α} {q d n}
    (h : t.Caps c (fun f => ok (down f)) q d n) (m) : (placed plan soon t m).Caps (fun _ => false) ok q d 0 := by
  induction t generalizing q d n m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) _
  | ask x k ih =>
    cases x with
    | call x => exact ⟨le_rfl, fun r => ih r (h.2 r) _⟩
    | note i =>
      cases soon
      · exact ih _ (h.2 _) _
      · exact caps_after_none fun b => ih _ (h.2 _) _
    | «recall» i =>
      rw [placed]
      cases m i with
      | none => exact caps_after_none fun b => ih _ (h.2 _) _
      | some b => exact ih _ (h.2 _) _
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i) _⟩
  | layer l f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 _⟩
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T)
theorem form_skip (host : (x : Q) → σ → PMF (R x × σ)) (val φ) {ok} {t : Player S C T Y R α} {q d}
    (h : t.Caps (· matches .extract _) ok q d 0) (L χ s) :
    (compress mark (skip t) L).form host val φ χ s = (compress mark t L).form host val φ χ s := by
  induction t generalizing q d L χ s with
  | ret a => rfl
  | draw p k ih =>
    simp only [skip, compress, Tree.form]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ p.support
    · rw [ih b (h b hb)]
    · rw [(p.apply_eq_zero_iff b).2 hb, zero_mul, zero_mul]
  | ask x k ih =>
    cases x with
    | extract τ => exact absurd h.1 (by simp)
    | hash c => simp only [skip, compress, Induct.form_measuring]; exact Finset.sum_congr rfl fun v _ => ih _ (h.2 _) _ _ _
    | other x => simp only [skip, compress, Tree.form]; exact tsum_congr fun r => by rw [ih _ (h.2 _)]
  | act m op k ih => simp only [skip, compress, Tree.form]; exact Finset.sum_congr rfl fun i _ => ih _ (h.2 _) _ _ _
  | layer l f k ih => rw [skip, form_layer, form_layer]; exact ih h.2.2.2 _ _ _
theorem defers : Defers := by
  intro C T Q Y N B α σ R S _ _ _ _ _ mark plan t ψ o j q d n w q₁ h₁ γ host s E one caps aft hp rare still x G
  have un (soon) : (G soon).Caps (fun _ => false) (Slot o j) q d 0 := caps_placed plan soon caps _
  have m : mass (empty (C := C) (Y := Y) ψ) = 1 := (mass_empty ψ).trans one
  have le (soon) : (compress mark (G soon) ∅).form host (Induct.value host) (ind E) (empty ψ) s ≤ 1 := by
    simpa [m] using form_le_mass host (Induct.value host) (caps_compress mark (c := fun _ => false) ∅
      (caps_unmark (fun x => by cases x <;> rfl) (un soon))) (ind_le E) (empty ψ) s
  have run {K L₀ a₁ b₁ a₂ b₂} (leaf : Leaf (regs S C Y) K L₀ a₁ b₁ a₂ b₂) := defer_run mark plan leaf rare w (n * w) hp host
    (Induct.value host) (ind_le E) t Unit (fun _ => ()) (fun _ => []) (fun _ _ => none) (fun _ => false) ∅ (fun _ => empty ψ) (empty ψ) s
    caps (.inr ⟨fun _ => rfl, aft⟩) (fun _ _ _ _ _ => rfl) (by simp) (fun _ _ => rfl) fun _ _ _ e => nomatch e
  have zero : dist (fun _ : DB C Y => ()) (fun _ => (empty ψ : (regs S C Y).Basis → ℂ)) (empty ψ) = 0 := by
    simp only [Induct.dist, Fintype.sum_unique]
    exact mass_eq_zero.2 (funext fun z => by simp [pj_apply])
  simp only [Fintype.sum_unique, m, zero, Real.sqrt_zero, Real.sqrt_one, zero_add, mul_one, ENNReal.ofReal_one] at run
  have main : Close (chance host s E (simulated mark (G false) ψ)) (chance host s E (simulated mark (G true) ψ)) x 0 := by
    rw [simulated_form stays mark still (un false) one, simulated_form stays mark still (un true) one,
      show x = (q₁ + h₁) * (8 * √((n * w : ℕ) * γ)) by simp only [x]; push_cast; ring]
    exact close_of (le true) (le false) (by positivity) (fun t ht => run (leaf_root ht)) fun t ht => run (leaf_add ht)
  refine ⟨main, fun none' => ?_⟩
  rwa [chance, exact C T Q Y α σ R S mark _ ψ o j q d host s one (un false) still, ← chance,
    simulated_form stays mark still (Induct.caps_skip (un false)) one, form_skip mark host _ _ none',
    ← simulated_form stays mark still (un false) one]

/-! ## A blind player as a schedule -/
def raise (f : Code C T Y R β) : Prog (Step C T Q T) (Step.Reply Y (Option C) R) β := f.via fun x => call (Step.call x)
theorem down_raise (f : Code C T Y R β) : down (raise f) = f := by
  induction f with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
def noted : Player S C T Y R α → Schedule S C T Y T (Option C) R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => noted (k b)
  | .ask (.extract τ) k => .ask (.note τ) fun _ => noted (k none)
  | .ask (.hash c) k => .ask (.call (.hash c)) fun y => noted (k y)
  | .ask (.other x) k => .ask (.call (.other x)) fun r => noted (k r)
  | .act m op k => .act m op fun i => noted (k i)
  | .layer l f k => .layer l (fun x => raise (f x)) (noted k)
def single (τ : T) : Plan C T (Option C) := .ask τ .ret
theorem placed_soon {t : Player S C T Y R α} (h : Blind t) (m) : placed single true (noted t) m = t := by
  induction t generalizing m with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b (h b) _)
  | ask x k ih =>
    cases x with
    | extract τ => exact congrArg (Tree.ask _) (funext fun v => (ih none h.2 _).trans (h.1 v).symm)
    | hash c => exact congrArg (Tree.ask _) (funext fun y => ih y (h y) _)
    | other x => exact congrArg (Tree.ask _) (funext fun y => ih y (h y) _)
  | act n op k ih => exact congrArg (Tree.act n op) (funext fun i => ih i (h i) _)
  | layer l f k ih => exact congrArg₂ (Tree.layer l) (funext fun x => down_raise (f x)) (ih h _)
theorem placed_late (t : Player S C T Y R α) (m) : placed single false (noted t) m = skip t := by
  induction t generalizing m with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b _)
  | ask x k ih =>
    cases x with
    | extract τ => exact ih none _
    | hash c => exact congrArg (Tree.ask _) (funext fun y => ih y _)
    | other x => exact congrArg (Tree.ask _) (funext fun y => ih y _)
  | act n op k ih => exact congrArg (Tree.act n op) (funext fun i => ih i _)
  | layer l f k ih => exact congrArg₂ (Tree.layer l) (funext fun x => down_raise (f x)) (ih _)
theorem caps_noted {c : Call C T Q → Bool} {c' : Step C T Q T → Bool} (e1 : ∀ x, c' (.call (.hash x)) = c (.hash x))
    (e2 : ∀ x, c' (.call (.other x)) = c (.other x)) (e3 : ∀ τ, c' (.note τ) = c (.extract τ)) {ok ok'}
    (hok : ∀ f, ok f → ok' (raise f)) {t : Player S C T Y R α} {q d n} (h : t.Caps c ok q d n) : (noted t).Caps c' ok' q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    cases x with
    | extract τ => exact ⟨by rw [e3]; exact h.1, fun _ => by rw [e3]; exact ih _ (h.2 _)⟩
    | hash x => exact ⟨by rw [e1]; exact h.1, fun _ => by rw [e1]; exact ih _ (h.2 _)⟩
    | other x => exact ⟨by rw [e2]; exact h.1, fun _ => by rw [e2]; exact ih _ (h.2 _)⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih => exact ⟨fun x => hok _ (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem after_noted {a c : Call C T Q → Bool} {a' c' : Step C T Q T → Bool} (e1 : ∀ x, c' (.call (.hash x)) = c (.hash x))
    (e2 : ∀ x, c' (.call (.other x)) = c (.other x)) (e3 : ∀ τ, c' (.note τ) = c (.extract τ))
    (s1 : ∀ x, a' (.call (.hash x)) = a (.hash x)) (s2 : ∀ x, a' (.call (.other x)) = a (.other x))
    (s3 : ∀ τ, a' (.note τ) = a (.extract τ)) {t : Player S C T Y R α} {q h} (u : After a c t q h) : After a' c' (noted t) q h := by
  have step {b b' : Bool} (e : b' = b) {k : Player S C T Y R α} (ih : After a c k q h → After a' c' (noted k) q h)
      (v : if b then ∃ d, k.Caps c (fun _ => True) q d h else After a c k q h) :
      if b' then ∃ d, (noted k).Caps c' (fun _ => True) q d h else After a' c' (noted k) q h := by
    subst e
    split_ifs at v ⊢
    · exact v.imp fun d => caps_noted e1 e2 e3 fun _ _ => trivial
    · exact ih v
  induction t with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb)
  | ask x k ih =>
    cases x with
    | extract τ => exact fun _ => step (s3 τ) (ih none) (u none)
    | hash x => exact fun y => step (s1 x) (ih y) (u y)
    | other x => exact fun y => step (s2 x) (ih y) (u y)
  | act m op k ih => exact fun i => ih i (u i)
  | layer l f k ih => exact ih u
theorem gentleAfter : GentleAfter := by
  intro C T Q Y α σ R S _ _ _ _ mark t ψ o j q d h l q₁ h₁ γ host s E one fits aft rare still bl
  have := (defers C T Q Y T (Option C) α σ R S mark single (noted t) ψ o j q d l 1 q₁ h₁ γ host s E one
    (caps_noted (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun f hf => by rwa [down_raise]) fits.2)
    (after_noted (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) aft)
    (fun _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩) rare still).1
  simp only [placed_soon bl, placed_late, Nat.cast_one, mul_one] at this
  rwa [chance, exact C T Q Y α σ R S mark t ψ o j q d host s one fits.1.unmark still, ← chance]
end Quantum.Extract.Defer
