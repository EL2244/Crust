import Quantum.Witness.BuiltClaims
import Quantum.Witness.MoreHost
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # The control for Still with a slot

A host counts calls. A tree of the usual model with n inputs and at most four layers ends at a count n L with L at most 4.
The adversary ends at 3, 4 and 6 under three hosts, and no n fits all three. -/
noncomputable section
namespace Quantum.Last
open Classical Common Matrix Quantum.More
variable {α β : Type} {S : Regs}

/-- The host that counts calls and answers call number n by a n. -/
def tally (a : ℕ → Bool) (_ : Unit) (n : ℕ) : PMF (Bool × ℕ) := .pure (a n, n + 1)
/-- If each program moves the count by step, then m of them move it m times. -/
theorem tally_each (a : ℕ → Bool) (step : ℕ → ℕ) {m : ℕ} {F : Fin m → Prog Unit (Bits _) β}
    (hF : ∀ i n, ∃ v, lawWith (tally a) (F i) n = .pure (v, step n)) (n : ℕ) :
    ∃ v, lawWith (tally a) (each m F) n = .pure (v, step^[m] n) := by
  induction m generalizing n with
  | zero => exact ⟨_, rfl⟩
  | succ m ih =>
    obtain ⟨v, hv⟩ := hF 0 n
    obtain ⟨w, hw⟩ := ih (F := fun i => F i.succ) (fun i => hF _) (step n)
    refine ⟨Fin.cons v w, ?_⟩
    show lawWith _ ((F 0).bind fun a => (each m fun i => F i.succ).bind fun w => .ret (Fin.cons a w : Fin (m + 1) → β)) n = _
    rw [lawWith_bind, hv, PMF.pure_bind, lawWith_bind, hw, PMF.pure_bind]
    rfl
theorem tally_layer (a : ℕ → Bool) (step : ℕ → ℕ) {l} {f : S.X → Prog Unit (Bits _) S.V} (k : Tree S Unit (Bits _) α)
    (hf : ∀ x n, ∃ v, lawWith (tally a) (f x) n = .pure (v, step n)) (ψ n) :
    ∃ v, lawWith (tally a) ((Tree.layer l f k).shadow ψ) n =
      lawWith (tally a) (k.shadow (shift l v ψ)) (step^[Fintype.card S.X] n) := by
  obtain ⟨w, hw⟩ := tally_each a step (F := fun i => f ((Fintype.equivFin S.X).symm i)) (fun i => hf _) n
  exact ⟨_, by rw [shadow_layer, lawWith_bind, every, lawWith_map, hw, PMF.pure_map, PMF.pure_bind]⟩
theorem multiples (a : ℕ → Bool) {t : Tree S Unit (Bits _) α} {v : Bool → S.V} {q d : ℕ}
    (ht : t.Caps all (Once all fun _ => v) q d 0) (ψ n) :
    ∀ r ∈ (lawWith (tally a) (t.shadow ψ) n).support, ∃ L ≤ d, r.2 = n + Fintype.card S.X * L := by
  induction t generalizing q d ψ n with
  | ret x => intro r hr; exact ⟨0, Nat.zero_le _, by rw [(PMF.mem_support_pure_iff _ _).1 hr]; rfl⟩
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (ht b hb) ψ n r h
  | ask x k ih => exact absurd ht.1 (Nat.not_succ_le_zero 0)
  | act m op k ih =>
    intro r hr
    obtain ⟨o, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih o (ht.2 o) _ n r h
  | layer l f k ih =>
    intro r hr
    obtain ⟨w, hw⟩ := tally_layer a (· + 1) (l := l) (f := f) k (fun x n => by
      obtain ⟨_, _, e⟩ := ht.1 x; rw [e]; exact ⟨v (a n), PMF.pure_bind _ _⟩) ψ n
    obtain ⟨L, hL, e⟩ := ih ht.2.2.2 (shift l w ψ) ((· + 1)^[Fintype.card S.X] n) r (hw ▸ hr)
    have := ht.2.2.1
    exact ⟨L + 1, by omega, by rw [e, add_right_iterate_apply, smul_eq_mul, Nat.mul_one, Nat.mul_succ]; omega⟩
theorem thrice_count (a : ℕ → Bool) : ∀ r ∈ (lawWith (tally a) (thrice.shadow ()) 0).support,
    r.2 = (fun n => if a n then n + 2 else n + 1)^[3] 0 := by
  intro r hr
  obtain ⟨w, hw⟩ := tally_layer (S := reg (Fin 3) 1) a (fun n => if a n then n + 2 else n + 1) (l := Finset.univ)
    (f := fun _ => .ask () fun r => if r then one () else .ret 0) (tilt 1) (fun _ n => by
      refine ⟨if a n then bit (a (n + 1)) else 0, (PMF.pure_bind _ _).trans ?_⟩
      cases a n <;> [rfl; exact PMF.pure_bind _ _]) (point (0, 0, ())) 0
  obtain ⟨o, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 (hw ▸ hr : r ∈ _)
  rw [(PMF.mem_support_pure_iff _ _).1 h, Fintype.card_fin]
theorem needsStillSlot : NeedsStillSlot := by
  refine ⟨⟨mass_point _, fun _ => ⟨fun _ => ⟨rfl, two_pos, fun r => ?_⟩, (Finset.card_fin 1).le, le_rfl,
    tilt_caps zero_le_one le_rfl⟩⟩, fun ⟨B, e, _, caps, law⟩ => ?_⟩
  · cases r <;> [trivial; exact plain_one () rfl]
  have key (a : ℕ → Bool) : ∃ L ≤ 4, (fun n => if a n then n + 2 else n + 1)^[3] 0 = Fintype.card B.S.X * L := by
    obtain ⟨r, hr⟩ := (lawWith (tally a) (B.shadow ()) 0).support_nonempty
    obtain ⟨L, hL, h⟩ := multiples a (caps ()) B.start 0 r hr
    exact ⟨L, hL, (thrice_count a r (law () _ _ _ False.elim ▸ hr)).symm.trans (h.trans (Nat.zero_add _))⟩
  obtain ⟨a, _, ha⟩ := key fun _ => false
  obtain ⟨b, _, hb⟩ := key fun n => n == 0
  obtain ⟨c, hc, h⟩ := key fun _ => true
  generalize Fintype.card B.S.X = n at ha hb h
  have three : n ∣ 3 := ⟨a, ha⟩
  have four : n ∣ 4 := ⟨b, hb⟩
  have : n = 1 := Nat.eq_one_of_dvd_coprimes (by decide) three four
  subst this
  have : 6 = 1 * c := h
  omega
end Quantum.Last
