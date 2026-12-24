import Glaze.Game.Quantum.Proof.Argument.Agreed.Taped
import Quantum.Extract.Proof.ExactServe
import Common.Hops.Proof.Basic
/-! # A label is rarely early -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open Game.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {Q α τ : Type} {R : Q → Type} {S : Regs}

namespace Chance
theorem plain_unshown {f : Prog (Want Γ) Want.Ans α} {j : ℕ} (h : Law.Plain Want.isApart f j) : Law.Calls (fun x => isShown (.other x)) f 0 := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih =>
    cases x with
    | apart z => exact ⟨le_rfl, fun r => ih r (h.2.2 r)⟩
    | _ => exact absurd h.1 (by simp [Want.isApart])
/-- The shadow makes no more marked calls than the player, if no slot makes one. -/
theorem calls_compress {C T Y : Type} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mk : C → Y → T) {t : Extract.Player S C T Y R α}
    {c : Call C T Q → Bool} {ok q d n} (h : t.Caps c ok q d n) (h₁ : ∀ x, c (.hash x) = false) (h₂ : ∀ x, c (.extract x) = false)
    (h₃ : ∀ f, ok f → Law.Calls (fun x => c (.other x)) (Extract.rest (S := Extract.regs S C Y) f) 0) (K φ) :
    Law.Calls (fun x => c (.other x)) ((Extract.compress mk t K).shadow φ) n := by
  induction t generalizing q d n K φ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) _ _
  | ask x k ih =>
    cases x with
    | hash x => exact fun i _ => ih _ (by simpa only [h₁, Bool.toNat_false, Nat.sub_zero] using h.2 _) _ _
    | extract x => exact fun i _ => ih _ (by simpa only [h₂, Bool.toNat_false, Nat.sub_zero] using h.2 _) _ _
    | other x => exact ⟨h.1, fun r => ih r (h.2 r) _ _⟩
  | act m op k ih => exact fun i _ => ih i (h.2 i) _ _
  | layer l f k ih =>
    refine fun _ _ => Hop.calls_le (n := 0) (Law.calls_map.2 ?_) (fun v => ih h.2.2.2 _ _) (Nat.zero_add _).le
    exact Law.calls_mono (Hop.calls_each (n := 0) fun i => h₃ _ (h.1 ((Fintype.equivFin (Extract.regs S C Y).X).symm i))) (Nat.mul_zero _).le
theorem kept_caps {t : Extract.Player S (Cell Γ) (Tag Γ) Dig (Want.Ans (Γ := Γ)) α} {c ok q d n} (h : t.Caps c ok q d n) (L) :
    (kept t L).Caps c ok q d n := by
  induction t generalizing q d n L with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) _
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) _⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i) _⟩
  | layer l f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 _⟩
theorem worth_early (h : (x : Q) → τ → PMF (R x × τ)) (tell : (z : Apart Γ) → Prog Q R (Told z)) {p : Prog (Want Γ) Want.Ans α} {N : ℕ}
    (hp : Law.Calls (fun x => isShown (.other x)) p N) (T : τ) :
    worth h tell (fun _ e => ind e) p ⟨[], ∅, False⟩ T ≤ N * (N / 2 ^ 512) := by
  rw [worth, mean_lawWith_serve]
  refine (mean_lawWith_le_calls (δ := N / 2 ^ 512) (Ψ := fun u : Feed × τ => ind u.1.early) (Inv := fun n u => u.1.tape = [] ∧ #u.1.seen + n ≤ N)
    (fun x u n l i r hr => ?_) (fun x u n l i => ?_) hp hp ⟨rfl, by simp⟩).trans (by simp)
  · obtain ⟨⟨tape, a, e⟩, T⟩ := u
    obtain ⟨rfl, i⟩ : tape = [] ∧ #a + n ≤ N := i
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    cases x with
    | apart z => obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hy; exact ⟨rfl, i⟩
    | seed => obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy; obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hv; exact ⟨rfl, i⟩
    | node =>
      obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy; obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hv
      have : 1 ≤ n := l
      exact ⟨rfl, (Nat.add_le_add_right (card_insert_le ..) _).trans (show #a + 1 + (n - 1) ≤ N by omega)⟩
    | note r =>
      obtain rfl := mem_lawWith_pure.1 hy
      have : 1 ≤ n := l
      exact ⟨rfl, (Nat.add_le_add_right (card_insert_le ..) _).trans (show #a + 1 + (n - 1) ≤ N by omega)⟩
  · obtain ⟨⟨tape, a, e⟩, T⟩ := u
    obtain ⟨rfl, i⟩ : tape = [] ∧ #a + n ≤ N := i
    rw [under, Common.mean_map]
    cases x with
    | apart z => simp only [feed, mean_lawWith_map, mean_const, le_self_add]
    | seed => simp only [feed, pop, mean_lawWith_map, mean_const, le_self_add]
    | note r => simp only [feed, mean_lawWith_pure, le_self_add]
    | node =>
      simp only [feed, pop, mean_lawWith_map, mean_lawWith_sample]
      refine (mean_ind_or_le ..).trans (add_le_add (mean_const ..).le ?_)
      refine (mean_unif_set (a : Set Dig) N ((Set.encard_coe_eq_coe_finsetCard a).le.trans (by exact_mod_cast (by omega : #a ≤ N)))).trans ?_
      rw [card_Dig]; simp [isShown]
end Chance
open Chance

theorem timely : Timely := by
  intro Γ C cap q d h m 𝒟 c
  rw [fed_eq]
  refine (ENNReal.toReal_mono (by finiteness) (worth_early _ _ (calls_compress mark (kept_caps c.shown []) (fun _ => rfl) (fun _ => rfl)
    (fun _ hf => plain_unshown (Extract.plain_rest (S := Extract.regs 𝒟.S (Cell Γ) Dig) hf)) _ _) _)).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  push_cast; ring

end Glaze.Game.Quantum.Argument.Agree
