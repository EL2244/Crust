import Frm.AdRuns
import Frm.UovMain
namespace Frm.Oil
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Key Frm.Ad Arith
set_option linter.unusedSectionVars false

section
variable {K Key Pk Sa Vn U V J : Type} [CommRing K] [Mod K U] [Mod K V] [FinT Vn] [FinT U] [FinT J] [Mod K Sa] [Mod K Key]
  {S : Oil K Key Pk Sa Vn U V J}
/-- The draw of a slot stops at a key without vinegar values of full rank. -/
theorem slot_stops (col x) (f : ¬ ∃ v, S.Full x.2.2.2 (S.vin v)) : ((S.mayo col).slot K x).mass = 0 := by
  have e : (Ov.cond fun v => S.Full x.2.2.2 (S.vin v)).atoms = [] := by
    simp only [Ov.cond, unif, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    exact fun v _ c => f ⟨v, of_decide_eq_true c⟩
  simp only [mass, Mayo.slot, mayo, E_bind, E_map]
  refine (E_congr _ fun s => ?_).trans (E_zero _)
  unfold E; rw [e]; rfl
/-- **Slots for an oil space dealt at the start.** The dealing runs with the probability that the key has vinegar values of full
rank, the standard source exceeds it by at most the probability of a key without any, and it does not stop if no such key
is generated. -/
theorem early_runs (h : S.Ok) (hs : S.salt.mass = 1) (Pt In : Type) (col) (n : Nat) :
    let early := stdEarly (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr (n + 1)
    early.init.mass = S.gen.Pr (fun k => decide (∃ v, S.Full k (S.vin v))) ∧
    Le (S.gen.Pr fun k => decide (¬ ∃ v, S.Full k (S.vin v)))
      (stdSrc (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr (n + 1)) early ∧
    (S.gen.mass = 1 → (∀ k, S.gen.Supp k → ∃ v, S.Full k (S.vin v)) → Whole early) := by
  have p : ∀ k, ((S.mayo col).slot K (0, 0, 0, k)).mass ^ (n + 1) = ind (decide (∃ v, S.Full k (S.vin v))) := fun k => by
    by_cases f : ∃ v, S.Full k (S.vin v)
    · rw [slot_mass h hs col _ f, decide_eq_true f]; show (1 : Rat) ^ _ = 1; generalize n + 1 = j; induction j <;> simp [Rat.pow_succ, *]
    · rw [slot_stops col _ f, decide_eq_false f, Rat.pow_succ, Rat.mul_zero]; rfl
  refine ⟨?_, ?_, fun hg f => stdEarly_whole _ _ _ ((Unif.map_mass _ _).trans hg) fun x hx => ?_⟩
  · simp only [stdEarly, alg, mass, Pr, E_bind, E_map]
    exact E_congr _ fun k => by
      show (prodF _ _ _).mass = _
      rw [draws_mass, List.length_range]; exact p k
  · have e : S.gen.Pr (fun k => decide (¬ ∃ v, S.Full k (S.vin v))) =
        (S.alg Pt In).gen.E fun x => 1 - ((S.mayo col).slot K x).mass ^ (n + 1) := by
      simp only [alg, Pr, E_map, p]
      exact E_congr _ fun k => by by_cases f : ∃ v, S.Full k (S.vin v) <;> simp [f, ind] <;> grind
    rw [e]; exact std_le_early _ _ _ _ _
  · obtain ⟨k, hk, rfl⟩ := supp_map hx
    exact slot_mass h hs col _ (f k hk)
end

variable {K Sa : Type} [CommRing K] [FinT K] [Mod K Sa] {v o m κ : Nat}
/-- **Both kinds of key exist.** The dealing does not stop on the keys of uov_full, for UOV of each size, and on those of whip_full,
for the whipped map with one oil variable. Both maps of each size have keys, with P⁽¹⁾ = P⁽²⁾ = 0, at which the draw of a slot stops. -/
theorem early_keys (h01 : (0 : K) ≠ 1) {salt : Dist Sa} (hs : salt.mass = 1) (Pt In : Type) (n : Nat) :
    (∀ (d : Dist (Mat K (v + 1) m)) col, d.mass = 1 → let S := uov (d.map fun O => key O fun j a => a = j) salt
      Whole (stdEarly (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr (n + 1))) ∧
    (∀ (d : Dist (Mat K (v + 1) 1)) (E : Fin (m + 2) → Fin (m + 2) → Mat K (m + 2) (m + 2)) col, d.mass = 1 →
      (∀ b j, E 0 b j 0 = if j = b.rev then 1 else 0) →
      let S := (uov (d.map fun O => key O fun (j : Fin (m + 2)) _ => j = 0) salt).whip (m + 2) E
      Whole (stdEarly (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr (n + 1))) ∧
    ∀ (gen : Dist (UKey K (v + 1) o (m + 1))) (O : Mat K (v + 1) o) (E : Fin κ → Fin κ → Mat K (m + 1) (m + 1)),
      let S := uov gen salt; let k := key O fun _ _ => False
      (∀ col, ((S.mayo col).slot K (0, 0, 0, k)).mass = 0) ∧ ∀ col, (((S.whip κ E).mayo col).slot K (0, 0, 0, k)).mass = 0 := by
  refine ⟨fun d col hd => (early_runs (uov_ok _ salt) hs Pt In col n).2.2 ((Unif.map_mass _ _).trans hd) fun k hk => ?_,
    fun d E col hd hE => (early_runs (whip_ok (uov_ok _ salt) _ E) hs Pt In col n).2.2 ((Unif.map_mass _ _).trans hd) fun k hk => ?_,
    fun gen O E => ?_⟩
  · obtain ⟨O, -, rfl⟩ := supp_map hk; exact ⟨_, uov_full _ salt O⟩
  · obtain ⟨O, -, rfl⟩ := supp_map hk; exact (whip_full h01 _ salt O E hE).2
  have z : ∀ x y j, (uov gen salt).A (key O fun _ _ => False) ((uov gen salt).vin x) y j = 0 := fun x y j => by
    rw [key_A]; exact (congrArg (x 0 * ·) (lsum_eq_zero fun _ _ => if_neg id)).trans (Semiring.mul_zero _)
  refine ⟨fun col => slot_stops col _ fun ⟨x, f⟩ => ?_, fun col => slot_stops col _ fun ⟨x, f⟩ => ?_⟩
  · obtain ⟨y, e⟩ := f fun _ => 1
    exact h01 ((z x y 0).symm.trans (congrFun e 0))
  · obtain ⟨y, e⟩ := f fun _ => 1
    refine h01 (Eq.trans (Eq.symm ?_) (congrFun e 0))
    refine (whip_A (uov_ok gen salt) E _ _ y 0).trans (lsum_eq_zero fun a _ => lsum_eq_zero fun b _ => lsum_eq_zero fun l _ => ?_)
    have z' : ∀ c d, (uov gen salt).A (key O fun _ _ => False) (((uov gen salt).whip κ E).vin x c) (y d) l = 0 := fun c d => z (x c) (y d) l
    simp only [z']; grind

end Frm.Oil
