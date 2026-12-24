import Common.Hops.Proof.HiddenApart
import Common.Hops.Proof.Back
/-! # Hidden names that no two handles share a rest: the way back -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Function Common Common.Hop Common.Hop.Key Common.Hop.Keyed
open scoped ENNReal
variable {N H X : Type} {Y : X → Type} {may : H → X → Prop} [Fintype H] [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x))

theorem early_back (apart : ∀ h h' x, may h x → may h' x → h = h') (B : Caller (Keyed.Call.Reply (N := N) Y may)) :
    Hide.chance (host may ν) true ((B ()).via (pass may)) (fun a _ => .ret a) ≤ (early may ν).chance B := by
  have e : early may ν = box (Cell.law ν) () (earlyCall (N := N) may) fun _ => True := by
    unfold early; congr 1
  rw [e, box_eq, Key.chance_eq may ν true _ fun a _ => a]
  refine le_of_eq (congrArg ENNReal.toReal ?_)
  symm
  rw [lv, planted ν _ _ Finset.univ]
  refine congrArg _ (funext fun f => ?_)
  rw [lv, serve_pass may (h' := trueCall may) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl]
  exact early_sep ν (fun h h' x _ a b => apart h h' x a b) indB (B ()) [] _ _ (by simp)
    ⟨fun h => by simp [plant], fun n x => by cases who may f n x <;> rfl⟩
theorem late_back (B : Caller (Keyed.Call.Reply (N := N) Y may)) :
    (late may ν).chance B ≤ Hide.chance (host may ν) false ((B ()).via (pass may)) (fun a _ => .ret a) := by
  have e : late may ν = box (Cell.law ν) [] (lateCall (N := N) may) fun _ => True := by
    unfold late; congr 1; funext c s
    rcases c with ⟨n, x⟩ | _ | h
    · simp only [lateCall, shownAt]; split <;> simp only [*] <;> rfl
    · rfl
    · rfl
  have u := late_eq may ν (fun a _ => indB a) (fun _ _ _ _ _ => rfl) ((B ()).via (pass may)) [] (fun _ => none) (fun f => f)
    fun _ _ _ => rfl
  simp only [Key.avg_const] at u
  rw [lv, serve_pass may (h' := lateCall may) (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ => rfl] at u
  rw [e, box_eq, Key.chance_eq may ν false _ fun a _ => a]
  exact ge_of_eq (congrArg ENNReal.toReal u)
theorem keyedApartBack [∀ x, Countable (Y x)] (B : Caller (Keyed.Call.Reply (N := N) Y may)) (v : Gains) (apart : ∀ h h' x, may h x → may h' x → h = h')
    (back : v.Back (· matches .ask ..) B) : let μ : ℝ := 1 / Fintype.card N
    Near ((late may ν).chance B) ((early may ν).chance B) (v.hideX 1 0 μ) (v.hideE 1 0 μ) := by
  intro μ
  have few (x : X) : (Finset.univ.filter (may · x)).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => apart a b x (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  have near := back 1 0 ((1 : ℕ) / Fintype.card N) (by positivity) _ _ _ _ (relay may)
    (relay_fits may B (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) _ _ (host may ν)
    (fun a _ => .ret a) (host_ok may ν) (fun _ _ => rfl) (hidden may ν 1 few)
  rw [relay_run] at near
  simp only [Nat.cast_one] at near
  exact (Real.sqrt_le_sqrt (late_back ν B)).trans (near.trans (add_le_add (Real.sqrt_le_sqrt (add_le_add (early_back ν apart B) le_rfl)) le_rfl))
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
