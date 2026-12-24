import Common.Hops.Proof.HiddenEarly
import Common.Hops.Proof.LawVal
/-! # Hidden names: the relay into Hide, and equal names -/
noncomputable section
namespace Common.Hop.Key
open Classical Function Keyed
open scoped ENNReal
variable {N H X α σ : Type} {Y : X → Type} (may : H → X → Prop)

abbrev Up (N : Type) (Y : X → Type) := Hide.Call.Reply (Keyed.Call.Reply (N := N) Y may) (At N Y)
/-- The calls of the box as calls of Hide. -/
def pass : (c : Keyed.Call N may) → Prog _ (Up may N Y) (c.Reply Y may)
  | .ask n x => .ask (.ask (n, x)) .ret
  | c => .ask (.send c) .ret
def relay : Relay (Frame.Reply (Q := Keyed.Call N may) (α := Bool) (Keyed.Call.Reply Y may) Unit) (Up may N Y) where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  start := ()
  answer
    | .start, s => .ret ((), s)
    | .call (.ask n x), s => .ask (.inl (.ask (n, x))) fun y => .ret (y, s)
    | .call (.eval h x ok), s => .ask (.inl (.send (.eval h x ok))) fun y => .ret (y, s)
    | .call (.show h), s => .ask (.inl (.send (.show h))) fun y => .ret (y, s)
    | .finish b, s => .ret (b, s)
theorem relay_run (B : Caller (Keyed.Call.Reply (N := N) Y may)) : (relay may).run (framed B) = (B ()).via (pass may) := by
  rw [Relay.run_eq]
  show (relay may).go (((B ()).serve (fun x _ => .ask (Frame.call x) fun r => .ret (r, ())) ()).bind
    fun a => .ask (.finish a.1) .ret) () (fun _ => none) = _
  induction B () with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask c k ih => rcases c with _ | _ | _ <;> exact congrArg _ (funext ih)
theorem relay_fits (B : Caller (Keyed.Call.Reply (N := N) Y may)) {o : Keyed.Call N may → Bool}
    {a c : Hide.Call (Keyed.Call N may) (N × X) → Bool} (o₁ : ∀ n x, o (.ask n x) = true) (o₂ : ∀ h x ok, o (.eval h x ok) = false)
    (o₃ : ∀ h, o (.show h) = false) (ha : ∀ p, a (.ask p) = true) (hc : ∀ m, c (.send m) = false) :
    (relay (Y := Y) may).Fits (Frame.mark o) a c (framed B) 1 0 := by
  refine fits_of_own _ ?_ ?_
  · rintro (_ | (⟨n, x⟩ | _ | _) | _) s u <;> simp only [Frame.mark, o₂, o₃, Bool.false_eq_true] at u
    exact ⟨.ask (.inl (.ask (n, x))) .ret, ⟨ha _, one_pos, fun _ => trivial⟩, rfl⟩
  · induction framed B with
    | ret a => trivial
    | draw p k ih => exact fun b _ => ih b
    | ask x k ih =>
      unfold Law.Own
      rcases x with _ | (_ | _ | _) | _ <;> simp only [Frame.mark, o₁, o₂, o₃, Bool.false_eq_true, if_true, if_false]
      exacts [ih _, ih, ⟨(congrArg Bool.toNat (hc _)).le, fun r => by rw [Nat.zero_sub]; exact ih r⟩, ⟨(congrArg Bool.toNat (hc _)).le, fun r => by rw [Nat.zero_sub]; exact ih r⟩, ih _]
theorem serve_pass {h : (c : Hide.Call (Keyed.Call N may) (N × X)) → σ → Code N H Y (Up may N Y c × σ)}
    {h' : (c : Keyed.Call N may) → σ → Code N H Y (c.Reply Y may × σ)} (e₁ : ∀ n x, h (.ask (n, x)) = h' (.ask n x))
    (e₂ : ∀ g x ok, h (.send (.eval g x ok)) = h' (.eval g x ok)) (e₃ : ∀ g, h (.send (.show g)) = h' (.show g))
    (p : Prog _ (Keyed.Call.Reply (N := N) Y may) α) : ∀ s, (p.via (pass may)).serve h s = p.serve h' s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw p k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask c k ih =>
    intro s
    rcases c with _ | _ | _ <;> rw [Prog.serve]
    · rw [← e₁]; exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
    · rw [← e₂]; exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
    · rw [← e₃]; exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)
variable [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))
omit [Fintype H] in
theorem box_eq (s : σ) (h : (c : Keyed.Call N may) → σ → Code N H Y (c.Reply Y may × σ))
    (B : Caller (Keyed.Call.Reply (N := N) Y may)) : (box (Cell.law ν) s h fun _ => True).chance B =
      (lv (Cell.law ν) h (fun a _ => indB a) (B ()) s fun _ => none).toReal := by
  rw [box, chance_on, ← lazy_end (out := fun a _ => a)]
  simp only [decide_true, Bool.and_true]; rfl
theorem clash : avg (unif (H → N)) (fun f => indB (decide (¬ Injective f))) ≤
    .ofReal (Fintype.card H ^ 2 / (2 * Fintype.card N)) := by
  have two (a b : H) (e : a ≠ b) : avg (unif (H → N)) (fun f => indB (decide (f a = f b))) = (Fintype.card N : ℝ≥0∞)⁻¹ := by
    rw [avg_redraw a, avg_comm]
    simp only [update_self, update_of_ne e.symm, avg_point, avg_const]
  have sum : avg (unif (H → N)) (fun f => indB (decide (¬ Injective f)) + indB (decide (¬ Injective f))) ≤
      Fintype.card H ^ 2 * (Fintype.card N : ℝ≥0∞)⁻¹ := by
    calc _ ≤ avg (unif (H → N)) fun f => ∑ p ∈ Finset.univ.offDiag, indB (decide (f p.1 = f p.2)) := by
          refine avg_mono _ fun f => ?_
          by_cases u : Injective f
          · simp [indB, u]
          · obtain ⟨a, b, e, ne⟩ := not_injective_iff.1 u
            refine le_trans ?_ (Finset.sum_le_sum_of_subset (s := {(a, b), (b, a)}) (by simp [Finset.insert_subset_iff, ne, ne.symm]))
            rw [Finset.sum_pair (by simp [ne])]; simp [indB, u, e]
      _ ≤ _ := by
          rw [avg_sum, Finset.sum_congr rfl fun p m => two p.1 p.2 (Finset.mem_offDiag.1 m).2.2, Finset.sum_const, nsmul_eq_mul,
            Finset.offDiag_card]
          exact mul_le_mul' (by rw [sq]; exact_mod_cast Nat.sub_le _ _) le_rfl
  have pos : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  rw [avg_add, ← two_mul] at sum
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, div_eq_mul_inv,
    ENNReal.mul_inv (by simp) (by simp), mul_left_comm]
  calc _ = 2⁻¹ * (2 * _) := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := mul_le_mul' le_rfl sum
theorem ind_le (b : Bool) : indB b ≤ 1 := by cases b <;> simp [indB]
end Common.Hop.Key
