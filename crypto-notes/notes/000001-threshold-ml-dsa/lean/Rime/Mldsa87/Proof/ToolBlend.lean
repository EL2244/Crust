import Common.Hops.Proof.On
import Rime.Mldsa87.Proof.ToolBlendHost
import Rime.Mldsa87.Proof.ToolSpec
import Rime.Mldsa87.Proof.ToolTv
import Rime.Proof.Tools.All
open Common.Hop Common.Hop.Rule Common.SmallRange
noncomputable section
namespace Rime.Kit
open Classical Function Shared.Games Common Rime.Tool
open scoped ENNReal
variable {X β : Type} {Y : X → Type}

theorem via_call {Q α : Type} {R : Q → Type} (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem chance_entries (ν : (x : X) → PMF (Y x)) (B : Caller Y) :
    (entries ν).chance B = (lazy ν (B ()) (fun _ => none) true).toReal := by
  rw [entries, Hop.box, chance_on, play_route call B _ (by simp), via_call]
  exact congrArg (fun p => (lazy ν p _ true).toReal) (Rule.bind_ret _)
namespace Blend
variable (P : (x : X) → PMF (Option (Y x))) (R : (x : X) → PMF (Y x))
theorem law_true (p : Prog X Y β) : lazy (cellLaw P R) (p.via (reading true)) (fun _ => none) =
    lazy (fun x => ((P x).bind fun o => (R x).map (o, ·)).map fun v => v.1.getD v.2) p fun _ => none := by
  have a := tools.tables.1 _ _ β Y (Two Nothing fun x => Option (Y x) × Y x) _
    (laws (fun e => e.elim) fun x => (P x).bind fun o => (R x).map (o, ·)) Sum.inr (fun _ v => v.1.getD v.2) p Sum.inr_injective
    fun _ => rfl
  refine Eq.trans ?_ a
  rw [← tools.tables.2.2.1, via_via]; rfl
theorem law_false (p : Prog X Y β) : lazy (cellLaw P R) (p.via (reading false)) (fun _ => none) = lazy R p fun _ => none :=
  tools.tables.1 _ _ β Y (Cells Y) R (cellLaw P R) (.inr <| .inr ·) (fun _ => id) p (fun a b h => by simpa using h)
    fun _ => PMF.map_id _
def asking (B : Caller Y) : Hide.Player Nothing Y Bool := (sending (RG := Hide.Call.Reply Nothing Y) Hide.Call.ask id).run B ()
theorem chance_asking (b : Bool) (B : Caller Y) : Hide.chance (host P R) b (asking B) (fun a _ => pure a) =
    (lazy (cellLaw P R) ((B ()).via (reading b)) (fun _ => none) true).toReal := by
  rw [chance_eq, bind_pure, asking, run_sending]
  congr 3
  induction B () with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.bind (reading b x)) (funext ih)
end Blend
open Rime.Kit.Blend in
theorem blends : Blends := by
  intro X Y L R B δ hδ h
  have rare (x : X) : (patch (h x)).map Option.isSome true ≤ .ofReal δ := by
    rw [patch_some_le, tsub_le_iff_right, ENNReal.ofReal_sub _ hδ, ENNReal.ofReal_one]
    exact le_add_tsub
  have hid := host_hidden (fun x => patch (h x)) R hδ rare
  have yes : Hide.chance (host (fun x => patch (h x)) R) true (asking B) (fun a _ => pure a) = (entries L).chance B := by
    rw [chance_asking, law_true, chance_entries]; simp only [mix]
  have no : Hide.chance (host (fun x => patch (h x)) R) false (asking B) (fun a _ => pure a) = (entries R).chance B := by
    rw [chance_asking, law_false, chance_entries]
  have fit {a c : Hide.Call Empty X → Bool} := fits_sending (RG := Hide.Call.Reply Nothing Y) Hide.Call.ask id B (a := a) (c := c)
  have run := run_relayOf (sending (RG := Hide.Call.Reply Nothing Y) Hide.Call.ask id) () B
  rw [← yes, ← no, asking, ← run]
  exact ⟨fun v hv => ((hv 1 0).1 δ hδ).1 _ _ _ _ _ (fit fun _ => rfl) _ _ _ _ (host_ok _ _) hid,
    fun w hw => ((hw 1 0).2 δ hδ).2.2 _ _ _ _ _ (fit fun _ => rfl) _ _ _ _ (host_ok _ _) (fun _ _ => rfl) hid⟩
theorem common {p q : PMF β} {δ : ℝ} (hδ : 0 ≤ δ) (h : tv p q ≤ .ofReal δ) :
    ∃ m : PMF β, (∀ y, .ofReal (1 - δ) * m y ≤ p y) ∧ ∀ y, .ofReal (1 - δ) * m y ≤ q y := by
  have le : ENNReal.ofReal (1 - δ) ≤ ∑' a, min (p a) (q a) := by
    rw [ENNReal.ofReal_sub _ hδ, ENNReal.ofReal_one, tsub_le_iff_right, ← common_add_tv p q]
    exact add_le_add le_rfl h
  by_cases z : ∑' a, min (p a) (q a) = 0
  · exact ⟨p, by simp [le_zero_iff.1 (z ▸ le)]⟩
  · have one (y : β) : ENNReal.ofReal (1 - δ) * PMF.normalize _ z (common_ne_top p q) y ≤ min (p y) (q y) := by
      rw [PMF.normalize_apply, mul_left_comm]
      exact mul_le_of_le_one_right' ((mul_le_mul_left le _).trans (ENNReal.mul_inv_cancel z (common_ne_top p q)).le)
    exact ⟨_, fun y => (one y).trans (min_le_left ..), fun y => (one y).trans (min_le_right ..)⟩
theorem entries_near : Entries := by
  intro X Y L B v w δ b hδ h hv pos hw
  have h' (x : X) : tv (L b x) (L (!b) x) ≤ .ofReal δ := by
    cases b
    · exact (tv_symm ..).trans_le (h x)
    · exact h x
  choose m left right using fun x => common hδ (h' x)
  have back := (hw 1 0).2 δ hδ
  exact chains.2.1 _ _ _ _ _ _ _ (chance_nonneg ..) (add_nonneg (chance_nonneg ..) back.2.1) pos back.1
    ((blends X Y _ m B δ hδ left).1 v hv) ((blends X Y _ m B δ hδ right).2 w hw)
theorem parts : Parts := by
  intro X P Y Z _ _ _ _ s B w M b pos le bounds
  have rule' := ((bounds 1 0).1 M pos).2.2 X P Y Z s
    (relayOf (sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id) ()) le
    (fits_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id B fun _ => rfl)
  have rule := run_relayOf (sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id) () B ▸ rule'
  have same (c : Bool) : (factoring Y Z s c).chance B =
      chance s c ((sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id).run B ()) := by
    cases c
    · exact (chance_on ..).trans (congrArg (fun p => (lazy _ p _ true).toReal)
        ((play_route call B _ (by simp)).trans (served_sending (RG := fun c : Probe X => Y × Z (s c.point)) Probe.ask id B
          fun c => call (R := fun x => Y × Z (s x)) c.point).symm))
    · exact (chance_on ..).trans (congrArg (fun p => (lazy _ p _ true).toReal)
        ((play_route (factored s) B _ (by simp)).trans (served_sending (RG := fun c : Probe X => Y × Z (s c.point))
          Probe.ask id B fun c => factored s c.point).symm))
  rw [same, same]
  cases b
  exacts [rule.2, rule.1]
end Rime.Kit
