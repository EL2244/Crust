import LateApproval.Proof.Quantum.Hosts
import LateApproval.Proof.Quantum.Bound

/-! # Many keys around a quantum adversary -/
noncomputable section
namespace LateApproval.Keys
open Common Common.KeyOnly Common.Ladder Function Classical Quantum.Lifting
open MoulinTables (Setup)
open MoulinTables.Keys (leaves_mapped cap serve_cap costs_cap Short short_start)
open MoulinCores.Gained (spends_of_costs)
variable {G : ℕ} (s : Fin G → Setup) (g : Fin G)

def refuseAll (x : (g : Fin G) × Call (s g)) : Reply (s x.1) x.2 := refuse (s x.1) x.2
theorem all_keeps (key) (x st) (i : AllShort s st) : Leaves (AllShort s ·.2) (allHost s key x st) := by
  rcases x with x | ⟨j, x⟩
  · exact fun _ => i
  · refine leaves_mapped (whole_kept _ 0 _ x _ (i j)).2 fun r h g => ?_
    by_cases e : g = j
    · subst e; simpa only [update_self] using h
    · simpa only [update_of_ne e] using i g
/-- The other keys, with their secrets in the state. -/
def others (x : Bytes ⊕ (g : Fin G) × Call (s g)) (u : (Fin G → Key) × States s) :
    Announcer (profile (s g)) (s g).Reply (Two (fun _ => Out) (fun x => Reply (s x.1) x.2) x × (Fin G → Key) × States s) :=
  (fun r => (r.1, u.1, r.2)) <$> cap (AllShort s) (refuseAll s) (otherHost s g u.1) x u.2
theorem atKey_wrapped (A : Keyed s) : atKey s g A =
    wrapped ((·, starts s) <$> sample (each G fun _ => ideal Stock.key)) (others s g) (fun a _ => pure a.2) A := by
  rw [atKey_eq, wrapped, bind_map_left]
  refine congrArg _ (funext fun key => ?_)
  rw [serve_cap (no := refuseAll s) (other_keeps s g key) A _ fun g => short_start _]
  exact (map_eq_pure_bind ..).trans (Quantum.Lifting.carried (fun k => cap (AllShort s) (refuseAll s) (otherHost s g k)) key A _ fun a _ => pure a.2)
variable {A : Keyed s} {m : ℕ} {v : Gains}
theorem others_forward : KeyOnly.Forwards (others s g) Sum.isLeft Sum.isLeft := by
  rintro (x | c) u h
  · exact ⟨.inl x, id, rfl, rfl⟩
  · cases h
theorem atKey_bounds (sends : Sends Sum.isLeft (fun _ : Unit => A) m) (h : v.Bounds Sum.isLeft fun _ : Unit => A) :
    (v.under (fun k => k) (544 * m + 0)).Bounds Sum.isLeft fun _ : Unit => atKey s g A := by
  rw [atKey_wrapped]
  have : Nonempty ((Fin G → Key) × States s) := ⟨0, starts s⟩
  refine bounds_wrapped (e := 0) (last := fun (a : Fin G × Bytes × Sig) _ => pure a.2) (by exact fun _ => trivial) (others_forward s g) sends ?_
    (fun _ _ => trivial) h
  rintro (x | x) B hx
  · exact absurd rfl hx
  · exact spends_of_costs (costs_cap (costs_other s g (j := 1) (fun _ => le_rfl) le_rfl (fun _ => Nat.zero_le _) _) x _).map
theorem atKey_sends (sends : Sends Sum.isLeft (fun _ : Unit => A) m) : Sends Sum.isLeft (fun _ : Unit => atKey s g A) (1 * m + 0) := by
  rw [atKey_wrapped]
  refine sends_wrapped (e := 0) (last := fun (a : Fin G × Bytes × Sig) _ => pure a.2) (fun _ => trivial) (others_forward s g) sends ?_
    fun _ _ => trivial
  rintro (x | x) B hx
  · exact absurd rfl hx
  · exact spends_of_costs (costs_cap (costs_other s g (j := 0) (fun _ => le_rfl) (by omega) (fun _ => le_rfl) _) x _).map

end LateApproval.Keys

namespace LateApproval
open Common Common.KeyOnly Common.Ladder Function Classical Quantum.Lifting Keys
open MoulinTables.Keys (hosts_kept short_start leaves_mapped leaves_then)
open MoulinCores (Costs costs_read Hosts bits)

theorem quantumKeyed (h₀ : AnyGains) : QuantumKeyed := by
  intro G s ν F q d h m sends
  refine ⟨⟨?_, fun g => ?_⟩, fun W a ok caps hq hd hh hm => ?_⟩
  · refine hosts_kept sends (fun _ => sample (each G fun _ => ideal Stock.key)) (allHost s) (starts s)
      (fun r u => won ν (s r.1) (u.1 r.1) r.2 (u.2 r.1)) (fun _ _ => none) (AllShort s) (refuseAll s) (fun _ => short_start _) (all_keeps s)
      (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun k x u i => (whole_kept _ 1 _ _ _ (i x.1)).1.map) (fun _ _ => calls_won _ _ _ _ _)
      fun A _ => gameKeyed_eq s ν A
  · refine hosts_kept (n := 0) (K := Public × (Fin G → Key)) sends (fun k => (k, ·) <$> sample (each G fun _ => ideal Stock.key))
      (fun k x (u : States s × Gate (profile (s g)) × Inner (s g)) =>
        (fun r => (r.1.1, r.1.2, r.2)) <$> (otherHost s g k.2 x u.1).serve (behind m (s g) k.1) u.2)
      (starts s, {}, inner₀ (s g)) (fun r _ => pure r.2) (fun u => table (s g) u.2.2) (fun u => AllShort s u.1 ∧ Fine (s g) u.2.2) (refuseAll s)
      ⟨fun _ => short_start _, fine₀ _⟩ (fun k x u i => ?_) (fun _ _ _ => trivial) (fun k x u => ?_) (fun k x u i => ?_) (fun _ _ => trivial)
      fun A k => ?_
    · refine leaves_mapped (P := fun r => AllShort s r.1.2 ∧ Fine (s g) r.2.2) ?_ fun _ h => h
      have keep := other_keeps s g k.2 x u.1 i.1
      generalize otherHost s g k.2 x u.1 = o at keep
      have f := i.2
      generalize u.2 = t at f
      induction o generalizing t with
      | ret r => exact ⟨keep, f⟩
      | draw l c ih => exact fun b => ih b (keep b) t f
      | ask y c ih => exact leaves_then (behind_keeps _ _ _ y t f) fun r j => ih r.1 (keep r.1) r.2 j
    · simp only [otherHost, serve_map, serve_call, behind, Functor.map_map]
    · refine (MoulinTables.Counted.serve_kept (I := fun t => Fine (s g) t.2) (c := fun y => if Sum.isLeft y then 1 else 544) ?_
        (costs_other s g (j := 1) (fun _ => le_rfl) le_rfl (fun _ => le_rfl) _ x _ i.1) _ i.2).map
      rintro (y | y) t j
      · exact ⟨(costs_read _ _).map, behind_keeps _ _ _ _ _ j⟩
      · exact behind_kept _ _ _ y t j
    · simp only [forger_shut, atKey_eq, serve_seq, serve_sample, serve_map, serve_serve_pair, _root_.map_bind, bind_map_left, Functor.map_map]
      simp only [map_eq_pure_bind]
  · refine (eachKey G s ν (F.shadow ())).1.trans (Finset.sum_le_sum fun g _ => ?_)
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    let n : ℝ := 2 ^ 22 * (m + 1) + 544 * m
    have e := h₀ (s g) ν (atKey s g (F.shadow ())) ((Gains.quantum q d h).under (fun k => k) (544 * m + 0)) m
      (advantage (s g) m (atKey s g (F.shadow ())) + bits 300 + (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512) (ok g)
      (atKey_bounds s g sends ((Hop.meets _ _ _ _ _).2 F q d h caps)) (by simpa using atKey_sends s g sends) (Real.sqrt_nonneg _)
      (le_of_eq (by
        simp only [Gains.quantum, Gains.under, n]
        norm_num
        ring))
    refine e.trans (le_trans (le_of_eq ?_) (boundAt_le (ok g) a (n := n) (W := W) (Nat.cast_nonneg q) (Nat.cast_nonneg d)
      (Nat.cast_nonneg h) (by simp only [n]; linarith) (by exact_mod_cast hq) (by exact_mod_cast hd) (by exact_mod_cast hh)
      (by have : (2 ^ 23 * (m + 1) : ℝ) ≤ W := by exact_mod_cast hm
          simp only [n]; linarith) (advantage_nonneg ..)))
    congr 1 <;> simp only [Gains.quantum, Gains.under, n] <;> push_cast <;> ring_nf

end LateApproval
