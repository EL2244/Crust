import MoulinMajority.WithoutKeyFile.Proof.Combined.Count
import MoulinMajority.WithoutKeyFile.Algorithms.Proof.KemRowLow
open Common.Hop MoulinMajority.ManyKeys MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls
open MoulinMajority.OnBytes.KemSolverCalls
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Byte MoulinMajority.Linking MoulinMajority.ByteMove MoulinMajority.ByteMove.YCount MoulinMajority.WithoutKeyFile.Approvals
open Common (Layer Nothing onBelow)
open Common.Hop (tools)
open Common.Hop (calls_le calls_one)
open Moulin.Proof.Box (Ora X)

theorem serve_still {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} (h : (y : Q) → σ → Prog Q' R' (R y × σ)) (c : Q' → Bool)
    (other a : Q → Bool) (t : σ) (step : ∀ y, other y = false → Law.Spends c (h y t) (a y).toNat fun r _ => r.2 = t)
    {p : Prog Q R β} {n d : ℕ} (none : Law.Calls other p 0) (u : Law.Calls a p n) :
    Law.Spends c (p.serve h t) (n + d) fun r m => r.2 = t ∧ d ≤ m := by
  induction p generalizing n with
  | ret b => exact ⟨rfl, Nat.le_add_left _ _⟩
  | draw q k ih => exact fun b hb => ih b (none b hb) (u b hb)
  | ask y k ih =>
    have hy : other y = false := by simpa using none.1
    have u1 := u.1
    refine Law.spends_bind.2 (Made.spends_up (step y hy) (by omega) fun r m e l => ?_)
    rw [e]
    exact Pass.spends_up (ih r.1 (by simpa [hy] using none.2 r.1) (u.2 r.1)) (by omega) fun b m m' e e' => ⟨e.1, by omega⟩

variable {G : Setup} (k : Kit G) (level : ℕ)
theorem lost_all (o : LayerOutput G (End G)) (s : State G) : Law.Calls (fun _ => true) (lost level o s) (2048 + s.reports.length) := by
  have un (o : LayerOutput G (ℕ × Bytes × Sig)) : Law.Calls (fun _ => true) (unapproved o s) 1024 := by
    unfold unapproved; cases s.stored[o.1.1]?
    · trivial
    · exact calls_le (n := 1) (m := 4 + 0) (calls_one _) (fun _ => calls_add (calls_add (a := 3) (b := 1)
        (Shared.Gauss.Core.calls_recompute calls_hash ..) fun ⟨_, _, _⟩ => calls_add (b := 0) (calls_hash _) fun _ => trivial) fun _ => trivial) (by omega)
  have w : Law.Calls (fun _ => true) (outputWins o.2.1 o.2.2 s o.1.1) 2048 := by
    rcases o.1.1 with w | ⟨no, r, σ⟩ | ⟨no, r, f⟩
    · cases w
      · exact calls_add (a := 1024) (b := 1024) (Law.calls_map.2 (calls_verdict ..)) fun _ => Law.calls_map.2 (un _)
      exacts [Law.calls_mono (calls_verdict false (.key ..) s) (by omega), Law.calls_mono (calls_verdict false (.shareModP ..) s) (by omega),
        Law.calls_mono (calls_verdict false (.shareModQ ..) s) (by omega)]
    all_goals trivial
  have b : Law.Calls (fun _ => true) (inconsistent () s) s.reports.length :=
    calls_le (m := 0) (calls_mapM' (n := 1) (fun _ => Law.calls_map.2 (calls_one _)) _) (fun _ => trivial) (by omega)
  refine calls_le (n := 0) (m := 2048 + (s.reports.length + 0)) ?_ (fun _ => calls_add w fun _ => calls_add b fun _ => trivial) (by omega)
  cases o.1.2.1 <;> trivial

def unprobed : Vault G ⊕ Empty → Bool
  | .inl .look | .inl (.sec (.tag ..) _) | .inl (.sec (.check ..) _) => false | _ => true
def direct : SecretCall G → Bool | .ask _ | .tag .. | .check .. => true | _ => false
abbrev closing : LayerOutput G (End G) × Bool → State G → X Bool := fun o s => (o.2 || ·) <$> lost level o.1 s
theorem both_only (o : LayerOutput G (End G)) (s : Wires G) : Law.Calls unprobed (Count.both o s) 0 :=
  ⟨le_rfl, fun _ => Law.calls_map.2 (probe_calls0 _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) s)⟩
theorem inner_still (c) (a : Vault G ⊕ Empty → Bool) (t : (lowC (closing level)).σ)
    (ht : ∀ n y h, (c (.inl (.tag n y))).toNat ≤ (a (.inl (.sec (.tag n y) h))).toNat)
    (hc : ∀ n y τ h, (c (.inl (.check n y τ))).toNat ≤ (a (.inl (.sec (.check n y τ) h))).toNat) (y) (hy : unprobed y = false) :
    Law.Spends c ((lowC (closing level)).inner Nothing y t) (a y).toNat fun r _ => r.2 = t := by
  obtain ⟨u, w, s⟩ := t
  rcases y with y | e
  · cases y with
    | look => exact rfl
    | sec x h =>
      cases x with
      | tag n y => exact ⟨ht n y h, fun _ => rfl⟩
      | check n y τ => exact ⟨hc n y τ h, fun _ => rfl⟩
      | _ => cases hy
    | _ => cases hy
  · exact e.elim
theorem low_last {α : Type} {p : X Bool} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (a : α) (t : Unit × GameState G) :
    Law.Calls (fun _ => true) (right (V₀ := Nothing) ((lowC fun (_ : α) _ => p).last a t)) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q g ih => exact fun b m => ih b (h b m)
  | ask z g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem probed_last (o : LayerOutput G (End G)) (s : (probed k level).σ) (j : ℕ) (hs : Grown j s) :
    Law.Calls (fun _ => true) ((probed k level).last o s) (2 * j ^ 2 + 2 ^ 19 * j + 2049) := by
  have a : s.1.stored.length ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left hs.2.2.1 2
  have b := hs.2.2.2
  refine Law.calls_mono (Law.calls_bind.2 ((serve_still ((lowC (closing level)).inner Nothing) _ unprobed (onBelow (!Vault.isOra ·)) s.2
    (inner_still level _ _ s.2 (fun _ _ _ => le_rfl) fun _ _ _ _ => le_rfl) (d := 2048 + s.2.2.2.reports.length) (both_only o s.1)
    (Count.both_light o s.1).2.1).imp fun r m e => ?_)) (by omega)
  exact Law.calls_mono (low_last (p := closing level r.1 r.2.2.2) (Law.calls_map.2 (lost_all level r.1.1 r.2.2.2)) r.1 r.2)
    (by rw [e.1]; exact e.2)
theorem probed_direct (o : LayerOutput G (End G)) (s : (probed k level).σ) :
    Law.Calls (onBelow (!direct ·)) ((probed k level).last o s) 0 :=
  Law.calls_bind.2 ((serve_still ((lowC (closing level)).inner Nothing) _ unprobed unprobed s.2
    (inner_still level _ _ s.2 (fun _ _ _ => le_rfl) fun _ _ _ _ => le_rfl) (d := 0) (both_only o s.1) (both_only o s.1)).imp
      fun _ _ _ => Law.calls_mono (calls_right (calls_right (Count.calls_side _ _))) (Nat.zero_le _))

theorem safe_direct : ((safe k false).comp (toMany k)).Profile direct (fun _ => false) fun _ => 1 := by
  refine (tools.passes _ _ _ _ _ _ _ _ (safe k false) direct (fun _ => false) (fun _ => 1) fun x s hx => ?_).2.2 _ _ _ _ _ _ _
    (many_profile k)
  cases x with
  | ask f => exact ⟨.ask (.inr f) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | tag n y => exact ⟨(·.read 0 32) <$> Safe.prfAt (s.pairs.getD n []) "echo" y, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | check n y τ =>
    exact ⟨(fun u => decide (τ = u.read 0 32)) <$> Safe.prfAt (s.pairs.getD n []) "echo" y, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | _ => cases hx
theorem below_last (o : LayerOutput G (End G)) (s : (kemBelow k level).σ) (j : ℕ) (hs : Grown j s.1) :
    Law.Calls (Sum.elim (fun _ => false) fun _ => true) ((kemBelow k level).last o s) (2 * j ^ 2 + 2 ^ 19 * j + 2057) := by
  have st := safeMany_steps k
  have st' : ((safe k false).comp (toMany k)).Steps direct (Sum.elim (fun _ => false) fun _ => true) (fun _ => True ∧ True) 8 :=
    ⟨st.first, fun x t hx => st.host x t fun h => hx (by cases x <;> first | rfl | cases h), st.last⟩
  exact Law.calls_bind.2 ((Made.spends_inner (d := 8) (safe_direct k) st'
    (Law.calls_iff.1 (calls_true (probed_last k level o s.1 j hs))) (probed_direct k level o s.1) ⟨trivial, trivial⟩
    (by simp only [max_self]; omega)).imp fun r _ e => Made.calls_of_spends
      (Made.spends_right (Law.calls_iff.1 (Law.calls_mono (st.last r.1 r.2 e.2.1) e.2.2))))
end MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
