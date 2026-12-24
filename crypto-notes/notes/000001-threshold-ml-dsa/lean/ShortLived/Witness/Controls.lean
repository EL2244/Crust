import ShortLived.Statement.Rows
import ShortLived.Witness.Sure
import ShortLived.Proof.Ledger
import Common.Tools.Ring
import Common.Tools.RingRot
/-! # Controls for the one-signer game

Each control takes one rule away and shows what breaks, beside a twin that keeps the rule.

* `KeyFixedFirst`: if the offset of the key may follow the sight of the share's image, a forger wins for sure.
* `OneNonceOneChallenge`: two responses on one nonce under two challenges fix the share's first part, and one response
  does not.
* `CapIsNoLedger`: a count of sessions does not bound the charges. One challenge that SampleInBall can give spends the
  budget of the row for 17 signers in 50 sessions, where the cap is 2,357.
* `ZeroIsDrawn`, a witness: the sampler draws the pair 0 with positive chance.
* `RowsAreTight`: a slightly larger budget misses the posterior width that `RowsFit` states. -/
noncomputable section
namespace ShortLived.Witness
open Common Classical Finset Function Polynomial
variable (S : Signer)

/-! ## The key's offset comes first -/
/-- The signer that lets the adversary fix the key again. -/
def stepAgain (a : Rho × Mat) : (x : Move S.X S.Off) → State S → Prg (x.Reply × State S)
  | .key r o, st => step S a (.key r o) { st with t := none }
  | x, st => step S a x st
def gameAgain (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (stepAgain S a) ⟨s, none, 0, fun _ => none⟩
  winsWith S call a r.1 r.2.t r.2.sessions
/-- It reads the share's image, cancels it by a second offset, and signs under the key 0. -/
def rogue : Adversary S := fun a => do
  let t ← call (R := Move.Reply) (.key 0 0)
  let _ ← call (R := Move.Reply) (.key 0 (-t.getD 0))
  pure ([], [← zeroSig (fun x => call (R := Move.Reply) (.hash x)) a []])
/-- The forger wins the changed game for sure. In the game itself it makes three calls of `H` and outputs one signature, so
the bound covers it. -/
def KeyFixedFirst : Prop := ∀ S : Signer, Pr (gameAgain S (rogue S)) = 1 ∧
  (∀ a, (rogue S a).Calls Move.isHash 3) ∧ ∀ a, Leaves (fun r => r.2.length ≤ 1) (rogue S a)

theorem keyFixedFirst : KeyFixedFirst := fun S => by
  refine ⟨?_, fun a => ⟨by simp [Move.isHash], fun _ => ⟨by simp [Move.isHash], fun _ => ?_⟩⟩, fun a _ _ _ _ _ => le_rfl⟩
  · rw [Pr, law_eq_lazy]
    refine sure _ fun g => ?_
    have e : ∀ x, fixed g (call x : Prg Out) = .pure (g x) := fun _ => rfl
    simp only [gameAgain, fixed_bind, fixed_sample]
    have run : ∀ (a : Rho × Mat) (s : Pair), fixed g ((rogue S a).serve (stepAgain S a) ⟨s, none, 0, fun _ => none⟩) =
        .pure (([], [zeroAt g a []]), ⟨s, some 0, 0, fun _ => none⟩) := fun a s => by
      simp only [rogue, zeroSig, digest, serve_seq, serve_call, serve_pure, stepAgain, step, pure_bind,
        fixed_bind, fixed_map, fixed_call, fixed_pure, PMF.pure_bind, Option.getD_some, add_zero, add_neg_cancel]
      rfl
    simp only [run, PMF.pure_bind, winsWith, points, List.mapM_cons, List.mapM_nil, fixed_bind, fixed_map, fixed_pure,
      accepts_zero e, fixed_recompute e, fixed_digest e]
    simp
  · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩

/-! ## One nonce, one challenge -/
/-- Two nonces and shares that give the same responses to two challenges have one share. With one challenge, any share
fits any response. -/
def OneNonceOneChallenge : Prop :=
  (∀ (c c' : Fin 256 → ℤ) (y y' s s' : Vec 5 ℤ), c ≠ c' → y + scale c s = y' + scale c s' →
    y + scale c' s = y' + scale c' s' → s = s') ∧
  ∀ (c : Fin 256 → ℤ) (z s : Vec 5 ℤ), ∃ y, y + scale c s = z

/-- `X^256 + 1` is the cyclotomic polynomial of order 512, so the ring of integer polynomials modulo it has no zero divisor. -/
instance : IsDomain (Negacyclic.Rg ℤ) := by
  have h : (X ^ 256 + C 1 : ℤ[X]) = cyclotomic (2 ^ (8 + 1)) ℤ := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]; simp [sum_range_succ, add_comm]
  refine AdjoinRoot.isDomain_of_prime ?_
  rw [h]
  exact (cyclotomic.irreducible (Nat.two_pow_pos _)).prime

theorem oneNonceOneChallenge : OneNonceOneChallenge := by
  refine ⟨fun c c' y y' s s' hc h h' => Negacyclic.ext_ev fun j => ?_, fun c z s => ⟨z - scale c s, sub_add_cancel ..⟩⟩
  have k : scale c s + scale c' s' = scale c s' + scale c' s := by linear_combination h - h'
  have k' := congrArg (fun v => Negacyclic.ev (Negacyclic.elt v j)) k
  have add : ∀ u v : Vec 5 ℤ, Negacyclic.ev (Negacyclic.elt (u + v) j) =
      Negacyclic.ev (Negacyclic.elt u j) + Negacyclic.ev (Negacyclic.elt v j) := fun u v => by
    simp [Negacyclic.ev, Negacyclic.elt, add_mul, sum_add_distrib]
  simp only [add, Negacyclic.ev_scale, Int.cast_id] at k'
  have ne : Negacyclic.ev c - Negacyclic.ev c' ≠ 0 := sub_ne_zero.2 fun e => hc (Negacyclic.ev_injective e)
  refine sub_eq_zero.1 ((mul_eq_zero.1 (show (Negacyclic.ev c - Negacyclic.ev c') * _ = 0 by
    linear_combination k')).resolve_left ne)

/-! ## The cap is no ledger -/
/-- The challenge `1 + X + .. + X^48`. -/
def peak : Fin 256 → ℤ := fun k => if k.val < 49 then 1 else 0
def CapIsNoLedger : Prop := (∃ o, sampleInBall o = peak) ∧
  ∃ w ∈ rows, w.tMax = 17 ∧ w.cap = 2357 ∧ Fits w.B (List.replicate 48 peak) ∧ ¬ Fits w.B (List.replicate 50 peak)

theorem fits_replicate (B n : ℕ) (c : Fin 256 → ℤ) : Fits B (List.replicate n c) ↔ ∀ j, n * charge c j ≤ B * 2 ^ 32 := by
  simp [Fits]
theorem peak_drawn : sampleInBall (fun i => if 8 ≤ i.val then .ofNat _ (i.val - 8) else 0) = peak := by decide +kernel
theorem peak_charge : 2310 * 2 ^ 32 < charge peak 0 := by decide +kernel
theorem capIsNoLedger : CapIsNoLedger := by
  refine ⟨⟨_, peak_drawn⟩, ⟨17, [1, 7], [1, 4], [1, 7, 49, 346, 631], [1, 7, 49, 195], 11, 115500, 2357, 48762⟩,
    by simp [rows], rfl, rfl, ?_, ?_⟩ <;> rw [fits_replicate]
  · intro j
    have := charge_le (peak_drawn ▸ light_ball _) j
    simp only [worst] at this ⊢
    omega
  · intro h
    have := h 0
    have := peak_charge
    simp only at *
    omega

/-! ## The sampler can draw zero -/
/-- The pair 0 has positive mass under the sampler, whatever the weights, so runs on zero shares and nonces can occur. -/
def ZeroIsDrawn : Prop := ∀ ws ws' : List ℕ, (0 : Pair) ∈ (Draw.pair ws ws').support
theorem zero_value (ws : List ℕ) : (0 : ℤ) ∈ (Draw.value ws).support := by
  have b : (0 : ℤ) ∈ Draw.base.support :=
    (PMF.mem_support_map_iff ..).2 ⟨fun _ => 255, PMF.mem_support_uniformOfFintype _, by decide +kernel⟩
  suffices h : ∀ p : PMF ℤ, 0 ∈ p.support →
      (0 : ℤ) ∈ (ws.foldl (fun p (w : ℕ) => do let v ← p; let a ← Draw.base; pure (v + w * a)) p).support from
    h _ ((PMF.mem_support_pure_iff ..).2 rfl)
  induction ws with
  | nil => exact fun _ h => h
  | cons w ws ih =>
    exact fun p h => ih _ ((PMF.mem_support_bind_iff ..).2 ⟨0, h, (PMF.mem_support_bind_iff ..).2
      ⟨0, b, (PMF.mem_support_pure_iff ..).2 (by simp)⟩⟩)
theorem zeroIsDrawn : ZeroIsDrawn := fun ws ws' => by
  have e : ∀ n l, (0 : Fin n → ℤ) ∈ (each n fun _ => Draw.value l).support := fun n l => by
    rw [PMF.mem_support_iff, each_apply]
    exact prod_ne_zero_iff.2 fun _ _ => zero_value l
  exact (PMF.mem_support_bind_iff ..).2 ⟨0, e _ ws, (PMF.mem_support_bind_iff ..).2 ⟨0, e _ ws', (PMF.mem_support_pure_iff ..).2 rfl⟩⟩

/-! ## The rows leave little room -/
/-- At the row for 17 signers, a budget of 115,600 in place of 115,500 leaves a posterior width under 7.5. -/
def RowsAreTight : Prop := Widths.post 115600 (Draw.spread [1, 4]) (Draw.spread [1, 7, 49, 195]) < 7.5
theorem rowsAreTight : RowsAreTight := by
  unfold RowsAreTight Widths.post Widths.cont Draw.spread
  rw [Real.sqrt_lt' (by norm_num), mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num
end ShortLived.Witness
