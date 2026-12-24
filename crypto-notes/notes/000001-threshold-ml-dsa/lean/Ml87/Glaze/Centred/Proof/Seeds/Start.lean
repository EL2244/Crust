import Ml87.Glaze.Centred.Proof.Seeds.Ops
import Ml87.Glaze.Centred.Proof.Service.Kem
-- A copy of `Glaze.Centred.Proof.Seeds.Start` at the constants of ML-DSA-87.
/-! # The seeds of a run, and the prices of the slots -/
noncomputable section
namespace Glaze.Game.Generated.Secret
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Serves
open Finset hiding image
open Gyre.Links (closed Nil dist)
open scoped ENNReal
open Common.Subgaussian (pi_apply pi_map)
variable {Γ : Setting} {π : Coined} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {W n : ℕ} {a : Party Γ.ρ → B32} {b : Party Γ.ρ → Dig} {U : Set (Slot Γ)}
  (i : Party Γ.ρ)

theorem seeds_near (h : Party Γ.ρ × ℕ) {N : ℕ} {e : Fin N → PieceSet Γ.ρ} (inj : Injective e) (m : ∀ j, (h, .seed (e j)) ∈ U) {k : _ → Hid Γ → _} {k'}
    (next : ∀ v U', (∀ t ∈ U, (∀ V, t.2 ≠ .seed V) → t ∈ U') → Close π W a b U' n (k v) (k' v)) :
    Close π W a b U n (fun ω => each N (fun j => if Deals i (e j) then call (R := Hashes₀ π Γ) (.inr (.seed (ω.2 h) (e j))) else pure 0) >>= (k · ω))
      (each N (fun j => if Deals i (e j) then sample (Common.unif B32) else pure 0) >>= k') := by
  induction N generalizing U with
  | zero => exact next _ U fun _ q _ => q
  | succ N ih =>
    have ih (U₁) (m₁ : ∀ j : Fin N, (h, .seed (e j.succ)) ∈ U₁) (sub : ∀ t ∈ U, (∀ V, t.2 ≠ .seed V) → t ∈ U₁) (v : B32) :=
      ih (U := U₁) (inj.comp (Fin.succ_injective N)) m₁ (k := fun u => k (Fin.cons v u)) (k' := fun u => k' (Fin.cons v u))
        fun u U' c => next _ U' fun t q s => c t (sub t q s) s
    simp only [each_succ, bind_assoc, pure_bind]
    split
    · refine take (U' := U \ {(h, .seed (e 0))}) h (.seed (e 0)) (m 0) Set.diff_subset (by simp) _ (fun y T v => put T (.inr (.seed y (e 0))) v) (fun _ _ _ => only_put)
        (k := fun v ω => each N (fun j => if Deals i (e j.succ) then call (R := Hashes₀ π Γ) (.inr (.seed (ω.2 h) (e j.succ))) else pure 0) >>= fun u => k (Fin.cons v u) ω)
        (fun w _ q => (val_new q _).trans (by rfl)) (ih _ (fun j => ⟨m _, by simpa using fun q => Fin.succ_ne_zero j (inj q)⟩) fun t q s => ⟨q, fun g => s (e 0) (congrArg Prod.snd g)⟩)
    · simp only [pure_bind]; exact ih U (fun j => m _) (fun _ q _ => q) 0
theorem first_same (keys : Listed Γ π.toPrimitives) (c : ℕ) :
    (first i keys c).Same (across (fun V => if Deals i V then sample (Common.unif B32) else pure 0) >>= firstOn i keys c) := by
  let cut (s : Box Γ.ρ) : Box Γ.ρ := fun V => if Deals i V then s V else 0
  have e (s) : firstOn i keys c (cut s) = firstOn i keys c s := by
    have one (j p) : Box.only i j (cut s + p) = Box.only i j (s + p) := funext fun V => by by_cases q : Deals i V <;> simp [Box.only, cut, q]
    have two (V) : (if Deals i V then some (cut s V) else none) = if Deals i V then some (s V) else none := by by_cases q : Deals i V <;> simp [cut, q]
    simp only [firstOn, two]
    exact congrArg _ (funext fun cm => congrArg (others i none · >>= _) (funext fun j => congrArg _ (funext fun e => congrArg _ (funext fun p => by erw [one j p]))))
  have law : dist (across fun V => if Deals i V then sample (Common.unif B32) else pure 0) = (Common.unif (Box Γ.ρ)).map cut := by
    have : Common.unif (Box Γ.ρ) = Subgaussian.pi fun _ => Common.unif B32 := by ext y; simp [pi_apply, ENNReal.inv_pow]
    rw [dist_across, this, ← pi_map (f := fun V (v : B32) => if Deals i V then v else 0)]
    refine congrArg Subgaussian.pi (funext fun V => ?_)
    split
    exacts [(Gyre.Links.dist_sample _).trans (PMF.map_id _).symm, (PMF.map_const ..).symm]
  refine (Prog.Same.sample_comm _ (op₅ .toss) _).symm.trans (.symm ?_)
  have := (closed_same (Q := Op₅ π.toPrimitives Γ) (R := Op₅.Ans) (across fun V => if Deals i V then sample (Common.unif B32) else pure 0)).left (firstOn i keys c)
  rw [law] at this
  refine .trans (.of_eq ?_) ((this.trans (.sample_map _ cut _)).trans (.of_eq (by simp only [e]; rfl)))
  simp only [closed, across, via_map, via_each, via_ite, via_sample, via_pure]

/-- The price that bounds the reads of a slot. -/
def Kind.fee : Kind Γ.ρ → Fee | key | fresh => ⟨0, 0, 0, fun _ => 0, 1⟩ | hedge => ⟨1, 0, 0, fun _ => 0, 0⟩ | _ => ⟨0, 0, 0, fun _ => 0, 0⟩
theorem meets (κ : Kind Γ.ρ) (keys : Listed Γ π.toPrimitives) : κ.fee.Meets κ.mark keys :=
  ⟨fun x e => by cases x <;> first | exact Bool.noConfusion e | (cases κ <;> rfl), fun _ _ _ => by cases κ <;> rfl, fun _ => by cases κ <;> exact le_rfl,
    fun _ => by cases κ <;> exact le_rfl, fun _ => by cases κ <;> exact le_rfl⟩
theorem control_slots {x} (h : ¬ Starts x) (r : Option (Run π.toPrimitives Γ.ρ)) (f : Folder) (κ : Kind Γ.ρ) :
    Owes κ.mark (control₅ i True True x r f) (κ.fee.run r) fun y m => κ.fee.run y.2.1 ≤ m := by
  obtain ⟨body, e, k⟩ := control_owes (own := True) (binds := True) i x r f
  have z (c) : κ.fee.ψ c = 0 := by cases κ <;> rfl
  exact e ▸ .free (Prog.Calls.call_zero (by cases κ <;> rfl) _) fun keys =>
    ((k keys _ _ (meets κ keys) fun s => (h s).elim).mono (by simp [z, h])).within fun _ _ q => by omega
theorem firstOn_slots (keys : Listed Γ π.toPrimitives) (c : ℕ) (s) (κ : Kind Γ.ρ) (h : ∀ V, κ ≠ .seed V) :
    Owes κ.mark (firstOn i keys c s) 1 fun y m => κ.fee.run y.2 ≤ m := by
  have calls : (firstOn i keys c s).Calls κ.mark (opener κ.mark keys c) :=
    (op_calls _ le_rfl).bind fun _ => (parcels_calls i (meets κ keys) ..).bind_le (b := 0) (fun _ => trivial) le_rfl
  refine (Owes.of_leaves (n := κ.fee.start Γ) calls (leaves_all (P := fun _ => True) _ fun _ => trivial) ?_).within fun y m q => q.2 ▸ run_le _
  cases κ <;> simp [opener, Kind.mark, Kind.fee, Fee.start, Bool.toNat, cond_eq_ite]

end Glaze.Game.Generated.Secret
