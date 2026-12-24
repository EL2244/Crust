import Graupel.Flat.Proof.Plan.Lower
import Graupel.LockHides.Proof.Each
import Graupel.Proof.GMixReads
import Graupel.Proof.NoiseSlotJoin
/-! # Flat Graupel: the two keys are independent of each other and of what the games read of a block -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Finset Function Common
open Graupel.Proof.Plan (flatten position entry_eq position_inj)
open Graupel.Proof.Noise.Slots (tableOf entry_maps)
open Graupel.Lock (each_pmf_map unif_each)

section
variable {Ω I J A Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype (J → A)] [Nonempty (J → A)]
/-- Distinct places of a uniform table are uniform, and independent of a function that reads the other places alone. -/
theorem unif_split (e : Ω ≃ (I → A)) {ι : J → I} (hι : Injective ι) (f : Ω → Y)
    (hf : ∀ ω ω', (∀ i, (∀ j, ι j ≠ i) → e ω i = e ω' i) → f ω = f ω') :
    (unif Ω).map (fun ω => (f ω, e ω ∘ ι)) = (unif Ω).bind fun ω => (unif (J → A)).map (f ω, ·) := by
  let σ (p : Ω × (J → A)) : Ω × (J → A) := (e.symm (extend ι p.2 (e p.1)), e p.1 ∘ ι)
  have inv : Involutive σ := fun p => by
    refine Prod.ext ?_ ?_
    · simp only [σ, Equiv.apply_symm_apply, Equiv.symm_apply_eq]
      funext i
      by_cases h : ∃ j, ι j = i
      · obtain ⟨j, rfl⟩ := h; rw [hι.extend_apply]; rfl
      · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h]
    · simp only [σ, Equiv.apply_symm_apply]; exact extend_comp hι _ _
  have a : (unif (Ω × (J → A))).map (fun p => (f p.1, e p.1 ∘ ι)) = (unif Ω).map fun ω => (f ω, e ω ∘ ι) := by
    rw [unif_prod, PMF.map_bind]
    exact congrArg _ (funext fun ω => (PMF.map_comp ..).trans (PMF.map_const _ (f ω, e ω ∘ ι)))
  rw [← a, ← unif_map_equiv inv.toPerm, PMF.map_comp, unif_prod, PMF.map_bind]
  refine congrArg _ (funext fun ω => (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun x => ?_)))
  refine Prod.ext (hf _ _ fun i hi => ?_) ?_
  · show e (e.symm (extend ι x (e ω))) i = _
    rw [Equiv.apply_symm_apply, extend_apply' _ _ _ fun ⟨j, h⟩ => hi j h]
  · show e (e.symm (extend ι x (e ω))) ∘ ι = x
    rw [Equiv.apply_symm_apply, extend_comp hι]
theorem unif_places (e : Ω ≃ (I → A)) {ι : J → I} (hι : Injective ι) : (unif Ω).map (e · ∘ ι) = unif (J → A) := by
  have := congrArg (PMF.map Prod.snd) (unif_split e hι (fun _ => ()) fun _ _ _ => rfl)
  rw [PMF.map_comp, PMF.map_bind] at this
  refine this.trans (Eq.trans (congrArg _ (funext fun _ => ?_)) (PMF.bind_const _ (unif (J → A))))
  exact (PMF.map_comp ..).trans (PMF.map_id _)
end

/-! ## The unlock keys -/
def keyRow (x : Fin 7 × Fin 6) : Fin 60 := ⟨6 * x.1 + x.2, by omega⟩
theorem keyRow_inj : Injective keyRow := by decide
theorem unlock_law : (unif (Fin 60 → Fin 256 → ZP)).map (fun φ => unlockKey fun r a => quarter (φ r a)) =
    each 7 fun _ => unlockKeys := by
  unfold unlockKeys
  rw [each_pmf_map, ← unif_each, ← unif_map_equiv (Equiv.curry (Fin 7) (Fin 6) (Fin 256 → ZP)),
    ← unif_places (Equiv.refl (Fin 60 → Fin 256 → ZP)) keyRow_inj, PMF.map_comp, PMF.map_comp]
  rfl

/-! ## The gate keys -/
/-- The entries of W₈ that gate keys may read. -/
def Gated (s : Spot) : Prop := s.1 ∈ ({10, 12, 13, 14, 16, 18} : Finset (Fin 20)) ∧ 96 ≤ s.2.val
instance : DecidablePred Gated := fun _ => inferInstanceAs (Decidable (_ ∧ _))
theorem gate_gated : ∀ k n b, Gated (gateSpot k n b) := by decide +kernel
theorem noise_free (k i) : ¬ Gated (noiseSpot k i) := by
  have a : ∀ k i, ¬ Gated (noiseSpot k (.inl i)) := by decide +kernel
  have b : ∀ k i, ¬ Gated (noiseSpot k (.inr i)) := by decide +kernel
  rcases i with i | i
  exacts [a k i, b k i]
/-- The position, the entry and the side, read back from a spot. -/
def spotBack (s : Spot) : ℕ × ℕ × Bool :=
  let a := s.2.val; let m := s.1.val
  (if a % 16 < 7 then a % 16 else a % 16 - 7,
    14 * (if m = 10 ∨ m = 14 then 0 else if m = 12 ∨ m = 16 then 1 else 2) + (if a % 16 < 7 then (a - 96) / 16 else (a + 57) / 16),
    decide (14 ≤ m))
theorem spotBack_gate : ∀ k n b, spotBack (gateSpot k n b) = (k.val, n.val, b) := by decide +kernel
abbrev Behind := Fin 7 × Fin 42 × Bool × Bool
/-- The residues behind the gate keys. -/
def behind (x : Behind) : Fin 3 × Spot × Fin 8 := (2, gateSpot x.1 x.2.1 x.2.2.1, if x.2.2.2 then 5 else 2)
theorem behind_inj : Injective behind := by
  rintro ⟨k, n, b, c⟩ ⟨k', n', b', c'⟩ h
  obtain ⟨s, i⟩ := Prod.mk.inj (Prod.mk.inj h).2
  have := congrArg spotBack s
  simp only [spotBack_gate, Prod.mk.injEq, Fin.val_inj] at this
  obtain ⟨rfl, rfl, rfl⟩ := this
  revert i; cases c <;> cases c' <;> simp
def regroup : (Behind → ZP) ≃ (Fin 7 → Fin 42 → (ZP × ZP) × ZP × ZP) where
  toFun x k n := ((x (k, n, false, false), x (k, n, false, true)), x (k, n, true, false), x (k, n, true, true))
  invFun y j := let v := y j.1 j.2.1; let w := if j.2.2.1 then v.2 else v.1; if j.2.2.2 then w.2 else w.1
  left_inv x := by funext ⟨k, n, b, c⟩; cases b <;> cases c <;> rfl
  right_inv _ := rfl
def plainOf (φ : Residues) : PlainBlock := fun j t π => stepMaps π (φ j t π)
def keysOf (x : Behind → ZP) (k : Fin 7) : GateKey := fun n =>
  (Rejection.unitValue (regroup x k n).1 + 32 * Rejection.unitValue (regroup x k n).2 : ℤ)
theorem keys_law : (unif (Behind → ZP)).map keysOf = each 7 fun _ => gateKeys := by
  unfold gateKeys
  rw [each_pmf_map, ← unif_each, ← unif_map_equiv regroup, PMF.map_comp]
  rfl
theorem arrayW_eight (φ : Residues) (s : Spot) :
    arrayW (plainOf φ) 8 s = Rejection.unitValue (entry φ 2 s 2, entry φ 2 s 5) :=
  congrArg₂ (· + ·) (entry_maps φ 2 s 2) (entry_maps φ 2 s 5)
theorem gateKey_plain (φ : Residues) : gateKey (plainOf φ) = keysOf (flatten φ ∘ position ∘ behind) := by
  funext k n
  simp only [gateKey, gateEntry, arrayW_eight, keysOf, regroup, Equiv.coe_fn_mk, comp_apply, ← entry_eq, behind]
  rfl
theorem view_plain {φ φ' : Residues} (h : ∀ i, (∀ j, (position ∘ behind) j ≠ i) → flatten φ i = flatten φ' i) :
    view (plainOf φ) = view (plainOf φ') := by
  have e (z s i) (c : ¬ (z = 2 ∧ Gated s ∧ (i = 2 ∨ i = 5))) : entry (plainOf φ) z s i = entry (plainOf φ') z s i := by
    refine (entry_maps φ z s i).trans (Eq.trans (congrArg _ ?_) (entry_maps φ' z s i).symm)
    refine (entry_eq φ (z, s, i)).trans ((h _ fun j m => c ?_).trans (entry_eq φ' (z, s, i)).symm)
    obtain ⟨a, m⟩ := Prod.mk.inj (position_inj m)
    obtain ⟨b, d⟩ := Prod.mk.inj m
    refine ⟨a.symm, b ▸ gate_gated .., ?_⟩
    rw [← d]; split_ifs <;> simp
  have w (n s) (c : n = 8 → ¬ Gated s) : arrayW (plainOf φ) n s = arrayW (plainOf φ') n s := by
    refine congrArg₂ (· + ·) (e _ _ _ fun ⟨a, b, d⟩ => c ?_ b) (e _ _ _ fun ⟨a, b, d⟩ => c ?_ b) <;>
      simp only [Fin.ext_iff] at a d ⊢ <;> omega
  have m : mixInput (plainOf φ) = mixInput (plainOf φ') := funext fun v => funext fun s =>
    congrArg₂ (· + ·) (w _ _ fun c => by simp only [Fin.ext_iff] at c; omega) (w _ _ fun c => by simp only [Fin.ext_iff] at c; omega)
  have g : signs (plainOf φ) = signs (plainOf φ') := funext fun v => funext fun s => prod_congr rfl fun z _ => by
    rw [e z s _ fun ⟨_, _, d⟩ => by simp only [Fin.ext_iff] at d; omega]
  funext k
  have n : nonce (plainOf φ) k = nonce (plainOf φ') k := by simp only [nonce, nonceCoefficient, m, g]
  have x : exponentialNoise (plainOf φ) k = exponentialNoise (plainOf φ') k :=
    congrArg noiseOf (funext fun i => w _ _ fun _ => noise_free k i)
  have r : maskBits (plainOf φ) k = maskBits (plainOf φ') k := by simp only [maskBits, g]
  rw [view, view, n, x, r]
theorem gate_law : Rejection.idealBlock.map (fun b => (view b, gateKey b)) =
    Rejection.idealBlock.bind fun b => (each 7 fun _ => gateKeys).map (view b, ·) := by
  have := congrArg (PMF.map (Prod.map id keysOf))
    (unif_split flatten (position_inj.comp behind_inj) (fun φ => view (plainOf φ)) fun _ _ => view_plain)
  rw [PMF.map_comp, PMF.map_bind] at this
  unfold Rejection.idealBlock
  rw [PMF.map_comp, PMF.bind_map]
  refine Eq.trans (congrArg (PMF.map · _) (funext fun φ => ?_)) (this.trans (congrArg _ (funext fun φ => ?_)))
  · exact congrArg (Prod.mk _) (gateKey_plain φ)
  · rw [PMF.map_comp, ← keys_law]; exact (PMF.map_comp keysOf _ (view (plainOf φ), ·)).symm

theorem splice : Splice := by
  have a := congrArg (PMF.bind · fun y => (each 7 fun _ => unlockKeys).map fun u => (y.1, y.2, u)) gate_law
  simp only [PMF.bind_map, PMF.bind_bind, comp_def] at a
  refine Eq.trans ?_ a
  unfold freshClear
  rw [PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [← unlock_law, PMF.map_comp, PMF.map_comp]
  rfl
end Graupel.Flat.Signer
