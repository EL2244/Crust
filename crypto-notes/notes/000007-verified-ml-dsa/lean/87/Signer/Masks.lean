import Signer.MasksC
/-! Hidden seeds give fresh keys and masks. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Skel.Dist Classical
open Problems (Y Rho unifT)
open Orc (octets)
open Mk
variable {P : Type} [FinSum.FinT P] {G : Reg XQ Y}

theorem Mk.fresh_masks {B : QP G (MQ P) MA Bool} {q s n m : Nat} (hq : B.Budget MQ.isXof 0 q) (hs : B.Budget (fun _ => 0) 1 s)
    (hn : B.Budget MQ.isBegin 0 n) (hm : B.Budget MQ.isNext 0 m) {η : Rat} (hη : 0 < η) :
    (seedLaw (FinSum.univ P)).E (fun Φ => val (FinSum.univ Y) [] (served (fun _ p => .ret (Φ p)) mskS B)) ≤
      (1 + η) * (val (FinSum.univ Y) [] (served preU mskU B) + q * (((n + 1 : Nat) : Rat) * (1 / 2 ^ 512))) +
      (1 + η⁻¹) * (4 * s * s * (((n + 1 : Nat) : Rat) * (1 / 2 ^ 512))) + ((n + 1 : Nat) : Rat) * (((n + 1 : Nat) : Rat) * (1 / 2 ^ 512)) := by
  obtain ⟨K, hK, inK⟩ := exists_cover ((List.finRange (n + 1)).flatMap fun i => (List.range 1024).map (i, ·))
  have inK' : ∀ i j, j < 1024 → (i, j) ∈ K := fun i j hj =>
    inK _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)
  obtain ⟨_, H1⟩ := seed_places (FinSum.nodup_univ (α := P))
  obtain ⟨_, H2⟩ := seed_places (List.nodup_finRange (n + 1))
  obtain ⟨_, H3⟩ := block_places hK
  have a := val_mean fullY _ _ _ fun h => early_pre H1 h mskS (fun _ p => p) (fun l j => j ∈ l)
    (fun l p c _ => ⟨FinSum.mem_univ p, c, List.mem_cons_self⟩) (fun l p j => List.mem_cons_of_mem p) hn G.v0
  have b := val_mean fullY _ _ _ fun h => early_pre H2 h mskS (fun i _ => Fin.ofNat (n + 1) i) (fun l j => j.val < l.length)
    (fun l p _ c => by
      have e : (Fin.ofNat (n + 1) l.length).val = l.length := Nat.mod_eq_of_lt (by omega)
      exact ⟨List.mem_finRange _, by rw [e]; omega, by rw [e, List.length_cons]; omega⟩)
    (fun l p j c => by rw [List.length_cons]; omega) hn G.v0
  have c := hop_masks (List.nodup_finRange (n + 1)) List.mem_finRange hK inK' (Fin.ofNat (n + 1)) hq hs hm hη
  have d := val_mean fullY _ _ _ fun h => early_msk H3 inK' h (fun b => cut (Spec.unpacked 20 524288 b 0)) hn G.v0
  have e := Quant.val_le (a := 1) (κ := 0) fullY (by decide) (T' := served preU mskU B)
    (T := served (fun i _ => .ret (Fin.ofNat (n + 1) i))
      (fun _ _ => .coin (octets 4480) fun b => .ret (cut (Spec.unpacked 20 524288 b 0))) B) fun h => by
    rw [Rat.one_mul, Rat.add_zero]
    exact served_le h (pre := fun i _ => .ret (Fin.ofNat (n + 1) i)) (pre' := preU) (msk' := mskU)
      (msk := fun _ _ => .coin (octets 4480) fun b => .ret (cut (Spec.unpacked 20 524288 b 0))) (fun _ _ => True)
      (fun i p g g' hg => hg (Fin.ofNat (n + 1) i) () trivial) (fun _ _ _ g _ _ => le_of_eq' (law_mask g)) B G.v0
  rw [Rat.one_mul, Rat.add_zero] at e
  rw [List.length_finRange, d] at c
  rw [a, ← b]
  refine Rat.le_trans c (Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 e) ?_)))
  grind

/-- q classical queries, s calls in superposition, n calls and m attempts. -/
theorem masks_le (enc : P → Bytes) (inj : ∀ p p', enc p = enc p' → p = p') (long : ∀ p, 96 ≤ (enc p).length)
    (B : Rho → List Bytes → QP G (MQ P) MA Bool) {q s n m : Nat} (hq : ∀ ρ ss, (B ρ ss).Budget MQ.isXof 0 q)
    (hs : ∀ ρ ss, (B ρ ss).Budget (fun _ => 0) 1 s) (hn : ∀ ρ ss, (B ρ ss).Budget MQ.isBegin 0 n)
    (hm : ∀ ρ ss, (B ρ ss).Budget MQ.isNext 0 m) {e η : Rat} (he : 0 < e) (hη : 0 < η) :
    val (FinSum.univ Y) [] (seeded enc B) ≤ (1 + e⁻¹) * (4 * s ^ 2 / 2 ^ 256) + (1 + e) * (((q + 70 * m : Nat) : Rat) / 2 ^ 256 +
      (n + 1) ^ 2 / 2 ^ 512 + (1 + η⁻¹) * (4 * s ^ 2 * (n + 1) / 2 ^ 512) + (1 + η) * (q * (n + 1) / 2 ^ 512 +
        (unifT Rho).E fun ρ => (iid (octets 512) 15).E fun ss => val (FinSum.univ Y) [] (served preU mskU (B ρ ss)))) := by
  have k := hop_keys enc inj long FinSum.nodup_univ FinSum.mem_univ B hq hs hm he
  have m1 := @Problems.PF.E_one _ _ (Orc.octets_mass 32)
  have m2 := @Problems.PF.E_one _ _ (Problems.PF.draws_mass (Orc.octets_mass 512) [] 15)
  have l : ((octets 32).E fun a => (Problems.draws (octets 512) [] 15).E fun W =>
      val (FinSum.univ Y) [] (served preU mskU (B (rhoOf a) (Problems.tab 15 W)))) =
      (unifT Rho).E fun ρ => (iid (octets 512) 15).E fun ss => val (FinSum.univ Y) [] (served preU mskU (B ρ ss)) :=
    (E_congr _ fun a => Orc.draws_iid (octets 512) [] 15 fun ss => val (FinSum.univ Y) [] (served preU mskU (B (rhoOf a) ss))).trans
      (law_rho fun ρ => (iid (octets 512) 15).E fun ss => val (FinSum.univ Y) [] (served preU mskU (B ρ ss)))
  have f := E_mono (octets 32) fun a => E_mono (Problems.draws (octets 512) [] 15) fun W =>
    fresh_masks (hq (rhoOf a) (Problems.tab 15 W)) (hs _ _) (hn _ _) (hm _ _) hη
  simp only [E_add, E_mul_left, m1, m2, l] at f
  simp only [visLaw, E_bind, E_map] at k
  have g := Rat.mul_le_mul_of_nonneg_left f (show 0 ≤ 1 + e by grind)
  refine Rat.le_trans k ?_
  rw [Rat.natCast_add n 1, show ((1 : Nat) : Rat) = 1 from rfl] at g
  simp only [Rat.div_def, Rat.one_mul] at g ⊢
  generalize ((2 : Rat) ^ 512)⁻¹ = x at *
  generalize ((2 : Rat) ^ 256)⁻¹ = y at *
  grind
end MlDsa.Signer.Sd
