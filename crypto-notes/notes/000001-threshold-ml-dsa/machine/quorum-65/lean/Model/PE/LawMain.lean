import Model.PE.LawGen
namespace E2E.PE
open MM Skel Skel.Dist Classical
attribute [local irreducible] unifT unifNat draws

theorem law_gauss (G : Int → Rat) : (unifT (Fin (2 ^ 128))).E (fun x => G (Sig.gauss gaussM x.val)) = gaussLaw.E G := by
  unfold gaussLaw; rw [E_map]; exact unifT_fin _ fun x => G (Sig.gauss gaussM x)
theorem dep_chain (m : Nat) (a : Int) : Dep (m + 1) (Sig.chainVal m a) := fun e e' h => by
  unfold Sig.chainVal
  rw [h m (by omega), Sig.sumTo_congr (g := fun i => Sig.chainA (i + 1) * e' i) fun i hi => by rw [h i (by omega)]]
theorem law_wide (G : Int → Rat) : (unifT (Fin 10 → Fin (2 ^ 128))).E
    (fun w => G (wideOf fun k => Sig.gauss gaussM (ofFin w 0 k).val)) = wideL.E G := by
  unfold wideL; rw [E_map]
  exact unifT_draws (Nat.le_refl 10) (fun x : Fin (2 ^ 128) => Sig.gauss gaussM x.val) 0 0 law_gauss
    (fun v => G (wideOf v)) fun e e' h => congrArg G (dep_chain 9 9437184 e e' h)
theorem law_nats (p n : Nat) [NeZero p] (G : (Nat → Nat) → Rat) :
    (unifT (Fin n → Fin p)).E (fun w => G fun i => (ofFin w 0 i).val) = (draws (unifNat p) 0 n).E G :=
  unifT_draws' n Fin.val (0 : Fin p) (unifT_fin p) G
theorem law_bits (n : Nat) (G : (Nat → Bool) → Rat) :
    (unifT (Fin n → Bool)).E (fun w => G (ofFin w false)) = (draws fairBit false n).E G :=
  unifT_draws' n id false unifT_bool G

theorem lawK : StLawK := fun G => by
  unfold keyDraw keyLaw
  simp only [E_bind, E_map]
  rw [unifT_prod, ← unifT_groups (N := 5632) (a := 2816) (b := 2) rfl (0 : Fin 3)
    (fun v => 3 * ((v 0).val : Int) + (v 1).val - 4) (fun e e' h => by simp only [h 0 (by omega), h 1 (by omega)]) 0
    (fun G => by
      rw [E_map, ← unifT_trits]
      exact E_congr _ fun w => congrArg G (by simp only [Int.natCast_add, Int.natCast_mul]; rfl))]
  refine E_congr _ fun tr => ?_
  rw [unifT_prod, ← law_nats]
  refine E_congr _ fun sd => ?_
  rw [draws, ← unifT_fun 2902 (fun _ (w : Fin 10 → Fin (2 ^ 128)) =>
    wideOf fun k => Sig.gauss gaussM (ofFin w 0 k).val) _ _ fun _ _ => law_wide]
  rfl

end E2E.PE
