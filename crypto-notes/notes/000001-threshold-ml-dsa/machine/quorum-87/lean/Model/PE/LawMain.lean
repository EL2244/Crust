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
  rw [unifT_prod, draws, ← unifT_fun 3840 (fun _ (v : Fin 5) => (v.val : Int) - 2) _ _ fun _ _ G => by
    rw [E_map]; exact unifT_fin 5 fun x => G ((x : Int) - 2)]
  refine E_congr _ fun tr => ?_
  rw [unifT_prod, ← law_nats]
  refine E_congr _ fun sd => ?_
  rw [draws, ← unifT_fun 3926 (fun _ (w : Fin 10 → Fin (2 ^ 128)) =>
    wideOf fun k => Sig.gauss gaussM (ofFin w 0 k).val) _ _ fun _ _ => law_wide]
  have e : (fun i => if h : i < 3840 then ((tr ⟨i, h⟩).val : Int) - 2 else 0) =
      fun n => if n < 3840 then ((ofFin tr 0 n).val : Int) - 2 else 0 := funext fun i => by
    by_cases h : i < 3840
    · rw [dif_pos h, if_pos h, show ofFin tr 0 i = tr ⟨i, h⟩ from dif_pos h]
    · rw [dif_neg h, if_neg h]
  rw [e]; rfl

end E2E.PE
