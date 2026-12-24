import Gyre.Async.Quantum.Proof.Attackers.PairSpec
import Gyre.Async.Quantum.Proof.Attackers.Reach
import Quantum.Witness.GroverTop
noncomputable section
namespace Quantum.Wit
open Classical Shared.Games Common
variable {I Q α β : Type} {R : Q → Type}
theorem exists_coins {p : Prog Q R α} (h : NoDraw p) : ∃ c : Coin.Prog Q R α, ofCoins c = p := by
  induction p with
  | ret a => exact ⟨.ret a, rfl⟩
  | draw q k _ => exact h.elim
  | ask x k ih =>
    choose c e using fun r => ih r (h r)
    exact ⟨.ask x c, congrArg (Prog.ask x) (funext e)⟩
theorem fixed_lawWith (g : (x : Q) → R x) {p : Prog Q R β} {v : β} (h : fixed g p = .pure v) :
    lawWith (fun x (_ : Unit) => PMF.pure (g x, ())) p () = .pure (v, ()) := by
  have e := fixed_eq_lawWith g p
  rw [h] at e
  have : lawWith (fun x (_ : Unit) => PMF.pure (g x, ())) p () =
      ((lawWith (fun x (_ : Unit) => PMF.pure (g x, ())) p ()).map Prod.fst).map fun b => (b, ()) := by
    rw [PMF.map_comp]; exact (PMF.map_id _).symm
  rw [this, ← e, PMF.pure_map]
theorem parity_holds : Parity := by
  intro I Q α R f m out o ok hm hok hn A
  have keeps := (deutsch_holds.1.2 ()).2.2.2.1
  have alike (i : I) : Alike (A.shadow i)
      ((every (S := one 2) f).bind fun v => .ask m fun _ => .ret (out (if v 0 + v 1 = 1 then 1 else 0))) :=
    Alike.bind_right _ fun (v : Fin 2 → ZMod 2) => by
      show Alike (.draw (born signs (shift (S := one 2) {0} v (first 2))) fun i => Prog.ask m fun _ => .ret (out i)) _
      rw [born_signs]; exact .sure _ _
  refine ⟨⟨⟨deutsch_holds.1.1, fun _ => ⟨hok, (Finset.card_singleton _).le, le_rfl, keeps, fun _ => ⟨by simp [hm], fun _ => trivial⟩⟩⟩,
    ⟨deutsch_holds.1.1, fun _ => ⟨hok, (Finset.card_singleton _).le, le_rfl, keeps, fun _ => ⟨by simp [hm], fun _ => trivial⟩⟩⟩⟩,
    fun _ _ _ => trivial, ?_, fun i g v hv => ?_⟩
  · obtain ⟨c, e⟩ := exists_coins (noDraw_bind (noDraw_every (S := one 2) hn)
      (f := fun (v : Fin 2 → ZMod 2) => Prog.ask m fun _ => .ret (out (if v 0 + v 1 = 1 then 1 else 0))) fun _ _ => trivial)
    exact ⟨fun _ => c, fun i => e ▸ (alike i).symm⟩
  · rw [fixed_eq_lawWith, (alike i).lawWith_eq, lawWith_bind, lawWith_every (S := one 2) fun x => fixed_lawWith g (hv x),
      PMF.pure_bind]
    simp only [lawWith, PMF.pure_bind, PMF.pure_map]
theorem oneChance : OneChance := fun I Q G α R RG _ A o j q d h ν F x x' a u u' => by
  refine eq_of_forall_dist_le fun η hη => ?_
  obtain ⟨B, c, _, _, _, near⟩ := reaches I Q α R A o j q d h (η / 2) a (half_pos hη)
  have e := abs_le.1 (near G RG ν F x u); have e' := abs_le.1 (near G RG ν F x' u')
  rw [Real.dist_eq, abs_le]; constructor <;> linarith
end Quantum.Wit
