import Sylvanite.Proof.Math.Quantum.BlindHop
/-! A fresh seed expands into fresh tapes for KeyGen, in the quantum model. -/
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Quantum Seeding Bridge Privacy
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {α : Type}

theorem keyTapes_qrom (M : Reg (TQ C N)) (K : KeyTapes C N → (qrom (TR C N) M).Prog α) {T : ℕ}
    (hK : ∀ ts, (K ts).Cost (Sum.elim (qrom (TR C N) M).cost (wRaw (C.seeding N))) T) :
    Close (2 * (C.seeding N).qKeyErr 0 T)
      ((qrom (TR C N) M).run (coin (PMF.uniformOfFintype Digest) >>= fun s =>
        Model.hon (liftR ((C.seeding N).keyTapes s)) >>= K))
      ((qrom (TR C N) M).run (coin (piPMF fun _ => PMF.uniformOfFintype (C.seeding N).KT) >>= K)) := by
  have := (keyTapes_ACC (Z := C.seeding N) (A := Block) (M := M) 0 T).qcc.close
    (K := fun ts => toGame (K ts)) fun ts => Cost.subst ?_ (hK ts)
  · erw [qrom_run_eq_law, qrom_run_eq_law, toGame_bind, toGame_bind]
    rw [bind_assoc'] at this
    refine (Close.of_eq (congrArg (law · []) (congrArg (Comp.sample _) (funext fun s => ?_)))).trans
      this |>.mono (zero_add _).le
    exact (toGame_bind ..).trans (congrArg (· >>= _) (toGame_hon _))
  · rintro (o | b | q | x)
    · refine (Cost.ask _).mono ?_
      cases o <;> exact le_rfl
    all_goals refine (Cost.ask _).mono ?_
    · simp [wq, weight, seedQ]
    · simp [wq, weight, seedQ]
    · change _ ≤ (C.seeding N).wSeed (.inr x)
      cases e : (C.seeding N).seedOf x <;> simp [wq, weight, seedQ, Seeds.wS, e]

theorem keyTapes_qromT (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) (M : Reg Bytes)
    (K : KeyTapes C N → (qromT β M).Prog α) {T : ℕ}
    (hK : ∀ ts, (K ts).Cost (Sum.elim (qromT β M).cost (wRaw (C.seeding N))) T) :
    Close (2 * (C.seeding N).qKeyErr 0 T)
      ((qromT β M).run (coin (PMF.uniformOfFintype Digest) >>= fun s =>
        Model.hon (liftR ((C.seeding N).keyTapes s)) >>= K))
      ((qromT β M).run (coin (piPMF fun _ => PMF.uniformOfFintype (C.seeding N).KT) >>= K)) := by
  have := keyTapes_qrom _ (fun ts => Prod.fst <$> Comp.sim (viaProg (M := M) (apart β)) (K ts) [])
    (T := T) fun ts => (Cost.sim ?_ (hK ts) _).map _
  · rw [via_prog (raises_bridge β), via_prog (raises_bridge β)]
    convert this using 2
    swap; · rfl
    erw [coin_bind, coin_bind, sim_sample]
    refine congrArg (Comp.sample _) (funext fun s => ?_)
    refine (congrArg (Prod.fst <$> ·) ((sim_bind ..).trans ((congrArg (· >>= _)
      (viaProg_hon _ _ (free_liftR _) _)).trans (bind_map_left ..)))).trans ?_
    exact _root_.map_bind ..
  · rintro (o | q | q) L
    · refine (((apart β).step_cost (.inl o) L).mono_weight ?_).mono ?_
      · rintro ((_ | _) | _ | q)
        exacts [le_rfl, le_rfl, le_rfl, wSeed_le q]
      · cases o <;> exact le_rfl
    · refine ((apart β).step_cost (M := M) (.inr q) L).mono_weight ?_
      rintro ((_ | _) | _ | q)
      exacts [le_rfl, le_rfl, le_rfl, wSeed_le q]
    · exact (Cost.ask _).map _

end Sylvanite.Final
