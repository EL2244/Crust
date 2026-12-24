import Sylvanite.Proof.Math.Quantum.ExpAsm
import Sylvanite.Proof.Math.Quantum.KeyStepDefs
/-! The searches on strings have the law of the typed searches. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function Sylvanite.Cost Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)
  (E : (C.suite N).cl.Thin) {u : ℕ} {M : Reg Bytes} {α : Type} (d : (C.suite N).ServerKey)

theorem advB_qext (A : Rest (T.regI M) α) (ks sec) : advB T (u := u) (E.qext _ _ _) d A ks sec =
    (preB T d A ks sec).sim (E.step' (ctxOf fun j => (sks u d ks j).pub)) (([], true), []) := by
  have h : ∀ (l : List (Fin u)) ctx t, (corruptV T (M := M) l).sim (E.step' ctx) t =
      (·, t) <$> corruptAll l := fun l ctx t => by
    induction l with
    | nil => rfl
    | cons j l ih =>
      change Comp.sim _ (vcall T _ >>= fun _ => corruptV T l) _ =
        _ <$> (ask _ >>= fun _ => corruptAll l)
      rw [sim_bind, vcall]
      erw [sim_ask, ProofSys.Thin.step']
      simp only [bind_map_left, ih, _root_.map_bind]
  rw [preB, sim_bind, h, bind_map_left]
  rfl

/-- The typed search for the maker `J`; for `Maker.plain` it is `search`. -/
noncomputable abbrev searchG (J : Maker C N) (X : QExtractor C N (u + 1)) (A : Rest (T.regI M) α)
    (two : Bool) (n : ℕ) [NeZero n] := J.after T d (family T d X A two n)

theorem exp_matches (J : Maker C N) (hs : Single T.β E) (hb : Blockwise T) (A : RestS T M α)
    (two : Bool) (n : ℕ) [NeZero n] (G L) :
    Matches (Z := C.seeding N) G
      (searchG T d J (u := u) (E.qext _ _ _) (fun m => T.hatFrom L (A m)) two n)
      (ownTab T.β G (fun k => denE T E (expG (u := u) T E T.β.read d J A two n k)) L) := by
  let v := fun H Hc τ ks (i : Fin (u + 1)) (c : VP T (u + 1) M α) =>
    Ex (PMF.uniformOfFintype (Fin n)) fun m => valE T E (keysOf (sks (u + 1) d ks))
      (update (symsOf (sks (u + 1) d ks)) i 0) G τ Hc H (ctxOf fun j => (sks (u + 1) d ks j).pub)
      i two c m
  have hv : ∀ H Hc τ ks i c, v H Hc τ ks i c ≤ 1 := fun _ _ _ _ _ _ =>
    ex_le_of_le _ fun _ _ => valE_le ..
  refine family_matches T d J _ G _ L (fun k H Hc => Ex ((J.first k).eval H) fun l =>
    Ex (PMF.uniformOfFintype (Fin (u + 1))) fun i =>
    Ex ((iter J.mk u).eval H) fun ks => Ex (PMF.uniformOfFintype _) fun τ =>
      let ks := ks.insertIdx i (l, (blank T d k).2)
      v H Hc τ ks i (preB T d (fun m => T.hatFrom L (A m)) ks (secs (u + 1) ks)))
    (fun k H => ?_) fun k H Hc => ?_
  · erw [Maker.evalAt_among]
    simp only [ex_bind]
    refine Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ =>
      ex_le_of_le _ fun _ _ => hv ..) fun l =>
      Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ => hv ..) fun i =>
      Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => hv ..) fun ks => ?_
    generalize ks.insertIdx i (l, (blank T d k).2) = ks
    have p : ∀ x : PMF Bool, (Ex x fun b => if b then 1 else 0) = Pr x (· = true) := fun x => by
      rw [pr_eq_ex]; exact ex_congr _ fun b _ => by split_ifs <;> rfl
    erw [p, family, EProg.evalAt_alg, advB_qext, winAt_eq]
    exact Mean.ex _ (fun _ _ => hv ..) fun τ => Mean.ex _ (fun _ _ => valE_le ..) fun m => mean_valE ..
  · refine Mean.congr ?_ fun Hr => ((ex_denE ..).trans ((ex_congr _ fun τ _ =>
      val_expS T E G Hc H (Log.overlay L Hr) two d J τ A n k).trans
      ((Hidden.ex_comm ..).trans (ex_congr _ fun l _ => (Hidden.ex_comm ..).trans
        (ex_congr _ fun i _ => Hidden.ex_comm ..))))).symm
    simp only [← valS_eq (hs := hs) (hb := hb)]
    refine Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ =>
      ex_le_of_le _ fun _ _ => hv ..) fun l =>
      Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => ex_le_of_le _ fun _ _ => hv ..) fun i =>
      Mean.ex _ (fun _ _ => ex_le_of_le _ fun _ _ => hv ..) fun ks =>
      Mean.ex _ (fun _ _ => hv ..) fun τ => Mean.ex _ (fun _ _ => valE_le ..) fun m => ?_
    exact mean_front T d (sub_κV T E _ _ G τ Hc H _ i two) (won_le _) ..

end Sylvanite.Final.QPrf
