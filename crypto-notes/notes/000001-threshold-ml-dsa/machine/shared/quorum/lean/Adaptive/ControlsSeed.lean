import Adaptive.SeedCoinsA
/-! Controls of the game that reveals the coins of make. -/
namespace Threshold.Moulin.Control
open Skel hiding upd
open Skel.Dist Skel.Prog Classical
open E2E (Y upd bytesOf)
variable {Q σ ρ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) (tb : Id → Bytes) (st : Step ρ Q Y) (s : ρ)

theorem pair_one (c : Rat) : ((iid (unif (MM.univ Y)) 2).E fun _ => c) = c := by
  simp only [iid, E_bind, E_map, E_pure, E2E.PF.E_one (mass_unif E2E.PF.univ_ne)]
theorem make_goes (p : Id) : stepA m (W, w, ()) (.base (.make p)) = (step0 m W (w, ()) (.make p)).map fun r => (.inl r.1, W, r.2) := by
  rw [stepA, adaptive]; exact if_pos fun _ z => nomatch z
/-- A party makes its keys on uniform coins x and is corrupted: the secret revealed is x and the secret of the reply on x. -/
theorem made_shows {p : Id} (h : Corruptible W p) (e : w.ek p = none) (g : Bytes → Rat) :
    (((shown some (fun x => stepA (m.fix x)) ((W, w, ()), tb) (.base (.make p))).bind fun r =>
      shown some (fun x => stepA (m.fix x)) r.2 (.corrupt p)).run st s).E (fun r => r.1.1.elim (fun _ => 0) fun l => g l.secret) =
    (iid (unif (MM.univ Y)) 2).E fun ys => ((m.exec .make (m.blank 0 0) ⟨[], [], [], ys.flatMap bytesOf⟩).run st s).E fun r =>
      g (ys.flatMap bytesOf ++ ((replies r.1).headD ([], [])).2) := by
  rw [E_run_bind]
  simp only [shown, run, E_bind, E_run_map, make_goes, step0, step, if_pos (And.intro h.1 e)]
  refine E_congr _ fun ys => Eq.trans (E_congr _ fun _ => ?_) (pair_one _)
  refine E_congr _ fun r => ?_
  simp only [stepA, adaptive, if_pos h, run, E_pure, Sum.map, Sum.elim_inr, Function.comp, World.loot, e, and_self, if_true, upd]
/-- Less the kept coins, a command has the law that it has in stepA. -/
theorem base_same (c : Cmd Q) (g : ((Ans ⊕ Loot σ) × State σ Unit) × ρ → Rat) :
    ((shown some (fun x => stepA (m.fix x)) ((W, w, ()), tb) (.base c)).run st s).E (fun r => g ((r.1.1, r.1.2.1), r.2)) =
      ((stepA m (W, w, ()) (.base c)).run st s).E g := by
  simp only [shown, run, E_bind, E_run_map]
  by_cases k : Making W w c
  · obtain ⟨p, rfl, h⟩ := k
    simp only [run, E_bind, E_run_map, make_goes, step0, step, if_pos h, see_fixed]
    simp only [Machine.fix, if_true, pair_one]
  · refine Eq.trans (E_congr _ fun ys => ?_) (pair_one _)
    simp only [stepA, adaptive, step0, step_fix m W w _ k]
/-- Less the kept coins, a corruption is that of stepA. -/
theorem corruption_same (p : Id) : (shown some (fun x => stepA (m.fix x)) ((W, w, ()), tb) (.corrupt p)).map
    (fun r => (r.1.map id fun l => { l with secret := l.secret.drop (tb p).length }, r.2.1)) = stepA m (W, w, ()) (.corrupt p) := by
  simp only [shown, stepA, adaptive, Prog.map, Prog.bind]
  split <;> simp [Sum.map]
attribute [local irreducible] Orc.octets Kem.keyGen in
/-- Public key and secret key from the seed have the law of ML-KEM. -/
theorem seed_law (g : Bytes × Bytes → Rat) : seedsK.gen.E (fun x => g (x.1, seedsK.dk x.2)) = mlkem.gen.E g :=
  (E_map (fun x => ((Kem.keyGen x).1, x)) (Orc.octets 64) fun x => g (x.1, (Kem.keyGen x.2).2)).trans (E_map Kem.keyGen (Orc.octets 64) g).symm
end Threshold.Moulin.Control
