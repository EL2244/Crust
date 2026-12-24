import MoulinHelped.Proof.KeyConsistency.AboveFam
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}
namespace Fast.Key

theorem keyHeld_shift (z : Upst G) (n : ℕ → Omega) (o : OutputShares) (no : ℕ) (j : Party G) :
    keyWithMasks (o + z.shift n no j) = keyWithMasks o := by
  unfold Upst.shift
  repeat' split
  all_goals simp [keyWithMasks]

theorem anchored_congr {s s' : State G} (hr : s'.stored = s.stored) (f : OnlineRun G → OnlineRun G) (hs : s'.runs = s.runs.map f)
    (h1 : ∀ a, (f a).own.1 = a.own.1) (h2 : ∀ a, (f a).party = a.party) (h3 : ∀ a, (f a).transcript = a.transcript)
    (h4 : ∀ a, keyWithMasks (f a).own.2 = keyWithMasks a.own.2) (of : ℕ) (u : MoulinMajority.Vals) : s'.Anchored of u ↔ s.Anchored of u := by
  unfold State.Anchored
  rw [hr, hs]
  simp only [List.forall_mem_map, h1, h2, h3, h4]

theorem split_congr {s s' : State G} (hr : s'.stored = s.stored) (f : OnlineRun G → OnlineRun G) (hs : s'.runs = s.runs.map f)
    (h1 : ∀ a, (f a).own.1 = a.own.1) (h2 : ∀ a, (f a).party = a.party) (h3 : ∀ a, (f a).transcript = a.transcript)
    (h4 : ∀ a, keyWithMasks (f a).own.2 = keyWithMasks a.own.2) : s'.Split ↔ s.Split := by
  have ha : ∀ key v, s'.Agrees key v ↔ s.Agrees key v := fun key v => by unfold State.Agrees; rw [hr]
  unfold State.Split
  simp only [anchored_congr hr f hs h1 h2 h3 h4, ha, hr]

theorem split_plant (z : Upst G) (n : ℕ → Omega) : (z.plant n).2.1.Split ↔ z.2.1.Split :=
  split_congr rfl _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun a => keyHeld_shift z n a.own.2 a.own.1 a.party
end Fast.Key
end MoulinHelped
