import Gyre.Async.Proof.Lemmas.WitDrop
import Gyre.Async.Proof.Model.Source
import Gyre.Async.Witness.Control.EndsDef

namespace Gyre.Async

namespace Wit

/-- The small circuit with each result replaced by the mark 0, as in the game's circuit. -/
def marked : Ctx Z Z ℕ := { ctxE false plan0 with circ := { circE false plan0 with result := fun _ _ _ _ _ => some 0 } }

theorem goodMarked : marked.Good := { (goodE : (ctxE false plan0).Good) with }

theorem preFreeMarked : PreFree marked := (preFreeE : PreFree (ctxE false plan0))

def marksB (σ : St) : Bool :=
  σ.procs.all fun x => x.mem.all fun y => match y with
    | .result _ _ a => decide (a = 0)
    | _ => true

theorem oneSignature_of_marks {σ : St} (h : marksB σ = true) : σ.OneSignature := by
  have z : ∀ {s j a}, σ.Had (.result s j a) → a = 0 := fun ⟨x, hx, hy⟩ => by
    simpa using List.all_eq_true.1 (List.all_eq_true.1 h x hx) _ hy
  exact fun _ _ _ _ h1 h2 => (z h1).trans (z h2).symm

def signedB (σ : St) (r : ℕ) : Bool :=
  σ.procs.any fun x => decide (marked.outcome Faults.none x (ssE σ) r = some (1, some 0)) &&
    decide (Fact.result (ssE σ) 1 0 ∈ x.mem)

theorem signedB_sound {σ : St} {r : ℕ} (h : signedB σ r = true) :
    ∃ x ∈ σ.procs, ∃ pub xs, marked.Signs Faults.none x.mem (ssE σ) r pub xs 0 ∧ pub.msgs.length = 1 := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨x, hx, Ctx.signs_of_outcome h.1⟩

theorem marked_run : playDrop marked (Faults.only .showEachAccepted)
    (toSignE ++ (attemptSetTests ssE [0, 1] ++ signing ssE 0 ++ signing ssE 1)) State.init
    (fun σ => noLuckIn marked σ && (marksB σ && (signedB σ 0 && signedB σ 1))) = true := by
  rw [playDrop_each]; decide +kernel

/-- Two attempts give a signature on one index. The recorded marks agree, and the sources do not. -/
theorem oneSource_beyond_marks : marked.Fails (Faults.only .showEachAccepted) fun σ =>
    σ.OneSignature → marked.OneSource Faults.none σ :=
  fails_of_drop goodMarked preFreeMarked marked_run (fun _ _ => rfl) fun _ h hq => by
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, hx, _, _, a, la⟩ := signedB_sound h.2.1
    obtain ⟨_, hy, _, _, b, lb⟩ := signedB_sound h.2.2
    exact absurd ((hq (oneSignature_of_marks h.1)).2 _ hx _ hy _ _ _ _ _ _ _ _ _ a b (la.trans lb.symm)).1 (by decide)

end Wit

end Gyre.Async
