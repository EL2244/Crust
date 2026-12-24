import Graupel.Adaptive.Quantum.Proof.Strong.Waits
import Graupel.Adaptive.Quantum.Proof.StrongAfter.WaitsTools
/-! # After influenced keys, for any verdict: values wait for the opening -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Falls.Wide.Wait Graupel.Proof
open Graupel.Adaptive.After.Steady (cacheOf Wait.Blank Wait.early Wait.tied)
open Graupel.Adaptive.Strong (Verdict)
open Graupel.Falls.Wide.Steady.Claims
namespace WaitHop
variable (S : Source) {E : Evaluator} {α : Type} (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
theorem worth (g g' : (z : Table') → z.Ans) (hn : 1 ≤ n) (B) : ((boxL g).under (committed S F n N fin) (gLeft g g')).worth B ≤
    ((boxS g).under (tossing S F n N fin) (gRight g g')).worth B := by
  have ups (z) : (simJudge (HL g g') (HS g g')).Still (fun _ => Wait.Blank (E := E) ∅ .start (.start .start fun _ => [])) 0
      (Wide.box (.ora (.inl z))) (Wide.table (.top z)) :=
    still_pure (g (.top z)) (at_ (givesL g g' (.top z))) (at_ (givesS g g' (.top z)))
  refine Stage.loaded_le S F n N fin (boxL g) (boxS g) _ _ rfl rfl hn (fun _ => PMF.pure_apply_of_ne false true nofun) Wait.Blank
    (fun _ _ => rfl) (fun _ _ => rfl) ups (Wait.early g g') ⟨rfl, rfl, rfl⟩ ?_ B
  rintro C d _ _ _ few ⟨rfl, rfl, rfl⟩ K
  refine Judge.ret _ fun h κ p => ?_
  have e : covered (gLeft g g') K = gLeft (covered g K) g' := funext fun z => by cases z <;> rfl
  have e' : covered (gRight g g') K = gRight (covered g K) g' := funext fun z => by cases z <;> rfl
  rw [e, e']
  exact Adaptive.Strong.WaitHop.from_state (covered g K) g' (named F h) n N fin (Wait.tied _ (good_fresh _ few d).2 (valuesOf g K))
    (cacheOf g K) p
def leftPart : Up.Part ((committed S F n N fin).comp (Commit.last _)) law :=
  let W := Wide.Wait.leftPart F n N true; { e := W.e, m := W.m, inj := W.inj, law := W.law }
def rightPart : Up.Part ((tossing S F n N fin).comp (Toss.Steady.real Wide.coins)) law :=
  let W := Wide.Wait.rightPart F n N true; { e := W.e, m := W.m, inj := W.inj, law := W.law }
end WaitHop
theorem waits : Waits := fun S E F n N α fin B hn _ _ _ => by
  have : ∀ z : Table' ⊕ Table', Countable (Two Table'.Ans Table'.Ans z) := fun | .inl z | .inr z => table_countable z
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (WaitHop.leftPart S F n N fin) (WaitHop.rightPart S F n N fin) B B fun G => ?_
  convert WaitHop.worth S F n N fin (fun z => G (.inl z)) (fun z => G (.inr z)) hn B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((Up.fix_on ..).trans ?_) (funext fun z => by cases z <;> rfl))
    exact congrArg (Up.Fix.on · _ _ _) (funext fun z => by cases z <;> rfl)
  · exact (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (Up.fix_on ..) (funext fun z => by cases z <;> rfl))
end Graupel.Adaptive.After.Strong
