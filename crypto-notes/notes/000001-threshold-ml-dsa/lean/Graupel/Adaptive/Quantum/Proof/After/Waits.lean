import Graupel.Adaptive.Quantum.Proof.After.Tools
import Graupel.Adaptive.Quantum.Proof.WaitAll
/-! # After influenced keys, with calls in superposition: values wait for the opening -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Falls.Wide.Wait Graupel.Proof
open Graupel.Falls.Wide.Steady (Agree)
open Graupel.Falls.Wide.Steady.Claims
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool)
namespace Wait
variable (g g' : (z : Table') → z.Ans)
/-- The states before the change, and at the change with the gate values y. -/
abbrev unsealed : Wide.Wait.Late := (.start _, fun _ => none)
abbrev idle : Box := ⟨0, [], [], false⟩
def gateAt (y : Gate.Values) : Falls.Gate.State := { Falls.Gate.State.start with value := y }
def sideAt (C : Finset Party) (y : Gate.Values) : Side E :=
  { (Waiting.start (fresh (E := E) C).book fun _ => [] : Side E) with gate := gateAt y }
theorem tied {P : Setting E} {κ C K} (G : Good P (fresh C K)) (y) : Tied g P κ (fresh C K) (gateAt y) unsealed (sideAt C y) idle :=
  ⟨⟨rfl, rfl, rfl, G, ⟨(sealing_start (P := P) (gs := gs g)).apart, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun, nofun,
      fun e => (Option.some_ne_none _ e.symm).elim, fun _ _ => rfl⟩,
    ⟨nofun, fun e => (Option.some_ne_none _ e.symm).elim, nofun, nofun, zero_le⟩, nofun, fun _ _ => rfl⟩,
    rfl, by simp, fun _ ⟨_, l, _⟩ => nomatch l⟩
/-- Before the change nothing is committed and no coin is due, and the pads know the corrupted parties. -/
def Blank (C : Finset Party) (a : Falls.Gate.State) (b : Side E) (w : Wide.Wait.Late × Box) : Prop :=
  a = gateAt (fun _ => none) ∧ b = sideAt C (fun _ => none) ∧ w = (unsealed, idle)
theorem early (P : Setting E) (κ) : Early (sealing P κ) extraL (simJudge (HL g g') (HS g g')) (codeS P κ) (extraS P) (fun _ => Blank) 0 0 := by
  refine ⟨fun _ _ _ _ _ _ _ => id, fun C a b => ?_, ?_⟩
  · have G := (good_fresh { P with n := #C + 1 } (Nat.lt_succ_self _) ⟨0, 0, 0, ⟨0, by simp⟩, false, 0, 0, none⟩).1
    have u := agree (g' := g') (tied g (κ := κ) G fun _ => none) (by rintro (c | c | c) <;> cases c) 0
    have still {α : Type} {p : Falls.Gate.State → Prog _ _ α} {q : Side E → Prog _ _ α} (h : (simJudge (HL g g') (HS g g')).Still
        (fun _ w => w = (unsealed, idle)) 0 (p (gateAt fun _ => none)) (q (sideAt C fun _ => none))) :
        (simJudge (HL g g') (HS g g')).Still (fun _ => Blank C a b) 0 (p a) (q b) := by
      rintro k _ ⟨rfl, rfl, rfl⟩
      exact Judge.mono _ (h k _ rfl) fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
    let L (a) := extraL.reads (fresh (E := E) C) a 0; let R (b) := (extraS P).reads (fresh C) b 0
    exact ⟨fun z => still (p := fun a => (L a).up z) (q := fun b => (R b).up z) (u.up z),
      fun st o => still (p := fun a => (L a).commit st o) (q := fun b => (R b).commit st o) (u.commit st o),
      fun x => still (p := fun a => (L a).coin x) (q := fun b => (R b).coin x) (u.coin x),
      fun d i k x => still (p := fun a => (L a).gate d i k x) (q := fun b => (R b).gate d i k x) (u.gate d i k x),
      fun k x e => still (p := fun a => (L a).other k x) (q := fun b => (R b).other k x) (u.other k x e), nofun⟩
  · rintro C i _ _ _ _ - ⟨rfl, rfl, rfl⟩
    exact Judge.ret _ ⟨rfl, rfl, rfl, rfl⟩
variable (S : Source)
theorem worth (hn : 1 ≤ n) (B) : ((boxL g).under (committed S F n N rel) (gLeft g g')).worth B ≤
    ((boxS g).under (tossing S F n N rel) (gRight g g')).worth B := by
  have ups (z) : (simJudge (HL g g') (HS g g')).Still (fun _ => Blank (E := E) ∅ .start (.start .start fun _ => [])) 0
      (Wide.box (.ora (.inl z))) (Wide.table (.top z)) :=
    still_pure (g (.top z)) (at_ (givesL g g' (.top z))) (at_ (givesS g g' (.top z)))
  refine loaded_le S F n N rel (boxL g) (boxS g) _ _ rfl rfl hn (fun _ => PMF.pure_apply_of_ne false true nofun) Blank
    (fun _ _ => rfl) (fun _ _ => rfl) ups (early g g') ⟨rfl, rfl, rfl⟩ ?_ B
  rintro C d _ _ _ few ⟨rfl, rfl, rfl⟩ K
  refine Judge.ret _ fun h κ p => ?_
  have e : covered (gLeft g g') K = gLeft (covered g K) g' := funext fun z => by cases z <;> rfl
  have e' : covered (gRight g g') K = gRight (covered g K) g' := funext fun z => by cases z <;> rfl
  rw [e, e']
  exact from_state (covered g K) g' (named F h) n N rel (tied _ (good_fresh _ few d).2 (valuesOf g K)) (cacheOf g K) p
def leftPart : Up.Part ((committed S F n N rel).comp (Commit.last _)) law :=
  let W := Wide.Wait.leftPart F n N rel; { e := W.e, m := W.m, inj := W.inj, law := W.law }
def rightPart : Up.Part ((tossing S F n N rel).comp (Toss.Steady.real Wide.coins)) law :=
  let W := Wide.Wait.rightPart F n N rel; { e := W.e, m := W.m, inj := W.inj, law := W.law }
end Wait
theorem waits_le : Waits := fun S E F n N rel B hn _ _ => by
  have : ∀ z : Table' ⊕ Table', Countable (Two Table'.Ans Table'.Ans z) := fun | .inl z | .inr z => table_countable z
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (Wait.leftPart F n N rel S) (Wait.rightPart F n N rel S) B B fun G => ?_
  convert Wait.worth F n N rel (fun z => G (.inl z)) (fun z => G (.inr z)) S hn B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((Up.fix_on ..).trans ?_) (funext fun z => by cases z <;> rfl))
    exact congrArg (Up.Fix.on · _ _ _) (funext fun z => by cases z <;> rfl)
  · exact (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (Up.fix_on ..) (funext fun z => by cases z <;> rfl))
end Graupel.Adaptive.After.Steady
