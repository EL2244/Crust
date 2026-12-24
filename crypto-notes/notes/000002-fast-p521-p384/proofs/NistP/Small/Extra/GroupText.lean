import NistP.Small.Extra.Calls
import NistP.Small.Extra.Room
import NistP.Small.Extra.Group
import NistP.Small.Extra.GroupMap
import NistP.Small.Check.ExtraGroup
/-! # One group of claims over the assembly (statement) -/
namespace NistP.Small.Extra
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Expect.Batch
open Isa.Sym (Trie)
open NistP.SmallBase.Trace (Atoms Sig RTree Poly DT)
open NistP.SmallBase.Words.Modulus (Gives)
variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- fastp_group returns an outcome that is true of the claims, if their keys are those of the case. -/
def Grouped (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (P : Program) (c : Case) : Prop :=
  ∀ ι x z, Batch.Given C ι c x z → Answers C D R X P (group D c) (groupGiven D c) ι fun out => ∃ o, out = [[o]] ∧ Batch.Outcome C D.consts c x z o

def groupTrees (K : Consts) (c : Case) (x y : ℕ) : Trees := ⟨fun _ => fun S => Expect.Batch.group S K c x y, fun _ => group_natural K c x y, rfl, fun _ _ => rfl⟩

/-- Behind the functions for table and pick, which begin at a: the test of keys, and tables of 64 entries -/
def moreAids (D : Dump) (a b : ℕ) : List Fn := Seam.apartFn :: Seam.roomAids D.form.limbs a (b + 1) [6]
def moreLanes (D : Dump) (b : ℕ) : List (ℕ × ℕ × List Lane) := (b, 1, [Seam.apartLane]) :: Seam.roomLanes D.form.limbs D.form.entryClass (b + 1) [6]

theorem more_mean {R : C.S} {F : Calls} {split parts a} (c : Seam.aidsOk D split parts = true) (le : X.le 0 1) (fit : ∀ G, Gives G (parts.map some) → Seam.Fit X D.form.limbs D.form.entryClass G)
    (B : Text.Part F a (Seam.aids D split parts a ++ moreAids D a (a + (Seam.aids D split parts a).length))) :
    ∀ e ∈ moreLanes D (a + (Seam.aids D split parts a).length), Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2 := by
  simp only [Seam.aidsOk, Bool.and_eq_true] at c
  have M := B.right
  refine List.forall_mem_cons.2 ⟨fun x L hL => ?_, Seam.room_sound c.1.1.1.1.1.1.1.1.2 c.1.1.1.1.1.1.1.2 (by simp) le fit B.left.left fun i g e x => ?_⟩
  · cases List.mem_singleton.1 hL
    have := M 0 _ rfl x
    rw [Nat.add_zero] at this
    exact this ▸ Seam.apart_lane x
  · rw [Nat.add_assoc _ 1, Nat.add_comm 1]; exact M (i + 1) g e x

omit rt in
theorem _root_.NistP.Small.Batch.Given.congr {ι ι' c x z} (g : Batch.Given C ι c x z) (few : c.count ≤ 100) (e : ∀ i < rawBase, ι' i = ι i) : Batch.Given C ι' c x z := by
  have num {h a} (l : h < rawBase) (n : Batch.Num C ι h a) : Batch.Num C ι' h a := by rwa [Batch.Num, e h l]
  refine ⟨g.curve, g.keys, fun i hi q hq => num ?_ (g.claims i hi q hq), fun i hi => by rw [e _ (by unfold rawBase; omega)]; exact g.random i hi, g.apart,
    fun v hv q hq n => num (by unfold rawBase; omega) (g.spares v hv q hq n), g.base, e 4005 (by decide) ▸ g.blank, g.spare, ?_⟩
  · have := List.idxOf_le_length (a := c.keyOf i) (l := c.key)
    unfold Case.source rawBase Case.count at *
    rw [if_pos hi]; split <;> omega
  · simpa only [Paired, e 30 (by decide), e 31 (by decide)] using g.start

/-- STATUS: if the checks on paths pass, fastp_group over the assembly returns a true outcome. -/
theorem grouped {R : ℕ} (ok : D.Ok C R) {P T aids jobs lanes le r A} {K : Key} {means inl laws known fine late c} (hl : le = X.le)
    (hb : ∀ F, Gives F T → Text.Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (e : bitsAny A.look (Expect.fine A.sig) 0 = fine ∧ (groupTrees (K.consts false) c C.gx C.gy).bt A false = late)
    (h : (ready D P K (group D c).runs r && decide (c.count ≤ 100) && decide (C.gx < C.p) && decide (C.gy < C.p)) = true)
    (w : Covered inl P rules (taken true (jobs.map (·.sum) ++ outsides D (group D c).runs r)) (group D c).entry late.paths (context A le means laws (keyed (infos D (group D c).runs r)) known) (groupGiven D c)
      (aims 0 fine false [] late late)) : Grouped C D R X P c := fun ι x z g => by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have kk : D.consts = K.consts false := by
    have := h.1.1.1; simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at this; rw [← this.1.2, D.consts_key]
  obtain ⟨a, b⟩ := g.base.2.2.unique C.G_isAff
  have a : x 4002 = C.gx := by simpa [Nat.mod_eq_of_lt g.base.1, Nat.mod_eq_of_lt h.1.2] using congrArg ZMod.val a
  have b : x 4003 = C.gy := by simpa [Nat.mod_eq_of_lt (show x 4003 < C.p from g.base.2.1), Nat.mod_eq_of_lt h.2] using congrArg ZMod.val b
  exact covered (E := groupTrees (K.consts false) c C.gx C.gy) (G := group D c) hl hb U hr wf L S ⟨e.1, e.2, e.2⟩ h.1.1.1 w
    (fun ι' s => .inl (by rw [← kk, ← a, ← b]; exact Batch.group_real (ok.of false) (g.congr h.1.1.2 s))) nofun

end NistP.Small.Extra
