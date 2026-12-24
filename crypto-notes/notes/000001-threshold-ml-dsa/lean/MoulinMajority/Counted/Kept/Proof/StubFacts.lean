import MoulinMajority.Counted.Proof.Forgery.AnsLay
import MoulinMajority.Counted.Proof.Forgery.AnsLayMat
import MoulinMajority.Counted.Proof.Forgery.AnsLaySet
import MoulinMajority.Counted.Proof.Forgery.AnsPick
import MoulinMajority.Counted.Proof.Forgery.AnsShelf
open Cost MoulinMajority.Counted.Programs
noncomputable section
namespace MoulinMajority.Counted.Kept
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Forgery
open Cost.Data (code)
open Common (Nothing)
open MoulinMajority.Counted.Programs (Shelf)
open MoulinMajority.Counted.Programs.Ans (dispatch)
open MoulinMajority.Counted.Forgery.Ans
set_option synthInstance.maxSize 8000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2100

def kemCode : Code := dispatch ownH ownA hashC genK prfC
def keyCode : Code := dispatch keyH plantA hashC genS prfC
def sisCode : Code := dispatch sisH plantA hashC genS prfC
theorem kem_facts : kemCode.size ≤ 2 ^ 14 ∧ Cost.Plain (fun _ => false) kemCode 2 ∧
    ∀ (G : Setup) (Q' : Type) [Data Q'] (R' : Q' → Type) [∀ x, Data (R' x)] E (y : Prices) [Throws E] [Tolls E y.g] b v,
    Answers (G := G) (R' := R') E y kemNums b kemAt kemOf kemAns kemCode false Circuit.nought' v := by
  unfold kemCode
  refine ⟨Sized.out.trans (by decide +kernel), Cost.Plain.mono inferInstance (by decide),
    fun G Q' _ R' _ E y _ _ b v => ?_⟩
  have row0 : Ans.Row kemNums 0 [8321, 3, 3, 3371, 2, 0, 0, 0, 0, 1, 1, 17, 2879, 0, 1, 0] := by unfold Ans.Row; decide
  have row1 : Ans.Row kemNums 1 [192844, 0, 300, 49066, 2, 0, 0, 0, 0, 2, 1, 0, 25920, 0, 2, 0] := by unfold Ans.Row; decide
  have row2 : Ans.Row kemNums 2 hashRow := by unfold Ans.Row; decide
  have row3 : Ans.Row kemNums 3 [1342185200, 10, 246727, 6772, 4, 0, 0, 0, 0, 1, 1, 41, 3264, 0, 1, 0] := by unfold Ans.Row; decide
  have row4 : Ans.Row kemNums 4 prfRow := by unfold Ans.Row; decide
  exact answers_of (fun x => does_ownH row0 x (kem_h x)) (fun x => does_ownA row1 x (kem_a x)) (does_hash kem_fun row2)
    (does_genK kem_fun kem_tie row3) (does_prf kem_fun row4) (lays_ownH row0) (lays_ownA row1) (lays_hash row2) (lays_genK row3) (lays_prf row4)
theorem key_facts : keyCode.size ≤ 2 ^ 14 ∧ Cost.Plain (fun _ => false) keyCode 2 ∧
    ∀ (G : Setup) E (y : Prices) [Throws E] [Tolls E y.g] b (shelf : Programs.Shelf G) rho A set v, 1 ≤ b → b ≤ 300 → Reads shelf rho A set b v →
    Answers (R' := Nothing) E y keyNums b keyAt keyRead
      (upAns (fun y => call (R := Two Nothing (Two UpV fun _ : Bytes => Out)) (.inr (.inr y))) shelf rho A set) keyCode false (upForm b) v := by
  unfold keyCode
  refine ⟨Sized.out.trans (by decide +kernel), Cost.Plain.mono inferInstance (by decide), ?_⟩
  rintro G E y _ _ b shelf rho A set _ hb hb' ⟨i, j, l, t₁, t₂, t₃, h₁, h₂, h₃, rfl⟩
  have row0 : Ans.Row keyNums 0 [10415, 8, 3, 3408, 3, 7753, 0, 0, 2, 1, 1, 16, 2879, 960, 1, 6657] := by unfold Ans.Row; decide
  have row1 : Ans.Row keyNums 1 plantRow := by unfold Ans.Row; decide
  have row2 : Ans.Row keyNums 2 hashRow := by unfold Ans.Row; decide
  have row3 : Ans.Row keyNums 3 shelfRow := by unfold Ans.Row; decide
  have row4 : Ans.Row keyNums 4 prfRow := by unfold Ans.Row; decide
  have cell := up_cell (R' := Nothing) (E := E) (π := y) (e := keyAt) (f := keyRead) (fun _ => rfl) fun _ => rfl
  exact answers_of (fun x => does_keyH (t := pair t₁.snd (pair t₂.snd (pair (code (rho, A)) t₃.snd))) (set := set) h₃.2 row0 x (key_h x))
    (fun x => does_plantA rfl row1 x (up_a (fun _ => rfl) (fun _ => rfl) x))
    (does_hash (fun x => cell (.inl x.1, x.2)) row2) (does_genS cell (up_tie (fun _ => rfl) fun _ => rfl) h₁ h₂ hb' row3)
    (does_prf (fun x => cell (.inl x.1, x.2)) row4) (lays_keyH row0) (lays_plantA row1) (lays_hash row2) (lays_genS hb hb' row3) (lays_prf row4)
theorem sis_facts : sisCode.size ≤ 2 ^ 14 ∧ Cost.Plain anyCall sisCode 2 ∧
    ∀ (G : Setup) E (y : Prices) [Throws E] [Tolls E y.g] b (shelf : Programs.Shelf G) rho A set v, 1 ≤ b → b ≤ 300 → Reads shelf rho A set b v →
    Answers (R' := fun _ : Bytes => Out) E y sisNums b sisAt sisOf
      (upAns (fun y => call (R := Two (fun _ : Bytes => Out) (Two UpV Nothing)) (.inl y)) shelf rho A set) sisCode true (upForm b) v := by
  unfold sisCode
  refine ⟨Sized.out.trans (by decide +kernel), Cost.Plain.mono inferInstance (by decide), ?_⟩
  rintro G E y _ _ b shelf rho A set _ hb hb' ⟨i, j, l, t₁, t₂, t₃, h₁, h₂, h₃, rfl⟩
  have row0 : Ans.Row sisNums 0 [10415, 7, 2, 1204, 3, 7753, 0, 0, 2, 1, 1, 0, 2100, 960, 1, 6657] := by unfold Ans.Row; decide
  have row1 : Ans.Row sisNums 1 plantRow := by unfold Ans.Row; decide
  have row2 : Ans.Row sisNums 2 hashRow := by unfold Ans.Row; decide
  have row3 : Ans.Row sisNums 3 shelfRow := by unfold Ans.Row; decide
  have row4 : Ans.Row sisNums 4 prfRow := by unfold Ans.Row; decide
  have cell := up_cell (R' := fun _ : Bytes => Out) (E := E) (π := y) (e := sisAt) (f := sisOf) (fun _ => rfl) fun _ => rfl
  exact answers_of (fun x => does_sisH (t := pair t₁.snd (pair t₂.snd (pair (code (rho, A)) t₃.snd))) (set := set) h₃.2 row0 x)
    (fun x => does_plantA rfl row1 x (up_a (fun _ => rfl) (fun _ => rfl) x))
    (does_hash (fun x => cell (.inl x.1, x.2)) row2) (does_genS cell (up_tie (fun _ => rfl) fun _ => rfl) h₁ h₂ hb' row3)
    (does_prf (fun x => cell (.inl x.1, x.2)) row4) (lays_sisH row0) (lays_plantA row1) (lays_hash row2) (lays_genS hb hb' row3) (lays_prf row4)
end MoulinMajority.Counted.Kept
