import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Witness.Game.Key
import Rime.Witness.Live.SignFlip
import Rime.Witness.Shake.Spec
open Rime.Model Rime.Shake
noncomputable section
namespace Rime.Witness.Shake
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Rime.Witness (idx')
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf)
abbrev Wm : World ρ.n := marked (toyWorld ρ.n C h F) (Embedding.refl Key) Tag
abbrev Gm : Setting := setting ρ (Wm C h F)
def p0 : Description (Gm C h F) := ⟨[], toySeed ρ.n⟩
def e1 (j : Party (Gm C h F)) : FirstEntry := ⟨0, 0, .replicate (above j).length 0⟩
def mark0 (c : String) : Mark Tag := (((context c, (0 : Dig).bytes), 0), none)
def m2 : SecondEntry (Gm C h F) := ⟨(), 0⟩
def e3 (j : Party (Gm C h F)) : ThirdEntry (Gm C h F) := ⟨.replicate (above j).length 0, 0, .replicate (above j).length 0, none,
  if dealtBy j = [] then none else some (0, .replicate (dealtBy j).length 1)⟩
def parcel0 (i j : Party (Gm C h F)) : Parcel (Gm C h F) := (0, .replicate (Rime.sent j i).length 1)
def e4 (j : Party (Gm C h F)) : Option Seed := if dealtBy j = [] then none else some 1
def pub0 : Public (Gm C h F) := ⟨0, 0, fun j => (0, .replicate (above j).length 0, none), fun _ => 0⟩
def box0 (j : Party (Gm C h F)) : Box := (.replicate (32 * secretLength j) 1, 0)
def rec0 : RecoveryData (Gm C h F) := ⟨0, pub0 C h F, fun j => (box0 C h F j, mark0 "certify")⟩
def group0 : Group (Gm C h F) := ⟨0, 0, 0, fun _ => 0, fun _ => none⟩
def held0 (i : Party (Gm C h F)) : Held (Gm C h F) := ⟨⟨i, 0, fun _ => 0⟩, 0, fun _ => 0⟩
def in1 (i : Party (Gm C h F)) : Run (Gm C h F) := .one 0 0 (e1 C h F i)
def in2 : Run (Gm C h F) := .two 0 0 0 (e1 C h F) (m2 C h F, mark0 "round")
def in3 (i : Party (Gm C h F)) : Run (Gm C h F) := .three 0 0 0 0 (e1 C h F) 0 0 (fun _ => 0) (e3 C h F i)
def got0 (i j : Party (Gm C h F)) : List Key := ((Rime.below i)[j.val]?.map fun a => .replicate (Rime.sent a i).length 0).getD []
def in4 (i : Party (Gm C h F)) : Run (Gm C h F) := .four 0 0 0 0 0 0 (e3 C h F) (fun _ => 0) (got0 C h F i) (e4 C h F i)
def parcels0 (i : Party (Gm C h F)) : List (Parcel (Gm C h F)) := (above i).map fun j => parcel0 C h F j i
def tau : (z : Ora (signer ρ (Wm C h F))) → z.Ans := toyTable (signer ρ (Wm C h F)) (fun x => (Masked.Point.law x).support_nonempty.some) Sign.hash
variable {C h F} (x : Tests)
theorem tau_h (y) : tau C h F (.h y) = toyH y := rfl
theorem tau_a (y) : tau C h F (.a y) = 0 := rfl
theorem val_sign (s c m r) : Live.val (α := no_index _) (tau C h F) (Model.identitySign s c m r) = some (((context c, m.bytes), r), none) := by
  simp [Model.identitySign]
theorem payload' (rs i j) : Live.val (tau C h F) (dealSeeds rs i j) = some (.replicate (Rime.sent i j).length 0) := by
  rw [dealSeeds, val_mapM _ _ _ (fun _ => 0) fun _ _ => rfl, List.map_const']
theorem view' (V k es) : Live.val (tau C h F) (view V k es) =
    some (if k = 2 ∧ ∃ j, toyH (.entry (es j)) = B.take 64 (2 : Key) then 1 else 0) := by
  rw [view, Live.val_bind, val_mapM _ _ _ (fun j => toyH (.entry (es j))) fun _ _ => rfl]
  simp [tau, toyTable, toyH, mem_parties]
theorem val_round1 (p s i) : Live.val (tau C h F) (Model.round1 p s i) = some (.one (e1 C h F i), in1 C h F i) := by
  have e : ∀ q : PMF Key, Live.val (tau C h F) (OptionT.lift (sample q)) = some q.support_nonempty.some := fun _ => rfl
  simp only [Model.round1, Live.val_bind, val_H, e, Option.bind_some]
  rw [val_mapM _ _ _ (fun _ => (0 : Dig)) fun j _ => by simp [payload', tau_h, toyH, headD_zero]]
  simp [tau, toyTable, toyH, zeroAns, e1, in1]
theorem val_one (s i) : Live.val (tau C h F) (Model.round x (p0 C h F) s i (in1 C h F i) (.one (e1 C h F))) =
    some (.two (m2 C h F, mark0 "round"), some (in2 C h F)) := by
  simp only [in1, Model.round, Live.val_bind, val_H, val_test, val_ite, val_all, view', val_sign, Option.bind_some]
  simp +contextual [tau, toyTable, toyH, zeroAns, e1, FirstEntry.deal, in2, m2, mark0, mem_above, idx']
theorem val_three (s i) : Live.val (tau C h F) (Model.round x (p0 C h F) s i (in3 C h F i)
    (.three (e3 C h F) (parcel0 C h F i))) = some (.four (e4 C h F i), some (in4 C h F i)) := by
  have h₁ : ∀ j, (e3 C h F j).tags = .replicate (above j).length 0 := fun _ => rfl
  simp only [in3, Model.round, Live.val_bind, val_H, val_test, view', val_mapM', Option.bind_some, ite_bind, val_pure]
  rw [if_pos ⟨trivial, fun j _ => by simp [parcel0], fun j => ⟨by simp [h₁], by simp [Listed, e3], by unfold e3; split <;> simp⟩⟩,
    mapM_eq _ _ (fun a => (.replicate (Rime.sent a i).length 0, 0)) fun a ha => by
      simp [h₁, tau, toyTable, toyH, zeroAns, parcel0, headD_one, idx' (mem_below.1 ha), hide_ones, sent_le, headD_zero, FirstEntry.deal, e1]]
  simp [tau, toyTable, toyH, zeroAns, in4, e4, comp_def, map_const_getD]
  split <;> rfl
variable (hy : (rowToy ρ C h F).Fit)
include hy
theorem piece' (seed sid D) : Live.val (tau C h F) (piece seed sid D) = some (0, 0) := by
  have a : ∀ K lab, ρ.dist.draw (F.use K (.piece lab)) = some 0 := hy.piece
  have b : ρ.keeps 0 = true := hy.redraw
  rw [piece, List.finRange_succ]
  simp only [pieceTries, Live.val_bind, val_H, Option.bind_some, a, val_need]
  simp [b]
theorem keyId' (K sid i j) : Live.val (tau C h F) (keyId K sid i j) = some 0 := by
  have a : ∀ K c lab, F.use K (.id c lab) = (0 : Dig) := hy.id
  simp [keyId, a]
theorem val_two (s i) : Live.val (tau C h F) (Model.round x (p0 C h F) s i (in2 C h F) (.two fun _ => (m2 C h F, mark0 "round"))) =
    some (.three (e3 C h F i) (parcels0 C h F i), some (in3 C h F i)) := by
  simp only [in2, Model.round, Live.val_bind, val_H, val_test, val_all, view', val_mapM', payload', piece' hy, keyId' hy, val_expand,
    val_ite, val_pure, Option.bind_some]
  simp [tau, toyTable, toyH, zeroAns, e1, m2, mark0, p0, parcels0, mapM_some, hide_zeros, sent_le, headD_one, in3, e3, parcel0, comp_def,
    map_const_getD, two_ne, or_not, b_one, wide_one]
  split <;> rfl
theorem image' (D : PieceSet (Gm C h F)) : (do
    let j ← dealer D; let k := (dealtBy j).idxOf D
    Wide.read (Wide.xor (← (← (e3 C h F j).images).2[k]?)
      (← (← ((parties (Gm C h F)).map fun j => List.replicate (dealtBy j).length (1 : Wide))[j.val]?)[k]?))) = some (0 : Vec 6 Fq) := by
  obtain ⟨j, hj⟩ := lead_some (G := Gm C h F) hy.one hy.le D
  have := mem_led hj
  simp [hj, e3, List.ne_nil_of_mem this, parties, get_idx this]
theorem load' (i : Party (Gm C h F)) : Live.val (tau C h F) (load (pub0 C h F) i (.replicate (secretLength i) 0)) = some (held0 C h F i) := by
  have b : keyCheck ρ.nb ρ.nom ρ.tilt ρ.off 0 = true := hy.check i ∅
  have z : (fun D : PieceSet (Gm C h F) => ((((held i).map fun _ => ((0 : Fin 64), (0 : Pair)))[(held i).idxOf D]?).map (·.2)).getD 0) = fun _ => 0 := by
    funext D; rw [List.getElem?_map]; cases (held i)[(held i).idxOf D]? <;> rfl
  have d : ∀ j ∈ others i, (List.replicate (above (min i j)).length (0 : Dig))[(above (min i j)).idxOf (max i j)]? = some 0 :=
    fun j hj => idx' (min_lt_max.2 (mem_others.1 hj).symm)
  simp only [load, Live.val_bind, val_H, val_expand, keyId' hy, val_test, val_mapM', Option.bind_some, ite_bind, val_pure, val_ite,
    piece' hy, mapM_some, fun D => congrFun z D, shareOf_zero, b, val_all, tau_h, tau_a, toyH, zeroAns, Live.image_zero, pub0]
  simp +contextual [d, held0]
omit hy in
theorem unbox' (s gid i) (x x' : Bytes) (m : Dig) (e : xorBytes x (1 : B (32 * (Gm C h F).width)).bytes = x') :
    Live.val (tau C h F) (unbox s gid i (x, m)) = if (fun _ => x'.sum) = m then some x' else none := by
  simp only [unbox, Live.val_bind, val_H, val_test, Option.bind_some, ite_bind, val_pure, tau, toyTable, toyH, zeroAns, e]
theorem val_four (s) (i : Party (Gm C h F)) : Live.val (tau C h F) (Model.round x (p0 C h F) s i (in4 C h F i) (.four (e4 C h F))) =
    some (.certification 0 (pub0 C h F) (box0 C h F i, mark0 "certify"), none) := by
  simp only [in4, Model.round, Live.val_bind, val_H, val_test, view', val_mapM', Option.bind_some, ite_bind]
  rw [if_pos ⟨trivial, fun j => by unfold e4; split <;> simp [*]⟩,
    mapM_eq _ _ (fun j => .replicate (dealtBy j).length 1) fun j _ => by
      unfold e4 e3; split <;> simp [*, val_test, tau, toyTable, toyH, b_one]]
  have t (x) : tau C h F (.h x) = toyH x := rfl
  simp only [Option.bind_some, image' hy, Option.isSome_some, implies_true, if_true, Option.getD_some, val_ite, Live.val_bind,
    val_mapM', val_H, mapM_some, val_pure, t, toyH, zeroAns, val_sign]
  have s : (0 : Key) :: ((others i).map fun _ => 0) ++ (held i).map (fun _ => 0) = .replicate (secretLength i) 0 := by
    unfold secretLength; rw [← length_others i]
    simp only [if_true, List.map_const', List.replicate_add, List.replicate_one, List.cons_append, List.nil_append]
  have l : 32 * secretLength i ≤ 32 * (Gm C h F).width := Nat.mul_le_mul_left _ (secret_le i)
  have g (j k) : (got0 C h F i j).getD k 0 = 0 := by unfold got0; cases (Rime.below i)[j.val]? <;> simp
  rw [mapM_eq (held i) _ (fun _ => 0) fun D _ => by
        obtain ⟨j, hj⟩ := lead_some (G := Gm C h F) hy.one hy.le D
        simp only [hj, val_ite, val_H, val_pure, g]; split <;> rfl,
      Option.bind_some, s, flat_zero, xor_zeros l, unbox' _ _ _ _ _ _ (xor_ones l), if_pos rfl,
      Option.bind_some, keys_zero, val_discard]
  erw [load' hy]
  simp [pub0, box0, mark0, e3, secret_pos]; rfl
omit hy in
theorem check' : Live.val (tau C h F) (Rime.check (p0 C h F) (rec0 C h F)) = some (group0 C h F) := by
  simp [Rime.check, val_test, val_all, tau, toyTable, toyH, zeroAns, rec0, pub0, box0, mark0, p0, Listed, group0]
theorem recover' (s i) : Live.val (tau C h F) (Rime.recover (p0 C h F) s i (rec0 C h F)) = some (group0 C h F, held0 C h F i) := by
  have l : 32 * secretLength i ≤ 32 * (Gm C h F).width := Nat.mul_le_mul_left _ (secret_le i)
  rw [Rime.recover, Live.val_bind, check']
  simp only [Live.val_bind, Option.bind_some, rec0, box0]
  rw [unbox' _ _ _ _ _ _ (xor_ones l), if_pos (by simp; rfl), Option.bind_some, keys_zero, load' hy]; rfl
end Rime.Witness.Shake
