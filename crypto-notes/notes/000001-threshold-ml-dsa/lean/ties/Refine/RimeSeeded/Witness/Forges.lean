import Refine.RimeSeeded.Proof.GameModel
import Refine.RimeSeeded.Proof.CheckModel
import Refine.RimeSeeded.Witness.Outside
import Refine.RimeSeeded.Witness.Toy
import Refine.Rime.Witness.Forges
/-! # A control wins the game on the code, with no crash, where the scheme of the identity keys accepts all signatures -/
noncomputable section
namespace Rime.Tie.Seeded.Witness.Forges
attribute [local instance] flagsForm
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Common.Hop Rime.Tie.Seeded.Play
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Repair.Model (Counts final)
/-- At functions and counts that meet all premises of Bounded, an adversary with no call of a hash and one message wins. -/
def Wins : Prop := ∃ (φ : Fns), ∃ ρ ∈ Estimates.rows, ∃ (κ : Tie.Caps ρ.n) (code : Tables φ κ → rime.Ext),
  (∀ g, Computes (X := code g) φ g.oracles ∧ @Lengths (code g)) ∧ ∃ U i k, Estimates.Premises (W := world φ κ) U i (wire φ κ) k ∧
    Estimates.Capped (world φ κ) k ∧ Estimates.GivesUp (world φ κ) 0 ∧ Estimates.Repair.Slip.Spread (world φ κ).kem 1 ∧
    ∃ A, (∀ vk, Law.Calls Sum.isLeft (A vk) 0) ∧ Sends Sum.isLeft A 1 ∧ ∀ least c, 0 < chance code k least c A
def fns : Fns := ⟨fun _ _ _ _ _ => 0, fun _ => true, fun x _ => x 0, fun _ _ _ _ => some 0, fun _ _ _ _ => true, fun _ => 0, fun _ => true,
  fun _ _ => (0, 0), fun _ _ => 0⟩
def caps : Tie.Caps rowStock.n := ⟨{1}, 0, 0, 0, 1, 0, 0⟩
abbrev none' : Counts := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- The description with the honest keys, and a key for the corrupt party. -/
def desc (vk : Identities fns caps) : Description (G fns caps) := ⟨[], fun j => (vk j).getD fun _ => 1⟩
def record : RecoveryData (G fns caps) :=
  ⟨0, ⟨0, 0, fun j => List.replicate (dealtBy j).length 0, 0⟩, fun j => ((List.replicate (32 * secretLength j) 0, 0), 0)⟩
def out : Forgery (G fns caps) := ⟨record, [], [], Rime.Live.forged 0, Rime.Live.forged 0⟩
def A : Player fns caps (Forgery (G fns caps)) := fun vk => .ask (.inr (.name (desc vk))) fun _ => .ret out
/-- The seeds at which the win is counted, the keys from the values x of the hash, and the state after the message. -/
def seeds : (Fin rowStock.n → Key) × (Fin none'.devices → Key) := (fun j _ => .ofNat 256 j.val, 0)
def keysOf (x : Fin rowStock.n → Key) : Identities fns caps := fun j => if j ∈ caps.C then none else some (fns.pub (x j))
def after (vk : Identities fns caps) : State fns caps := ⟨seeds.1, fun k => if h : k < none'.devices then seeds.2 ⟨k, h⟩ else 0, vk,
  if Names (desc vk) then some (desc vk) else none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩,
  [], false, [], [], [], 0⟩
variable (least : Prop)
def judged (c : Win) : X (T fns caps) Bool :=
  each rowStock.n (fun j => call (Estimates.Repair.Ora.h (.identity (seeds.1 j)))) >>= fun x => final none' least c out (after (keysOf x)).judged
theorem judged_still (c : Win) : NoDraw (judged least c) := by
  unfold judged
  exact noDraw_bind (noDraw_each fun _ => noDraw_call _) fun x => Play.still_final none' least c out (after (keysOf x)).judged
/-- Tables of zeros, but at inputs of 104 bytes, which name identity keys. -/
def cell (y : Bytes) : B (coding fns caps).L := if y.length = 104 then fun _ => y.getD 72 0 else 0
def table : Tables fns caps
  | .inl _ => (0 : B _)
  | .inr (.o y) => cell y
  | .inr (.a _) => (0 : Mat)
theorem at_table (c : Win) : value (oracle table.oracles) () (judged least c) = true := by
  have long : 0 < (coding fns caps).L := by show 0 < Estimates.Encoding.reach _ _; unfold Estimates.Encoding.reach; omega
  have id (j : Fin rowStock.n) : hk table.oracles (.identity (seeds.1 j)) 0 = .ofNat 256 j.val := by
    have e : Estimates.Repair.Encoding.input (wire fns caps) (.identity (seeds.1 j)) =
        (ascii "rime/keygen/identity" ++ List.replicate 44 0 ++ le64 32) ++ (seeds.1 j).bytes := by
      simp only [Estimates.Repair.Encoding.input, frame, List.flatMap_cons, List.flatMap_nil, length_B, List.append_nil, List.append_assoc]; rfl
    have l : (ascii "rime/keygen/identity" ++ List.replicate 44 0 ++ le64 32).length = 72 := by decide
    show Estimates.Whole.stream (cell (Estimates.Repair.Encoding.input (wire fns caps) (.identity (seeds.1 j)))) (0 + 0) = _
    rw [e, cell, if_pos (by rw [List.length_append, l, length_B]), List.getD_append_right _ _ _ _ l.le, l, Estimates.Whole.stream, dif_pos long]; rfl
  have names : Names (desc (keysOf fun j => hk table.oracles (.identity (seeds.1 j)))) := ⟨by show 0 < 256; omega, fun i j h => by
    have k (j : Fin rowStock.n) : (desc (keysOf fun j => hk table.oracles (.identity (seeds.1 j)))).keys j 0 = .ofNat 256 j.val := by
      simp only [desc, keysOf]; split
      · rename_i c; rw [Finset.mem_singleton.1 c]; rfl
      · exact id j
    have := congrArg Fin.val ((k i).symm.trans ((congrFun h 0).trans (k j)))
    have hi : i.val < 3 := i.isLt
    have hj : j.val < 3 := j.isLt
    simp only [Fin.val_ofNat] at this
    exact Fin.ext (by omega)⟩
  generalize hp : desc (keysOf fun j => hk table.oracles (.identity (seeds.1 j))) = p at names
  have ck := run_check table.oracles () p record (b := recordBytes p record) ⟨fun j => ⟨List.length_replicate, List.length_replicate⟩, rfl⟩
  rw [if_pos fun j => show Certified table.oracles p record j from rfl] at ck
  have f (y : Bytes) (h : y.length = 832) : value (oracle table.oracles) () (call (Estimates.Repair.Ora.f y)) = (0 : Out) := by
    funext i
    show Estimates.Whole.stream (cell y) (0 + i) = 0
    rw [cell, if_neg (by omega), Estimates.Whole.stream]; split <;> rfl
  have pt {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (hash : Bytes → Prog Z V Out) (h : ∀ y, y.length = 832 → value g () (hash y) = 0)
      (k : PK) (msg : Bytes) : ∃ x, value g () (pointOf hash k msg (Rime.Live.forged 0)) = some x := by
    simp only [pointOf, Rime.Live.forged, (Rime.Live.forged_exists 0).choose_spec, Option.elim_some, verify, recompute, digest, value_bind,
      value_pure]
    rw [h (_ ++ _) (by rw [List.length_append, length_w1Encode, length_take64])]
    simp [size, centred]
  obtain ⟨x, hx⟩ := pt (oracle table.oracles) (fun y => call (Estimates.Repair.Ora.f y)) f
    (groupOf table.oracles (gidAt table.oracles p record) record.publicValues).pk (format [] [])
  unfold run at ck
  rw [judged, value_bind, value_each, final]
  erw [show (after (keysOf fun j => hk table.oracles (.identity (seeds.1 j)))).judged.description = some p by
    simp only [after, State.judged, hp, if_pos names]]
  simp only [Option.elim_some, value_bind, out, ck, hx, value_pure]
  rw [decide_eq_true_eq]
  refine ⟨by decide, ⟨x, rfl, ?_⟩, le_rfl, ⟨(0 : Fin 3), by decide, .inr rfl, le_rfl⟩, ⟨le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩, le_rfl, le_rfl,
    fun _ _ _ => le_rfl, le_rfl⟩
  cases c
  · intro _ _ _ h; cases h
  · rintro ⟨_, _, _, ⟨_, _, h⟩, -⟩; cases h
  · left; rintro ⟨_, _, _, ⟨_, _, h⟩, -⟩; cases h
theorem forged (hR : Refines) (code : Tables fns caps → rime.Ext) (hc : ∀ g, Computes (X := code g) fns g.oracles) (c : Win) :
    0 < chance code none' least c A := by
  have hρ : rowStock ∈ Estimates.rows := List.mem_append_right _ (.head _)
  have : ∀ z, DiscreteMeasurableSpace ((face fns caps).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face fns caps).V z) := fun
    | .inl _ => inferInstanceAs (Countable (B 1344)) | .inr (.o _) => inferInstanceAs (Countable (B _)) | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg, tsum_fintype]
  have low (g : Tables fns caps) : unif _ seeds * Common.fixed g (down (judged least c)) true ≤ wins code none' least c A g := by
    let _ := code g
    have id := (hR fns rowStock hρ caps g.oracles (hc g)).1
    have ids : identities (φ := fns) (κ := caps) seeds.1 = ok (keysOf fun j => hk g.oracles (.identity (seeds.1 j))) := each_ok _ _ fun j => by
      unfold keysOf; split
      · rfl
      · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seeds.1 j)))
        rw [key_arr] at hr; dsimp only at hr
        rw [if_pos (show fns.made _ = true from rfl)] at hr
        obtain ⟨y, rfl, a⟩ := hr
        rw [e, bind_tc_ok]
        simp only [fixed, a, fix_B]
    have ge {α : Type} (p : PMF α) (f : α → PMF Bool) (a : α) {x} (h : x = f a true) : p a * x ≤ (p.bind f) true := by
      rw [PMF.bind_apply, h]; exact ENNReal.le_tsum (f := fun a => p a * f a true) a
    refine ge _ _ seeds ?_
    beta_reduce
    have some' (x) : ¬ ∃ j ∉ caps.C, keysOf x j = none := fun ⟨j, a, b⟩ => Option.some_ne_none _ ((if_neg a).symm.trans b)
    rw [ids, returned_ok, Option.elim_some, if_neg (some' _), Play.law_still g (judged_still least c), judged, value_bind, value_each]
    generalize hv : (keysOf fun j => hk g.oracles (.identity (seeds.1 j))) = vk
    have keys : ∀ j ∉ caps.C, vk j = some ((desc vk).keys j) := fun j hj => by
      have : vk j = some _ := (congrFun hv j).symm.trans (if_neg hj)
      rw [desc]; dsimp only; rw [this]; rfl
    simp only [A, lawWith, host, serve, returned_ok, Option.getD_some, Bool.false_eq_true, if_false, PMF.monad_map_eq_map, PMF.map_const,
      PMF.pure_bind, PMF.pure_map, true_and, eq_true keys, and_true]
    erw [PMF.map_const, PMF.pure_bind, PMF.pure_map, hv]
    unfold after; split <;> rfl
  have ms : Measurable fun g : Tables fns caps => Common.fixed g (down (judged least c)) true := by simp only [← one]; exact measurable_fixed _ _
  have mean : lazy (face fns caps).ν (down (judged least c)) (fun _ => none) true =
      ∫⁻ g, Common.fixed g (down (judged least c)) true ∂Measure.infinitePi fun z => ((face fns caps).ν z).toMeasure := by
    simp only [← one]; exact drawn _ _ _ _ _ _
  have pos : lazy (face fns caps).ν (down (judged least c)) (fun _ => none) true ≠ 0 :=
    Tie.Witness.Forges.lazy_pos _ table (fun z => by
      rcases z with p | y | r
      exacts [PMF.mem_support_uniformOfFintype (α := B 1344) _, PMF.mem_support_uniformOfFintype (α := B _) _,
        PMF.mem_support_uniformOfFintype (α := Mat) _]) true _ _ (fun _ _ e => by cases e)
      (by rw [Play.law_still table (judged_still least c), at_table]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (ENNReal.mul_pos (PMF.mem_support_uniformOfFintype seeds) pos)
    (le_iInf fun u => le_iInf fun _ => le_iInf fun h => ?_))) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
  · rw [mean, ← lintegral_const_mul _ ms]; exact lintegral_mono fun g => (low g).trans (h g)
  · exact (iInf_le _ fun _ => 1).trans ((iInf_le _ measurable_const).trans ((iInf_le _ fun g => PMF.coe_le_one _ _).trans (by simp)))
theorem wins (hR : Refines) : Wins :=
  ⟨fns, rowStock, List.mem_append_right _ (.head _), caps, fun g => strict (Tie.Witness.outside fns g.oracles),
    fun g => ⟨strict_computes (Tie.Witness.outside_computes fns g.oracles), strict_lengths _⟩,
    ⟨{1}, rfl⟩, (0 : Fin 3), none', premises fns caps _ _ _ (by decide) (Finset.Subset.refl _)
      (by show (List.finRange 3).find? (· ∉ ({1} : Finset (Fin 3))) = some 0; decide) (fun _ _ _ _ _ _ => rfl) (by simp [caps]) (by simp [caps]),
    by constructor <;> simp [caps], ⟨le_rfl, fun _ _ _ _ => by simp [fns]⟩,
    ⟨zero_le_one, fun _ _ => by
      rw [ENNReal.ofReal_one]; exact ((unif Key).toOuterMeasure.mono (Set.subset_univ _)).trans_eq 
        ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))⟩,
    A, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩,
    fun least => forged least hR _ fun g => strict_computes (Tie.Witness.outside_computes fns g.oracles)⟩
end Rime.Tie.Seeded.Witness.Forges
