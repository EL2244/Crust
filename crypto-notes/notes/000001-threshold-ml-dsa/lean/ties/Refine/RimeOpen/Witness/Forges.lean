import Refine.RimeOpen.Proof.GameBound
import Refine.RimeOpen.Proof.GroupBytes
import Refine.Rime.Witness.Forges
/-! # A control can win the game on the code of the open form, where the scheme of the identity keys accepts all signatures -/
noncomputable section
namespace Rime.Tie.OpenTie.Code.Forges
attribute [local instance] plainForm
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding Common.Hop
open Common hiding fixed
open Rime.Tie.Witness (outside outside_computes)
open Rime.Tie.Witness.Forges (fns lazy_pos)
/-- At some functions and counts that meet the premises of Bounded, an adversary with no call of a hash and one message wins with a
chance above zero. The proof takes toy functions, 2 of 2 and counts of zero, and opens no session. -/
def Wins : Prop := ∃ (φ : Fns), ∃ ℓ ∈ lines, ∃ (κ : Caps (rowOf ℓ).n) (code : Tables φ κ → rime.Ext), (∀ g, Computes (X := code g) φ g.oracles) ∧
  ∃ (U : PieceSet (G φ κ)) (i : Fin ℓ.n) (y : Bound.Choice) (k : Model.Counts), Bound.Fit U i ∧ y.Ok ∧ Outer.Covers (φ.world κ) k ∧
    ∃ A, (∀ vk, Law.Calls Sum.isLeft (A vk) 0) ∧ Sends Sum.isLeft A 1 ∧ ∀ least win, 0 < chance code k least win A
abbrev line : Line := ⟨2, 2, .gauss 14689 557, 9, 20765, 36, -40888982674, [.printed 210000000 4547400000 8840000 6 14404000 45753]⟩
def caps : Caps (rowOf line).n := ⟨{1}, 0, 0, 0, 1, 0, 0⟩
def desc : Description (G fns caps) := ⟨[], fun j _ => .ofNat 256 j.val⟩
def record : RecoveryData (G fns caps) :=
  ⟨0, ⟨0, 0, fun _ => (0, [], some (0 : B 2592)), 0⟩, fun j => ((List.replicate (32 * secretLength j) 0, 0), 0)⟩
theorem names : Names desc := ⟨by decide, fun i j h => by
  have := congrArg Fin.val (congrFun h 0)
  have hi : i.val < 2 := i.isLt
  have hj : j.val < 2 := j.isLt
  simp only [desc, Fin.val_ofNat] at this
  exact Fin.ext (by omega)⟩
theorem isRecord : IsRecord desc (recordBytes desc record) record :=
  ⟨fun j => ⟨listed_iff.2 ⟨rfl, _, rfl⟩, List.length_replicate⟩, rfl⟩
def out : Forgery (G fns caps) := ⟨record, [], [], Rime.Live.forged 0, Rime.Live.forged 0⟩
def A : Player fns caps (Forgery (G fns caps)) := fun _ => .ask (.inr (.name desc)) fun _ => .ret out
def zeros : Tables fns caps
  | .inl _ => ((face fns caps).ν _).support_nonempty.some
  | .inr (.o _) => (0 : B _)
  | .inr (.a _) => (0 : Mat)
theorem judge (least) (win : Win) (s : Outer.State line (fns.world caps)) (h1 : s.description = some desc) (h2 : s.runs = []) (h3 : s.log = []) :
    value (oracle zeros.oracles) () (Outer.final ⟨0, 0, 0, 0, 0, 0⟩ least win out s) = true := by
  have c := run_check zeros.oracles () desc record isRecord
  rw [if_pos fun j => show Certified zeros.oracles desc record j from rfl] at c
  have f (y : Bytes) : oracle zeros.oracles (.f y) = (0 : Out) := by
    funext i; show Whole.stream (0 : B _) (0 + i) = 0; unfold Whole.stream; split <;> rfl
  unfold run at c
  have pt {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (hash : Bytes → Prog Z V Out) (h : ∀ y, value g () (hash y) = 0) (k : PK) (msg : Bytes) :
      ∃ x, value g () (pointOf hash k msg (Rime.Live.forged 0)) = some x := by
    simp [pointOf, Rime.Live.forged, (Rime.Live.forged_exists 0).choose_spec, verify, recompute, digest, h, size, centred]
  obtain ⟨x, hx⟩ := pt (oracle zeros.oracles) (fun y => call (Ora.f y)) f
    (groupOf zeros.oracles (gidAt zeros.oracles desc record) record.publicValues).pk (format [] [])
  have u (gid) : Rime.under (G := G fns caps) s.log gid = [] := by rw [h3]; rfl
  have w : Outer.Within ⟨0, 0, 0, 0, 0, 0⟩ least s := ⟨by simp [h2], ⟨(0 : Fin 2), by decide, .inr rfl, by simp [h2]⟩, by simp [h3], fun gid => by
    rw [u]; exact ⟨le_rfl, le_rfl⟩⟩
  have g (y) : ¬ Open.Given (ℓ := line) (W := fns.world caps) [] (format [] []) y := by rintro ⟨_, _, _, -, _, -, _, h, -⟩; cases h
  simp only [Outer.final, h1, Option.elim_some, value_bind, out, c, value_map, verdict, value_pure, u, decide_eq_true w, Bool.and_true]
  refine decide_eq_true ⟨by decide, x, hx, ?_⟩
  cases win
  exacts [fun _ _ _ h => (by cases h), g x, Or.inl (g x)]
theorem forged (hR : Refines) (I : Identifies) (least) (code : Tables fns caps → rime.Ext) (hc : ∀ g, Computes (X := code g) fns g.oracles) (win : Win) :
    0 < chance code ⟨0, 0, 0, 0, 0, 0⟩ least win A := by
  have hρ : line ∈ lines := .head _
  rw [(chance_le hR I hρ code hc _ _ _ A).2 fun _ => rfl, Outer.game, chance_on]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  refine lazy_pos _ zeros (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with p | y | r
    · exact ((face fns caps).ν _).support_nonempty.some_mem
    · exact PMF.mem_support_uniformOfFintype (α := B (coding fns caps).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  have e := wins_le hR I hρ code hc ⟨0, 0, 0, 0, 0, 0⟩ least win A zeros (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h]) (.inl fun _ => rfl)
  rw [PMF.mem_support_iff, ← e]
  let _ := code zeros
  have id := (I fns caps zeros.oracles (hc zeros)).2
  have ids (seed : Fin line.n → Key) : identities (κ := caps) seed = ok fun j => if j ∈ caps.C then none else some 0 :=
    each_ok _ _ fun j => by
      split
      · rfl
      · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
        dsimp only at hr
        rw [if_pos (show fns.made _ = true from rfl)] at hr
        obtain ⟨y, rfl, a⟩ := hr
        rw [e, bind_tc_ok]
        simp only [fixed, a, fix_B]; rfl
  unfold wins
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff]
  refine ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [ids, returned_ok, Option.elim_some, if_neg (fun ⟨j, a, b⟩ => by simp [a] at b)]
  have keys : ∀ j ∉ caps.C, (if j ∈ caps.C then none else some (0 : B 2592)) = some (desc.keys j) := fun j hj => by
    rw [if_neg hj]
    obtain rfl : j = (0 : Fin 2) := by revert j; decide
    rfl
  simp only [A, lawWith, host, serve, returned_ok, Option.getD_some, Bool.false_eq_true, if_false]
  rw [if_pos ⟨trivial, names, keys⟩]
  rw [PMF.mem_support_map_iff]
  refine ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨(0, 0), PMF.mem_support_uniformOfFintype _, rfl⟩,
    (PMF.mem_support_pure_iff ..).2 rfl⟩, ?_⟩
  exact (Bool.false_or _).trans (judge least win _ rfl rfl rfl)
theorem wins (hR : Refines) (I : Identifies) : Wins :=
  ⟨fns, line, .head _, caps, fun g => outside fns g.oracles, fun g => outside_computes fns g.oracles, ⟨{1}, rfl⟩, (0 : Fin 2), ⟨1024, 2 ^ 18, 480⟩, ⟨0, 0, 0, 0, 0, 0⟩,
    ⟨by show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)); decide, Finset.Subset.refl _,
      by show (List.finRange 2).find? (· ∉ ({1} : Finset (Fin 2))) = some 0; decide, by simp [caps], fun _ _ _ _ _ _ => rfl⟩,
    by norm_num [Bound.Choice.Ok], by simp [Outer.Covers, caps], A, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩,
    fun least win => forged hR I least _ (fun g => outside_computes fns g.oracles) win⟩
end Rime.Tie.OpenTie.Code.Forges
