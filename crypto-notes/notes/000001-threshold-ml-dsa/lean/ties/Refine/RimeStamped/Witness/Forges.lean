import Refine.RimeStamped.Proof.GameTop
import Refine.RimeStamped.Witness.Stock
import Refine.RimeStamped.Witness.Toy
import Refine.Rime87.Witness.Forges
/-! # A control wins the game on the code, with no crash, where the scheme of the identity keys accepts all signatures -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Witness.Forges
attribute [local instance] plainForm someShown
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding Common.Hop
open Common hiding fixed
open MaskedForm.Tie.Witness (outside outside_computes)
open MaskedForm.Tie.Witness.Forges (lazy_pos sig sig_exists)
/-- At functions and counts that meet all premises of Bounded, an adversary with no call of a hash and one message wins. -/
def Wins : Prop := ∃ (φ : Fns), ∃ ρ ∈ served, ∃ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext), (∀ g, Computes (X := code g) φ g.oracles) ∧
  ∃ (U : PieceSet (G φ κ)) (i : _) (k : _) (n : ℕ) (y : Bound.Choice ρ (Fin (n + 1))), Bound.Fit U i ∧ y.Ok ∧ Model.Covers (φ.world87 κ) k ∧
    Joined.growth (φ.world87 κ) true (.counted 0) (2 * 1) ≤ 8 * y.s ^ 2 ∧
    ∃ A, (∀ vk, Law.Calls Sum.isLeft (A vk) 0) ∧ Sends Sum.isLeft A 1 ∧ ∀ pair, 0 < chance code k True pair A
abbrev row : Row := rowTwo
def fns : Fns := ⟨fun _ _ _ _ _ => 255, fun _ => true, fun _ => 0, fun _ _ _ _ => some 0, fun _ _ _ _ => true, fun _ => 0, fun _ => true,
  fun _ _ => (0, 0), fun _ _ => 0⟩
def caps : Caps row.n := ⟨{1}, 0, 0, 0, 1, 1, 1⟩
def desc : Description (G fns caps) := ⟨[], fun j _ => .ofNat 256 j.val⟩
def record : RecoveryData (G fns caps) :=
  ⟨0, ⟨0, 0, fun j => (0, List.replicate (above j).length 0, none), 0⟩, fun j => ((List.replicate (32 * secretLength j) 0, 0), 0)⟩
theorem names : Names desc := ⟨by decide, fun i j h => by
  have := congrArg Fin.val (congrFun h 0)
  have hi : i.val < 2 := i.isLt
  have hj : j.val < 2 := j.isLt
  simp only [desc, Fin.val_ofNat] at this
  exact Fin.ext (by omega)⟩
theorem isRecord : IsRecord desc (recordBytes desc record) record :=
  ⟨fun j => ⟨⟨List.length_replicate, by simp [record]⟩, List.length_replicate⟩, rfl⟩
def out : Model.Output row (fns.world87 caps) := ⟨record, List.replicate 66 0, [], sig⟩
def A : Player fns caps (Model.Output row (fns.world87 caps)) := fun _ => .ask (.inr (.name desc)) fun _ => .ret out
def zeros : Tables fns caps
  | .inl _ => ((face fns caps).ν _).support_nonempty.some
  | .inr (.o _) => (0 : B _)
  | .inr (.a _) => (0 : Mat)
theorem judge (pair : Bool) (s : Model.State row (fns.world87 caps)) (h1 : s.description = some desc) (h2 : s.runs = []) (h3 : s.log = []) :
    value (oracle zeros.oracles) () (Model.final ⟨0, 0, 0, 0, 0, 0⟩ True pair out s) = true := by
  have c := run_check zeros.oracles () desc record isRecord
  rw [if_pos fun j => show Certified zeros.oracles desc record j from rfl] at c
  have f (y : Bytes) : oracle zeros.oracles (.f y) = (0 : Out) := by
    funext i; show Whole.stream (0 : B _) (0 + i) = 0; unfold Whole.stream; split <;> rfl
  unfold run at c
  have pt {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (hash : Bytes → Prog Z V Out) (h : ∀ y, value g () (hash y) = 0) (k : PK) (msg : Bytes) :
      ∃ x, value g () (pointOf hash k msg (sig)) = some x := by
    simp [pointOf, sig, sig_exists.choose_spec, verify, recompute, digest, h, size, centred]
  simp only [Model.final, h1, Option.elim_some, value_bind, out, c]
  obtain ⟨x, hx⟩ := pt (oracle zeros.oracles) (fun y => call (Ora.f y)) f
    (groupOf zeros.oracles (gidAt zeros.oracles desc record) record.publicValues).pk (format (List.replicate 66 0) [])
  have u (gid) : Mldsa87.under (G := Model.setting row (fns.world87 caps)) s.log gid = [] := by rw [h3]; rfl
  refine (value_pure ..).trans (decide_eq_true ⟨by decide, ⟨x, hx, ?_⟩, ⟨by simp [h2], ⟨(0 : Fin 2), by decide, .inl trivial, by simp [h2]⟩, by simp [h3], fun gid => ?_⟩⟩)
  · rw [u]; cases pair
    · rw [if_neg (by simp)]; rintro ⟨_, _, _, ⟨_, h⟩, _⟩; cases h
    · rw [if_pos rfl]; exact ⟨le_rfl, fun ⟨_, _, _, _, h⟩ => by cases h⟩
  · rw [u]; exact ⟨le_rfl, le_rfl⟩
theorem forged (hR : Refines) (code : Tables fns caps → rime.Ext) (hc : ∀ g, Computes (X := code g) fns g.oracles) (pair : Bool) :
    0 < chance code ⟨0, 0, 0, 0, 0, 0⟩ True pair A := by
  have hρ : row ∈ served := toyTwo.mem
  have st : Stays fns row := fun _ _ => by show Mldsa87.low (n := 48) 12 (Block.cut (fun _ => 255) 0 48) = false; decide +kernel
  rw [(chance_le hR hρ code hc _ _ _ A).2.1 (fun _ => rfl) st, Model.game, chance_on]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  refine lazy_pos _ zeros (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with p | y | r
    · exact ((face fns caps).ν _).support_nonempty.some_mem
    · exact PMF.mem_support_uniformOfFintype (α := B (coding fns caps).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  have e := wins_le hR hρ code hc ⟨0, 0, 0, 0, 0, 0⟩ True pair A zeros (· = ·) (fun _ => rfl) (fun _ _ _ _ h => by simp only [h]) (.inl fun _ => rfl) (.inl st)
  rw [PMF.mem_support_iff, ← e]
  let _ := code zeros
  have id := (hR fns row hρ caps zeros.oracles (hc zeros)).1
  have ids (seed : Fin row.n → Key) : identities (κ := caps) seed = ok fun j => if j ∈ caps.C then none else some 0 :=
    each_ok _ _ fun j => by
      split
      · rfl
      · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
        dsimp only at hr
        rw [if_pos (show fns.made _ = true from rfl)] at hr
        obtain ⟨y, rfl, a⟩ := hr
        rw [e, bind_tc_ok]
        simp only [fixed, a, fix_B]; rfl
  unfold wins winsBy
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff]
  refine ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [ids, returned_ok, Option.elim_some, if_neg (fun ⟨j, a, b⟩ => by simp [a] at b)]
  have keys : ∀ j ∉ caps.C, (if j ∈ caps.C then none else some (0 : B 2592)) = some (desc.keys j) := fun j hj => by
    rw [if_neg hj]
    obtain rfl : j = (0 : Fin 2) := by revert j; decide
    rfl
  simp only [A, lawWith, host, serve, returned_ok, Option.getD_some]
  rw [if_pos ⟨trivial, names, keys⟩]
  rw [PMF.mem_support_map_iff]
  refine ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨(0, 0), PMF.mem_support_uniformOfFintype _, rfl⟩,
    (PMF.mem_support_pure_iff ..).2 rfl⟩, ?_⟩
  exact (Bool.false_or _).trans (judge pair _ rfl rfl rfl)
theorem wins (hR : Refines) : Wins := by
  obtain ⟨n, y, ok, gr⟩ := chosen toyTwo.mem (Joined.growth (fns.world87 caps) true (.counted 0) (2 * 1))
  exact ⟨fns, row, toyTwo.mem, caps, fun g => outside fns g.oracles, fun g => outside_computes fns g.oracles, ⟨{1}, rfl⟩, (0 : Fin 2),
    ⟨0, 0, 0, 0, 0, 0⟩, n, y, ⟨by decide, Finset.Subset.refl _, by show (List.finRange 2).find? (· ∉ ({1} : Finset (Fin 2))) = some 0; decide,
      by simp [caps], by simp [caps], fun _ _ _ _ _ _ => rfl⟩, ok, by simp [Model.Covers, caps], gr, A,
    fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, forged hR _ fun g => outside_computes fns g.oracles⟩
end Rime.Mldsa87.StampedTie.Witness.Forges
