import Refine.Rime87.Proof.AdaptiveTop
import Refine.Rime87.Witness.Forges
/-! # A control corrupts a party, names a key of its own for it and wins, where the scheme of the identity keys accepts all signatures -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Witness.Forges.Adaptive
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding Common.Hop
open Common hiding fixed
attribute [local instance] mode Tie.Adaptive.streams
/-- An adversary with no call of a hash and two messages wins at c = T, in a world that meets the premises of Bounded. -/
def Wins : Prop := ∃ (φ : Fns), ∃ ρ ∈ served, ∃ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext), κ.C = ∅ ∧
  (∀ g, Computes (X := code g) φ g.oracles) ∧ Model.Sound (φ.world87 κ) ∧ ∃ k : Model.Counts, k.Under (φ.world87 κ) ∧
    ∃ A, (∀ vk, Law.Calls Sum.isLeft (A vk) 0) ∧ Sends Sum.isLeft A 2 ∧ ∀ weak, 0 < Tie.Adaptive.chance code ρ.t k True weak A
def caps : Caps row.n := ⟨∅, 0, 0, 0, 1, 0, 0⟩
def desc : Description (G fns caps) := ⟨[], fun j _ => .ofNat 256 j.val⟩
def record : RecoveryData (G fns caps) :=
  ⟨0, ⟨0, 0, fun j => (0, List.replicate (above j).length 0, none), 0⟩, fun j => ((List.replicate (32 * secretLength j) 0, 0), 0)⟩
theorem names : Names desc := Forges.names
theorem isRecord : IsRecord desc (recordBytes desc record) record :=
  ⟨fun j => ⟨⟨List.length_replicate, by simp [record]⟩, List.length_replicate⟩, rfl⟩
def out : Model.Output row (fns.world87 caps) := ⟨record, [], [], sig⟩
def A : Tie.Adaptive.Player fns caps (Model.Output row (fns.world87 caps)) := fun _ =>
  .ask (.inr (.corrupt 1)) fun _ => .ask (.inr (.call (.name desc))) fun _ => .ret out
def zeros : Tables fns caps
  | .inl _ => ((face fns caps).ν _).support_nonempty.some
  | .inr (.o _) => (0 : B _)
  | .inr (.a _) => (0 : Mat)
theorem judge (weak : Bool) (s : Model.Adaptive.State row (fns.world87 caps)) (h1 : s.1.description = some desc) (h2 : s.1.runs = [])
    (h3 : s.1.log = []) (h4 : s.2.bad = {1}) :
    value (oracle zeros.oracles) () (Model.Adaptive.final row.t ⟨0, 0, 0, 0, 0, 0⟩ True weak out s) = true := by
  have c := run_check zeros.oracles () desc record isRecord
  rw [if_pos fun j => show Certified zeros.oracles desc record j from rfl] at c
  have f (y : Bytes) : oracle zeros.oracles (.f y) = (0 : Out) := by
    funext i; show Whole.stream (0 : B _) (0 + i) = 0; unfold Whole.stream; split <;> rfl
  unfold run at c
  have pt {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (hash : Bytes → Prog Z V Out) (h : ∀ y, value g () (hash y) = 0) (k : PK) (msg : Bytes) :
      ∃ x, value g () (pointOf hash k msg (sig)) = some x := by
    simp [pointOf, sig, sig_exists.choose_spec, verify, recompute, digest, h, size, centred]
  simp only [Model.Adaptive.final, Model.Adaptive.judge, h1, Option.elim_some, value_bind, out, c]
  obtain ⟨x, hx⟩ := pt (oracle zeros.oracles) (fun y => call (Ora.f y)) f
    (groupOf zeros.oracles (gidAt zeros.oracles desc record) record.publicValues).pk (format [] [])
  have w : Model.Adaptive.Within ⟨0, 0, 0, 0, 0, 0⟩ True {1} s.1 :=
    ⟨by simp [h2], ⟨(0 : Fin 2), by decide, .inl trivial, by simp [h2]⟩, by simp [h3], fun gid => by rw [h3]; exact ⟨le_rfl, le_rfl⟩⟩
  refine (value_pure ..).trans (decide_eq_true ⟨by decide, x, hx, ?_⟩)
  cases weak
  · refine (if_neg (by simp)).mpr ?_
    rw [h4, h3]; exact ⟨by decide, (fun ⟨_, _, _, ⟨_, _, h⟩, _⟩ => nomatch h), w⟩
  · have e (gid msg) : Model.Adaptive.spent s gid msg = {1} := by simp [Model.Adaptive.spent, h3, h4, Mldsa87.under]
    refine (if_pos rfl).mpr ?_
    rw [e]; exact ⟨by decide, w⟩
theorem forged (hR : Refines) (code : Tables fns caps → rime.Ext) (hc : ∀ g, Computes (X := code g) fns g.oracles) (weak : Bool) :
    0 < Tie.Adaptive.chance code row.t ⟨0, 0, 0, 0, 0, 0⟩ True weak A := by
  have hρ : row ∈ served := List.mem_append_left _ (.head _)
  rw [(Tie.Adaptive.carries_of hR fns row hρ caps rfl code hc weak nofun _ _ _ A).2 fun _ => rfl, Model.Adaptive.chance, Model.Adaptive.game,
    chance_on]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  refine lazy_pos _ zeros (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with p | y | r
    · exact ((face fns caps).ν _).support_nonempty.some_mem
    · exact PMF.mem_support_uniformOfFintype (α := B (coding fns caps).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  have e := Tie.Adaptive.wins_le hR hρ rfl code hc row.t ⟨0, 0, 0, 0, 0, 0⟩ True weak nofun A zeros (· = ·) (fun _ => rfl)
    (fun _ _ _ h => by simp only [h]) (.inl fun _ => rfl)
  rw [PMF.mem_support_iff, ← e]
  let _ := code zeros
  have id := (hR fns row hρ caps zeros.oracles (hc zeros)).1
  have ids (seed : Fin row.n → Key) : identities (κ := caps) seed = ok fun _ => some 0 :=
    each_ok _ _ fun j => by
      obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
      dsimp only at hr
      rw [if_pos (show fns.made _ = true from rfl)] at hr
      obtain ⟨y, rfl, a⟩ := hr
      rw [if_neg (show j ∉ caps.C from Finset.notMem_empty j), e, bind_tc_ok]
      simp only [fixed, a, fix_B]; rfl
  unfold Tie.Adaptive.wins
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff]
  refine ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [ids, returned_ok, Option.elim_some, if_neg (fun ⟨j, b⟩ => by cases b)]
  have keys : ∀ j ∉ (insert 1 ∅ : Finset (Fin row.n)), some (0 : B 2592) = some (desc.keys j) := fun j hj => by
    obtain rfl : j = (0 : Fin 2) := by revert j; decide
    rfl
  simp only [A, lawWith, Tie.Adaptive.host, Tie.Adaptive.serve, returned_ok, Option.getD_some, PMF.pure_bind]
  rw [if_pos ⟨trivial, names, keys⟩, PMF.mem_support_map_iff]
  refine ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨(0, 0), PMF.mem_support_uniformOfFintype _, rfl⟩,
    (PMF.mem_support_pure_iff ..).2 rfl⟩, ?_⟩
  exact (Bool.false_or _).trans (judge weak _ rfl rfl rfl rfl)
theorem wins (hR : Refines) : Wins :=
  ⟨fns, row, List.mem_append_left _ (.head _), caps, fun g => outside fns g.oracles, rfl, fun g => outside_computes fns g.oracles,
    fun _ _ _ _ _ _ => rfl, ⟨0, 0, 0, 0, 0, 0⟩, by simp [Model.Counts.Under, caps], A, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, forged hR _ fun g => outside_computes fns g.oracles⟩
end Rime.Mldsa87.MaskedForm.Tie.Witness.Forges.Adaptive
