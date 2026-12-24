import Refine.Rime87.Proof.Bound
import Refine.Rime87.Proof.GameTop
import Refine.Rime87.Proof.LoadModel
import Refine.Rime87.Witness.Outside
import Rime.Mldsa87.Witness.Live.KeyWin
/-! # A control wins the game on the code, with no crash, where the scheme of the identity keys accepts all signatures -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Witness.Forges
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding Common.Hop
open Common hiding fixed
/-- The control runs in the plain mode. -/
abbrev mode : Form := { mode := .plain }
attribute [local instance] mode
variable [Shown]
/-- At functions and counts that meet all premises of Bounded, an adversary with no call of a hash and one message wins. -/
def Wins : Prop := ∃ (φ : Fns), ∃ ρ ∈ served, ∃ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext), (∀ g, Computes (X := code g) φ g.oracles) ∧
  ∃ U i k, Premises φ κ U i k ∧ Model.Closed.Capped (φ.world87 κ) ∧ Model.Identity.Rarely (φ.world87 κ).identity 0 ∧
    ∃ A, (∀ vk, Law.Calls Sum.isLeft (A vk) 0) ∧ Sends Sum.isLeft A 1 ∧ ∀ weak, 0 < forges code k True weak A
theorem lazy_pos {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (hg : ∀ z, g z ∈ (ν z).support) (a : α) :
    ∀ (p : Prog Z V α) (T : (z : Z) → Option (V z)), (∀ z v, T z = some v → v = g z) → a ∈ (Common.fixed g p).support → a ∈ (lazy ν p T).support
  | .ret _, _, _, h => h
  | .draw p k, T, t, h => by
    simp only [Common.fixed, lazy, PMF.mem_support_bind_iff] at h ⊢
    obtain ⟨b, hb, h⟩ := h
    exact ⟨b, hb, lazy_pos ν g hg a (k b) T t h⟩
  | .ask z k, T, t, h => by
    rw [lazy]
    split
    · rename_i v e
      rw [t z v e]; exact lazy_pos ν g hg a (k (g z)) T t h
    · rw [PMF.mem_support_bind_iff]
      refine ⟨g z, hg z, lazy_pos ν g hg a (k (g z)) _ (fun y v e => ?_) h⟩
      by_cases c : y = z
      · subst c; rw [update_self] at e; exact (Option.some.inj e).symm
      · rw [update_of_ne c] at e; exact t y v e
abbrev row : Row := ⟨2, 2, .uniform, 9, 194400000, 19999, 4255000000, 8484000, 32, -35083440358, 4⟩
def fns : Fns := ⟨fun _ _ _ _ _ => 0, fun _ => true, fun _ => 0, fun _ _ _ _ => some 0, fun _ _ _ _ => true, fun _ => 0, fun _ => true,
  fun _ _ => (0, 0), fun _ _ => 0⟩
def caps : Caps row.n := ⟨{1}, 0, 0, 0, 1, 0, 0⟩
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
theorem sig_exists : ∃ y, Strong.sigDecode y = some ⟨take 64 (0 : Out), 0, fun _ => false⟩ := Live.forged_exists 0
def sig : Bytes := sig_exists.choose
def out : Model.Output row (fns.world87 caps) := ⟨record, [], [], sig⟩
def A : Player fns caps (Model.Output row (fns.world87 caps) × ℕ) := fun _ => .ask (.inr (.name desc)) fun _ => .ret (out, 0)
def zeros : Tables fns caps
  | .inl _ => ((face fns caps).ν _).support_nonempty.some
  | .inr (.o _) => (0 : B _)
  | .inr (.a _) => (0 : Mat)
theorem judge (weak : Bool) (s : Model.State row (fns.world87 caps)) (h1 : s.description = some desc) (h2 : s.runs = []) (h3 : s.log = []) :
    value (oracle zeros.oracles) () (Model.final ⟨0, 0, 0, 0, 0, 0⟩ True weak (out, 0) s) = true := by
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
    (groupOf zeros.oracles (gidAt zeros.oracles desc record) record.publicValues).pk (format [] [])
  have u (gid) : Mldsa87.under (G := Model.setting row (fns.world87 caps)) s.log gid = [] := by rw [h3]; rfl
  refine (value_pure ..).trans (decide_eq_true ⟨by decide, ⟨x, hx, ?_⟩, ⟨by simp [h2], ⟨(0 : Fin 2), by decide, .inl trivial, by simp [h2]⟩, by simp [h3], fun gid => ?_⟩, le_rfl⟩)
  · rw [u]; cases weak
    · rw [if_neg (by simp)]; rintro ⟨_, _, _, ⟨_, _, h⟩, _⟩; cases h
    · rw [if_pos rfl]; intro _ _ _ h; cases h
  · rw [u]; exact ⟨le_rfl, le_rfl⟩
theorem forged (hR : Refines) (code : Tables fns caps → rime.Ext) (hc : ∀ g, Computes (X := code g) fns g.oracles) (weak : Bool) :
    0 < chance code ⟨0, 0, 0, 0, 0, 0⟩ True weak A := by
  have hρ : row ∈ served := List.mem_append_left _ (.head _)
  rw [(chance_le hR hρ code hc _ _ _ nofun A).2 fun _ => rfl, Model.game, chance_on]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  refine lazy_pos _ zeros (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with p | y | r
    · exact ((face fns caps).ν _).support_nonempty.some_mem
    · exact PMF.mem_support_uniformOfFintype (α := B (coding fns caps).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  have e := wins_le hR hρ code hc ⟨0, 0, 0, 0, 0, 0⟩ True weak nofun A zeros (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h]) (.inl fun _ => rfl)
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
  unfold wins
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
  exact (Bool.false_or _).trans (judge weak _ rfl rfl rfl)
theorem wins (hR : Refines) : Wins :=
  ⟨fns, row, List.mem_append_left _ (.head _), caps, fun g => outside fns g.oracles, fun g => outside_computes fns g.oracles,
    ⟨{1}, rfl⟩, (0 : Fin 2), ⟨0, 0, 0, 0, 0, 0⟩, premises fns caps _ _ _ (by decide) (Finset.Subset.refl _)
      (by show (List.finRange 2).find? (· ∉ ({1} : Finset (Fin 2))) = some 0; decide) (fun _ _ _ _ _ _ => rfl) (by simp [caps]) (by simp [caps]),
    by simp [Model.Closed.Capped, caps], ⟨le_rfl, fun _ _ _ _ => by simp [fns]⟩, fun _ => .ask (.inr (.name desc)) fun _ => .ret out,
    fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, forged hR _ fun g => outside_computes fns g.oracles⟩
end Rime.Mldsa87.MaskedForm.Tie.Witness.Forges
