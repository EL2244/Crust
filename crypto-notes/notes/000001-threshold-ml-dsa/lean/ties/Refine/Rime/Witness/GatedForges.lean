import Refine.Rime.Witness.Forges
import Refine.Rime.Witness.Stock
import Refine.Rime.Statement.Gated.Bound
/-! # Bound sessions: the premises of the bounds can be met, and a control wins the game on the code -/
noncomputable section
namespace Rime.Tie.Gated.Witness
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding Common.Hop
open Common hiding fixed
open Tie.Witness Tie.Witness.Forges
section
variable [Form] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α δ : Type}
/-- At each row of 3 of 5, of which there is one at least, with two corrupt parties and 2^64 sessions, the premises of Bounded but for GivesUp hold with the
translated bodies of KMACXOF256 and ML-DSA-87. -/
def Stocked : Prop := (∃ ρ ∈ served, ρ.t = 3 ∧ ρ.n = 5) ∧ ∀ φ : Fns, ∀ ρ ∈ served, ρ.t = 3 → ρ.n = 5 → ∃ (κ : Caps ρ.n) (X : Tables φ.stock κ → rime.Ext), ∃ U i,
  κ.C.card = 2 ∧ (∀ g, Computes (X := keyed (X g)) φ.stock g.oracles) ∧
  Premises (W := φ.stock.world κ) U i (wire φ.stock κ) ⟨0, 3, 1, 2 ^ 69 - 1, 2 ^ 68, 2 ^ 64⟩ ∧ Capped (φ.stock.world κ)
theorem stocked (hB : Bodies) : Stocked := And.intro (Tie.Witness.stocked hB).1 fun φ ρ hρ ht hn => by
  obtain ⟨κ, -, U, i, c, -, p, cap⟩ := (Tie.Witness.stocked hB).2 φ ρ hρ ht hn
  choose X hX using fun g : Tables φ.stock κ => bodies_at hB φ κ g.oracles
  exact ⟨κ, X, U, i, c, hX, p, cap⟩
omit [Form] in
theorem value_mem {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : ∀ p : Prog Z V α, value g () p ∈ (Common.fixed g p).support
  | .ret _ => (PMF.mem_support_pure_iff ..).2 rfl
  | .ask z k => value_mem g (k (g z))
  | .draw (β := β) p k => by
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, ?_, value_mem g (k _)⟩
    split
    · rename_i h; subst h; exact p.support_nonempty.some_mem
    · exact p.support_nonempty.some_mem
theorem read_text (g : Tables φ κ) (v : δ) (p : BoundSessions.X (T φ κ) α) :
    value g v (p.via (face φ κ).text) = value (oracle g.oracles) v p := by
  have (z : BoundSessions.Ora (T φ κ)) : value g v ((face φ κ).text z) = oracle g.oracles z := by
    cases z with
    | a rho =>
      have (p : Wide.Spot) : (g.oracles.shake128 (spotBytes p)).cut 0 1344 = g (.inl p) := by
        have e : ∃ p', spotBytes p' = spotBytes p := ⟨p, rfl⟩
        simp only [Tables.oracles, dif_pos e]; rw [spotBytes_injective e.choose_spec]; exact cut_stream _
      show value g v (Wide.expandA Wide.shake rho >>= fun a => Prog.ret a) = _
      simp only [value_bind, value_ret, Wide.expandA, value_each, Wide.shake]
      funext r s; simp only [oracle, Oracles.matrix, this]; rfl
    | _ => rfl
  rw [value_via]; simp only [this]
set_option maxRecDepth 20000 in
theorem name_once (g : Tables φ κ) (p : Description (G φ κ)) (a : α) (vk) (s : BoundSessions.Model.State ρ (φ.world κ)) :
    value g () (Prog.serve (BoundSessions.Model.host tests (face φ κ)) ((fun x => (x, 0)) <$>
      toModel (fun _ => .ask (.inr (.name p)) fun _ => .ret a) vk) s) = ((a, (0 : ℕ)), (value g () ((BoundSessions.Model.answer tests (.name p) s).via (face φ κ).text)).2) := rfl
end
/-- The control runs in suite 1 with bound sessions. -/
abbrev mode : Form := { mode := .plain, bound := true }
attribute [local instance] mode
/-- At functions and counts that meet all premises of Bounded, an adversary with no call of a hash and one message wins. -/
def Wins : Prop := ∃ (φ : Fns), ∃ ρ ∈ served, ∃ (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext), (∀ g, Computes (X := code g) φ g.oracles) ∧
  ∃ U i k, Premises (W := φ.world κ) U i (wire φ κ) k ∧ Capped (φ.world κ) ∧ GivesUp (φ.world κ) 0 ∧
    ∃ A, (∀ vk, Law.Calls Sum.isLeft (A vk) 0) ∧ Sends Sum.isLeft A 1 ∧ ∀ weak, 0 < forges code k True weak A
def zeros : Tables fns caps
  | .inl _ => ((face fns caps).ν _).support_nonempty.some
  | .inr (.o _) => (0 : B _)
  | .inr (.a _) => (0 : Mat)
theorem judge (hS : Same) (weak : Bool) (s : BoundSessions.Model.State row (fns.world caps)) (h1 : s.description = some desc) (h2 : s.runs = [])
    (h3 : s.log = []) : value (oracle zeros.oracles) () (BoundSessions.Model.final ⟨0, 0, 0, 0, 0, 0⟩ True weak (out, 0) s) = true := by
  have c := run_check zeros.oracles () desc record ⟨fun j => ⟨⟨List.length_replicate, by simp [record]⟩, List.length_replicate⟩, rfl⟩
  rw [if_pos fun j => show Certified zeros.oracles desc record j from rfl, ← (hS _ _ _ desc 0 (0 : Fin 2) record "" 0 0).1] at c
  have f (y : Bytes) : oracle zeros.oracles (.f y) = (0 : Out) := by
    funext i; show Whole.stream (0 : B _) (0 + i) = 0; unfold Whole.stream; split <;> rfl
  unfold run at c
  have pt {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (hash : Bytes → Prog Z V Out) (h : ∀ y, value g () (hash y) = 0) (k : PK) (msg : Bytes) :
      ∃ x, value g () (pointOf hash k msg (Rime.Live.forged 0)) = some x := by
    simp [pointOf, Rime.Live.forged, (Rime.Live.forged_exists 0).choose_spec, verify, recompute, digest, h, size, centred]
  simp only [BoundSessions.Model.final, h1, Option.elim_some, value_bind, out, c]
  obtain ⟨x, hx⟩ := pt (oracle zeros.oracles) (fun y => call (BoundSessions.Ora.f y)) f
    (groupOf zeros.oracles (gidAt zeros.oracles desc record) record.publicValues).pk (format [] [])
  have u (gid) : Rime.under (G := Model.setting row (fns.world caps)) s.log gid = [] := by rw [h3]; rfl
  refine (value_pure ..).trans (decide_eq_true ⟨by decide, ⟨x, hx, ?_⟩, ⟨by simp [h2], ⟨(0 : Fin 2), by decide, .inl trivial, by simp [h2]⟩, by simp [h3], fun gid => ?_⟩, le_rfl⟩)
  · rw [u]; cases weak
    · rw [if_neg (by simp)]; rintro ⟨_, _, _, ⟨_, _, h⟩, _⟩; cases h
    · rw [if_pos rfl]; intro _ _ _ h; cases h
  · rw [u]; exact ⟨le_rfl, le_rfl⟩
def names : Player fns caps (Model.Output row (fns.world caps)) := fun _ => .ask (.inr (.name desc)) fun _ => .ret out
theorem forged (hC : Carries) (hS : Same) (weak : Bool) :
    0 < forges (fun g : Tables fns caps => outside fns g.oracles) ⟨0, 0, 0, 0, 0, 0⟩ True weak names := by
  have hρ : row ∈ served := List.mem_append_left _ (.head _)
  rw [forges, (hC fns row hρ caps _ (fun g => outside_computes fns g.oracles) _ _ _ names).2.2.1 fun _ => rfl, BoundSessions.Model.chance,
    BoundSessions.Model.game, chance_on]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  refine lazy_pos _ zeros (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with p | y | r
    · exact ((face fns caps).ν _).support_nonempty.some_mem
    · exact PMF.mem_support_uniformOfFintype (α := B (coding fns caps).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  convert value_mem zeros _
  symm
  simp only [play, value_bind, read_text]
  unfold names
  rw [name_once, read_text]
  simp only [BoundSessions.Model.answer, BoundSessions.Model.setup, value_bind, value_each, value_pure]
  rw [if_pos ⟨trivial, Forges.names.1, Forges.names.2, fun j hj => by
    obtain rfl : j = (0 : Fin 2) := by revert j; decide
    rw [value_ite, if_pos hj]; rfl⟩]
  exact judge hS weak _ rfl rfl rfl
theorem wins (hC : Carries) (hS : Same) : Wins :=
  ⟨fns, row, List.mem_append_left _ (.head _), caps, fun g => outside fns g.oracles, fun g => outside_computes fns g.oracles,
    ⟨{1}, rfl⟩, (0 : Fin 2), ⟨0, 0, 0, 0, 0, 0⟩, premises fns caps _ _ _ (by decide) (Finset.Subset.refl _)
      (by show (List.finRange 2).find? (· ∉ ({1} : Finset (Fin 2))) = some 0; decide) (fun _ _ _ _ _ _ => rfl) (by simp [caps]) (by simp [caps]),
    by constructor <;> simp [caps], ⟨le_rfl, fun _ _ _ _ => by simp [fns]⟩, names,
    fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, forged hC hS⟩
end Rime.Tie.Gated.Witness
