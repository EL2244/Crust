import MoulinUnaided.Proof.Shared.RarePlan
import MoulinUnaided.Proof.Whole.Crs.CoinLoose
open _root_.Common Moulin.Base Moulin.Engine MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg)
open Common.Hop (val)
open Common.Hop (leaves_bind leaves_map leaves_true)
open Shared.Gauss.Tool.Hyb (avg_const avg_add avg_mono avg_map avg_bind' val_pure val_draw val_bind val_bind' val_sample val_le_one)
open MoulinUnaided.Whole.LatticeCommit (Reply gap)
open Moulin.Engine.Maj.Com (one_two val_le_add)
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer.Land (within_each pledges_eq start_le)
variable {G : Setup} {F : Face G} {α τ : Type} {D : Finset (Fin 256)} {name : Digest G → Piece} {gate : ℕ → ℕ} {nb : ℕ}
  {μ ν : Drawing}

theorem within (k : Supply D G) (x) (a b s n two four) :
    Maj.Com.Within (.ofReal (gap (keyAt k x))) (pledges a b s n two four) (loosely k x a b s n two four) := by
  unfold loosely
  split_ifs with h
  swap
  · exact fun _ _ => le_self_add
  have sum : ∑ e : Fin 4, (if e = 3 then ENNReal.ofReal (gap four) else 0) = .ofReal (gap four) := by simp
  rw [pledges_eq, ← h, ← sum]
  refine within_each fun e g hg => ?_
  split_ifs
  exacts [(one_two four).1 g hg, le_self_add]
theorem opens_made (c : ℕ) (u : Book G (Slot G)) : Leaves (·.2.notes.made = u.notes.made) (opens (F := F) (D := D) c u) := by
  refine leaves_bind (leaves_true _) fun s _ => ?_
  split
  · dsimp only
    repeat' split
    all_goals first
      | rfl
      | exact leaves_map _ fun _ => rfl
      | exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl
  · rfl
theorem layer_other (x : Act (upper F)) (hx : ∀ j t, x ≠ .move (.start j t)) (u : Book G (Slot G)) :
    layer D name gate nb μ x u = layer D name gate nb ν x u ∧
      Leaves (·.2.notes.made = u.notes.made) (layer D name gate nb ν x u) := by
  rcases x with ((y | s) | ⟨j, t⟩ | c | ⟨e, d⟩ | ⟨c, v⟩ | ⟨c, r, held, off⟩ | _) | p
  any_goals first | exact absurd rfl (hx _ _) | exact ⟨rfl, rfl⟩ | exact ⟨rfl, leaves_map _ fun _ => rfl⟩
  · refine ⟨rfl, leaves_bind (leaves_true _) fun s _ => ?_⟩
    split
    · split
      · exact leaves_bind (leaves_true _) fun y _ => show Notes.made (Book.notes (ite _ _ _)) = _ by split <;> rfl
      · rfl
    · rfl
  have go (u' : Book G (Slot G)) (e : u'.notes.made = u.notes.made) :
      Leaves (·.2.notes.made = u.notes.made) (tell (F := F) (D := D) (Tell.move (.reply c r held off)) >>= fun y : Seen G =>
      (fun z => (((y, z.1), z.2) : (Seen G × List ℕ) × Book G (Slot G))) <$> opens c u') :=
    leaves_bind (leaves_true _) fun _ _ => leaves_bind (opens_made c u') fun _ h => h.trans e
  refine ⟨rfl, leaves_bind (leaves_true _) fun s _ => ?_⟩
  repeat' split
  all_goals first
    | exact leaves_map _ fun _ => rfl
    | exact go _ rfl
    | exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => go _ rfl
theorem close {c : ℝ≥0∞} (hc : ∀ a b s n two four, Maj.Com.Within c (μ a b s n two four) (ν a b s n two four))
    (h : (x : Call F D) → τ → PMF (x.Reply × τ)) {fin : α × Book G (Slot G) → τ → ℝ≥0∞}
    (hf : ∀ a t, fin a t ≤ 1) (B : Prog (Act (upper F)) Reply α) (u : Book G (Slot G)) (t : τ) :
    val h fin (B.serve (layer D name gate nb μ) u) t ≤
      val h fin (B.serve (layer D name gate nb ν) u) t + (nb - u.notes.made.length : ℕ) * c := by
  induction B generalizing u t with
  | ret a => exact le_self_add
  | draw p f ih =>
    refine (val_draw h _ p _ t).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (val_draw h _ p _ t).symm))
    rw [← avg_const p (_ * c), ← avg_add]
    exact avg_mono _ fun b => ih b u t
  | ask x f ih =>
    refine (val_bind' h _ (layer D name gate nb μ x u) _ t).trans_le
      (le_of_le_of_eq ?_ (congrArg (· + _) (val_bind' h _ (layer D name gate nb ν x u) _ t).symm))
    by_cases hx : ∀ j t, x ≠ .move (.start j t)
    · rw [(layer_other x hx u).1]
      exact val_le_add h (layer_other (μ := μ) x hx u).2 (fun r t hr => (ih r.1 r.2 t).trans_eq (by rw [hr])) t
    obtain ⟨j, a, rfl⟩ : ∃ j t, x = .move (.start j t) := by simpa using hx
    simp only [layer]
    by_cases h0 : j ∈ G.C ∨ nb ≤ u.notes.made.length ∨ ((honest a.old).head? = some j ∧ a.to.isSome) ∧ G.R ≤ u.leads
    · simp only [if_pos h0, val_pure]; exact ih _ u t
    simp only [if_neg h0]
    rcases u.source D gate a with _ | s
    · simp only [val_pure]; exact ih _ u t
    simp only [val_bind]
    refine val_le_add h (leaves_true _) (fun s t _ => val_le_add h (leaves_true _) (fun y t _ => ?_) t) t
    cases y with
    | none => simp only [val_pure]; exact ih _ u t
    | some y =>
      simp only [val_bind, val_sample, val_pure]
      refine val_le_add h (leaves_true _) (fun two t _ => val_le_add h (leaves_true _) (fun four t _ => ?_) t) t
      refine (avg_mono _ fun o => ih _ _ t).trans ?_
      simp only [List.length_cons]
      have hn : u.notes.made.length < nb := not_le.1 fun e => h0 (.inr (.inl e))
      rw [avg_add, avg_const, show nb - u.notes.made.length = nb - (u.notes.made.length + 1) + 1 by omega, Nat.cast_succ, add_mul,
        one_mul, add_comm _ c, ← add_assoc]
      exact add_le_add (hc _ _ _ _ _ _ _ fun _ => val_le_one _ _ hf _ _) le_rfl
theorem mean_deals (μ : M (Store D G)) (f : Store D G → ℝ≥0∞) : avg (deals μ) (fun y => f y.1.1) = mean (distM 0 μ) f := by
  simp only [deals, avg_bind', avg_map, avg_const]
  rfl
theorem lifted_gap (x : Fin 256) : mean (distM 0 (lifted (G := G) D x)) (fun s => .ofReal (gap (s.fixed.1 x))) ≤ 1 / 2 ^ 257 := by
  rw [lifted, lawM_bind, Moulin.Base.mean_bind]
  refine (Moulin.Base.mean_mono _ fun y _ => ?_).trans hiding_holds
  rw [swapped, lawM_map, Moulin.Base.mean_map]
  simp only [Function.update_self, Moulin.Base.mean_const, le_refl]
theorem loosens : Loosens :=
  ⟨fun _ _ _ _ _ _ K _ k _ _ _ x => start_le K fun _ _ _ => close (within k x) _ (fun _ _ => by split_ifs <;> simp) _ .empty _,
    fun _ _ x => (mean_deals _ fun s => .ofReal (gap (s.fixed.1 x))).trans_le (lifted_gap x)⟩
end MoulinUnaided.Whole.CrsLayer.Fourth
