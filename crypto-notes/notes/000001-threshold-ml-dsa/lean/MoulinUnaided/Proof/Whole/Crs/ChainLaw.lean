import Moulin.Proof.Majority.Roster.LoneChainLaw
import MoulinUnaided.Proof.Whole.Crs.ChainSteps
open Common
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open Common (avg ofCoins Two Tab lazy lazyT lazyT_map)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab avg_map avg_bind' val_ret val_pure val_draw val_ask val_bind val_map val_sample)
open MoulinUnaided.Whole.LatticeCommit (ComKey ComKeys Value Bits Pledge Reply entry piece comKeys)
open MoulinUnaided.Whole.SeedLayer (keyOf cellsOf place lower Taking)
open MoulinUnaided.Whole.KeyStore (Source Ring Covered Store upTo)
open Moulin.Engine.Maj.Com (oneReal oneLoose)
open MoulinUnaided.Whole.SeedLayer (start)
open Moulin.Engine.Maj.Com (avg_under val_right val_below)
open MoulinUnaided.Whole.KeyStore.Chain (val_embed upd_ne pure_both join join_none tab_left tab_right avg_congr)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α β σ τ Q Z Z' : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

variable {D : Finset (Fin 256)} (K : Taking F α) (ρ : Moulin.Engine.Rules G) (k : Supply D G)
def spread (z : Base K × Written × Blocks) : Under D K × Tab (Cell2 G) × Tab K.V :=
  ((z.1.1, z.1.2.1.1, some k, z.2.1), KeyStore.Chain.join (V := fun _ => Moulin.Engine.Val G) (V' := fun _ => Block) z.1.2.2 z.2.2, z.1.2.1.2)
attribute [local irreducible] Engine.Shared.answer layer
theorem read_eq (N : ℕ) (s : Option Moulin.Engine.Piece) (z : Base K × Written × Blocks) (g : Block → Tab (Cell2 G) × Tab K.V → ℝ≥0∞) :
    val (ground K) g (readG K s z.2.1) (spread K k z).2 = avg ((keeper (fun _ => False) N k).read s z.2) fun r =>
      g r.1 (spread K k (z.1, z.2.1, r.2.2)).2 := by
  simp only [readG, keeper]
  cases z.2.1.1 s with
  | some b => exact pure_both rfl
  | none =>
    refine (val_below (R := Cell2 G) (tabO G) K.ν _ _ (Sum.inr s) g).trans (Eq.trans ?_ (avg_map ..).symm)
    exact tab_right (V := fun _ => Moulin.Engine.Val G) (V' := fun _ => Block) _ _ _ _ s fun r => g r.1 (r.2, z.1.2.1.2)
theorem read_keeps {anew N s z r} (h : r ∈ ((keeper anew N k).read s z).support) :
    r.2.1 = z.1 ∧ ∀ b, z.1.1 s = some b → r.1 = b := by
  simp only [keeper] at h
  cases e : z.1.1 s with
  | some b => rw [e] at h; cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨rfl, fun _ h => Option.some.inj h⟩
  | none => rw [e] at h; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact ⟨rfl, nofun⟩
theorem step_eq (s y) (z : Base K × Written × Blocks) (g : y.Reply × Under D K × Tab (Cell2 G) × Tab K.V → ℝ≥0∞) :
    val (ground K) (fun r t => g (r.1, r.2, t)) (stepT D K ρ s y (spread K k z).1) (spread K k z).2 =
      avg (moved K ρ s y z.1) fun r => g (r.1, spread K k (r.2, z.2)) := by
  rw [stepT, val_map, moved, avg_map, Moulin.Engine.Toss.lawU_upper, avg_map]
  exact val_right ..
theorem text_step (N : ℕ) (x : Tell F (ComKeys G) Unit) (z : Base K × Written × Blocks) (g) :
    avg (Moulin.Engine.Maj.Com.under (ground K) (textT D K ρ N) x (spread K k z)) g =
      avg (host K ρ (keeper (fun _ => False) N k) x z) fun r => g (r.1, spread K k r.2) := by
  refine (avg_under ..).trans ?_
  have read (s : Option Moulin.Engine.Piece) {γ : Type} (f : Block → γ) (g : γ × Under D K × Tab (Cell2 G) × Tab K.V → ℝ≥0∞) :
      val (ground K) (fun r t => g (r.1, r.2, t)) ((fun y => (f y, (spread K k z).1)) <$> readG K s z.2.1) (spread K k z).2 =
        avg (((keeper (fun _ => False) N k).read s z.2).map fun r => (f r.1, z.1, r.2)) fun r => g (r.1, spread K k r.2) := by
    rw [val_map, read_eq K k N, avg_map]
    exact avg_congr fun r hr => by simp only [spread, (read_keeps k hr).1]
  rcases x with y | ⟨j, a, b | ⟨s, n⟩⟩ | p | ⟨e, d, v⟩ | ⟨d, l⟩ | s | (b | ⟨s, n⟩) | m
  · rw [textT, host, avg_map]
    exact step_eq ..
  · rw [textT, val_bind, host, avg_bind']
    refine (read_eq K k N none z _).trans (avg_congr fun c hc => ?_)
    rw [avg_map, ← show (z.2.1, c.2.2) = c.2 from Prod.ext (read_keeps k hc).1.symm rfl]
    exact step_eq K ρ k _ (.start j a) (z.1, z.2.1, c.2.2) g
  · rw [textT, val_bind, host, avg_bind']
    refine (read_eq K k N none z _).trans (avg_congr fun c hc => ?_)
    rw [val_bind, avg_bind', ← show (z.2.1, c.2.2) = c.2 from Prod.ext (read_keeps k hc).1.symm rfl]
    refine (read_eq K k N _ (z.1, z.2.1, c.2.2) _).trans (avg_congr fun b hb => ?_)
    rw [avg_map, ← show (z.2.1, b.2.2) = b.2 from Prod.ext (read_keeps k hb).1.symm rfl]
    exact step_eq K ρ k _ (.start j a) (z.1, z.2.1, b.2.2) g
  · rw [textT, val_map, host, avg_map]
    exact (val_below _ _ _ _ (Sum.inl p) _).trans (tab_left ..)
  · exact pure_both rfl
  · exact pure_both rfl
  · exact read s id g
  · exact read none (fun y => (y.keys b, y.keys b)) g
  · exact read (some s) (fun y => (y.keys false, y.keys false)) g
  · simp only [textT, spread, host, keeper, if_false, PMF.pure_bind]
    by_cases q : m.Keys <;> by_cases l : m.n < N <;> simp only [q, l, and_self, and_true, and_false, if_true, if_false, avg_map]
    · rw [val_map, val_sample]
    all_goals rw [val_pure, avg_pure]
theorem laws : Laws := fun G F α D name gate K ρ A N μ k => by
  unfold atStore kept played worth
  refine congrArg (start K) (funext fun i => funext fun w => funext fun T => ?_)
  have e := val_embed (spread K k) (text_step K ρ k N) (fun z => endT D K z.1)
    ((A i).serve (layer (X := Unit) D name gate ρ.nb μ) .empty) ((⟨[], [], [], []⟩, (w, T), fun _ => none), k.first, fun _ => none)
  simp only [spread, join_none] at e
  refine e.trans (congrArg (val _ · _ _) (funext fun a => funext fun z => ?_))
  exact (val_map ..).trans ((val_right ..).trans (KeyStore.Chain.pay_eq K a.1 z.1.2.1 z.2.1.2))
theorem moved_did {s y} {b : Base K} {r} (h : r ∈ (moved K ρ s y b).support) : Did ρ y b.1 (r.1, r.2.1) := by
  obtain ⟨a, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨_, _, _, _, a.2, h'⟩
theorem hosting : Hosting := fun G F α D K ρ anew n N k hn => by
  have mom {m : Lead G} {t : Base K × Written × Blocks} {r} (hr : r ∈ (host K ρ (keeper anew N k) (.lead m) t).support) :
      r.2.1 = t.1 ∧ r.2.2.1 ∈ (if m.Keys ∧ m.n < N then k.write { m with y := r.1 } t.2.1 else .pure t.2.1).support := by
    rw [host] at hr
    split_ifs at hr with q
    · obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      obtain ⟨y, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      obtain ⟨T, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      exact ⟨rfl, by simpa only [q, true_and] using h'⟩
    · cases (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨rfl, by rw [if_neg fun z => q z.1]; exact (PMF.mem_support_pure_iff _ _).2 rfl⟩
  have go {j a s} {t : Base K × Written × Blocks} {r} (hr : r ∈ (host K ρ (keeper anew N k) (.start j a s) t).support) :
      Did (F := lower F (ComKeys G) Unit) ρ (.start j a) t.1.1 (r.1, r.2.1.1) ∧ r.2.2.1 = t.2.1 := by
    rcases s with _ | _ <;> obtain ⟨c, hc, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    · obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨moved_did K ρ h, (read_keeps k hc).1⟩
    · obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨moved_did K ρ h, (read_keeps k hb).1.trans (read_keeps k hc).1⟩
  refine ⟨fun y t r hr => ?_, fun _ _ _ _ _ hr => (go hr).1, fun x t hx hs r hr w => ?_, fun x t hx r hr => ?_,
    fun s t P hs r hr j hj => ?_, fun m t r hr => ?_, fun m t q hm r hr hf => ?_⟩
  · obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact moved_did K ρ h
  · rcases x with y | ⟨j, a, s⟩ | p | ⟨e, d, v⟩ | ⟨d, l⟩ | s | (b | ⟨s, n⟩) | m
    · exact absurd rfl (hx y)
    · exact absurd rfl (hs j a s)
    rotate_right
    · rw [(mom hr).1]; exact ⟨w, .refl _⟩
    any_goals first
      | (obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨w, .refl _⟩)
      | (cases (PMF.mem_support_pure_iff _ _).1 hr; first | exact ⟨w, .refl _⟩ | exact w.fix ..)
  · rcases x with y | ⟨j, a, s⟩ | p | ⟨e, d, v⟩ | ⟨d, l⟩ | s | (b | ⟨s, n⟩) | m
    rotate_right
    · have h := (mom hr).2
      rwa [if_neg fun z => hx m rfl z.1, PMF.mem_support_pure_iff] at h
    rotate_left
    · exact (go hr).2
    any_goals first
      | (obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; first | rfl | exact (read_keeps k h).1)
      | (cases (PMF.mem_support_pure_iff _ _).1 hr; rfl)
  · obtain ⟨b, hb, h⟩ := hs
    rcases s with _ | _ <;> obtain ⟨_, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr <;>
      exact ((read_keeps k h').2 b hb).symm ▸ (h j hj).1
  · have h := (mom hr).2
    split_ifs at h
    · obtain ⟨b, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      rw [← e]
      dsimp only
      refine ⟨KeyStore.Chain.upd_ne (Option.some_ne_none _).symm _ _, fun hf => ?_⟩
      obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 hf
      refine ⟨h1, fun s b' hs => (Function.update_of_ne ?_ _ _).trans hs⟩
      rintro rfl
      rw [hs] at h2; cases h2
    · rw [(PMF.mem_support_pure_iff _ _).1 h]
      exact ⟨rfl, fun h => ⟨h, fun _ _ h => h⟩⟩
  · have h := (mom hr).2
    rw [if_pos ⟨q, hm.trans_le hn⟩] at h
    obtain ⟨b, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    exact ⟨b, by rw [← e]; exact Function.update_self ..⟩
end MoulinUnaided.Whole.CrsLayer.Chain
