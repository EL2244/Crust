import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Layer.Prim.Law
import Moulin.Proof.Majority.Link.FullBase
import MoulinUnaided.Whole.Coins.Marking
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Common Shared.Gauss
open scoped ENNReal
open Shared.Gauss.Tool.Hyb (both tab val_draw val_bind val_map val_aside)
open Moulin.Engine.Maj.Full (Can)
variable {ι L Z β I Q τ α : Type} {V : Z → Type} {R : Q → Type}

theorem value_mem' (p : PMF β) (n : ℕ) : value p n ∈ p.support := by
  unfold value
  split
  · next h => exact h.choose_spec.1
  · exact p.support_nonempty.some_mem
theorem Marks.path {p : Prog (Empty ⊕ Z) (Two Nothing V) β} {p' : Keyed ι L V β} (hm : Marks p p') (ν : (z : Z) → PMF (V z))
    (h : (y : Draw ι L) → τ → PMF (ℕ × τ)) (t : τ × Tab V) :
    ∀ r ∈ (lawWith (both h ν) p' t).support, (r.1, r.2.2) ∈ (lazyT ν (raise p) t.2).support := by
  induction hm generalizing t with
  | ret b => exact fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact (PMF.mem_support_pure_iff _ _).2 rfl
  | @ask z k k' _ ih =>
    intro r hr
    obtain ⟨_, h1, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h1
    have := ih _ _ r hr
    show _ ∈ (lazyT ν (.ask z fun v => raise (k v)) t.2).support
    unfold tab at ho
    cases e : t.2 z with
    | some v =>
      rw [e] at ho
      cases (PMF.mem_support_pure_iff _ _).1 ho
      rw [lazyT_ask_some _ e]; exact this
    | none =>
      rw [e] at ho
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      rw [lazyT_ask_none _ e]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨v, hv, this⟩
  | fresh p _ ih =>
    intro r hr
    obtain ⟨c, hc, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨c, hc, ih c t r hr⟩
  | keyed p c l _ ih =>
    intro r hr
    obtain ⟨_, h1, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h1
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, value_mem' p o.1, ih _ (o.2, t.2) r hr⟩
  | cut p q f _ ih =>
    intro r hr
    obtain ⟨a, ha, h1⟩ := (PMF.mem_support_bind_iff _ _ _).1 (ih t r hr)
    obtain ⟨b, hb, h1⟩ := (PMF.mem_support_bind_iff _ _ _).1 h1
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨f a b, (PMF.mem_support_bind_iff _ _ _).2
      ⟨a, ha, (PMF.mem_support_map_iff _ _ _).2 ⟨b, hb, rfl⟩⟩, h1⟩
variable {Γ : Game I R α} (m : Marking ι L Γ) {Inv P : Γ.σ → Prop}
  (host : ∀ x s y, Inv s → Can Γ.ν (raise (Γ.host x s)) y → Inv y.2)
  (last : ∀ a s b, Inv s → P s → Can Γ.ν (raise (Γ.last a s)) b → b = true)
include host last
theorem Marking.runs (h : (y : Draw ι L) → τ → PMF (ℕ × τ)) (fin : Bool → τ × Tab Γ.V → ℝ≥0∞) (B : Prog Q R α) {s} (hs : Inv s) (t) :
    val (both h Γ.ν) fin (B.serve m.host s >>= fun r => (· || decide (P r.2)) <$> m.last r.1 r.2) t ≤
      val (both h Γ.ν) fin (B.serve m.host s >>= fun r => m.last r.1 r.2) t := by
  induction B generalizing s t with
  | ret a =>
    refine (val_map _ _ (m.last a s) _ t).trans_le (avg_le_avg fun b hb => le_of_eq ?_)
    by_cases hp : P s
    · rw [last a s b.1 hs hp ⟨_, _, (m.marks.2.2 a s).path _ _ _ b hb⟩]; rfl
    · simp only [hp, decide_false, Bool.or_false]
  | draw p k ih => exact (Tool.Hyb.val_draw ..).trans_le (le_of_le_of_eq (avg_le_avg fun b _ => ih b hs t) (Tool.Hyb.val_draw ..).symm)
  | ask x k ih =>
    refine (congrArg (val (both h Γ.ν) fin · t) (LawfulMonad.bind_assoc (m.host x s) _ _)).trans_le
      (le_of_le_of_eq ?_ (congrArg (val (both h Γ.ν) fin · t) (LawfulMonad.bind_assoc (m.host x s) _ _)).symm)
    refine (val_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun o ho => ?_) (val_bind ..).symm)
    exact ih _ (host x s _ hs ⟨_, _, (m.marks.2.1 x s).path _ _ _ o ho⟩) _
theorem Marking.adds (first : ∀ y, Can Γ.ν (raise (Γ.first ())) y → Inv y.2)
    (D : Game Unit (fun _ : Draw ι L => ℕ) Bool) (A : I → Prog Q R α) :
    D.chance (Layer.run { m.layer with last := fun a s => (· || decide (P s)) <$> m.last a s } A) ≤ D.chance (m.layer.run A) := by
  refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 ?_
  refine (valued _ _ _ _ D _).trans_le (le_of_le_of_eq (avg_le_avg fun y _ => ?_) (valued _ _ _ _ D _).symm)
  refine (val_aside ..).trans_le (le_of_le_of_eq ?_ (val_aside ..).symm)
  refine (val_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun r hr => ?_) (val_bind ..).symm)
  exact m.runs host last _ _ _ (first _ ⟨_, _, m.marks.1.path _ _ _ r hr⟩) _
end MoulinUnaided.Whole.Draws
