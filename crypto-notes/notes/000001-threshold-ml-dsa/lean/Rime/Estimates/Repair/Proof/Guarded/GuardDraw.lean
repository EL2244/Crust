import Rime.Estimates.Proof.Guarded.GuardDraw
import Rime.Estimates.Proof.Recorded.Base
import Rime.Estimates.Repair.Proof.Guarded.Plan
import Rime.Proof.Tools.PrimLaw
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
open Classical Function Shared.Games Common Rime.Tool
open scoped ENNReal
variable {G : Setting} {T : Signer G} (w : Watch T) (C' : PieceSet G)
abbrev Table (T : Signer G) := (z : Dealt.Ora T) → z.Ans
export Rime.Estimates.Strict (use_countable)
theorem ora_countable (h : ∀ x, Countable (T.A x)) : ∀ z : Dealt.Ora T, Countable z.Ans
  | .s x => h x | .f _ => inferInstance | .own _ u => use_countable u | .pair _ _ u => use_countable u
def asks (g : Table T) (i : Party G) (k : Party G → Key) : Asks T := fun x => Hop.eval g (Dealt.serves i k x)
theorem noDraw_serves (i : Party G) (k : Party G → Key) (x : Ask G T.P) : NoDraw (Dealt.serves i k x) := by
  cases x with
  | pair j u => rw [Dealt.serves]; split <;> [exact noDraw_call _; trivial]
  | _ => exact noDraw_call _
theorem fixed_serves {α : Type} (g : Table T) (i k) (p : Prog (Ask G T.P) (Ask.Reply T.A) α) :
    fixed g (p.via (Dealt.serves i k)) = fixed (asks g i k) p := Recorded.fixed_via (noDraw_serves i k) p
theorem avg_answer (g : Table T) (x : Dealt.Call T) (s : State w) (Φ : Option (Party G × Fire T) → ℝ≥0∞) :
    avg (fixed g (w.answer C' x s)) (fun r => Φ r.2.fire) = Φ s.fire ∨ ¬ x.isOra ∧ ∃ (i : Party G) (τ : Asks T), ∃ γ a room y l m,
      avg (fixed g (w.answer C' x s)) (fun r => Φ r.2.fire) =
        avg (fixed τ (w.step γ a room y l m)) fun r => Φ (s.fire.or (r.2.2.map (i, ·))) := by
  have still {β : Type} (p : Prog _ (Dealt.Ora.Ans (T := T)) (β × Dealt.State T)) :
      avg (fixed g ((fun r => (r.1, { s with s := r.2 })) <$> p)) (fun r : β × State w => Φ r.2.fire) = Φ s.fire := by
    rw [fixed_map, avg_map]; exact avg_const _ (Φ s.fire)
  cases x with
  | request i l free y =>
    rw [Watch.answer]; split
    · exact .inr ⟨nofun, i, _, _, _, _, _, _, _, by rw [fixed_map, avg_map, fixed_serves]; rfl⟩
    · exact .inl (avg_pure ..)
  | _ => exact .inl (still _)
def drew (f : Option (Party G × Fire T)) : ℝ≥0∞ := indB (decide (∃ y ∈ f, y.2 = .draw))
theorem val_draws {α : Type} {ε : ℝ} (h : w.Seldom ε) (g : Table T) (p : Prog (Dealt.Call T) Dealt.Call.Reply α) :
    ∀ (N : ℕ) s, Law.Calls (!·.isOra) p N →
      val (fun x s => fixed g (w.answer C' x s)) (fun _ s => drew s.fire) p s ≤ drew s.fire + N * .ofReal ε := by
  induction p with
  | ret a => exact fun N s _ => (val_ret ..).trans_le le_self_add
  | draw q k ih => exact fun N s c => (val_draw ..).trans_le ((avg_le_avg fun b hb => ih b N s (c b hb)).trans (avg_const ..).le)
  | ask x k ih =>
    intro N s c
    refine (val_ask ..).trans_le ((avg_le_avg fun r _ => ih r.1 _ r.2 (c.2 r.1)).trans ?_)
    rw [Hyb.avg_add, avg_const]
    rcases avg_answer w C' g x s drew with e | ⟨o, i, τ, γ, a, room, y, l, m, e⟩ <;> rw [e]
    · gcongr; exact Nat.sub_le ..
    · have one : (!x.isOra).toNat = 1 := by simp [o]
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := c.1; simp only [one] at this; omega⟩
      simp only [one, Nat.add_sub_cancel, Nat.cast_succ, add_mul, one_mul]
      rw [add_comm (_ * _), ← add_assoc]
      refine add_le_add_left ?_ _
      refine (avg_le_avg (F' := fun r => drew s.fire + Set.indicator {r | r.2.2 = some .draw} 1 r) fun r _ => ?_).trans ?_
      · rcases s.fire with _ | f
        · rcases e' : r.2.2 with _ | f <;> simp [drew, indB, Set.indicator, e']
        · exact le_self_add
      · rw [Hyb.avg_add, avg_const]
        refine add_le_add_right (le_trans (le_of_eq ?_) (h τ γ a room y l m)) _
        rw [PMF.toOuterMeasure_apply]
        exact tsum_congr fun r => by by_cases c : r.2.2 = some .draw <;> simp [Set.indicator, c]
theorem avg_first (g : Table T) (Φ : Dealt.Input G × State w → ℝ≥0∞) : avg (fixed g w.first) Φ =
    avg (unif Key) fun rho => avg (unif Mat) fun A => avg (unif (Party G → Key)) fun ks => Φ ((rho, A, fun i => (G.W.identity.gen (ks i)).1),
      ⟨⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩, fun _ => w.empty, none⟩) := by
  simp only [Watch.first, bind, Prog.bind, sample, fixed, Hyb.avg_bind', pure, avg_pure]
export Rime.Estimates.Strict (fixed_play fixed_ind)
theorem draws : Draws := fun G T w C' B N ε hc h0 h n => by
  have := ora_countable hc
  have k := lazy_le Dealt.Ora.law (play w.first (w.answer C') (fun _ s => pure (decide (∃ y ∈ s.fire, y.2 = .draw))) B)
    (pure false) (pure false) 0 (N * .ofReal ε) fun g => by
      rw [fixed_play, avg_first]
      refine le_add_left ((Hyb.avg_mono _ fun _ => (Hyb.avg_mono _ fun _ => (Hyb.avg_mono _ fun _ => ?_).trans
        (avg_const ..).le).trans (avg_const ..).le).trans (avg_const ..).le)
      simp only [fixed_ind]
      exact (val_draws w C' h g _ N _ (n _)).trans_eq (by simp [drew, indB])
  rw [Watch.game, chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (k.trans_eq ?_)
  simp [lazy_pure, ENNReal.ofReal_mul]
theorem kinds (B : Player T) : (w.game C' fun _ => True).chance B ≤ (w.game C' (· = .draw)).chance B +
    (w.game C' fun f => ∃ l, f = .points l).chance B := by
  have s (E E₁ E₂ : Fire T → Prop) (h : ∀ f, E f → E₁ f ∨ E₂ f) :
      (w.game C' E).chance B ≤ (w.game C' E₁).chance B + (w.game C' E₂).chance B :=
    splits _ _ _ _ (w.game C' E) B _ (fun _ s => pure s.fire) (fun f => decide (∃ y ∈ f, E y.2)) (fun f => decide (∃ y ∈ f, E₁ y.2))
      (fun f => decide (∃ y ∈ f, E₂ y.2)) fun f hf => by
        obtain ⟨y, hy, e⟩ := of_decide_eq_true hf
        exact (h _ e).imp (fun e => decide_eq_true ⟨y, hy, e⟩) fun e => decide_eq_true ⟨y, hy, e⟩
  exact s _ _ _ fun f _ => by cases f <;> simp
end Rime.Estimates.Repair.Strict
