import Refine.MoulinMajorityFull.Proof.LevelSplitDefs
import MoulinMajority.Proof.PostPlan
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
open scoped ENNReal
variable {G : Setup} {α β β' γ σ : Type}

theorem distOn_fmap {Q δ ε : Type} {R : Q → Type} (ans : (x : Q) → σ → PMF (R x × σ)) (f : δ → ε) :
    ∀ (p : Prog Q R δ) (s : σ), distOn ans (f <$> p) s = (distOn ans p s).map fun r => (f r.1, r.2) := by
  intro p
  induction p with
  | ret a => intro s; show PMF.pure (f a, s) = (PMF.pure (a, s)).map _; rw [PMF.pure_map]
  | draw q g ih =>
    intro s
    show q.bind (fun b => distOn ans (f <$> g b) s) = (q.bind fun b => distOn ans (g b) s).map _
    rw [PMF.map_bind]; exact congrArg _ (funext fun b => ih b s)
  | ask x g ih =>
    intro s
    show (ans x s).bind (fun r => distOn ans (f <$> g r.1) r.2) = ((ans x s).bind fun r => distOn ans (g r.1) r.2).map _
    rw [PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)

theorem meet_ret_map (k : Kit G) (z : β × List ℕ) (z' : β' × List ℕ) (hz : z.2 = z'.2) :
    ∀ (P : Prog (OnBytes.Play G) Play.Reply α) (l : OnBytes.Log G),
      (fun o : α × Option β × Bool => (o.1, o.2.1.map fun _ => z'.1, o.2.2)) <$> meet k P (.ret z) l =
        meet k P (.ret z') l := by
  intro P
  induction P with
  | ret a => intro l; rfl
  | draw p g ih => intro l; exact congrArg (Prog.draw p) (funext fun b => ih b l)
  | ask x g ih =>
    intro l
    rcases x with x | a
    · rcases x with w | x
      · exact congrArg (Prog.ask _) (funext fun r => ih r _)
      · rcases x with z0 | f | ⟨ρ', d⟩ | ⟨h', ct, y, i, j, lo, hi⟩ | ⟨j, d⟩ | ⟨c, cm, pr⟩ | c | ⟨c, o⟩ | ⟨y, n⟩ | ⟨c, o⟩
        · exact congrArg (Prog.ask _) (funext fun r => ih r _)
        · exact congrArg (Prog.ask _) (funext fun r => ih r _)
        · exact congrArg (Prog.ask _) (funext fun r => ih r _)
        · exact congrArg (Prog.ask _) (funext fun r => ih r _)
        · exact congrArg (Prog.ask _) (funext fun r => ih r _)
        · simp only [meet, links, hz]
          by_cases hc : Holds z'.2 (.reply c cm pr : ByteMove G)
          · simp only [hc, if_true]; exact ih none l
          · simp only [hc, if_false]; exact congrArg (Prog.ask _) (funext fun r => ih r _)
        · simp only [meet, links, hz]
          by_cases hc : Holds z'.2 (.abort c : ByteMove G)
          · simp only [hc, if_true]; exact ih none l
          · simp only [hc, if_false]; exact congrArg (Prog.ask _) (funext fun r => ih r _)
        · simp only [meet, links, hz]
          by_cases hc : Holds z'.2 (.sign c o : ByteMove G)
          · simp only [hc, if_true]; exact ih none l
          · simp only [hc, if_false]; exact congrArg (Prog.ask _) (funext fun r => ih r _)
        · exact congrArg (Prog.ask _) (funext fun r => ih r _)
        · exact congrArg (Prog.ask _) (funext fun r => ih r _)
    · exact ih none l

variable (k : Kit G) (h : (x : Call G) → σ → PMF (Approvals.Reply x × σ))
  (root : Prog (OnBytes.Play G) Play.Reply α)

theorem restG_le (last : α × Option β × Bool → σ → PMF Bool) (last' : α × Option β' × Bool → σ → PMF Bool)
    (z : β × List ℕ) (z' : β' × List ℕ) (hz : z.2 = z'.2)
    (hlast : ∀ a b t, last (a, some z.1, b) t true ≤ last' (a, some z'.1, b) t true)
    (hnone : ∀ a b t, last (a, none, b) t true ≤ last' (a, none, b) t true) :
    ∀ s, restG k h last root z s true ≤ restG k h last' root z' s true := by
  have hm : ∀ (P : Prog (OnBytes.Play G) Play.Reply α) l t,
      ((distOn h (meet k P (.ret z) l) t).bind fun r => last r.1 r.2) true ≤
        ((distOn h (meet k P (.ret z') l) t).bind fun r => last' r.1 r.2) true := by
    intro P l t
    rw [← meet_ret_map k z z rfl P l, ← meet_ret_map k z z' hz P l, distOn_fmap, distOn_fmap, PMF.bind_map, PMF.bind_map,
      PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
    rcases r with ⟨⟨a, (_ | y), b⟩, t'⟩
    · exact hnone a b t'
    · exact hlast a b t'
  rintro ⟨w, l, t⟩
  rcases w with _ | e | a
  · exact hm root l t
  · exact hm _ l t
  · exact hnone a false t

theorem restG_false (z : β × List ℕ) (s : Wait G α root × OnBytes.Log G × σ) :
    restG k h (fun _ _ => PMF.pure false) root z s true = 0 := by
  rcases s with ⟨w, l, t⟩
  rcases w with _ | e | a
  · show ((distOn h _ t).bind fun _ => PMF.pure false) true = 0
    rw [PMF.bind_const]; simp
  · show ((distOn h _ t).bind fun _ => PMF.pure false) true = 0
    rw [PMF.bind_const]; simp
  · show (PMF.pure false : PMF Bool) true = 0
    simp
theorem restG_zero (last : α × Option β × Bool → σ → PMF Bool) (z : β × List ℕ)
    (hlast : ∀ a b t, last (a, some z.1, b) t true = 0) (hnone : ∀ a b t, last (a, none, b) t true = 0) :
    ∀ s, restG k h last root z s true = 0 := fun s =>
  have p0 : (PMF.pure false : PMF Bool) true = 0 := by simp
  le_antisymm ((restG_le k h root last (fun _ _ => PMF.pure false) z z rfl (fun a b t => (hlast a b t).trans_le (p0 ▸ le_rfl))
    (fun a b t => (hnone a b t).trans_le (p0 ▸ le_rfl)) s).trans_eq (restG_false k h root z s)) zero_le
end Refine.MoulinMajorityFull.Level
