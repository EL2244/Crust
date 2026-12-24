import Common.Hops.Proof.On
import Common.Hops.Proof.ToolsHold
import MoulinHelped.Sealed.Proof.Inner.Fill
import MoulinHelped.Sealed.Proof.Inner.NoDraws
import MoulinHelped.Threshold.Proof.Top
open Common Common.Hop Common.Threshold
noncomputable section
namespace MoulinHelped.Sessions
open Classical Function Moulin.Proof
open Shared.Games
variable {G : Setup} {α β : Type}

abbrev Pair' (G : Setup) := Party G × Party G
def Open (p : Pair' G) : Prop := p.1 ∈ G.corrupt ∨ p.2 ∈ G.corrupt
theorem serve_bind' {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (k : α → Prog Q R β) (s : σ) : (p >>= k).serve h s = p.serve h s >>= fun r => (k r.1).serve h r.2 := Law.serve_bind ..
theorem serve_nest {Q Q' Q'' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (h' : (y : Q') → τ → Prog Q'' R'' (R' y × τ)) (p : Prog Q R α) (s : σ) (t : τ) :
    (p.serve h s).serve h' t = (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (Law.nest h h') (s, t) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s t)
  | ask x k ih =>
    refine (Law.serve_bind ..).trans (Eq.trans (congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)) ?_)
    show _ = _ <$> ((_ <$> (h x s).serve h' t) >>= _)
    rw [bind_map_left, _root_.map_bind]; rfl
theorem pair_swap (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
theorem mem_opened {p : Pair' G} : p ∈ corruptPairs G ↔ p.1 ≤ p.2 ∧ Open p := by simp [corruptPairs, Open]
theorem pair_opened {i : Party G} (h : i ∈ G.corrupt) (j) : pairOf i j ∈ corruptPairs G :=
  mem_opened.2 ⟨min_le_max, by rcases le_total i j with u | u <;> simp [Open, pairOf, u, h]⟩
theorem lookup_keys (K : Pair' G → PairKey) {l : List (Pair' G)} {p} (h : p ∈ l) : (l.map fun p => (p, K p)).lookup p = some (K p) := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    by_cases c : p = q
    · simp [c]
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne c]; exact ih ((List.mem_cons.1 h).resolve_left c)
theorem via_call' {Z : Type} {W : Z → Type} (p : Prog Z W α) : (p.via fun x => call x) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
end MoulinHelped.Sessions
