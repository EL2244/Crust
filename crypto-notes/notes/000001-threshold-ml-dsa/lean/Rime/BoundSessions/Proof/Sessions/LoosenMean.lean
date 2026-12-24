import Rime.BoundSessions.Proof.Sessions.LoosenForm
open Common.Hop Rime.Recorded
noncomputable section
namespace Rime.BoundSessions.Loosen
open Classical Finset Shared.Games Common Rime.Tool
open Function (update update_eq_self)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

section
variable {Q α β τ : Type} {R : Q → Type} (h : (x : Q) → τ → PMF (R x × τ))
theorem mean_bind (p : Prog Q R β) (f : β → Prog Q R α) (t : τ) (F) :
    avg (lawWith h (p >>= f) t) F = avg (lawWith h p t) fun r => avg (lawWith h (f r.1) r.2) F :=
  (congrArg (avg · F) (lawWith_bind p f t)).trans (avg_bind ..)
theorem mean_pure (a : α) (t : τ) (F) : avg (lawWith h (pure a) t) F = F (a, t) := avg_pure ..
theorem mean_map (p : Prog Q R β) (f : β → α) (t : τ) (F) :
    avg (lawWith h (f <$> p) t) F = avg (lawWith h p t) fun r => F (f r.1, r.2) :=
  (mean_bind h p (fun b => pure (f b)) t F).trans (by simp only [mean_pure])
theorem fixed_serve {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (k : (x : Q) → τ → Prog Z V (R x × τ)) (p : Prog Q R α) (s : τ) :
    fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask x f ih => exact (fixed_bind g (k x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
end
variable (C' : PieceSet (Gs ρ W)) (g : (y : Y ρ W) → YAns ρ W y)
def low (y : Dealt.Call (Lower ρ W) ⊕ Cell ρ) (b : Lo ρ W) :
    PMF (Two Dealt.Call.Reply (fun z : Cell ρ => z.2.2.Ans) y × Lo ρ W) :=
  fixed g (Hop.under (fun z : Cell ρ => z.2.2.Ans) (Dealt.answer C') y b)
theorem fixed_second {α : Type} (p : Prog (Dealt.Ora (Lower ρ W)) Dealt.Ora.Ans α) :
    fixed g (second (V₀ := fun z : Cell ρ => z.2.2.Ans) p) = fixed (fun z => g (.inr z)) p :=
  fixed_via (g := g) (fun z => noDraw_call (Sum.inr z)) p
theorem low_below (x : Dealt.Call (Lower ρ W)) (b : Lo ρ W) :
    lawWith (low C' g) (below x) b = fixed (fun z => g (.inr z)) (Dealt.answer C' x b) :=
  (PMF.bind_pure _).trans (fixed_second g _)
theorem low_pairs (i k j u) (b : Lo ρ W) : lawWith (low C' g) (pairs i k j u) b = .pure (pairsAt g i k j u, b) := by
  unfold pairs pairsAt
  split_ifs
  · exact PMF.pure_bind ..
  · rfl
theorem low_tags (i k S c lab) (b : Lo ρ W) :
    lawWith (low C' g) (Masked.tags (pairs i k) i S c lab) b = .pure (tagsAt (asksUp g i k) i S c lab, b) := by
  refine Quantum.lawWith_each fun j => ?_
  simp only [tagsAt, Masked.tags, eval_each]
  split_ifs
  · unfold Masked.tag
    refine (lawWith_bind _ _ _).trans ?_
    rw [low_pairs, PMF.pure_bind, ← asks_tag g i k j _ rfl, eval_bind]
    split_ifs
    · rw [lawWith_map, low_pairs, PMF.pure_map, ← asks_tag g i k j _ rfl]; rfl
    · rw [lawWith_map, low_pairs, PMF.pure_map, ← asks_tag g i k j _ rfl]; rfl
    · rfl
  · rfl
theorem noDraw_serves (T : Signer (Gs ρ W)) (i k) (x : Ask (Gs ρ W) T.P) : NoDraw (Dealt.serves i k x) := by
  cases x with
  | pair j u => rw [Dealt.serves]; split <;> [exact noDraw_call _; trivial]
  | _ => exact noDraw_call _
def roomAt (log : List (Fin ρ.n × Note (Gs ρ W))) (γ : Group (Gs ρ W)) (free : Bool) : Room :=
  let r := room (G := Gs ρ W) (log.map (γ.gid, ·)) γ.gid; { r with offer := free && r.offer }
variable {g} {s : Dealt.State (Upper ρ W)} {γ : Group (Gs ρ W)} {i : Fin ρ.n} {E k}
theorem up_some (hγ : s.group = some γ) (hs : s.shares i = some (E, k)) (l free y F) :
    avg (fixed (pull g) (Dealt.answer C' (.request i l free y) s)) F =
      avg (fixed (asksUp g i k) (Masked.step γ ⟨i, s.ks i, E⟩ (roomAt s.log γ free) y (s.links (i, l))))
        fun r => F ((r.1, r.2.2), upper s i l r.2.1 r.2.2) := by
  simp only [Dealt.answer, hγ, hs]
  rw [fixed_map, avg_map, fixed_via (noDraw_serves _ i k)]
  refine congrArg _ (funext fun r => congrArg F (Prod.ext rfl ?_))
  simp only [upper, hγ]
theorem up_none (no : s.group = none ∨ s.shares i = none) (l free y F) :
    avg (fixed (pull g) (Dealt.answer C' (.request i l free y) s)) F = F ((none, []), s) := by
  rcases u : s.group with _ | γ <;> rcases v : s.shares i with _ | ⟨E, k⟩ <;> simp only [Dealt.answer, u, v]
  iterate 3 exact avg_pure ..
  simp [u, v] at no
theorem low_some (hγ : s.group = some γ) (hs : s.shares i = some (E, k)) (lk l st n free y F) :
    avg (lawWith (low C' g) (below (.request i (n, 0) free y)) (relink s lk)) F =
      avg (fixed (asksUp g i k) (Share.Masked.step γ ⟨i, s.ks i, E⟩ (roomAt s.log γ free) y (lk (i, n, 0))))
        fun r => F ((r.1, r.2.2), relink (upper s i l st r.2.2) (update lk (i, n, 0) r.2.1)) := by
  rw [low_below, fixed_like (τ' := asks g i k) (fun x hx => asks_same g i k x fun j u e => by subst e; exact hx) (untagged ..)]
  simp only [Dealt.answer, relink, hγ, hs]
  rw [fixed_map, avg_map, fixed_via (noDraw_serves _ i k)]
  rfl
theorem low_none (no : s.group = none ∨ s.shares i = none) (lk n free y F) :
    avg (lawWith (low C' g) (below (.request i n free y)) (relink s lk)) F = F ((none, []), relink s lk) := by
  rw [low_below]
  rcases u : s.group with _ | γ <;> rcases v : s.shares i with _ | ⟨E, k⟩ <;> simp only [Dealt.answer, relink, u, v]
  iterate 3 exact avg_pure ..
  simp [u, v] at no
theorem noting_self (t : State ρ W) (i l) : noting t i l (t.noted (i, l)) t.next = t := by simp [noting]
end Rime.BoundSessions.Loosen
