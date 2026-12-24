import Twins.LogJudge
import Twins.ToyBindingsRuns
/-! The judge does not win by refusing; a closed instance. -/
open Classical
noncomputable section
namespace LazyTwins
namespace Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D : L T} {α : Type}
theorem run_logged {P : P T α} {a} (h : run (get D) P = some a) : run (get D) (logged P D) = some (a, D) := by
  induction P with
  | ret a => cases h; rfl
  | fail => cases h
  | call c j ih =>
    obtain ⟨v, g, y⟩ := Option.bind_eq_some_iff.1 h
    simpa [logged, g] using ih v y
theorem judge_total {ev} (h : Free ev D) {n u} (x : S.UnfBoth b D u) :
    run (get D) (S.judge n u D) = some none ∨ run (get D) (S.judge n u D) = some (some D) := by
  induction n generalizing u with
  | zero => exact .inl rfl
  | succ n ih =>
    obtain ⟨f, c⟩ := x
    obtain ⟨y, y1, y2, -⟩ := f.valid
    simp only [judge, f.tab]
    rw [if_pos ⟨y, y1, y2⟩, run_bind, run_logged (a := ()) (each_pairs.2 fun q m =>
      let ⟨v, e, o, _⟩ := f.gates q m; ⟨v, h.get_mono (older_suffix _ _) _ _ e, o⟩), Option.bind_some,
      if_pos (run_mono (h.get_mono (older_suffix _ _)) f.app)]
    generalize (S.frame _ _).kids = l at c
    induction l with
    | nil => exact .inr rfl
    | cons a l il =>
      obtain ⟨c1, c2⟩ := List.forall_mem_cons.1 c
      rcases ih c1 with e | e <;> simp only [all, run_bind, e, Option.bind_some]
      exacts [.inl rfl, il c2]
/-- off the events the judge passes exactly the checked objects that unfold -/
theorem judge_iff (H : S.SoundBoth b) (hc : ∀ i, b.com i) (k : S.Keys D) (h : Free (S.EvBoth b) D) {u o} (a : S.Semi D u o) :
    run (get D) (S.judge D.length u D) = some (some D) ↔ S.UnfBoth b D u := by
  obtain ⟨c, ac⟩ := ver_at k h List.suffix_rfl a.1 (H.an _).1
  obtain ⟨-, -, -, v, -, -, -, m, -⟩ := ac.ch k
  have j := (judge_ok H hc k h a ac (older_cons (h.get m)).length_le).2
  exact ⟨fun e => (j _ e).2, fun x => (judge_total h x).resolve_left fun e => nomatch (j _ e).1⟩
end Sys
namespace BindingToy
open Sys
variable {K : Type} [Fintype K] [Inhabited K]
theorem closed_trial {A : P (T K) (Node (T K))} {q Q : ℕ} (hq : Len A q) (hQ : Q = q + 9) :
    ex (fun r _ => if r = some none then 1 else 0) ((S fun _ => True).trial A []) [] ≤ Q * (3 * Q + 5) / Fintype.card K :=
  (judge_bound (D0 := []) sound (fun _ => trivial) rare two keys trivial adds8 hq (by simp [size, hQ])).trans (kap_le Q)
end BindingToy
end LazyTwins
