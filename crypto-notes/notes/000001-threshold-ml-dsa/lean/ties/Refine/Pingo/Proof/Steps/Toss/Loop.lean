import Refine.Pingo.Proof.Steps.Base
/-! # Loops that read one item a turn -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs loop_turn)
open ControlFlow
open Refine.Pingo.Signer (sizes kappaWidths)
variable {ζ β σ α : Type}

theorem map_reads (l : List ζ) (g : ζ → P β)
    (body : Span × wire.Reader × σ → Result (ControlFlow (Span × wire.Reader × σ) (core.result.Result α Abort × wire.Reader)))
    (I : σ → List β → Prop) (Q : α → List β → Prop) (n : Usize) (hn : n.val = l.length) {r : wire.Reader} {s : Bytes} (h : Left r s)
    (x : σ) (h0 : I x [])
    (hs : ∀ (i : Usize) it it' r' s' x (acc : List β) (hi : i.val < l.length), nextOf it = ok (some i, it') → acc.length = i.val →
      r'.b = r.b → Left r' s' → I x acc → Runs (body (it, r', x)) (g l[i.val] s').run fun y z => match z with
        | .ok v => ∃ r'' x', y = cont (it', r'', x') ∧ r''.b = r.b ∧ Left r'' v.2 ∧ I x' (acc ++ [v.1])
        | .error e => ∃ r'', y = .done (.Err e, r'') ∧ r''.b = r.b)
    (hd : ∀ it it' r' x (acc : List β), nextOf it = ok (none, it') → acc.length = l.length → I x acc →
      body (it, r', x) ⦃ y => ∃ a, y = .done (.Ok a, r') ∧ Q a acc ⦄) :
    Reading Q (loop body (⟨0#usize, n⟩, r, x)) r (l.mapM g) s := by
  have key : ∀ (l' : List ζ) (it : Span) r' s' x (acc : List β), it.end = n → l.drop it.start.val = l' → it.start.val ≤ l.length →
      acc.length = it.start.val → r'.b = r.b → Left r' s' → I x acc →
      Reading Q (loop body (it, r', x)) r (l'.mapM g >>= fun t => pure (acc ++ t)) s' := by
    intro l'
    induction l' with
    | nil =>
      intro it r' s' x acc h1 h2 h3 h4 h5 h6 h7
      have e5 : it.start.val = l.length := by have := congrArg List.length h2; simp at this; omega
      obtain ⟨⟨o, it'⟩, e, e1, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_neg (by omega)] at e1
      obtain ⟨rfl, -⟩ := e1
      rw [Reading, loop_turn, List.mapM_nil, pure_bind, List.append_nil, run_pure]
      refine Runs.step (spec_mono (hd it it' r' x acc e (by omega) h7) ?_)
      rintro _ ⟨y, rfl, hy⟩
      exact Runs.ok ⟨h5, hy, h6⟩
    | cons z l' ih =>
      intro it r' s' x acc h1 h2 h3 h4 h5 h6 h7
      have e5 : it.start.val < l.length := by have := congrArg List.length h2; simp at this; omega
      rw [List.drop_eq_getElem_cons e5] at h2
      obtain ⟨rfl, e6⟩ := List.cons.inj h2
      obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
      rw [h1, if_pos (by omega)] at e1
      obtain ⟨rfl, e1⟩ := e1
      rw [Reading, loop_turn, List.mapM_cons]
      simp only [bind_assoc, pure_bind]
      rw [run_bind]
      refine Runs.bind (hs _ it it' r' s' x acc e5 e h4 h5 h6 h7) ?_
      rintro y (a | ⟨t', m'⟩) - hy
      · obtain ⟨r'', rfl, hb⟩ := hy
        exact Runs.ok ⟨hb, rfl⟩
      · obtain ⟨r'', x', rfl, hb, hl, hi⟩ := hy
        rw [← e1] at e6
        have := ih it' r'' m' x' (acc ++ [t']) (e2.trans h1) e6 (by omega) (by simp; omega) hb hl hi
        simpa only [Reading, List.append_assoc, List.singleton_append] using this
  have := key l ⟨0#usize, n⟩ r s x [] rfl rfl (Nat.zero_le _) rfl rfl h h0
  simpa only [List.nil_append, bind_pure] using this

/-- Items of k bytes each take k bytes each. -/
theorem map_len (l : List ζ) (g : ζ → P β) (k : ℕ) (hg : ∀ z s a s', (g z s).run = some (.ok (a, s')) → s.length = s'.length + k) :
    ∀ s a s', (l.mapM g s).run = some (.ok (a, s')) → s.length = s'.length + k * l.length := by
  induction l with
  | nil => intro s a s' h; cases h; simp
  | cons z l ih =>
    intro s a s' h
    rw [List.mapM_cons, run_bind] at h
    rcases e : (g z s).run with _ | (x | v) <;> rw [e] at h
    · cases h
    · cases h
    · replace h : ((l.mapM g >>= fun t => pure (v.1 :: t) : P _) v.2).run = _ := h
      rw [run_bind] at h
      rcases e' : (l.mapM g v.2).run with _ | (x | w) <;> rw [e'] at h
      · cases h
      · cases h
      · cases h
        rw [hg z s v.1 v.2 e, ih _ w.1 w.2 e', List.length_cons]; ring
theorem element_len (s a s') (h : (element' s).run = some (.ok (a, s'))) : s.length = s'.length + 32 := by
  rw [element', run_bind, run_take] at h
  split at h
  · replace h : (orElse _ _ _).run = _ := h
    rw [run_orElse] at h
    rcases e : getF (s.take 32) with _ | y <;> rw [e] at h <;> cases h
    simp; omega
  · cases h

end Refine.Pingo
