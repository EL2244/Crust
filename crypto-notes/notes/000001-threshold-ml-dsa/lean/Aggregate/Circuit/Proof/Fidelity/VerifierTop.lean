import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Circuit.Proof.Fidelity.VerifierAux
import Aggregate.Circuit.Proof.Fidelity.WalkRules
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R} {p : Top.Pins}

theorem t_scope {α} {q : T R α} {Φ} (h : SpecT X σ q Φ) : SpecT X σ (scopeT X.O q) Φ := by
  refine monoT (bindT (liftT spec_flush) fun _ => bindT h fun r =>
    bindT (liftT spec_flush) fun _ => pureT r) ?_
  rintro - m a m' ⟨_, _, ⟨-, rfl⟩, r, m₁, hr, _, _, ⟨-, rfl⟩, rfl, rfl⟩
  exact hr

theorem absorbAll_append (m : Mach K) (a b : List K) :
    m.absorbAll X (a ++ b) = (m.absorbAll X a).absorbAll X b := List.foldl_append

theorem t_absorbs (l : List (Lc R)) : SpecT X σ (seqT (absorb X.O) l) fun m _ m' =>
    (∀ a ∈ l, IsWord σ a) ∧ m' = m.absorbAll X (l.map (vk σ)) := by
  induction l with
  | nil => exact monoT (pureT _) fun _ _ _ _ h => ⟨by simp, h.2⟩
  | cons a l ih =>
    refine monoT (bindT (spec_absorb a) fun u => bindT ih fun r => pureT (u :: r)) ?_
    rintro - m _ _ ⟨_, _, ⟨h1, rfl⟩, _, _, ⟨h2, rfl⟩, -, rfl⟩
    exact ⟨by simpa using ⟨h1, h2⟩, rfl⟩

theorem vk_const (T : Tied X φ lb) (h1 : σ (stmt 0) = 1) {k : ℕ} (hk : k < 2 ^ 64) :
    vk σ (const X.O k) = word k := by rw [vk_eq (ev_const h1 k), T.word k hk]

theorem map_const (T : Tied X φ lb) (h1 : σ (stmt 0) = 1) {l : List ℕ} (hl : ∀ k ∈ l, k < 2 ^ 64) :
    (l.map (const X.O)).map (vk σ) = l.map word := by
  rw [List.map_map]; exact List.map_congr_left fun k hk => vk_const T h1 (hl k hk)

theorem vk_nil : vk σ ([] : Lc R) = 0 := vk_eq (by simp)

theorem t_start (lanes st : List (Lc R)) : SpecT X σ (start X.O p lanes st) fun m r m' =>
    let pre := p.vk.map (const X.O) ++ lanes ++ [const X.O (st.length + p.clearWords)] ++ st
    (∀ a ∈ pre ++ r.2.1 ++ r.1.root, IsWord σ a) ∧ r.1.pub = lanes ∧
    r.2.1.length = 16 * (p.clearWords / 16) ∧ r.2.2.length = p.saltWords ∧
    r.1.root.length = 7 * p.cap1 ∧ r.1.bind.tau.length = p.n ∧ r.1.bind.pJ.length = p.logWords ∧
    ∃ m₁, Draws X σ ((m.absorbAll X ((pre ++ r.2.1 ++ r.2.2).map (vk σ))).digests X p.cap1
      (r.1.root.map (vk σ))) (r.1.bind.tau ++ r.1.bind.pJ) m₁ ∧ Reads X σ m₁ [r.1.bind.value] m' := by
  refine monoT (bindT (t_scope (t_absorbs _)) fun _ => bindT (spec_readCalls _) fun cw =>
    bindT (spec_readKs _) fun sw => bindT (spec_readDigests _) fun root =>
    bindT (t_chals Transcript.steps _) fun tau => bindT (t_chals Transcript.steps _) fun pJ =>
    bindT (t_readE Transcript.steps) fun v => pureT _) ?_
  rintro - m _ _ ⟨_, _, ⟨h1, rfl⟩, cw, _, ⟨h2, h2', rfl⟩, sw, _, ⟨h3, -, rfl⟩, root, _, ⟨h4, h4', rfl⟩,
    tau, _, ⟨h5, d1⟩, pJ, m₁, ⟨h6, d2⟩, v, _, hv, rfl, rfl⟩
  refine ⟨fun a ha => ?_, rfl, h2, h3, h4, h5, h6, m₁, ?_, hv⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact (List.mem_append.1 ha).elim (h1 a) (h2' a)
    · exact h4' a ha
  · rw [List.map_append, List.map_append, absorbAll_append, absorbAll_append]
    exact d1.append d2

theorem ItemsAre.join {a b : Both R} {lo t} (h : ItemsAre σ p a lo t)
    (h' : ItemsAre σ p b (lo + a.length) t) : ItemsAre σ p (a ++ b) lo t := by
  intro i hi
  by_cases hl : i < a.length
  · rw [List.getD_append _ _ _ _ hl]; exact h i hl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hl)
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc]
    exact h' j (by simpa using hi)

theorem ItemsAre.congr {a : Both R} {lo t t'} (h : ItemsAre σ p a lo t)
    (e : ∀ i < a.length, ∀ π, t' π (lo + i) = t π (lo + i)) : ItemsAre σ p a lo t' := fun i hi => by
  rw [e i hi, e i hi]; exact h i hi

theorem words_half {Row : Type} {wd : Row → ℕ → K} {r : Row} {w : List (Lc R)}
    (h0 : p.lw0 = (276 + np p.n) / 2) (h1 : p.lw1 = (128 + np p.n) / 2)
    (hl : w.length = p.lw0 + p.lw1) (hw : ∀ a ∈ w, IsWord σ a)
    (hr : ∀ i, wd r i = (w.map (vk σ)).getD i 0) :
    Words σ (halvesOf p w).1 ((276 + np p.n) / 2) (half wd p.n 0 r) ∧
      Words σ (halvesOf p w).2 ((276 + np p.n) / 2) (half wd p.n 1 r) := by
  have ev_at : ∀ i < w.length, ev σ (w.getD i []) = algebraMap K R (wd r i) := fun i hi => by
    rw [hr, getD_vk, List.getD_eq_getElem _ _ hi]; exact hw _ (List.getElem_mem hi)
  have he : np p.n % 2 = 0 := by unfold np; omega
  refine ⟨⟨by simp [halvesOf]; omega, fun i hi => ?_⟩, by simp [halvesOf, resize]; omega, fun i hi => ?_⟩
  · rw [half, if_pos (by simp; omega)]
    simp only [halvesOf, if_true, Nat.zero_add]
    rw [← ev_at i (by omega)]
    simp [List.getD_eq_getElem?_getD, show i < p.lw0 by omega]
  · by_cases hi' : i < p.lw1
    · rw [half, if_pos (by simp; omega)]
      simp only [halvesOf, one_ne_zero, if_false]
      rw [← h0, ← ev_at (p.lw0 + i) (by omega)]
      simp [resize, List.getD_eq_getElem?_getD, show i < p.lw0 by omega,
        List.getElem?_append_left (show i < (w.drop p.lw0).length by simp; omega)]
    · rw [half, if_neg (by simp; omega), map_zero]
      simp only [halvesOf, resize, List.getD_eq_getElem?_getD, List.getElem?_take]
      rw [if_pos (by omega), List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      split_ifs <;> simp

theorem cap_sizes {c : Ran.Class} {Z : Statement} (A : Agree p c Z) :
    (∃ tr ∈ (Ran.sizes Z)[1]?, p.cap1 = 2 ^ tr.1) ∧ (∃ tr ∈ (Ran.sizes Z)[2]?, p.cap2 = 2 ^ tr.1) ∧
      ∃ tr ∈ (Ran.sizes Z)[3]?, p.cap3 = 2 ^ tr.1 := by
  have tr := A.trees.2.2.2.2
  obtain ⟨a0, a1, a2, a3, rest, e⟩ : ∃ a0 a1 a2 a3 rest, Ran.sizes Z = a0 :: a1 :: a2 :: a3 :: rest :=
    ⟨_, _, _, _, _, rfl⟩
  rw [e] at tr ⊢
  simp only [List.take, List.map, List.cons.injEq] at tr
  exact ⟨⟨a1, rfl, tr.2.1.symm⟩, ⟨a2, rfl, tr.2.2.1.symm⟩, a3, rfl, tr.2.2.2.1.symm⟩

theorem runs_closed {Row S : Type} {e : Trees K Row} {q : Iop Row S} {ss m s m'}
    (h : RunsQ X e q ss m s m') : RunsQ X e q (ss ++ [.skip [.boundary]]) m s (m'.boundary X) := by
  induction h with
  | ret => exact RunsQ.boundary (.ret _ _)
  | skip ws hl _ ih => exact .skip ws hl ih
  | more hs _ ih => exact .more hs ih
  | msg ws hl _ ih => exact .msg ws hl ih
  | cap hl _ ih => exact .cap hl ih
  | draw hs _ ih => exact .draw hs ih
  | read hs _ ih => exact .read hs ih

end Aggregate.Iop.Fidelity.Top
