import HidingJoin.ZeroKnowledgeAllFormats
/-! Statements that fix the games of FinSeal and hideK: weaker budgets, oracles or claims would make them false. -/
open Finset Classical TowerProofs SliceQuantum CosetLeafHiding
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace MaskedSeal

/-- An event that one call brings about with probability p is not rarer than p. -/
theorem one_call (q : Rows.In) (p : GSeal.Cell → Prop) {b : ℝ}
    (h : GSeal.ideal.Rare (fun D => ∃ c, (GSeal.own q, c) ∈ D ∧ p c) ∅ 1 b) : pr p ≤ b := by
  refine le_trans ?_ (h Unit (.ask q fun _ => .ret ()) fun _ => le_rfl)
  rw [Ideal.PrC_empty]
  refine le_trans ?_ (GSeal.ideal.Pr_mono (E := fun ω => p (ω (GSeal.own q))) fun ω e => .inr ⟨_, mem_insert_self .., e⟩)
  have := pr_equiv (Equiv.funSplitAt (GSeal.own q) GSeal.Cell) fun z => p z.1 ∧ True
  rw [pr_and p fun _ => True] at this
  have one : ∀ (X : Type) [Fintype X] [Nonempty X], (pr fun _ : X => True) = 1 := fun X _ _ => by simp [pr]
  rw [one, mul_one] at this
  rw [← this]; unfold pr Ideal.Pr; simp only [and_true]; exact le_of_eq (by congr!)

/-- A budget of Q calls lets a program read any Q cells. -/
theorem budget (l : List Rows.In) {b : ℝ}
    (h : GSeal.ideal.Rare (fun D => ∀ q ∈ l, ∃ c, (GSeal.own q, c) ∈ D) ∅ l.length b) : 1 ≤ b := by
  let A : List Rows.In → OP Rows.In (Rows.In × GSeal.Cell) Unit := List.foldr (fun q k => .ask q fun _ => k) (.ret ())
  have a : ∀ ω (u : List Rows.In) D, ((A u).calls (GSeal.ideal.ans ω)).length = u.length ∧
      ((∀ q ∈ l, q ∈ u ∨ ∃ c, (GSeal.own q, c) ∈ D) → GSeal.ideal.Ever (fun D => ∀ q ∈ l, ∃ c, (GSeal.own q, c) ∈ D) ω (A u) D) := fun ω u => by
    induction u with
    | nil => exact fun D => ⟨rfl, fun k q m => (k q m).resolve_left nofun⟩
    | cons x u i =>
      refine fun D => ⟨congrArg (· + 1) (i D).1, fun k => .inr ((i _).2 fun q m => ?_)⟩
      rcases k q m with (_ | ⟨_, n⟩) | ⟨c, n⟩
      exacts [.inr ⟨_, mem_insert_self ..⟩, .inl n, .inr ⟨c, mem_insert_of_mem n⟩]
  refine le_trans ?_ (h Unit (A l) fun ω => (a ω l ∅).1.le)
  rw [Ideal.PrC_empty]
  refine le_trans ?_ (GSeal.ideal.Pr_mono (E := fun _ => True) fun ω _ => (a ω l ∅).2 fun _ => .inl)
  have : ∀ {Qy Ent} (I : Ideal Qy Ent), Nonempty I.Ω → 1 ≤ I.Pr fun _ => True := fun I _ => by simp [Ideal.Pr]
  exact this _ (inferInstanceAs (Nonempty (_ → _)))

/-- The anchors that word J may use are those of index at most its bound. -/
theorem tabU_iff {n L J A} : A ∈ TL.tabU n L J ↔ ∃ j ≤ TL.bnd n L.toArray J, j < TL.naL n L.toArray ∧ L[n + j]? = some A := by
  simp only [TL.tabU, List.take_take, List.mem_iff_getElem?, List.getElem?_take, List.getElem?_drop]
  exact exists_congr fun j => by
    split; exact ⟨fun e => ⟨by omega, by omega, e⟩, fun e => e.2.2⟩
    exact ⟨nofun, fun e => by omega⟩

/-- One group, three anchors. A plain tail gives the bound 2; a tail with the bound 1 and the mark excludes the last anchor. -/
example : let d := fun n : ℕ => (⟨.ofNat 64 n, 0, 0, 0⟩ : Leaf.Dg)
    TL.tabU 2 [d 1, d 2, d 7, d 8, d 9] 0 = [d 7, d 8, d 9] ∧ TL.tabU 2 [d 1, d 2, d 7, d 8, d 9, d 1, TL.mark] 0 = [d 7, d 8] := by
  decide

/-- The budget of hideK admits q calls and n proofs. -/
theorem bd_admits {In Out Rq Rl : Type} (x : In) (r : Rq) (q n : ℕ) :
    Bd ((Adv.ask x fun _ : Out => ·)^[q] ((Adv.prove r fun _ : Rl => ·)^[n] (.ret true))) q n := by
  induction q with
  | zero => induction n with
    | zero => exact .ret
    | succ n i => rw [Function.iterate_succ_apply']; exact .prove fun _ => i
  | succ q i => rw [Function.iterate_succ_apply']; exact .ask fun _ => i

/-- In the game of hideK, a prover whose view shows the request loses to one proof. -/
theorem leak_loses : let L : Sl Unit Unit Unit Unit Unit Unit Bool Unit Unit Bool Unit 1 5 :=
      ⟨fun _ _ _ => (), fun _ _ => (), fun _ _ => (), fun _ _ => (), fun _ => (), fun _ => (), fun _ _ _ => (),
        fun r _ _ => r, fun _ _ _ => false, fun _ _ _ => False, fun _ _ _ => ()⟩
    L.adv (.prove true fun v => .ret v.2) = 1 := by
  simp [Sl.adv, Sl.sch, Sl.fin, Sch.VR, Sch.VS, av_const]
end MaskedSeal
