import Aggregate.Circuit.Statement.Gates

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Route

def xorL : List W → W := List.foldr (· ^^^ ·) 0

@[simp] theorem xorL_nil : xorL [] = 0 := rfl
@[simp] theorem xorL_cons (w : W) (l : List W) : xorL (w :: l) = w ^^^ xorL l := rfl

theorem getLsbD_xorL (l : List W) (i : ℕ) : (xorL l).getLsbD i = l.foldr (fun w b => w.getLsbD i ^^ b) false := by
  induction l with
  | nil => simp
  | cons w l ih => simp [ih, BitVec.getLsbD_xor]

theorem getLsbD_xorL_map_single {α : Type} (F : α → W) (i : ℕ) (a : α) :
    ∀ l : List α, l.Nodup → a ∈ l → (∀ b ∈ l, b ≠ a → (F b).getLsbD i = false) →
      (xorL (l.map F)).getLsbD i = (F a).getLsbD i
  | [], _, ha, _ => by simp at ha
  | x :: l, hnd, ha, h => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, xorL_cons, BitVec.getLsbD_xor]
      by_cases hx : x = a
      · subst hx
        have : (xorL (l.map F)).getLsbD i = false := by
          rw [getLsbD_xorL]
          have hz : ∀ b ∈ l, (F b).getLsbD i = false := fun b hb => h b (List.mem_cons_of_mem _ hb)
            (fun e => hnd.1 (e ▸ hb))
          clear h hnd ha
          induction l with
          | nil => rfl
          | cons y l ih => simp [hz y List.mem_cons_self, ih fun b hb => hz b (List.mem_cons_of_mem _ hb)]
        simp [this]
      · rw [h x List.mem_cons_self hx, Bool.false_xor]
        exact getLsbD_xorL_map_single F i a l hnd.2 (by simpa [Ne.symm hx] using ha)
          fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem getLsbD_xorL_map_none {α : Type} (F : α → W) (i : ℕ) :
    ∀ l : List α, (∀ b ∈ l, (F b).getLsbD i = false) → (xorL (l.map F)).getLsbD i = false
  | [], _ => by simp
  | x :: l, h => by
      simp only [List.map_cons, xorL_cons, BitVec.getLsbD_xor, h x List.mem_cons_self, Bool.false_xor]
      exact getLsbD_xorL_map_none F i l fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem foldl_if_skip {α β : Type} (p : α → Prop) [DecidablePred p] (F : β → α → β) :
    ∀ (l : List α) (init : β), l.foldl (fun r a => if p a then r else F r a) init =
      (l.filter fun a => ¬ p a).foldl F init
  | [], _ => rfl
  | a :: l, init => by
      by_cases h : p a
      · simp [h, foldl_if_skip p F l]
      · simp [h, foldl_if_skip p F l]

theorem foldl_flatMap {α β γ : Type} (F : β → γ → β) (G : α → List γ) :
    ∀ (l : List α) (init : β), (l.flatMap G).foldl F init = l.foldl (fun b a => (G a).foldl F b) init
  | [], _ => rfl
  | a :: l, init => by simp [List.foldl_append, foldl_flatMap F G l]

theorem fold_modify_pair {α : Type} (f : α → ℕ) (g : α → WordExpr × W) (z : ℕ → W) :
    ∀ (l : List α) (init : List (WordExpr × W)) (i : ℕ), i < init.length →
      (((l.foldl (fun rows a => rows.modify (f a) fun r => (r.1 ^^^ (g a).1, r.2 ||| (g a).2)) init).getD i
        (kc 0, 0)).1.eval z = (init.getD i (kc 0, 0)).1.eval z ^^^ xorL ((l.filter fun a => f a = i).map
          fun a => (g a).1.eval z)) ∧
      ((l.foldl (fun rows a => rows.modify (f a) fun r => (r.1 ^^^ (g a).1, r.2 ||| (g a).2)) init).getD i
        (kc 0, 0)).2 = (init.getD i (kc 0, 0)).2 ||| ((l.filter fun a => f a = i).foldr (fun a m => (g a).2 ||| m) 0)
  | [], init, i, hi => by simp
  | a :: l, init, i, hi => by
      have hlen : (init.modify (f a) fun r => (r.1 ^^^ (g a).1, r.2 ||| (g a).2)).length = init.length := by simp
      obtain ⟨h1, h2⟩ := fold_modify_pair f g z l _ i (by rw [hlen]; exact hi)
      simp only [List.foldl_cons]
      rw [h1, h2]
      have hg : (init.modify (f a) fun r => (r.1 ^^^ (g a).1, r.2 ||| (g a).2)).getD i (kc 0, 0) =
          if f a = i then ((init.getD i (kc 0, 0)).1 ^^^ (g a).1, (init.getD i (kc 0, 0)).2 ||| (g a).2)
          else init.getD i (kc 0, 0) := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi), List.getD_eq_getElem _ _ hi, List.getElem_modify]
      rw [hg]
      by_cases hf : f a = i
      · simp only [hf, if_true, List.filter_cons, decide_true, List.map_cons, xorL_cons, List.foldr_cons]
        constructor
        · rw [eval_xor]; simp [BitVec.xor_assoc]
        · simp [BitVec.or_assoc]
      · simp only [hf, if_false, List.filter_cons, decide_false]
        exact ⟨rfl, rfl⟩

theorem fold_modify_and {α : Type} (f : α → ℕ) (g : α → AndW) (z : ℕ → W) :
    ∀ (l : List α) (init : List AndW) (i : ℕ), i < init.length →
      let r := (l.foldl (fun tw a => tw.modify (f a) fun x => (x.1 ^^^ (g a).1, x.2.1 ^^^ (g a).2.1,
        x.2.2.1 ^^^ (g a).2.2.1, x.2.2.2 ||| (g a).2.2.2)) init).getD i (kc 0, kc 0, kc 0, 0)
      let r0 := init.getD i (kc 0, kc 0, kc 0, 0)
      let us := l.filter fun a => f a = i
      r.1.eval z = r0.1.eval z ^^^ xorL (us.map fun a => (g a).1.eval z) ∧
      r.2.1.eval z = r0.2.1.eval z ^^^ xorL (us.map fun a => (g a).2.1.eval z) ∧
      r.2.2.1.eval z = r0.2.2.1.eval z ^^^ xorL (us.map fun a => (g a).2.2.1.eval z) ∧
      r.2.2.2 = r0.2.2.2 ||| us.foldr (fun a m => (g a).2.2.2 ||| m) 0
  | [], init, i, hi => by simp
  | a :: l, init, i, hi => by
      have hlen : (init.modify (f a) fun x => (x.1 ^^^ (g a).1, x.2.1 ^^^ (g a).2.1,
        x.2.2.1 ^^^ (g a).2.2.1, x.2.2.2 ||| (g a).2.2.2)).length = init.length := by simp
      obtain ⟨h1, h2, h3, h4⟩ := fold_modify_and f g z l _ i (by rw [hlen]; exact hi)
      simp only [List.foldl_cons]
      refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩ <;>
      · rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi), List.getD_eq_getElem _ _ hi, List.getElem_modify]
        by_cases hf : f a = i
        · simp [hf, eval_xor, BitVec.xor_assoc, BitVec.or_assoc]
        · simp [hf]

end Aggregate.Circuit.Rounds.Circ.Route
