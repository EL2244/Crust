import Gyre.Engine.Proof.Redraw
import Gyre.Engine.Proof.Maps
/-! # Bijections on disjoint coordinates, and true runs of circuits side by side -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {α : Type}

/-- Bijections that touch disjoint coordinates compose, and each keeps its fact. -/
theorem exists_compose {X I C : Type} {T : C → Type} (get : (c : C) → X → T c) (touch : I → C → Prop) (Fact : I → X → X → Prop)
    (Rel : X → X → Prop) (hrefl : ∀ x, Rel x x) (htrans : ∀ x y z, Rel x y → Rel y z → Rel x z) (L : List I) (hL : L.Nodup)
    (apart : ∀ i ∈ L, ∀ i' ∈ L, ∀ c, touch i c → touch i' c → i = i')
    (congr : ∀ i ∈ L, ∀ x x' y y', (∀ c, touch i c → get c x = get c y) → (∀ c, touch i c → get c x' = get c y') →
      Fact i x x' → Fact i y y')
    (one : ∀ i ∈ L, ∃ Λ : X ≃ X, ∀ x, (∀ c, ¬ touch i c → get c (Λ x) = get c x) ∧ Fact i x (Λ x) ∧ Rel x (Λ x)) :
    ∃ Θ : X ≃ X, ∀ x, (∀ c, (∀ i ∈ L, ¬ touch i c) → get c (Θ x) = get c x) ∧ (∀ i ∈ L, Fact i x (Θ x)) ∧ Rel x (Θ x) := by
  induction L with
  | nil => exact ⟨Equiv.refl X, fun x => ⟨fun _ _ => rfl, by simp, hrefl x⟩⟩
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨Θ, hΘ⟩ := ih hL (fun j hj j' hj' => apart j (.tail _ hj) j' (.tail _ hj')) (fun j hj => congr j (.tail _ hj))
      fun j hj => one j (.tail _ hj)
    obtain ⟨Λ, hΛ⟩ := one i (.head _)
    refine ⟨Θ.trans Λ, fun x => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hΘ x
    obtain ⟨g1, g2, g3⟩ := hΛ (Θ x)
    have hd : ∀ j ∈ L, ∀ c, touch i c → ¬ touch j c := fun j hj c hc hc' => hi (apart i (.head _) j (.tail _ hj) c hc hc' ▸ hj)
    refine ⟨fun c hc => (g1 c (hc i (.head _))).trans (h1 c fun j hj => hc j (.tail _ hj)), fun j hj => ?_, htrans _ _ _ h3 g3⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact congr j (.head _) _ _ _ _ (fun c hc => h1 c fun j' hj' => hd j' hj' c hc) (fun _ _ => rfl) g2
    · exact congr j (.tail _ hj) _ _ _ _ (fun _ _ => rfl) (fun c hc => (g1 c fun hc' => hd j hj c hc' hc).symm) (h2 j hj)

/-- A bijection on a part of a value. -/
def lensEquiv {X A : Type} (get : X → A) (put : X → A → X) (h1 : ∀ x a, get (put x a) = a) (h2 : ∀ x, put x (get x) = x)
    (h3 : ∀ x a a', put (put x a) a' = put x a') (Ψ : A ≃ A) : X ≃ X :=
  ⟨fun x => put x (Ψ (get x)), fun x => put x (Ψ.symm (get x)), fun x => by simp [h1, h2, h3], fun x => by simp [h1, h2, h3]⟩
/-- The values from place `o` on, and the tape with these values replaced. -/
def sliceOf {n : ℕ} (o l : ℕ) (τ : Fin n → Fq) : Fin l → Fq := fun i => nth τ (o + i)
def putSlice {n l : ℕ} (o : ℕ) (τ : Fin n → Fq) (v : Fin l → Fq) : Fin n → Fq := fun x =>
  if o ≤ x.val ∧ x.val < o + l then nth v (x - o) else τ x
theorem slice_put {n l o : ℕ} (h : o + l ≤ n) (τ : Fin n → Fq) (v : Fin l → Fq) : sliceOf o l (putSlice o τ v) = v := by
  funext i
  have hi := i.isLt
  rw [sliceOf, nth_lt _ _ (by omega), putSlice, if_pos (by constructor <;> simp only <;> omega)]
  simp only [Nat.add_sub_cancel_left, nth_lt _ _ hi]
theorem put_slice {n : ℕ} (l o : ℕ) (τ : Fin n → Fq) : putSlice o τ (sliceOf o l τ) = τ := by
  funext x
  unfold putSlice
  split
  · rw [nth_lt _ _ (by omega), sliceOf, nth_lt _ _ (by have := x.isLt; simp only; omega)]
    congr 1; ext; simp only; omega
  · rfl
theorem put_put {n l : ℕ} (o : ℕ) (τ : Fin n → Fq) (v v' : Fin l → Fq) : putSlice o (putSlice o τ v) v' = putSlice o τ v' := by
  funext x; unfold putSlice; split <;> rfl

/-! ## True runs -/
/-- The circuit after one true round. -/
def stepTrue : Circ Fq α → Circ Fq α | .ret a => .ret a | .ask r k => k r.value
theorem stepTrue_run (c : Circ Fq α) : (stepTrue c).run = (c.run.1.tail, c.run.2) := by cases c <;> rfl
theorem nextGates_value (c : Circ Fq α) : (nextGates c).map (fun g => g.1 * g.2.1 - g.2.2) = c.run.1.headD [] := by
  cases c with
  | ret => rfl
  | ask r k => exact gatesOf_value r
theorem joint_value (cs : List (Circ Fq α)) : (jointRound true cs).value = cs.flatMap fun c => c.run.1.headD [] := by
  simp only [jointRound, if_true, Round.value, List.append_nil, List.map_flatMap, nextGates_value]
theorem feed_joint (cs : List (Circ Fq α)) : feed cs (jointRound true cs).value = cs.map stepTrue := by
  apply List.ext_getElem? 
  intro i
  simp only [feed, List.getElem?_mapIdx, List.getElem?_map]
  cases hc : cs[i]? with
  | none => rfl
  | some c =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
    have e : (jointRound true cs).value = ((cs.take i).flatMap nextGates).map (fun g => g.1 * g.2.1 - g.2.2) ++
        ((nextGates cs[i]).map (fun g => g.1 * g.2.1 - g.2.2) ++ ((cs.drop (i + 1)).flatMap nextGates).map fun g => g.1 * g.2.1 - g.2.2) := by
      conv_lhs => rw [← List.take_append_drop i cs, List.drop_eq_getElem_cons hi]
      simp only [jointRound, if_true, Round.value, List.append_nil, List.flatMap_append, List.flatMap_cons, List.map_append]
    simp only [Option.map_some]
    rw [e, List.drop_left' (by simp)]
    generalize cs[i] = c
    cases c with
    | ret => rfl
    | ask r k =>
      simp only [nextGates, stepTrue]
      rw [List.take_left' (by simp), gatesOf_value]
theorem ended_iff (c : Circ Fq α) : Ended c ↔ c.run.1 = [] := by cases c <;> simp [Ended, Circ.run]
theorem together_run_fst (n : ℕ) (cs cs' : List (Circ Fq α)) (h : cs.map (·.run.1) = cs'.map (·.run.1)) :
    (together true n cs).run.1 = (together true n cs').run.1 := by
  induction n generalizing cs cs' with
  | zero => rfl
  | succ n ih =>
    have he (cs : List (Circ Fq α)) : (∀ c ∈ cs, Ended c) ↔ ∀ y ∈ cs.map (·.run.1), y = [] := by simp [ended_iff]
    by_cases hc : ∀ c ∈ cs, Ended c
    · rw [together_ended _ _ hc, together_ended _ _ ((he cs').2 (h ▸ (he cs).1 hc))]; rfl
    · rw [together_succ _ _ hc, together_succ _ _ fun hc' => hc ((he cs).2 (h ▸ (he cs').1 hc'))]
      simp only [Circ.run, feed_joint]
      have hv (cs : List (Circ Fq α)) : (jointRound true cs).value = (cs.map (·.run.1)).flatMap (·.headD []) := by
        rw [joint_value, List.flatMap_map]
      have hs (cs : List (Circ Fq α)) : (cs.map stepTrue).map (·.run.1) = (cs.map (·.run.1)).map List.tail := by
        simp [stepTrue_run, Function.comp_def]
      rw [hv, hv, h, ih (cs.map stepTrue) (cs'.map stepTrue) (by rw [hs, hs, h])]
theorem together_run_snd (n : ℕ) (cs : List (Circ Fq α)) :
    (together true n cs).run.2.map (·.run.2) = cs.map (·.run.2) := by
  induction n generalizing cs with
  | zero => rfl
  | succ n ih =>
    by_cases hc : ∀ c ∈ cs, Ended c
    · rw [together_ended _ _ hc]; rfl
    · rw [together_succ _ _ hc]
      simp only [Circ.run, feed_joint, ih]
      simp [stepTrue_run, Function.comp_def]
theorem walk_run (c : Circ Fq α) (V : View p) : walk c (c.run.1.map .sums ++ V) = some c.run.2 := by
  induction c with
  | ret => rfl
  | ask r k ih => simp only [Circ.run, List.map_cons, List.cons_append, walk, ih]
theorem walk_map {S S' β : Type} (χ : S → S') (ψ : α → β) (c : Circ S α) (V : View p) :
    walk (c.image χ ψ) V = (walk c V).map ψ := by
  induction c generalizing V with
  | ret => rfl
  | ask r k ih =>
    rcases V with _ | ⟨e, V⟩
    · rfl
    · cases e <;> first | rfl | exact ih _ _
theorem filterMap_place {β γ : Type} (g : β → Option γ) (L : List β) (i : ℕ) (r : γ) (h : (L.filterMap g)[i]? = some r) :
    ∃ a, (L.filter fun a => (g a).isSome)[i]? = some a ∧ g a = some r := by
  induction L generalizing i with
  | nil => simp at h
  | cons a L ih =>
    cases ha : g a with
    | none => simp only [List.filterMap_cons, ha] at h; simpa [ha] using ih i h
    | some y =>
      simp only [List.filterMap_cons, ha] at h
      cases i with
      | zero => exact ⟨a, by simp [ha], by simpa [ha] using h⟩
      | succ i => simpa [ha] using ih i (by simpa using h)
end Gyre.Engine
