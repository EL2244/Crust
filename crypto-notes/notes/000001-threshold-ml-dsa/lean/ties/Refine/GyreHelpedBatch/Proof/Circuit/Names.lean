import Refine.GyreHelpedBatch.Proof.Circuit.Numbers
/-! # Names, places and the model's circuit by rounds -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

variable {κ : ℕ} {t : Fq} {A : Mat} {τ : ℕ → Fq} {an an' : Ans κ} {r : ℕ}
theorem pairs_eq {X : Type} (F : N3 → X) : cands.flatMap (fun c => [F (c, 0), F (c, 1)]) = l3.map F := by
  rw [l3, List.map_flatMap]; rfl
theorem mem_l3 (x : N3) : x ∈ l3 := mem_pairs (fun c h => (c, h)) x.1 x.2
theorem mem_lK (k : NK) : k ∈ lK := List.mem_finRange k
theorem names_one : names 1 = tritList.map (.inr <| .cube ·) ++ l3.map (fun x => .inl (.sum x.1 x.2)) ++
    testList.map (.inl <| .testA ·) := by rw [names, ← pairs_eq]
theorem names_two : names 2 = l3.map fun x => .inl (.times x.1 x.2) := by rw [names, ← pairs_eq]
theorem fin3 (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
attribute [local irreducible] bitList tritList testList cands l3 lK List.finRange in
theorem mem_names (n : Nm) : n ∈ names (n.elim rndK rndO) := by
  rcases n with (p | g | ⟨c, h⟩ | g | ⟨c, h⟩ | i | k | i | ⟨j, k⟩ | k) | (p | p | c | k | ⟨j, k⟩)
  all_goals try rcases fin3 j with rfl | rfl | rfl
  all_goals simp only [Sum.elim_inl, Sum.elim_inr, rndK, rndO, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.mul_zero, Nat.mul_one,
    Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  all_goals first | rw [names_one] | rw [names_two] | rw [names]
  all_goals try simp only [List.mem_append]
  all_goals first
    | exact List.mem_map_of_mem (mem_lK _) | exact List.mem_map_of_mem (mem_cands _)
    | exact List.mem_map_of_mem (f := fun x : N3 => _) (mem_l3 (c, h))
    | exact .inl (.inr (List.mem_map_of_mem (f := fun x : N3 => _) (mem_l3 (c, h))))
    | exact .inl (.inl (List.mem_map_of_mem (mem_bitList _))) | exact .inl (.inl (List.mem_map_of_mem (mem_tritList _)))
    | exact .inl (.inr (List.mem_map_of_mem (mem_tritList _))) | exact .inr (List.mem_map_of_mem (mem_testList _))
    | exact .inl (.inl (List.mem_map_of_mem (List.mem_finRange _))) | exact .inl (.inr (List.mem_map_of_mem (mem_lK _)))
    | exact .inr (List.mem_map_of_mem (List.mem_finRange _))
theorem rnd_of_mem {n : Nm} (h : n ∈ names r) : n.elim rndK rndO = r := by
  rcases r with _|_|_|_|_|_|_|_|_|_|_|_|_|r
  all_goals first | rw [names_one] at h | rw [names_two] at h | skip
  all_goals simp only [names, List.mem_append, List.mem_map, List.not_mem_nil] at h
  all_goals first
    | (rcases h with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> rfl)
    | (obtain ⟨_, -, rfl⟩ := h; rfl)
/-- The number of a name in its round. -/
def ni : Nm → ℕ
  | .inr o => oi o | .inl (.tritSq p) => 85334 + ti p | .inl (.testSq g) => 90966 + gi g
  | .inl (.sum c h) => 5632 + (2 * ci c + h) | .inl (.testA g) => 11316 + gi g | .inl (.r k) => 1280 + k
  | .inl (.short i) => 2816 + i | .inl k => 0 + (slot k).2
def lenN : ℕ → ℕ | 0 => 95574 | 1 => 15924 | 2 => 5684 | 3 => 2842 | 4 => 4096 | r => if r < 13 then 1536 else 0
theorem map_l3 : l3.map (fun x => 2 * ci x.1 + x.2) = List.range 5684 := by
  rw [l3, map_flat _ _ _ ci 0 _ 2 map_ci fun c => by simp [List.range'], List.range_eq_range']
theorem shift {X : Type} {l : List X} {f : X → ℕ} {n} (h : l.map f = List.range n) (e : X → Nm) (a : ℕ)
    (he : ∀ x, ni (e x) = a + f x) : (l.map e).map ni = List.range' a n := by
  rw [List.map_map, show ni ∘ e = (a + ·) ∘ f from funext he, ← List.map_map, h, List.range'_eq_map_range]
theorem map_ni (r : ℕ) : (names r).map ni = List.range (lenN r) := by
  have e (s m n k) (h : s + m = k) : List.range' s m ++ List.range' k n = List.range' s (m + n) := h ▸ List.range'_append_1
  have K (e : NK → Nm) (he : ∀ x, ni (e x) = 0 + x.val) : (lK.map e).map ni = List.range 1536 := by
    rw [List.range_eq_range']; exact shift (val_fin _) e 0 he
  rcases r with _|_|_|_|_|_|_|_|_|_|_|_|_|r
  · rw [names, List.map_append, List.map_append, shift map_bi _ 0 fun _ => (Nat.zero_add _).symm, shift map_ti _ 85334 fun _ => rfl,
      shift map_gi _ 90966 fun _ => rfl, e 0 _ _ _ (by norm_num), e 0 _ _ _ (by norm_num), List.range_eq_range']; rfl
  · rw [names_one, List.map_append, List.map_append, shift map_ti _ 0 fun _ => (Nat.zero_add _).symm,
      shift map_l3 _ 5632 fun _ => rfl, shift map_gi _ 11316 fun _ => rfl, e 0 _ _ _ (by norm_num), e 0 _ _ _ (by norm_num),
      List.range_eq_range']; rfl
  · rw [names_two, shift map_l3 _ 0 fun _ => rfl, List.range_eq_range']; rfl
  · rw [names, shift map_ci _ 0 fun _ => (Nat.zero_add _).symm, List.range_eq_range']; rfl
  · rw [names, List.map_append, List.map_append, shift (val_fin _) _ 0 fun _ => rfl, lK, shift (val_fin _) _ 1280 fun _ => rfl,
      shift (val_fin _) _ 2816 fun _ => rfl, e 0 _ _ _ (by norm_num), e 0 _ _ _ (by norm_num), List.range_eq_range']; congr 1
  iterate 8 rw [names, show lenN _ = 1536 from rfl]; first | exact K _ fun _ => rfl | exact K _ fun _ => (Nat.zero_add _).symm
  · simp [names, lenN]
theorem nodup_names (r : ℕ) : (names r).Nodup := num_nodup (map_ni r)
theorem length_names (r : ℕ) : (names r).length < 2 ^ 17 := by
  have := congrArg List.length (map_ni r)
  rw [List.length_map, List.length_range] at this
  rw [this]; unfold lenN; split <;> first | omega | (split_ifs <;> omega)
theorem slot_inj {k k' : Kept} (h : slot k = slot k') : k = k' ∨ (slot k).1 = .form := by
  cases k <;> cases k' <;> simp only [slot, Prod.mk.injEq, reduceCtorEq, false_and, true_and, or_true, or_false] at h ⊢
  all_goals first
    | rw [ti_inj h] | rw [gi_inj h] | rw [Fin.ext h]
    | (rename_i c a c' b; have := a.2; have := b.2; rw [ci_inj (by omega : ci c = ci c'), Fin.ext (by omega : a.val = b.val)])
theorem place_inj {n n' : Nm} (hr : n.elim rndK rndO = n'.elim rndK rndO) (h : place' n = place' n') : n = n' := by
  rcases n with k | o <;> rcases n' with k' | o' <;> simp only [place', Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, Sum.elim_inl, Sum.elim_inr] at h hr ⊢
  · rcases slot_inj h with e | e
    · exact e
    · cases k <;> cases k' <;> simp only [slot, Prod.mk.injEq, reduceCtorEq, false_and, true_and, rndK] at h e hr
      rename_i j a j' b
      rw [Fin.ext h, Fin.ext (by omega : j.val = j'.val)]
  · cases o <;> cases o' <;> simp only [rndO, oi] at h hr
    all_goals first
      | omega | rw [bi_inj h] | rw [ti_inj h] | rw [ci_inj h]
      | (rename_i j a j' b; rw [Fin.ext h, Fin.ext (by omega : j.val = j'.val)]) | rw [Fin.ext h]
theorem nodup_place (r : ℕ) : ((names r).map place').Nodup :=
  (nodup_names r).map_on fun _ h _ h' e => place_inj ((rnd_of_mem h).trans (rnd_of_mem h').symm) e
theorem slot_lt (k : Kept) : (slot k).2 < (slot k).1.size := by
  cases k <;> simp only [slot, Fld.size]
  all_goals first
    | exact ti_lt _ | exact gi_lt _ | exact Fin.is_lt _
    | (rename_i c h; have := ci_lt c; have := h.2; omega)
theorem oi_lt (o : Opn) : oi o < nOpen (rndO o) := by
  rcases o with p | p | c | k | ⟨j, k⟩
  exacts [bi_lt p, ti_lt p, ci_lt c, k.2, by fin_cases j <;> exact k.2]
theorem held_shown {k : Kept} (h : .inl k ∈ shown κ r) : held t τ an k = kept (At κ t) (mask κ τ k) (ans an (.inl k)) := by
  have := (List.mem_filter.1 h).2
  unfold held
  split_ifs with hs
  · rw [sumVal, dif_neg (by simpa [hs] using this)]
  · rfl
theorem at_one (l : Fin 1 → Fq) : At 1 t l = l 0 := by
  simp [At, GyreHelped.Engine.evalAt, lanePoly, laneBasis]
theorem held_one {k : Kept} (h1 : κ = 1) (h : isSum (.inl k) = true) : held t τ an k = (ush t A τ an (.inl k)).value := by
  subst h1
  have e : ush t A τ an (.inl k) = (lin t τ an k).toShow (At 1 t) := by cases k <;> first | rfl | simp [isSum] at h
  rw [held, if_pos h, sumVal, dif_pos rfl, e, Lin.eval1, Lin.toShow, Show.value, List.map_map, add_assoc]
  congr 2
  exact List.map_congr_left fun p _ => by simp [at_one, mul_comm]

/-! ## The shown names by the model's lists -/
theorem shownOf_append (a b : List Nm) : shownOf κ (a ++ b) = shownOf κ a ++ shownOf κ b := List.filter_append ..
theorem shown_keep {X : Type} (l : List X) (f : X → Nm) (h : ∀ x, isSum (f x) = false) : shownOf κ (l.map f) = l.map f :=
  List.filter_eq_self.2 fun n hn => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hn; simp [h]
theorem shown_drop {X : Type} (l : List X) (f : X → Nm) (h : ∀ x, isSum (f x) = true) :
    shownOf κ (l.map f) = (if κ = 1 then [] else l).map f := by
  split_ifs with h1
  · exact List.filter_eq_nil_iff.2 fun n hn => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hn; simp [h, h1]
  · exact List.filter_eq_self.2 fun n _ => by simp [h1]
def e1 : N1 → Nm | .inl p => .inr (.square p) | .inr (.inl p) => .inl (.tritSq p) | .inr (.inr g) => .inl (.testSq g)
def e2 : N2 → Nm | .inl p => .inr (.cube p) | .inr (.inl x) => .inl (.sum x.1 x.2) | .inr (.inr g) => .inl (.testA g)
def e5 : N5 → Nm := fun n => .inl (vmask n)
theorem shown0 : shown κ 0 = l1.map e1 := by
  rw [shown, names, shownOf_append, shownOf_append, shown_keep _ _ fun _ => rfl, shown_keep _ _ fun _ => rfl,
    shown_keep _ _ fun _ => rfl, l1, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]; rfl
theorem shown1 : shown κ 1 = (l2 κ).map e2 := by
  rw [shown, names_one, shownOf_append, shownOf_append, shown_keep _ _ fun _ => rfl, shown_drop _ _ fun _ => rfl,
    shown_keep _ _ fun _ => rfl, l2, pairs_eq fun x => (Sum.inr (Sum.inl x) : N2), List.map_append, List.map_append,
    List.map_map, List.map_map]
  split_ifs
  · rfl
  · rw [List.map_map]; rfl
theorem shown2 : shown κ 2 = l3.map fun x => .inl (.times x.1 x.2) := by rw [shown, names_two, shown_keep _ _ fun _ => rfl]
theorem shown4 : shown κ 4 = (l5 κ).map e5 := by
  rw [shown, names, shownOf_append, shownOf_append, shown_drop _ _ fun _ => rfl, shown_drop _ _ fun _ => rfl,
    shown_drop _ _ fun _ => rfl, l5]
  split_ifs
  · rfl
  · rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]; rfl
theorem shown3 : shown κ 3 = cands.map (.inr <| .range ·) := shown_keep _ _ fun _ => rfl
theorem shown5 : shown κ 5 = lK.map (.inr <| .d ·) := shown_keep _ _ fun _ => rfl
theorem shown6 : shown κ 6 = (lS κ).map (.inl <| .form 0 ·) := shown_drop _ _ fun _ => rfl
theorem shown7 : shown κ 7 = lK.map (.inr <| .test 0 ·) := shown_keep _ _ fun _ => rfl
theorem shown8 : shown κ 8 = (lS κ).map (.inl <| .form 1 ·) := shown_drop _ _ fun _ => rfl
theorem shown9 : shown κ 9 = lK.map (.inr <| .test 1 ·) := shown_keep _ _ fun _ => rfl
theorem shown10 : shown κ 10 = (lS κ).map (.inl <| .form 2 ·) := shown_drop _ _ fun _ => rfl
theorem shown11 : shown κ 11 = lK.map (.inr <| .test 2 ·) := shown_keep _ _ fun _ => rfl
theorem shown12 : shown κ 12 = (lS κ).map (.inl <| .e ·) := shown_drop _ _ fun _ => rfl
theorem nodup_shown (r : ℕ) : (shown κ r).Nodup := (nodup_names r).filter _
theorem rnd_shown {n : Nm} (h : n ∈ shown κ r) : n.elim rndK rndO = r := rnd_of_mem (List.mem_filter.1 h).1
theorem Agree.before {o} (h : Agree (r + 1) (setA an r o) an') : Agree r an an' := fun n hn => by
  rw [← h n (by omega)]
  clear h
  rcases n with (p | g | ⟨c, h⟩ | g | ⟨c, h⟩ | i | k | i | ⟨j, k⟩ | k) | (p | p | c | k | ⟨j, k⟩)
  all_goals try fin_cases j
  all_goals rcases r with _|_|_|_|_|_|_|_|_|_|_|_|_|r
  all_goals first | rfl | (simp only [Sum.elim_inl, Sum.elim_inr, rndK, rndO] at hn; omega)
end Refine.GyreHelpedBatch.Attempt
