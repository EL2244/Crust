import Ml87.Glaze.Centred.Proof.Plants.LocksTools
import Ml87.Glaze.Centred.Proof.Plants.Fine
import Ml87.Glaze.Centred.Proof.Plants.Plan
import Ml87.Glaze.Centred.Common.Rare
-- A copy of `Glaze.Centred.Proof.Plants.Clashes` at the constants of ML-DSA-87.
/-! # Equal roots have equal inputs -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
namespace Clashing
open Locking
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {b : Notes π Γ.ρ} {T T' : Table π Γ R₀}

/-! ## Tables -/
def mark : (y : Low π Γ R₀) → y.Ans → Dig ⊕ Low π Γ R₀ | .pub (.root ..), v => .inl v | y, _ => .inr y
/-- Two roots are equal. -/
def Clash (T : Table π Γ R₀) : Prop := ∃ y y' v v', y ≠ y' ∧ T y = some v ∧ T y' = some v' ∧ mark y v = mark y' v'
/-- The roots in the table stay. -/
def Keeps (T T' : Table π Γ R₀) : Prop := ∀ sid G s v, T (.pub (.root sid G s)) = some v → T' (.pub (.root sid G s)) = some v
/-- A run on a name has read its roots. -/
def Filled (b : Notes π Γ.ρ) (T : Table π Γ R₀) : Prop :=
  ∀ i cm sid, (b.sec (i, cm)).sid = some sid → ∀ l, ∃ v, T (.pub (.root sid {i, l} (among (b.sec (i, cm)).seeds {i, l}))) = some v
theorem mark_eq {y y' : Low π Γ R₀} {v v'} (h : mark y v = mark y' v') (ne : y ≠ y') :
    ∃ sid G s sid' G' s', y = .pub (.root sid G s) ∧ y' = .pub (.root sid' G' s') := by
  unfold mark at h
  split at h <;> split at h <;> first | exact ⟨_, _, _, _, _, _, rfl, rfl⟩ | cases h
  exact (ne rfl).elim
theorem mark_rare (x y : Low π Γ R₀) (w : y.Ans) (ne : x ≠ y) : mean (Low.law x) (fun v => ind (mark x v = mark y w)) ≤ 1 / 2 ^ 512 := by
  by_cases h : ∃ v, mark x v = mark y w
  · obtain ⟨v, h⟩ := h
    obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := mark_eq h ne
    simp only [mark, Sum.inl.injEq]
    exact ((mean_ind_eq ..).trans (by rw [Low.law, Ora₅.law, unif_apply, card_Dig, one_div])).le
  · exact (mean_le _ fun v _ => (ind_neg fun e => h ⟨v, e⟩).le).trans zero_le'
theorem keeps_run (h : Keeps T T') (q : OnLow π Γ R₀ α) : ∀ r ∈ (lawWith (ro Low.law) q T').support, Keeps T r.2 :=
  lawWith_inv (Inv := Keeps T) (fun x s i r hr sid G l v e => by
    rw [(mem_ro _ hr).1]
    by_cases c : Low.pub (.root sid G l) = x
    · subst c; rw [update_self, (mem_ro _ hr).2 v (i _ _ _ _ e)]
    · rw [update_of_ne c, i _ _ _ _ e]) q h
theorem written_root {n w} (o : b.Open C R₀ (.put n w)) (sid G s) : written w T (.pub (.root sid G s)) = T (.pub (.root sid G s)) := by
  have : w (.root sid G s) = none := by_contra fun c => by cases o.2 _ c
  simp [written, this]
theorem each_congr {k : ℕ} {f f' : Fin k → OnLow π Γ R₀ α} (h : ∀ j T', Keeps T T' → lawWith (ro Low.law) (f j) T' = lawWith (ro Low.law) (f' j) T') (i : Keeps T T') :
    lawWith (ro Low.law) (each k f) T' = lawWith (ro Low.law) (each k f') T' := by
  induction k generalizing T' with
  | zero => rfl
  | succ k ih =>
    simp only [each_succ, lawWith_seq, ← h 0 T' i]
    exact bind_congr_support _ fun r hr => by rw [ih (fun j => h j.succ) (keeps_run i _ r hr)]
theorem each_fills {k : ℕ} {sid} {G : Fin k → Finset (Party Γ.ρ)} {s : Fin k → SeedList Γ.ρ} :
    ∀ r ∈ (lawWith (ro Low.law) (each k fun j => low (.pub (.root sid (G j) (s j)))) T).support, ∀ j, ∃ v, r.2 (.pub (.root sid (G j) (s j))) = some v := by
  induction k generalizing T with
  | zero => exact fun _ _ j => j.elim0
  | succ k ih =>
    intro r hr
    simp only [each_succ, mem_lawWith_seq, mem_lawWith_pure, low, lawWith_call] at hr
    obtain ⟨a, ha, c, hc, rfl⟩ := hr
    exact Fin.cases ⟨a.1, keeps_run (fun _ _ _ _ e => e) _ c hc _ _ _ _ (by rw [(mem_ro _ ha).1, update_self])⟩ (ih c hc)

/-! ## The two levels -/
theorem meeting_eq (fine : b.Fine C 3) (full : Filled b T) (apart : ¬ Clash T) {i cm same} (o : b.Open C R₀ (.meet i cm same)) :
    lawWith (ro Low.law) (meeting C 3 z u i cm same b) T = lawWith (ro Low.law) (meeting C 2 z u i cm same b) T := by
  obtain ⟨sid, e⟩ := Option.ne_none_iff_exists'.1 ((fine.stage i cm).2.2 (.inl o.2))
  simp only [meeting, lawWith_seq, beside, forMembers, e, Option.getD_some]
  refine congrArg (PMF.bind · _) (each_congr (fun l T' keep => ?_) fun _ _ _ _ e => e)
  by_cases hl : l ∈ univ.erase i ∧ l ∉ C
  swap
  · have same {sid i j e x} : sameAt C 3 z u sid i j e x = sameAt C 2 z u sid i j e x := by simp [sameAt]
    by_cases c : l ∈ univ.erase i <;> simp only [c, true_and, not_not, if_true, if_false] at hl ⊢
    simp [hl, rootAt, same]
  rcases own : b.owner (sid, l) with _ | cm'
  · simp [hl.1, hl.2]
  obtain ⟨x, hx⟩ := full i cm sid e l
  obtain ⟨x', hx'⟩ := full l cm' sid ((fine.owner ..).1 own) i
  rw [pair_comm] at hx'
  have both : x = x' ↔ among (b.sec (i, cm)).seeds {i, l} = among (b.sec (l, cm')).seeds {i, l} :=
    ⟨fun a => by_contra fun n => apart ⟨.pub (.root ..), .pub (.root sid {i, l} (among (b.sec (l, cm')).seeds {i, l})), x, x', by simpa using n, hx, hx', congrArg Sum.inl a⟩, fun a => Option.some.inj (hx.symm.trans (a ▸ hx'))⟩
  simp [hl.1, hl.2, rootAt, low, lawWith_call, lawWith_seq, lawWith_map, ro_some _ (keep _ _ _ _ hx), ro_some _ (keep _ _ _ _ hx'), both, PMF.pure_map]
theorem step_eq (fine : b.Fine C 3) (full : Filled b T) (apart : ¬ Clash T) {y} (o : b.Open C R₀ y) : step C 3 z u y (b, T) = step C 2 z u y (b, T) := by
  cases y with
  | meet i cm same => exact congrArg (PMF.map _) (meeting_eq fine full apart o)
  | deal => simp [step, code, dealing, padAt, tagAt]
  | take => simp [step, code, taking, padAt, tagAt]
  | greet => simp [step, code, greeting, sameAt, rootAt]
  | use => simp [step, code, rootAt]
  | _ => rfl
theorem filled_step (fine : b.Fine C 3) (full : Filled b T) {y} (o : b.Open C R₀ y) : ∀ r ∈ (step C 3 z u y (b, T)).support, Filled r.2.1 r.2.2 := by
  intro r hr
  have old {b' : Notes π Γ.ρ} {T'} (keep : Keeps T T') {i cm s} (e : b'.sec = update b.sec (i, cm) s)
      (h : ∀ sid, s.sid = some sid → ∀ l, ∃ v, T' (.pub (.root sid {i, l} (among s.seeds {i, l}))) = some v) : Filled b' T' := fun i' cm' sid a l => by
    by_cases c : (i', cm') = (i, cm)
    · cases c; rw [e, update_self] at a ⊢; exact h sid a l
    · rw [e, update_of_ne c] at a ⊢; exact (full i' cm' sid a l).imp fun v => keep _ _ _ v
  by_cases h : Coded y
  swap
  · cases y with
    | peek => cases (PMF.mem_support_pure_iff ..).1 hr; exact full
    | put n w => cases (PMF.mem_support_pure_iff ..).1 hr; exact fun i cm sid a l => (full i cm sid a l).imp fun _ => (written_root o ..).trans
    | _ => exact (h trivial).elim
  rw [step_code h, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  have keep := keeps_run (fun _ _ _ _ e => e) _ r hr
  have by' {P : Notes π Γ.ρ → Prop} (l : Leaves (fun r => P r.2) (code C 3 z u y b)) : P r.1.2 := lawWith_leaves l _ r hr
  cases y with
  | peek | put => exact h.elim
  | pub | root | use => exact by' (P := (Filled · r.2)) (lv_map (lv_all _ fun _ i cm sid a l => (full i cm sid a l).imp fun v => keep _ _ _ v))
  | deal => exact by' (P := (Filled · r.2)) (lv_seq _ fun _ => lv_seq _ fun _ => old keep rfl fun _ a => by cases a)
  | take i cm =>
    have e := fine.early (i := i) (cm := cm) (by rw [o.2.1]; norm_num)
    exact by' (P := (Filled · r.2)) (lv_seq _ fun _ => old keep rfl fun _ a => by split at a <;> cases e.symm.trans a)
  | meet i cm => exact by' (P := (Filled · r.2)) (lv_seq _ fun _ => old keep rfl fun sid a l => (full i cm sid a l).imp fun v => keep _ _ _ v)
  | greet i cm sid =>
    simp only [code, greeting, mem_lawWith_seq, mem_lawWith_pure, rootAt, show ¬ 4 ≤ 3 by norm_num, false_and, if_false] at hr
    obtain ⟨a, ha, c, hc, rfl⟩ := hr
    exact old keep rfl fun _ e l => by cases e; exact (each_fills a ha l).imp fun v => keeps_run (fun _ _ _ _ e => e) _ c hc _ _ _ v
theorem clash_step (apart : ¬ Clash T) {y} (o : b.Open C R₀ y) {Q : ℕ} (h : T.size + y.cost ≤ Q) :
    mean (step C 3 z u y (b, T)) (fun r => ind (Clash r.2.2)) ≤ y.cost * (Q * (1 / 2 ^ 512)) := by
  by_cases c : Coded y
  · have le : y.cost ≤ Q := by exact_mod_cast le_add_self.trans h
    have := ro_birthday Low.law mark mark_rare _ (reads_code (C := C) (k := 3) (z := z) (u := u) y b).law T (s₀ := Q - y.cost)
      (by rw [ENat.coe_sub]; exact (ENat.addLECancellable_coe _).le_tsub_of_add_le_right h)
    rw [step_code c, mean_map]
    refine le_trans this ?_
    rw [← Nat.cast_add, Nat.sub_add_cancel le]; exact (add_le_add_left (ind_neg apart).le _).trans_eq (zero_add _)
  cases y with
  | peek => exact (mean_pure ..).trans_le ((ind_neg apart).trans_le zero_le')
  | put n w =>
    refine (mean_pure ..).trans_le ((ind_neg fun ⟨y, y', v, v', ne, a, a', e⟩ => ?_).trans_le zero_le')
    obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := mark_eq e ne
    exact apart ⟨_, _, v, v', ne, (written_root o ..).symm.trans a, (written_root o ..).symm.trans a', e⟩
  | _ => exact (c trivial).elim
end Clashing
open Locking Clashing in
theorem clashes : Clashes := fun Γ π R₀ C z E σ α RE H s p Q _ _ _ hp F le => by
  rw [mean_outcome, mean_outcome, ← mean_add_const]
  refine mean_mono _ fun u _ => (follows (I := fun n s t => Clash s.1.2 ∨ s = t ∧ s.1.1.Fine C 3 ∧ Filled s.1.1 s.1.2 ∧ s.1.2.size + (n : ℕ∞) ≤ Q)
    (pot := fun n s _ => ind (Clash s.1.2) + n * (Q * (1 / 2 ^ 512))) (fun _ => le _) (fun _ => le _) (fun n a s t _ => ?_) (fun x n s t G G' c i one next => ?_) hp
    (.inr ⟨rfl, fine_start, fun _ _ _ a => (by cases a), by simp [Tab.size, Tab.dom]⟩)).trans (add_le_add_right (le_of_eq ?_) _)
  · exact le_self_add
  · by_cases apart : Clash s.1.2
    · exact (mean_le _ fun r _ => by cases r <;> [exact le _; exact one _]).trans (by rw [ind_pos apart]; exact le_self_add.trans le_add_self)
    obtain ⟨rfl, fine, full, size⟩ := i.resolve_left apart
    obtain ⟨⟨b, T⟩, s⟩ := s
    rcases x with y | x | v
    · simp only [world]
      split
      · next o =>
        rw [← step_eq fine full apart o, mean_map, mean_map]
        refine (mean_mono _ fun r hr => next r.1 (r.2, s) _ (.inr ⟨rfl, fine.step (b := (b, T)) o r hr, filled_step fine full o r hr, room size c (size_step (b := (b, T)) o r hr)⟩)).trans ?_
        rw [mean_add, mean_add_const, ind_neg apart, zero_add]
        refine add_le_add_right ((add_le_add_left (clash_step apart o ((add_le_add_right (Nat.cast_le.2 c) _).trans size)) _).trans_eq ?_) _
        rw [← add_mul, ← Nat.cast_add]; exact congrArg (fun k : ℕ => (k : ℝ≥0∞) * _) (Nat.add_sub_cancel' c)
      · exact le_self_add.trans_eq' (by simp)
    · simp only [world, mean_map, ← mean_add_const]
      exact mean_mono _ fun r _ => next r.1 ((b, T), r.2) _ (.inr ⟨rfl, fine, full, size⟩)
    · exact le_self_add.trans_eq' (by simp [world])
  · rw [ind_neg fun ⟨_, _, _, _, _, a, _⟩ => by cases a]
    simp [sq, div_eq_mul_inv, mul_assoc]

end Glaze.Game.Generated.Plants
