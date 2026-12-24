import Ml87.Glaze.Centred.Proof.Plants.Safe
-- A copy of `Glaze.Centred.Proof.Plants.Fine` at the constants of ML-DSA-87.
/-! # What the notes of the safe keep -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)}

/-! ## Results on all paths -/
section
variable {Q : Type} {V : Q → Type} {P : α → Prop} {S : β → Prop}
theorem lv_all (p : Prog Q V α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem lv_bind {p : Prog Q V α} {f : α → Prog Q V β} (h : Leaves P p) (hf : ∀ a, P a → Leaves S (f a)) : Leaves S (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem lv_seq (p : Prog Q V α) {f : α → Prog Q V β} (hf : ∀ a, Leaves S (f a)) : Leaves S (p >>= f) := lv_bind (lv_all p fun _ => trivial) fun a _ => hf a
theorem lv_map {p : Prog Q V α} {f : α → β} (h : Leaves (fun a => S (f a)) p) : Leaves S (f <$> p) := lv_bind h fun _ a => a
theorem lv_each {k : ℕ} {f : Fin k → Prog Q V α} {P : Fin k → α → Prop} (h : ∀ l, Leaves (P l) (f l)) : Leaves (fun v => ∀ l, P l (v l)) (each k f) := by
  induction k with
  | zero => exact fun l => l.elim0
  | succ k ih => exact lv_bind (h 0) fun a p => lv_bind (ih fun l => h l.succ) fun v q l => Fin.cases p q l
end

variable (C) in
/-- The notes of the safe. The last part holds from level 4 on. -/
structure Notes.Fine (k : ℕ) (b : Notes π Γ.ρ) : Prop where
  owner : ∀ sid i cm, b.owner (sid, i) = some cm ↔ (b.sec (i, cm)).sid = some sid
  stage : ∀ i cm, ((b.sec (i, cm)).stage ≠ 0 → i ∉ C) ∧ ((b.sec (i, cm)).sid ≠ none → 3 ≤ (b.sec (i, cm)).stage) ∧
    ((b.sec (i, cm)).stage = 3 ∨ (b.sec (i, cm)).stage = 4 → (b.sec (i, cm)).sid ≠ none)
  origin : ∀ i cm V, ((b.sec (i, cm)).origin V ≠ none → C ⊆ V.1 ∧ i ∉ V.1) ∧ ((b.sec (i, cm)).stage ≠ 0 → C ⊆ V.1 → Deals i V → (b.sec (i, cm)).origin V = some cm)
  met : 4 ≤ k → ∀ i cm sid, (b.sec (i, cm)).stage = 4 → (b.sec (i, cm)).sid = some sid → ∀ l ∉ C, ∃ cm', b.owner (sid, l) = some cm' ∧
    (b.sec (i, cm)).name sid {i, l} = (b.sec (l, cm')).name sid {i, l}
variable {k : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {b b' : Notes π Γ.ρ}
theorem fine_start : ({} : Notes π Γ.ρ).Fine C k := ⟨by simp, by simp, by simp, by simp⟩
/-- One run changes. -/
theorem Notes.Fine.change (h : b.Fine C k) {i cm} {s : Sec π Γ.ρ} (e : b'.sec = update b.sec (i, cm) s) (hi : i ∉ C)
    (owner : ∀ sid l cm', b'.owner (sid, l) = some cm' ↔ if (l, cm') = (i, cm) then s.sid = some sid else b.owner (sid, l) = some cm')
    (stage : (s.sid ≠ none → 3 ≤ s.stage) ∧ (s.stage = 3 ∨ s.stage = 4 → s.sid ≠ none))
    (origin : ∀ V, (s.origin V ≠ none → C ⊆ V.1 ∧ i ∉ V.1) ∧ (C ⊆ V.1 → Deals i V → s.origin V = some cm))
    (same : (b.sec (i, cm)).sid ≠ none → s.name = (b.sec (i, cm)).name ∧ s.sid = (b.sec (i, cm)).sid)
    (met : 4 ≤ k → ∀ sid, s.stage = 4 → s.sid = some sid → (b.sec (i, cm)).sid = some sid ∧ ∀ l ∉ C, l ≠ i → ∃ cm', b.owner (sid, l) = some cm' ∧
      s.name sid {i, l} = (b.sec (l, cm')).name sid {i, l}) : b'.Fine C k := by
  have keep {sid l cm'} (o : b.owner (sid, l) = some cm') : b'.owner (sid, l) = some cm' ∧ (b'.sec (l, cm')).name = (b.sec (l, cm')).name := by
    rw [owner, e]
    by_cases c : (l, cm') = (i, cm)
    · cases c
      have a := (h.owner ..).1 o
      obtain ⟨p, q⟩ := same (by simp [a])
      simp [p, q, a]
    · simp [c, o]
  refine ⟨fun sid l cm' => ?_, fun l cm' => ?_, fun l cm' V => ?_, fun k4 l cm' sid a b l' hl => ?_⟩
  · rw [owner, e]; split
    · next c => rw [c, update_self]
    · next c => rw [update_of_ne c, h.owner]
  · rw [e]; by_cases c : (l, cm') = (i, cm)
    · cases c; rw [update_self]; exact ⟨fun _ => hi, stage⟩
    · rw [update_of_ne c]; exact h.stage ..
  · rw [e]; by_cases c : (l, cm') = (i, cm)
    · cases c; rw [update_self]; exact ⟨(origin V).1, fun _ => (origin V).2⟩
    · rw [update_of_ne c]; exact h.origin ..
  · by_cases c : (l, cm') = (i, cm)
    · cases c
      by_cases d : l' = i
      · subst d; exact ⟨cm, (owner ..).2 (by simpa [e] using b), rfl⟩
      rw [e, update_self] at a b
      obtain ⟨cm'', o, n⟩ := (met k4 sid a b).2 l' hl d
      exact ⟨cm'', (keep o).1, by rw [(keep o).2, ← n, e, update_self]⟩
    · rw [e, update_of_ne c] at a b
      obtain ⟨cm'', o, n⟩ := h.met k4 l cm' sid a b l' hl
      exact ⟨cm'', (keep o).1, by rw [(keep o).2, ← n, e, update_of_ne c]⟩
theorem Notes.Fine.early (h : b.Fine C k) {i cm} (lt : (b.sec (i, cm)).stage < 3) : (b.sec (i, cm)).sid = none :=
  by_contra fun c => lt.not_ge ((h.stage i cm).2.1 c)
theorem Notes.Fine.still (h : b.Fine C k) {i cm} {o : Option Dig} (e : o = (b.sec (i, cm)).sid) (sid l cm') :
    b.owner (sid, l) = some cm' ↔ if (l, cm') = (i, cm) then o = some sid else b.owner (sid, l) = some cm' := by
  split
  · next c => cases c; rw [e, h.owner]
  · rfl
theorem Notes.Fine.code (h : b.Fine C k) {y} (o : b.Open C R₀ y) : Leaves (fun r => r.2.Fine C k) (code C k z u y b) := by
  cases y with
  | pub | root | use => exact lv_map (lv_all _ fun _ => h)
  | peek | put => exact h
  | deal i cm count keys =>
    have e := h.early (i := i) (cm := cm) (by rw [o.2.1]; norm_num)
    refine lv_seq _ fun s => lv_seq _ fun v => h.change rfl o.1 (h.still e.symm) (by simp) (fun V => ⟨fun c => ?_, fun a d => if_pos ⟨a, d⟩⟩) (fun c => (c e).elim) (by simp)
    have := by_contra fun d => c (if_neg d)
    exact ⟨this.1, Keys.deals_not_mem this.2⟩
  | take i cm cms parcels =>
    have e := h.early (i := i) (cm := cm) (by rw [o.2.1]; norm_num)
    have old V := (h.origin i cm V).2 (by rw [o.2.1]; norm_num)
    refine lv_seq _ fun got => h.change rfl o.1 (h.still ?_) ?_ (fun V => ?_) (fun c => (c e).elim) ?_ <;> split
    any_goals rfl
    any_goals simp [e]
    · refine ⟨fun a c => ⟨by_contra fun d => ?_, a⟩, fun a d => ?_⟩
      · have := mt (h.origin i cm V).1 fun x => d x.1
        simp_all
      · simp [old V a d, Keys.deals_not_mem d]
    · exact ⟨by simpa using (h.origin i cm V).1, old V⟩
  | greet i cm sid =>
    have e := h.early (i := i) (cm := cm) (by rw [o.2.1]; norm_num)
    refine lv_seq _ fun _ => lv_seq _ fun _ => h.change rfl o.1 (fun sid' l cm' => ?_) (by simp)
      (fun V => ⟨(h.origin i cm V).1, (h.origin i cm V).2 (by rw [o.2.1]; norm_num)⟩) (fun c => (c e).elim) (by simp)
    by_cases c : (sid', l) = (sid, i)
    · cases c; by_cases d : cm' = cm <;> simp [d, o.2.2, eq_comm]
    · dsimp only; rw [update_of_ne c]; split
      · next d => cases d; simp [h.owner, e]; rintro rfl; exact c rfl
      · rfl
  | meet i cm same =>
    obtain ⟨sid, e⟩ := Option.ne_none_iff_exists'.1 ((h.stage i cm).2.2 (.inl o.2))
    refine lv_bind (lv_each (P := fun l (ok : Prop) => 4 ≤ k → l ∉ C → l ≠ i → ok → ∃ cm', b.owner (sid, l) = some cm' ∧
      (b.sec (i, cm)).name sid {i, l} = (b.sec (l, cm')).name sid {i, l}) fun l => ?_) fun ok p =>
      h.change rfl o.1 (h.still rfl) ⟨fun _ => by dsimp only; split <;> norm_num, fun _ => by simp [e]⟩
        (fun V => ⟨(h.origin i cm V).1, (h.origin i cm V).2 (by rw [o.2]; norm_num)⟩) (fun _ => ⟨rfl, rfl⟩) fun k4 sid' a c => ?_
    · by_cases c : 4 ≤ k ∧ l ∉ C ∧ l ≠ i
      swap
      · exact lv_all _ fun _ a b d => (c ⟨a, b, d⟩).elim
      simp only [e, Option.getD_some, mem_erase, mem_univ, and_true, c.2.2, c.2.1, ne_eq, not_false_eq_true, if_true, show 2 ≤ k by omega,
        show k ≠ 2 by omega, show k ≠ 3 by omega, if_false]
      rcases b.owner (sid, l) with _ | cm'
      · exact fun _ _ _ f => f.elim
      · exact fun _ _ _ f => ⟨cm', rfl, f.1⟩
    · cases e.symm.trans c
      have all : ∀ l, ok l := by_contra fun d => by simp [d] at a
      exact ⟨e, fun l hl d => p l k4 hl d (all l)⟩
theorem Notes.Fine.step {b : Safe π Γ R₀} (h : b.1.Fine C k) {y} (o : b.1.Open C R₀ y) : ∀ r ∈ (step C k z u y b).support, r.2.1.Fine C k := by
  intro r hr
  cases y with
  | peek | put => cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | _ => obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact lawWith_leaves (h.code o) _ x hx
/-- Two runs on a name, one of which passed its test, read one name at each group that holds both parties. -/
theorem Notes.Fine.name (h : b.Fine C k) (k4 : 4 ≤ k) {i l cm cm' sid G} (s : (b.sec (i, cm)).stage = 4) (e : (b.sec (i, cm)).sid = some sid)
    (e' : (b.sec (l, cm')).sid = some sid) (hi : i ∈ G) (hl : l ∈ G) : (b.sec (i, cm)).name sid G = (b.sec (l, cm')).name sid G := by
  obtain ⟨cm'', o, n⟩ := h.met k4 i cm sid s e l ((h.stage l cm').1 (by have := (h.stage l cm').2.1 (by simp [e']); omega))
  cases o.symm.trans ((h.owner ..).2 e')
  have sub {V : PieceSet Γ.ρ} (d : Disjoint V.1 G) : Disjoint V.1 {i, l} := d.mono_right (by simp [insert_subset_iff, hi, hl])
  simp only [Sec.name, Prod.mk.injEq, true_and, funext_iff] at n ⊢
  refine ⟨fun V => ?_, fun V => ?_⟩ <;> by_cases d : Disjoint V.1 G
  · simpa only [d, sub d] using n.1 V
  · simp only [d, false_and, if_false]
  · simpa only [d, sub d] using n.2 V
  · simp only [d, if_false]
/-- At a group that meets `C` they hold the same seeds. -/
theorem Notes.Fine.among (h : b.Fine C k) (k4 : 4 ≤ k) {i l cm cm' sid G} (s : (b.sec (i, cm)).stage = 4) (e : (b.sec (i, cm)).sid = some sid)
    (e' : (b.sec (l, cm')).sid = some sid) (hi : i ∈ G) (hl : l ∈ G) (mixed : ¬ Disjoint G C) : among (b.sec (i, cm)).seeds G = among (b.sec (l, cm')).seeds G := by
  have n := congrArg (·.2.2.1) (h.name k4 s e e' hi hl)
  funext V
  by_cases d : Disjoint V.1 G
  · have none (i cm) : (b.sec (i, cm)).origin V = none := by_contra fun c => mixed (d.symm.mono_right ((h.origin i cm V).1 c).1)
    simpa only [Sec.name, Generated.among, d, none, and_self] using congrFun n V
  · simp only [Generated.among, d, if_false]
/-- At a small group of honest parties the name is hidden. -/
theorem Notes.Fine.hidden (h : b.Fine C k) (k4 : 4 ≤ k) (sz : Keys.Sizes Γ.ρ) (few : #C < Γ.ρ.T) {i cm sid G} (s : (b.sec (i, cm)).stage = 4)
    (e : (b.sec (i, cm)).sid = some sid) (hi : i ∈ G) (apart : Disjoint G C) (small : #G ≤ Γ.ρ.m) : ((b.sec (i, cm)).name sid G).Hidden := by
  obtain ⟨V, a, c, card⟩ := exists_subsuperset_card_eq (n := Γ.ρ.T - 1) (subset_compl_iff_disjoint_right.2 apart.symm) (by omega) (by
    have := sz.le; rw [card_compl, Fintype.card_fin]; rw [Row.m] at small; omega)
  obtain ⟨d, deals⟩ := Keys.exists_deals sz ⟨V, card⟩
  have out := Keys.deals_not_mem deals; have dis := subset_compl_iff_disjoint_right.1 c
  obtain ⟨cm', o, n⟩ := h.met k4 i cm sid s e d fun x => out (a x)
  have e' := (h.owner ..).1 o
  have := congrFun (congrArg (·.2.2.2) n) ⟨V, card⟩
  simp only [Sec.name, if_pos (show Disjoint V {i, d} by simp [out, disjoint_right.1 dis hi]),
    (h.origin d cm' _).2 (by have := (h.stage d cm').2.1 (by simp [e']); omega) a deals] at this
  exact ⟨⟨V, card⟩, by simp [Sec.name, dis, this]⟩

end Glaze.Game.Generated.Plants
