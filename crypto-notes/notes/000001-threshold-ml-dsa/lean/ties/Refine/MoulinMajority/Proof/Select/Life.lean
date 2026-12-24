import Refine.MoulinMajority.Proof.Select.Map
import MoulinMajority.Proof.Selection.All
open MoulinMajority
/-! # Runs of the selector, and the bounds -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset
variable {G : Setup} {ρ : ℕ}

theorem leave_congr {p q : Selector G} (h : p.disputes = q.disputes) (z : Search G) (e : ℤ) :
    ∀ l out, leave p z e l out = leave q z e l out
  | [], _ => rfl
  | i :: l, out => by simp only [leave, h, leave_congr h z e l]
def Same (q p : Selector G) : Prop := q = { p with matched := q.matched, allowed := q.allowed }
theorem prep_matched (p : Selector G) (M A) : Selector.prep ρ { p with matched := M, allowed := A } = { p.prep ρ with matched := M, allowed := A } := by
  unfold Selector.prep Selector.marked; dsimp only; split_ifs <;> rfl
theorem prep_kept (p : Selector G) : (p.prep ρ).matched = p.matched := by unfold Selector.prep; split_ifs <;> rfl
theorem pick_same {q p : Selector G} (h : Same q p) (z : Search G) :
    (q.pick ρ z).2 = (p.pick ρ z).2 ∧ Same (q.pick ρ z).1 (p.pick ρ z).1 ∧ ((p.pick ρ z).2.isSome → (q.pick ρ z).1 = (p.pick ρ z).1) ∧
      (q.matched = p.matched → (q.pick ρ z).1.matched = (p.pick ρ z).1.matched) := by
  rw [h]
  generalize q.matched = M, q.allowed = A
  have e : Selector.outOf ρ z { p.prep ρ with matched := M, allowed := A } = (p.prep ρ).outOf ρ z :=
    leave_congr (p := { p.prep ρ with matched := M, allowed := A }) (q := p.prep ρ) rfl z _ _ _
  have e2 : Selector.cand ρ z { p.prep ρ with matched := M, allowed := A } = (p.prep ρ).cand ρ z := rfl
  rw [pick_split, pick_split, prep_matched]
  simp only [e, e2, Same]
  cases Option.filter _ _ <;> simp [prep_kept]
theorem pick_prep (p : Selector G) (z : Search G) : Same (p.prep ρ) (p.pick ρ z).1 := by
  rw [pick_split, Same]; dsimp only
  cases Option.filter _ _ <;> rfl
theorem pick_allowed {p : Selector G} {z : Search G} {S} (h : (p.pick ρ z).2 = some S) : let A := (p.pick ρ z).1.allowed
    S <+: A ∧ A.Nodup ∧ ∀ i ∈ A, i ∈ G.members ρ := by
  rw [pick_split] at h ⊢; dsimp only at h ⊢
  cases hy : Option.filter _ _ with
  | none => rw [hy] at h; cases h
  | some y =>
    rw [hy] at h
    obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some (Option.filter_eq_some_iff.1 hy).1
    obtain ⟨U, -, rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain rfl := Option.some.inj h
    refine ⟨?_, sort_nodup _ _, fun i hi => (mem_sdiff.1 ((mem_sort _).1 hi)).1⟩
    split_ifs
    exacts [List.prefix_rfl, List.take_prefix _ _]
theorem pick_parties {p : Selector G} {z : Search G} {S} (h : (p.pick ρ z).2 = some S) : S.Nodup ∧ ∀ i ∈ S, i ∈ G.members ρ :=
  have ⟨a, b, c⟩ := pick_allowed h
  ⟨b.sublist a.sublist, fun i m => c i (a.subset m)⟩
theorem widen_between {p : Selector G} {W} (h : W <+: p.allowed) : W <+: (p.widen ρ W).1 ∧ (p.widen ρ W).1 <+: p.allowed := by
  unfold Selector.widen; dsimp only
  split_ifs
  · exact ⟨List.prefix_rfl, h⟩
  · exact ⟨List.prefix_take_iff.2 ⟨h, le_max_left _ _⟩, List.take_prefix _ _⟩
theorem Picks.life {L K T : Finset (Party G)} {q q' : Selector G} {o b} (h : Picks ρ T q o b q') :
    ∀ {m p}, History ρ L K m p → Same q p → (∀ i ∈ G.members ρ, i ∉ T → i ∈ K) →
    ∃ m' p' z, m ≤ m' ∧ History ρ L K m' p' ∧ Same q' (p'.pick ρ z).1 ∧
      (b = false → (p'.pick ρ z).2 = o) ∧ (o.isSome → b = false ∧ q' = (p'.pick ρ z).1) ∧
      (q.matched = p.matched → b = false → q'.matched = (p'.pick ρ z).1.matched) := by
  induction h with
  | stop =>
    intro m p hl e _
    refine ⟨m, p, textSearch, le_rfl, hl, ?_, by simp, by simp, by simp⟩
    rw [e, prep_matched, pick_prep p textSearch]; rfl
  | none z hz =>
    intro m p hl e _
    exact ⟨m, p, z, le_rfl, hl, (pick_same e z).2.1, fun _ => (pick_same e z).1.symm.trans hz, by simp, fun x _ => (pick_same e z).2.2.2 x⟩
  | some z hz _ =>
    intro m p hl e _
    have := (pick_same e z).1.symm.trans hz
    exact ⟨m, p, z, le_rfl, hl, (pick_same e z).2.1, fun _ => this, fun _ => ⟨rfl, (pick_same e z).2.2.1 (by simp [this])⟩,
      fun x _ => (pick_same e z).2.2.2 x⟩
  | @again T q W S o b q' z hz eS hS _ ih =>
    intro m p hl e hK
    have h1 : (p.pick ρ z).2 = Option.some W := (pick_same e z).1.symm.trans hz
    have h2 : (q.pick ρ z).1 = (p.pick ρ z).1 := (pick_same e z).2.2.1 (by simp [h1])
    obtain ⟨a1, a2, a3⟩ := pick_allowed h1
    rw [h2] at eS ih
    obtain ⟨w1, w2⟩ : W <+: S ∧ S <+: (p.pick ρ z).1.allowed := eS ▸ widen_between a1
    have hf : Finding.FairOn ρ L K W S { silent := S.filter (· ∉ T) } := by
      refine ⟨⟨by simp, by simp, ⟨(a2.sublist w2.sublist).filter _, fun i hi => ?_⟩, by simp⟩, ⟨by simp, by simp, by simp, by simp⟩, .inr (.inr (.inl ?_))⟩
      · obtain ⟨h3, h4⟩ := List.mem_filter.1 hi
        exact ⟨h3, hK i (a3 i (w2.subset h3)) (by simpa using h4)⟩
      · obtain ⟨i, h3, h4⟩ := hS
        exact List.ne_nil_of_mem (List.mem_filter.2 ⟨h3, by simpa using h4⟩)
    obtain ⟨m', p', z', h3, h4, h5, h6, h7, h8⟩ := ih (History.fails z (p.pick ρ z).1.failed hl h1 w1 w2 hf) rfl
      fun i hi hT => hK i hi fun x => hT (mem_union_left _ x)
    exact ⟨m', p', z', by omega, h4, h5, h6, h7, fun _ => h8 rfl⟩
theorem Picks.all {T : Finset (Party G)} {p p' : Selector G} {o b} (h : Picks ρ T p o b p') (hT : G.members ρ ⊆ T) :
    (b = true ∧ o = Option.none ∧ p' = p.prep ρ) ∨ (b = false ∧ ∃ z, p.pick ρ z = (p', o)) := by
  cases h with
  | stop => exact .inl ⟨rfl, rfl, rfl⟩
  | none z hz => exact .inr ⟨rfl, z, Prod.ext rfl hz⟩
  | some z hz _ => exact .inr ⟨rfl, z, Prod.ext rfl hz⟩
  | again z hz eS hS _ =>
    obtain ⟨i, h1, h2⟩ := hS
    obtain ⟨a1, -, a3⟩ := pick_allowed hz
    exact absurd (hT (a3 i ((widen_between a1).2.subset (eS ▸ h1)))) h2
theorem of_ok {α : Type} {f : Result α} {Q : α → Prop} {a : α} (h : f ⦃ Q ⦄) (e : f = ok a) : Q a := by
  rw [e] at h; exact (spec_ok _).1 h
theorem new_ok {n t attempts : Usize} {P} (e : select.Selector.new n t attempts = ok P) : 1 ≤ t.val ∧ t.val ≤ n.val ∧ n.val ≤ 128 := by
  unfold select.Selector.new select.Selector.with massert at e
  simp only [lift, bind_tc_ok] at e
  obtain ⟨j, ej, -⟩ := spec_imp_exists (Usize.div_spec (core.num.Usize.saturating_sub t 1#usize) (y := 2#usize) (by simp))
  rw [ej, bind_tc_ok] at e
  split_ifs at e with h1 h2 h3 <;> first | exact ⟨h1, h2, h3⟩ | simp at e
variable {σ : ℕ → Party G} {n t : ℕ}
theorem Linked.out {K : Finset (Party G)} {linked} (R : Committee G ρ n t σ) (h : Linked σ n K linked) :
    ∀ i ∈ G.members ρ, i ∉ (partiesOf σ linked.val).toFinset → i ∈ K := fun i hi hT => by
  rw [R.on] at hi
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hi
  refine h.2 s hs fun x => hT ?_
  rw [partiesOf_toFinset]; exact mem_image_of_mem _ (List.mem_toFinset.2 x)
theorem pick_life (H : PlanMeets) {L K : Finset (Party G)} {attempts m P p linked o P'} (R : Committee G ρ n t σ) (hs : Sound n t attempts P)
    (hl : History ρ L K m p) (e : Same (planner σ P) p) (hk : Linked σ n K linked)
    (hp : select.Selector.pick P linked = ok (o, P')) : Sound n t attempts P' ∧ (∀ k ∈ o, Given n attempts P' k) ∧
    (P'.bounded = true → Hard n t P') ∧
    ∃ m' p' z, m ≤ m' ∧ History ρ L K m' p' ∧ Same (planner σ P') (p'.pick ρ z).1 ∧
      (P'.bounded = false → (p'.pick ρ z).2 = o.map (partiesOf σ ·.parties.val)) ∧
      (∀ k ∈ o, P'.bounded = false ∧ planner σ P' (partiesOf σ k.allowed.val) = (p'.pick ρ z).1) ∧
      ((planner σ P).matched = p.matched → P'.bounded = false → (planner σ P').matched = (p'.pick ρ z).1.matched) := by
  obtain ⟨h1, h2, ⟨a', ha, h3⟩, h4⟩ := of_ok (H.pick G ρ n t σ attempts P [] linked R hs hk.1) hp
  obtain ⟨m', p', z, h5, h6, h7, h8, h9, h10⟩ := h3.life hl e (hk.out R)
  refine ⟨h1, h2, h4, m', p', z, h5, h6, ?_, h8, fun k x => ha k x ▸ h9 (by rw [show o = some k from x]; rfl), h10⟩
  exact congrArg (fun q : Selector G => { q with allowed := [] }) h7
theorem after_pick (H : PlanMeets) {attempts P' Q a} {p : Selector G} (h1 : Sound n t attempts P') (h6 : planner σ P' a = p)
    (hQ : Q = P' ∨ select.Selector.signed P' = ok Q) :
    Sound n t attempts Q ∧ Q.suspects = P'.suspects ∧ planner σ Q a = { p with failed := Q.failed } := by
  rcases hQ with rfl | hQ
  · exact ⟨h1, rfl, by rw [← h6]; rfl⟩
  · refine ⟨(of_ok (H.signed G σ _ _ _ _ a h1) hQ).1, ?_⟩
    obtain rfl : { P' with failed := false } = Q := by simpa only [select.Selector.signed, Result.ok.injEq] using hQ
    exact ⟨rfl, by rw [← h6]; rfl⟩
theorem same_of {P : select.Selector} {a} {p : Selector G} (h : planner σ P a = p) : Same (planner σ P) p ∧ (planner σ P).matched = p.matched := by
  subst h; exact ⟨rfl, rfl⟩
theorem lives_same (H : PlanMeets) {n t : Usize} {L K m P} (R : Committee G ρ n.val t.val σ) (h : Lived ρ σ n t L K m P) :
    (∃ attempts, Sound n.val t.val attempts P) ∧ ∃ m' p, m ≤ m' ∧ History ρ L K m' p ∧ Same (planner σ P) p ∧
      (n.val - t.val ≤ 12 → (planner σ P).matched = p.matched) := by
  induction h with
  | @start attempts P e =>
    obtain ⟨h1, h2, h3⟩ := new_ok e
    obtain ⟨h4, h5, -⟩ := of_ok (H.new G σ n t attempts h1 h2 h3) e
    exact ⟨⟨_, h4⟩, 0, {}, le_rfl, .start, (same_of h5).1, fun _ => (same_of h5).2⟩
  | picks _ hk e ih =>
    obtain ⟨⟨attempts, hs⟩, m', p, hm, hl, he, hx⟩ := ih
    obtain ⟨h1, -, h0, m'', p', z, h2, h3, h4, -, -, h5⟩ := pick_life H R hs hl he hk e
    exact ⟨⟨_, h1⟩, m'', _, by omega, .picks z h3, h4, fun x => h5 (hx x) (Bool.eq_false_iff.2 fun y => absurd (h0 y).1 (by omega))⟩
  | signs _ e ih =>
    obtain ⟨⟨attempts, hs⟩, m', p, hm, hl, he, hx⟩ := ih
    obtain ⟨h1, h2, -⟩ := of_ok (H.signed G σ _ _ _ _ [] hs) e
    exact ⟨⟨_, h1⟩, m', _, hm, .signs hl, by rw [h2, he]; rfl, fun x => by rw [h2]; exact hx x⟩
  | @chance m P linked k P' Q y P'' _ hk e hQ hy e' ih =>
    obtain ⟨⟨attempts, hs⟩, m', p, hm, hl, he, hx⟩ := ih
    obtain ⟨h1, hg, -, m'', p', z, h2, h3, -, h4, h5, -⟩ := pick_life H R hs hl he hk e
    obtain ⟨h5, h6⟩ := h5 _ rfl
    have := after_pick H h1 h6 hQ
    obtain ⟨h7, h8, -⟩ := of_ok (H.note G ρ _ _ σ _ _ (partiesOf σ k.allowed.val) _ _ _ R this.1 (hg _ rfl).indexed (this.2.1 ▸ (hg _ rfl).clear) hy) e'
    have u := same_of (p := Selector.note ρ (p'.pick ρ z).1 (partiesOf σ k.parties.val) {}) (h8.trans (by rw [this.2.2]; rfl))
    exact ⟨⟨_, h7⟩, m'', _, by omega, .chance z h3 (h4 h5), u.1, fun _ => u.2⟩
  | @fails m P linked k P' Q S y Y P'' _ hk e hQ hy w1 w2 hf e' ih =>
    obtain ⟨⟨attempts, hs⟩, m', p, hm, hl, he, hx⟩ := ih
    obtain ⟨h1, hg, -, m'', p', z, h2, h3, -, h4, h5, -⟩ := pick_life H R hs hl he hk e
    obtain ⟨h5, h6⟩ := h5 _ rfl
    have := after_pick H h1 h6 hQ
    obtain ⟨h7, h8, -⟩ := of_ok (H.note G ρ _ _ σ _ _ (partiesOf σ k.allowed.val) _ _ _ R this.1 (hg _ rfl).indexed (this.2.1 ▸ (hg _ rfl).clear) hy) e'
    rw [this.2.2] at h8
    have u := same_of h8
    exact ⟨⟨_, h7⟩, m'' + 1, _, by omega, .fails z Q.failed h3 (h4 h5) (w1.map _) (h6 ▸ w2.map _) hf, u.1, fun _ => u.2⟩
/-- A run of the code's selector is a run of the game's. -/
theorem lives_of (H : PlanMeets) : Lives := fun G ρ σ n t L K m P R h => by
  obtain ⟨s, m', p, a, b, c, d⟩ := lives_same H R h
  have e : planner σ P p.allowed = { p with matched := (planner σ P).matched } := congrArg (fun q : Selector G => { q with allowed := p.allowed }) c
  exact ⟨s, m', p, a, b, e, fun x => by rw [e, d x]⟩
theorem bounded_of (H : PlanMeets) : BoundedOnCode := by
  intro G ρ σ n t L K m P R hLK hK hL hc h
  obtain ⟨⟨attempts, hs⟩, m', p, hm, hl, he, -⟩ := lives_same H R h
  have hz := hs.sizes
  have hne : (G.members ρ).Nonempty := ⟨_, R.mem_on (s := 1) (mem_Icc.2 (by omega))⟩
  have B := fun m p => bounded G ρ L K m p R.ok hne hLK hK hL (by rw [R.t, R.card_on]; exact hc)
  obtain ⟨h1, -, h3⟩ := B m' p hl
  rw [R.t, R.card_on] at h3
  refine ⟨fun s h => h1 _ ?_, hm.trans h3, fun linked hk => ?_⟩
  · rw [show p.blamed = (planner σ P).blamed by rw [he]]; exact List.mem_map_of_mem h
  · obtain ⟨⟨o, P'⟩, e, -⟩ := spec_imp_exists (H.pick G ρ _ _ σ attempts P [] linked R hs hk.1)
    obtain ⟨-, -, h4, m'', p', z, -, h5, -, h6, -⟩ := pick_life H R hs hl he hk e
    rw [e, spec_ok]
    cases hb : P'.bounded
    · have := (B m'' p' h5).2.1 z
      rw [h6 hb] at this
      exact .inl (by simpa using this)
    · exact .inr ⟨hb, h4 hb⟩
theorem sure_of (H : PlanMeets) : SureOnCode := by
  intro G ρ σ n t L m P R hL h
  obtain ⟨-, m', p, -, hl, he, -⟩ := lives_same H R h
  obtain ⟨h1, h2⟩ := sure G ρ L m' p R.ok hL hl
  refine ⟨fun s h => h1 _ ?_, fun e h => ?_⟩
  · rw [show p.blamed = (planner σ P).blamed by rw [he]]; exact List.mem_map_of_mem h
  · have := h2 {σ e.1.val, σ e.2.val} (by rw [show p.disputes = (planner σ P).disputes by rw [he]]; exact List.mem_map_of_mem h)
    by_contra x
    simp_all
end Refine.Moulin.Plan
