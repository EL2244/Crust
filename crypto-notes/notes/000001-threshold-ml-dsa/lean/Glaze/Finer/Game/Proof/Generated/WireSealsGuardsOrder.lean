import Glaze.Finer.Game.Proof.Generated.WireSealsGuardsStep
import Glaze.Finer.Game.Proof.Generated.WireSealsSane
-- A copy of `Glaze.Game.Proof.Generated.WireSealsGuardsOrder` for cells of 11 bits and more signers.
/-! # Without a clash, the calls of the desk come in order -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Guard
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {test : Pair → Prop} {n : Numbers} {Qr : ℕ} {z : Stock π R₀}
  {i : Party Γ.ρ} {run : ℕ} {d d' : Desk π test} {P : Name Γ → Prop} {α : Type}

/-- Runs with their views of step 1. -/
abbrev Views (Γ : Setting) := Finset ((Party Γ.ρ × ℕ) × Entries Γ.ρ)
def pairs (G : Views Γ) : Finset (Name Γ) := (G ×ˢ univ).image fun y => named y.1.2 y.1.1.1 y.2
theorem mem_pairs {G : Views Γ} {v} (h : ((i, run), v) ∈ G) (l) : named v i l ∈ pairs G := mem_image.2 ⟨(_, l), mem_product.2 ⟨h, mem_univ _⟩, rfl⟩
theorem pairs_mono {G G' : Views Γ} (h : G ⊆ G') : pairs G ⊆ pairs G' := image_subset_image (product_subset_product_left h)
variable (C R₀) in
structure Ord (G : Views Γ) (d : Desk π test) : Prop where
  odd : ¬ d.odd
  held : ∀ q ∈ G, d.first q.1 ≠ none ∧ ∀ r ∈ d.runOf q.1.1 q.1.2, r.trail ≠ [] ∧ r.trail.step 1 = q.2
  once : ∀ q ∈ G, ∀ q' ∈ G, q.1 = q'.1 → q = q'
  all : ∀ i ∉ C, ∀ run, ∀ r ∈ d.runOf i run, r.trail ≠ [] → ((i, run), r.trail.step 1) ∈ G
  dealt : ∀ v U l, d.dealt (v, U, l) ≠ none → ∃ i, Deals i U ∧ ∃ run s, d.first (i, run) = some (v i, s) ∧ ((i, run), v) ∈ G
  second : ∀ i ∉ C, ∀ v b, .inl ([v], b) ∈ d.board.signed i → ∀ U l, Deals i U → l ∉ U.1 → l ≠ i → l ∉ C → d.dealt (v, U, l) = some (b.tag.2 (U, l))
  runs : ∃ W : Finset (Party Γ.ρ × ℕ), (∀ p, d.first p ≠ none → p ∈ W) ∧ #W ≤ ∑ i, d.count i
  count : ∀ i, d.count i ≤ R₀
variable {G : Views Γ}
theorem Ord.card (h : Ord R₀ C G d) : #(pairs G) ≤ cap Γ R₀ := by
  obtain ⟨W, a, b⟩ := h.runs
  have c : #G ≤ #W := card_le_card_of_injOn (·.1) (fun q m => a _ (h.held q m).1) fun q m q' m' => h.once q m q' m'
  have e : ∑ i, d.count i ≤ Γ.ρ.N * R₀ := by simpa using sum_le_card_nsmul univ _ R₀ fun i _ => h.count i
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_fin, cap, sq, mul_right_comm]
  exact Nat.mul_le_mul_right _ (c.trans (b.trans e))
theorem Ord.mild (h : Ord R₀ C G d) (s : Mild C i run d d') : Ord R₀ C G d' := by
  have back (j run') : ∀ r' ∈ d'.runOf j run', ∃ r ∈ d.runOf j run', r'.trail.step 1 = r.trail.step 1 ∧ (r'.trail = [] ↔ r.trail = []) := by
    by_cases e : (j, run') = (i, run)
    · cases e; exact s.here
    · rw [s.others j run' e]; exact Kept.same
  refine ⟨fun o => h.odd (s.odd o), fun q m => ⟨s.first ▸ (h.held q m).1, fun r' m' => ?_⟩, h.once, fun j hj run' r' m' ne => ?_,
    by rw [s.dealt, s.first]; exact h.dealt, fun j hj v b m => ?_, by rw [s.first, s.count]; exact h.runs, s.count ▸ h.count⟩
  · obtain ⟨r, a, b, c⟩ := back _ _ r' m'
    exact ⟨mt c.1 ((h.held q m).2 r a).1, b.trans ((h.held q m).2 r a).2⟩
  · obtain ⟨r, a, b, c⟩ := back _ _ r' m'
    exact b ▸ h.all j hj run' r a (mt c.2 ne)
  · rw [s.dealt]; exact h.second j hj v b ((s.signed j hj _ m).resolve_right fun t => t.2 v b rfl)
theorem deals_unique {j : Party Γ.ρ} {U} (h : Deals i U) (h' : Deals j U) : j = i := WithTop.coe_injective (h'.symm.trans h)
theorem hidden_of (h : Sane C z d) {v : Entries Γ.ρ} (s : ∀ l ∉ C, .inl ([], v l) ∈ d.board.signed l) (hi : i ∉ C) (l) (hl : l ∉ C) (ne : l ≠ i) :
    Hidden C z (named v i l) := by
  have key {a b : Party Γ.ρ} (ha : a ∉ C) (hb : b ∉ C) (lt : a < b) : Hidden C z (v, a, b) := by
    obtain ⟨run, t, f⟩ := h.firsts a ha _ (s a ha)
    obtain ⟨j, e⟩ := h.links a run _ f b hb lt.ne'
    exact .inl ⟨hb, (j, a, b), ha, lt, rfl, by rw [e, π.back]⟩
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [named, min_eq_right lt.le, max_eq_left lt.le]; exact key hl hi lt
  · rw [named, min_eq_left lt.le, max_eq_right lt.le]; exact key hi hl lt

/-! ## Steps 2 and 3 -/
theorem dealing_safe {v r s} (h : Ord R₀ C G d) (u : Unique d) (c : ¬ d.clash) (e : d.runOf i run = some r) (t : r.trail = [])
    (f : d.first (i, run) = some (r.own, s)) (hid : (∀ l, .inl ([], v l) ∈ d.board.signed l) → ∀ l ∉ C, l ≠ i → Hidden C z (named v i l)) :
    Safe (· ∈ pairs (insert ((i, run), v) G)) (dealing C n Qr 0 z i run v d) fun y => Ord R₀ C (insert ((i, run), v) G) y.2 := by
  have out (q) (m : q ∈ G) : q.1 ≠ (i, run) := fun a => by
    obtain ⟨⟨j, k⟩, w⟩ := q; cases a; exact ((h.held _ m).2 r e).1 t
  have free (o : v i = r.own) (U l) (a : Deals i U) : d.dealt (v, U, l) = none := by
    by_contra b
    obtain ⟨j, a', run', s', f', m⟩ := h.dealt v U l b
    cases deals_unique a a'
    exact out _ m (by rw [u.2 c i run' run _ _ f' f (by rw [o])])
  have fin {d' : Desk π test} {A : PieceSet Γ.ρ × Party Γ.ρ → Prop} {σ : PieceSet Γ.ρ × Party Γ.ρ → B32} (odd : ¬ d'.odd) (fi : d'.first = d.first)
      (co : d'.count = d.count) (ot : ∀ j run', (j, run') ≠ (i, run) → d'.runOf j run' = d.runOf j run') (he : ∀ r' ∈ d'.runOf i run, r'.trail = [v])
      (de : ∀ y, d'.dealt y = if y.1 = v ∧ A y.2 then some (σ y.2) else d.dealt y) (hA : ∀ x, A x → v i = r.own ∧ Deals i x.1)
      (sg : ∀ j ∉ C, ∀ a ∈ d'.board.signed j, a ∈ d.board.signed j ∨ j = i ∧ a = .inl ([v], { tag := (fun _ => [], σ) }) ∧
        ∀ U l, Deals i U → l ∉ U.1 → l ≠ i → l ∉ C → A (U, l)) : Ord R₀ C (insert ((i, run), v) G) d' := by
    refine ⟨odd, fun q m => ?_, fun q m q' m' a => ?_, fun j hj run' r' m ne => ?_, fun w U l a => ?_, fun j hj w b m U l a₁ a₂ a₃ a₄ => ?_,
      by rw [fi, co]; exact h.runs, co ▸ h.count⟩
    · rcases mem_insert.1 m with rfl | m
      · exact ⟨by rw [fi, f]; simp, fun r' m' => by rw [he r' m']; exact ⟨by simp, rfl⟩⟩
      · rw [fi, ot _ _ (out q m)]; exact h.held q m
    · rcases mem_insert.1 m with rfl | m <;> rcases mem_insert.1 m' with rfl | m'
      exacts [rfl, absurd a.symm (out _ m'), absurd a (out _ m), h.once q m q' m' a]
    · by_cases q : (j, run') = (i, run)
      · cases q; rw [he r' m]; exact mem_insert_self ..
      · exact mem_insert_of_mem (h.all j hj run' r' (ot _ _ q ▸ m) ne)
    · rw [de] at a; rw [fi]; split_ifs at a with b
      · obtain ⟨rfl, b⟩ := b; exact ⟨i, (hA _ b).2, run, s, by rw [f, ← (hA _ b).1], mem_insert_self ..⟩
      · obtain ⟨j, a₁, k, s', a₂, a₃⟩ := h.dealt w U l a; exact ⟨j, a₁, k, s', a₂, mem_insert_of_mem a₃⟩
    · rw [de]
      rcases sg j hj _ m with m | ⟨rfl, q, all⟩
      · have := h.second j hj w b m U l a₁ a₂ a₃ a₄
        rw [if_neg, this]
        rintro ⟨rfl, b⟩
        rw [free (hA _ b).1 U l (hA _ b).2] at this; cases this
      · cases q; exact if_pos ⟨rfl, all U l a₁ a₂ a₃ a₄⟩
  refine (play_deal e t free).bind fun y ⟨p, ml⟩ => (Safe.any (only_pads _ _) fun _ => trivial).bind fun pd _ => Safe.bind (Q := fun _ => True)
    (.any (by exact only_across fun x => Only.ite trivial (Only.ite trivial (Only.ite (Only.map (only_ask (mem_pairs (mem_insert_self ..) x.2))) fun _ => trivial)))
      fun _ => trivial) fun σ _ => ?_
  rcases p.here with q | ⟨q, own, sg⟩
  · have no : ¬ ∃ r ∈ ((y.2.game.state i).1 run).1, r.dealt := by rw [show ((y.2.game.state i).1 run).1 = none from q]; simp
    refine Safe.mono (act_idle fun r m => by cases q.symm.trans m) fun w b =>
      fin (A := fun _ => False) (σ := σ) (fun o => ?_) (b.first.trans p.first) (b.count.trans p.count) (fun j k ne => (b.others j k ne).trans (p.others j k ne))
        (fun r m => by rw [b.here] at m; cases m) (fun x => ?_) (fun _ => False.elim) fun j hj a m => .inl ?_
    · rcases b.odd o with o | ⟨_, o, -⟩; exacts [h.odd (p.odd o), no o.1]
    · rw [b.dealt, if_neg (by simp), ← p.dealt]; exact if_neg fun o => no o.2.1
    · exact (p.signed j hj a ((b.signed j hj a m).resolve_right (·.2))).resolve_right (·.2)
  · have ok : ∃ r ∈ ((y.2.game.state i).1 run).1, r.dealt := ⟨_, q, rfl⟩
    refine Safe.mono (act_seal (r := { r with trail := [v], dealt := true }) (by exact q) rfl) fun w b =>
      fin (A := fun x => (∃ r ∈ ((y.2.game.state i).1 run).1, r.dealt) ∧ Deals i x.1 ∧ x.2 ∉ x.1.1 ∧ x.2 ≠ i ∧ x.2 ∉ C) (σ := σ) (fun o => ?_)
        (b.first.trans p.first) (b.count.trans p.count) (fun j k ne => (b.others j k ne).trans (p.others j k ne))
        b.here (fun x => by rw [b.dealt, ← p.dealt]; dsimp only [Desk.flag]; congr) (fun _ a => ⟨own, a.2.1⟩) fun j hj a m => ?_
    · rcases b.odd o with o | ⟨x, a, o | o | o⟩
      · exact h.odd (p.odd o)
      · exact o (p.dealt ▸ free own x.1 x.2 a.2.1)
      · exact ml (by simp [q]) x.1 x.2 a.2.1 a.2.2.1 o
      · exact o (hid sg _ a.2.2.2.2 a.2.2.2.1)
    · exact (b.signed j hj a m).imp (fun m => (p.signed j hj a m).resolve_right (·.2)) fun m => ⟨m.1, m.2, fun U l a b c d => ⟨ok, a, b, c, d⟩⟩
theorem reading_safe {r es} (h : Ord R₀ C G d) (hi : i ∉ C) (e : d.runOf i run = some r) (t : r.trail.length = 1) (own : Owns C z i d (r.trail.step 1)) :
    Safe (· ∈ pairs G) (reading C n Qr 0 z i run r.trail es d) fun y => Ord R₀ C G y.2 := by
  have ne : r.trail ≠ [] := fun a => by simp [a] at t
  have use := mem_pairs (h.all i hi run r e ne)
  refine (Safe.any (only_pads _ _) fun _ => trivial).bind fun p _ => Safe.bind (Q := fun _ => True)
    (.any (by exact only_across fun x => Only.ite (only_ask (use x.2)) trivial) fun _ => trivial) fun q _ => Safe.mono (act_next fun r' m => ?_) fun y => Ord.mild (h.mild (i := i) (run := run) ?_)
  · cases e.symm.trans m; exact ⟨ne, own, use⟩
  · refine ⟨?_, rfl, rfl, rfl, fun j _ a m => .inl m, fun _ _ _ => rfl, Kept.same⟩
    rintro (o | ⟨x, ⟨-, sg, a, b, c, c'⟩, o | o⟩)
    · exact o
    · obtain ⟨v, tv⟩ := List.length_eq_one_iff.1 t
      rw [tv] at sg o
      exact absurd (h.second x.2 c' v _ (sg x.2) x.1 i a b c.symm hi) o
    · exact absurd (own.2 _ c' c) o

/-! ## All moves -/
theorem Ord.keygen (h : Ord R₀ C G d) (f : d.first (i, run) = none) (lt : d.count i < R₀)
    (s : Step C i run Tame (∀ r' ∈ ·, r'.trail = []) { d with count := update d.count i (d.count i + 1) } d') {d'' : Desk π test}
    (e : d''.odd = d'.odd ∧ d''.game = d'.game ∧ d''.dealt = d'.dealt ∧ d''.count = d'.count ∧ ∀ p ≠ (i, run), d''.first p = d'.first p) : Ord R₀ C G d'' := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e
  have fi (p) (ne : p ≠ (i, run)) : d''.first p = d.first p := (e₅ p ne).trans (congrFun s.first p)
  have ru (j k) : d''.runOf j k = d'.runOf j k := by simp only [Desk.runOf, e₂]
  have out (q) (m : q ∈ G) : q.1 ≠ (i, run) := fun a => (h.held q m).1 (a ▸ f)
  have co : d''.count = update d.count i (d.count i + 1) := e₄.trans s.count
  refine ⟨fun o => h.odd (s.odd (e₁ ▸ o)), fun q m => ?_, h.once, fun j hj k r m ne => ?_, fun v U l a => ?_, fun j hj v b m => ?_, ?_, fun j => ?_⟩
  · rw [fi _ (out q m), ru, s.others _ _ (out q m)]; exact h.held q m
  · rw [ru] at m
    by_cases q : (j, k) = (i, run)
    · cases q; exact absurd (s.here r m) ne
    · exact h.all j hj k r (s.others _ _ q ▸ m) ne
  · rw [e₃, s.dealt] at a
    obtain ⟨j, a₁, k, s', a₂, a₃⟩ := h.dealt v U l a
    exact ⟨j, a₁, k, s', (fi _ (out _ a₃)).trans a₂, a₃⟩
  · rw [e₃, s.dealt]
    exact h.second j hj v b ((s.signed j hj _ (by simpa only [Desk.board, e₂] using m)).resolve_right fun t => t.2 v b rfl)
  · obtain ⟨W, a, b⟩ := h.runs
    refine ⟨insert (i, run) W, fun p m => ?_, (card_insert_le ..).trans ?_⟩
    · by_cases q : p = (i, run); exacts [q ▸ mem_insert_self .., mem_insert_of_mem (a p (fi p q ▸ m))]
    · rw [co, sum_update_of_mem (mem_univ i), ← sum_erase_add _ _ (mem_univ i), ← sdiff_singleton_eq_erase] at *; omega
  · rw [co]; by_cases q : j = i
    · subst q; rw [update_self]; exact lt
    · rw [update_of_ne q]; exact h.count j
theorem Step.mild {T} (s : Step C i run (fun _ => False) T d d') (t : ∀ o, T o → o = none) : Mild C i run d d' :=
  ⟨s.1, s.2, s.3, s.4, fun j hj a m => .inl ((s.5 j hj a m).resolve_right (·.2)), s.6, t _ s.7 ▸ Kept.none⟩
theorem working_safe {x} (sane : Sane C z d) (c : ¬ d.clash) (h : Ord R₀ C G d) (ad : Admits C test n Qr R₀ d.log i run x) :
    ∃ G', G ⊆ G' ∧ Safe (· ∈ pairs G') (working C n Qr 0 z i run x d) fun y => Ord R₀ C G' y.2 := by
  have hi := ad.1
  have h₀ : Ord R₀ C G { d with register.fixed := True } := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
  have ent (a) : Ord R₀ C G (Desk.enter C { d with register.fixed := True } a) :=
    h.mild (i := i) (run := run) ⟨id, rfl, rfl, rfl, fun j hj b m => .inl (by simpa [Desk.enter, Desk.board, Desk.setBoard, hj] using m), fun _ _ _ => rfl, Kept.same⟩
  have idle {t} : Safe (· ∈ pairs G) (acting C n Qr 0 z i run (.inr (.seal (fun _ => [], 0))) t { d with register.fixed := True }) fun y => Ord R₀ C G y.2 :=
    Safe.mono (act_idle (by exact sane.idle i hi run)) fun _ s => h₀.mild (s.mild fun _ => id)
  unfold working; dsimp only; split
  · refine ⟨G, Subset.refl _, ?_⟩
    split_ifs
    · refine Safe.bind (Q := fun _ => True) (.any ?_ fun _ => trivial) fun e _ => (act_keygen ..).bind fun y s => .pure ?_
      · refine Only.each fun l => Only.ite trivial ?_
        split_ifs; exacts [trivial, Only.map (only_closed _)]
      · have f : d.first (i, run) = none := by
          by_contra a; obtain ⟨-, t, b⟩ := sane.started i run a; exact ad.2.2 rfl t b
        refine h₀.keygen f ((sane.count i).trans_lt (Keeping.admits_starts n Qr ad)) s ?_
        dsimp only; split
        · exact ⟨rfl, rfl, rfl, rfl, fun p ne => update_of_ne ne ..⟩
        · exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    · exact .pure h₀
  · rename_i t ne
    exact ⟨G, Subset.refl _, (act_command t _ (by cases t <;> simp_all)).mono fun _ => h₀.mild⟩
  · exact ⟨G, Subset.refl _, (act_session ..).mono fun _ => h₀.mild⟩
  · refine ⟨G, Subset.refl _, ?_⟩
    cases (d.view (i, run)).bind (·.2) with
    | none => exact (act_last _).mono fun _ => h₀.mild
    | some a => simp only [Option.elim_some]; split_ifs; exacts [(act_last _).mono fun _ => (ent _).mild, idle]
  · rename_i es sigs
    rw [sane.view i hi run]
    rcases e : d.runOf i run with _ | r
    · exact ⟨G, Subset.refl _, .pure h₀⟩
    obtain ⟨b, s, f, o₁, o₂⟩ := sane.own i hi run r e
    have own (ne : r.trail ≠ []) : Owns C z i d (r.trail.step 1) :=
      ⟨⟨run, s, by rw [f, (o₂ ne).1]⟩, hidden_of sane (fun l _ => (o₂ ne).2 l) hi⟩
    simp only [Option.map_some, Option.elim_some]
    split_ifs with k t₀ t₁
    · have t := List.length_eq_zero_iff.1 t₀
      exact ⟨_, subset_insert .., dealing_safe (ent _) sane.unique c e t (by rw [(o₁ t).1]; exact f) fun sg =>
        hidden_of sane (fun l hl => by simpa [Desk.enter, Desk.board, Desk.setBoard, hl] using sg l) hi⟩
    · exact ⟨G, Subset.refl _, reading_safe (ent _) hi e t₁ (own fun a => t₀ (by simp [a]))⟩
    · have ne : r.trail ≠ [] := fun a => t₀ (by simp [a])
      exact ⟨G, Subset.refl _, (act_next fun r' m => by cases e.symm.trans m; exact ⟨ne, own ne, mem_pairs (h.all i hi run r e ne)⟩).mono fun _ => (ent _).mild⟩
    · exact ⟨G, Subset.refl _, idle⟩

end Glaze.Game.Generated.Seal.Guard
