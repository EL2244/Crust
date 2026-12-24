import Refine.Yedoma.Statement.StepForms
import Refine.Yedoma.Proof.Forms.Gates
import Refine.Yedoma.Proof.Forms.Rounding
import Refine.Yedoma.Proof.Batch.Still
/-! # The gifts of the rounding and of gates -/
namespace Refine.Yedoma.Proof.Forms
open Aeneas Aeneas.Std Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play Classical Deal
open Common (q Fq)
open Sign (vector)
open Refine.Yedoma.Proof.Batch (given_eq run_may run_look Still still_residues still_count all_some)

theorem turns_fold {α β σ τ : Type} {f : β → α → Does σ β} {P : α → τ → τ → Prop} (view : β → σ → τ) {l : List α}
    (h : ∀ a ∈ l, ∀ x s y t, f x a s = some (y, t) → P a (view x s) (view y t)) {x s y t} (e : l.foldlM f x s = some (y, t)) :
    Turns P l (view x s) (view y t) := by
  induction l generalizing x s with
  | nil => cases e; exact .nil _
  | cons a l ih =>
    obtain ⟨z, u, e1, e2⟩ := run_foldlM_cons.1 e
    exact .cons (h a (by simp) _ _ _ _ e1) (ih (fun c m => h c (by simp [m])) e2)
theorem turns_for {α σ : Type} {f : α → Does σ Unit} {P : α → σ → σ → Prop} {l : List α}
    (h : ∀ a ∈ l, ∀ s t, f a s = some ((), t) → P a s t) {s t} (e : l.forM f s = some ((), t)) : Turns P l s t :=
  turns_fold (fun _ s => s) (fun a m _ s _ t => h a m s t) (Deal.forM_as_fold l f ▸ e)

variable [X : Engine]
theorem still_known (m w) : Still (knownResidues m w) := .reads _ _
theorem moved_adds {a b x : List ℕ} {r t : X.Run} (e : Dealing.moved a b r = some (x, t)) : t = r ∧ Adds x a 1 b := by
  simp only [Dealing.moved, run_bind, run_need, run_pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, _, ⟨h, -, rfl⟩, rfl, rfl⟩ := e
  exact ⟨rfl, by simp; omega, fun l hl => by simp [hl, show l < b.length by omega]⟩

theorem shifted {D : Dealing} {me i here all r all' r'} (e : D.shift me i here all r = some (all', r')) :
    Shifted D me i here (all, r) (all', r') := by
  simp only [Dealing.shift, run_bind, run_entry] at e
  obtain ⟨x, _, ⟨hi, e0⟩, e⟩ := e
  cases e0
  refine ⟨_, List.getElem?_eq_getElem hi, ?_⟩
  generalize D.entries[i] = x at e
  rcases hs : x.source with _ | w <;> rw [hs] at e
  · cases e; rfl
  simp only [Option.elim, run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e ⊢
  obtain ⟨n, s, e1, _, u, e2, rfl, rfl⟩ := e
  have one : s = r ∧ if x.Knows me then ∃ ξ m, knownResidues q w r = some (ξ, r) ∧ Adds m ξ 1 here ∧ n = all.set i m else n = all := by
    unfold Dealing.note at e1
    split at e1
    · simp only [run_bind, run_need, run_map] at e1
      obtain ⟨_, _, ⟨-, e3⟩, ξ, t, e4, m, t', e5, e6⟩ := e1
      cases e3; cases e6
      obtain rfl := still_known _ _ _ _ _ e4
      obtain ⟨rfl, a⟩ := moved_adds e5
      exact ⟨rfl, by rw [if_pos ‹_›]; exact ⟨ξ, m, e4, a, rfl⟩⟩
    · cases e1; exact ⟨rfl, by rw [if_neg ‹_›]⟩
  obtain ⟨rfl, one⟩ := one
  refine ⟨one, ?_⟩
  rcases hd : x.side with _ | z <;> rw [hd] at e2
  · cases e2; rfl
  · change (residues q w >>= fun a => Dealing.moved a here >>= fun v => giveResidues z v) s = _ at e2
    obtain ⟨ξ, e3, e2⟩ := (still_residues _ _).run e2
    obtain ⟨v, t, e4, e5⟩ := run_bind.1 e2
    obtain ⟨rfl, a⟩ := moved_adds e4
    exact ⟨ξ, v, e3, a, e5⟩

theorem absorbed {D : Dealing} {me L d all r all' r'} (e : D.absorb me L d all r = some (all', r')) :
    Absorbed D me L d (all, r) (all', r') := by
  simp only [Dealing.absorb, run_bind, run_entry, run_need, run_map] at e
  obtain ⟨_, _, ⟨hi, e0⟩, _, _, ⟨-, e1⟩, ⟨a, k⟩, t, e, e2⟩ := e
  cases e0; cases e1; cases e2
  refine ⟨_, List.getElem?_eq_getElem hi, k, turns_fold (fun x s => (x.2, x.1, s)) ?_ e⟩
  rintro z - ⟨x, j⟩ s ⟨y, j'⟩ t e
  simp only [run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, _, e, ⟨rfl, rfl⟩, rfl⟩ := e
  exact ⟨rfl, shifted e⟩

omit X in
theorem images_form {A} {b : Mind} {first count f l} (e : b.images A first count f = some l) : b.Images A first count f l := by
  simp only [Mind.images, Option.map_eq_map, Option.map_eq_some_iff] at e
  obtain ⟨m, e, rfl⟩ := e
  have all := all_some e
  have len : m.length = count := by simpa using all.length_eq.symm
  have at' : ∀ a (h : a < m.length), ∃ K ∈ b.part (first + a) 0, ∃ F ∈ b.part (first + a) 1, ∃ u ∈ f K, ∃ v ∈ f F, m[a] ∈ times A u v :=
    fun a h => by
      have := (List.forall₂_iff_get.1 all).2 a (by simp; omega) h
      simp only [List.get_eq_getElem, List.getElem_range', one_mul, Option.bind_eq_bind, Option.bind_eq_some_iff] at this
      obtain ⟨K, h1, u, h2, F, h3, v, h4, h5⟩ := this
      exact ⟨K, h1, F, h3, u, h2, v, h4, h5⟩
  have each : ∀ x ∈ m, x.length = 1536 := fun x hx => by
    obtain ⟨a, h, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨_, _, _, _, _, _, _, _, t⟩ := at' a h
    exact (times_form _ _ _ _ t).1
  refine ⟨by rw [flatten_length each, len], fun a h => ?_⟩
  obtain ⟨K, h1, F, h2, u, h3, v, h4, t⟩ := at' a (by omega)
  refine ⟨K, h1, F, h2, u, h3, v, h4, ?_⟩
  rw [← (times_form _ _ _ _ t).2]
  funext n
  rw [flatten_get each (by omega) n.isLt, getElem!_pos m a (by omega)]
  simp [vector, List.getElem!_eq_getElem?_getD]

theorem differs {A} {b : Mind} (valid : b.p.Valid) {r r'} (e : b.differences A r = some ((), r')) :
    Turns (b.Differs A ·.2) b.layout.slots r r' := by
  refine turns_for ?_ e
  rintro ⟨_, l⟩ - s t e
  unfold Mind.Differs
  rcases hr : l.rounding with _ | ρ <;> simp only [hr] at e ⊢
  · cases e; rfl
  change (entry _ _ >>= _) s = _ at e
  simp only [run_bind, run_entry, run_look] at e
  obtain ⟨low, _, ⟨hi, e0⟩, ξ, _, ⟨⟨u, e1⟩, e2⟩, form, v, e3, e4⟩ := e
  cases e0; cases e2
  generalize hl : l.lots[l.lots.length - 1] = low at e3
  have := foldlM_keeps (fun k (form : List ℕ) t => t = s ∧ form.length = ξ.length ∧
    (∀ a < k, ∃ x, b.Image A (low.first + a) (some ·.y) x ∧ ∀ n : Fin (6 * 256),
      (form[rounded b.p low.count a n]! : Fq) = 4190208 + x n - ξ[rounded b.p low.count a n]!) ∧
    ∀ i, (∀ a < k, ∀ n < 1536, rounded b.p low.count a n ≠ i) → form[i]! = ξ[i]!) e3 ⟨rfl, rfl, nofun, fun _ _ => rfl⟩ ?_
  · obtain ⟨rfl, h⟩ := this
    simp only [List.length_range] at h
    exact ⟨low, by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi, hl]; rfl, ξ, u, form, e1, e4, h⟩
  rintro k hk old _ new t ⟨rfl, h1, h2, h3⟩ e
  simp only [List.length_range] at hk
  simp only [List.getElem_range, run_may, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨x, e5, e6⟩, rfl⟩ := e
  obtain ⟨g1, g2, g3⟩ := roundingForms.2.2.1 x _ old (fun n hn n' hn' c => (rounded_inj valid hk hk hn hn' c).2) new e6
  refine ⟨rfl, g1.trans h1, fun a ha => ?_, fun i hi => by rw [g3 i fun n hn => hi k (by omega) n hn, h3 i fun a ha => hi a (by omega)]⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 ha with c | rfl
  · obtain ⟨y, y1, y2⟩ := h2 a c
    refine ⟨y, y1, fun n => ?_⟩
    rw [g3 _ fun m hm z => by have := (rounded_inj valid hk (by omega) hm n.isLt z).1; omega, y2]
  · refine ⟨_, (images_form e5).2 0 Nat.one_pos, fun n => ?_⟩
    rw [g2 n n.isLt, h3 _ fun c hc m hm z => by have := (rounded_inj valid (by omega) hk hm n.isLt z).1; omega]
    simp

theorem led {A} {b : Mind} {run z points own} (e : b.ledWord A run z.2 = some (points, own)) (m : run.2.2[z.2]? = some z.1) (x : Mind.Noted) :
    b.Led A run z x ((x.1.1.set z.1 own, x.1.2 ++ [(z.1, points)]), x.2) := by
  have key : ∃ p y o, (if z.2 < run.2.2.length - 1 then b.images A run.1 run.2.1 (·.summands[z.2]?) else some []) = some p ∧
      b.d.entries[z.1]? = some y ∧ (if y.Knows b.me then b.images A run.1 run.2.1 (some ·.own) else some []) = some o ∧
      (if z.2 = run.2.2.length - 1 then lastWords b.p.codeOf o else some o) = some own ∧ p = points := by
    simp only [Mind.ledWord, m, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at e
    obtain ⟨_, -, e⟩ := e
    have last (p : List ℕ) (x : Option (List ℕ)) (c : Prop) [Decidable c] (e : x.bind (fun o => if c then (lastWords b.p.codeOf o).bind
        fun v => some (p, v) else (some o).bind fun v => some (p, v)) = some (points, own)) :
        ∃ o, x = some o ∧ (if c then lastWords b.p.codeOf o else some o) = some own ∧ p = points := by
      obtain ⟨o, h, e⟩ := Option.bind_eq_some_iff.1 e
      refine ⟨o, h, ?_⟩
      split at e <;> obtain ⟨v, h, e⟩ := Option.bind_eq_some_iff.1 e <;> cases e <;> simp [*]
    split at e <;> simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at e
    · obtain ⟨p, h1, y, h2, e⟩ := e
      split at e <;> obtain ⟨o, h3, h4⟩ := last _ _ _ e <;> exact ⟨p, y, o, by simp [*], h2, by simp [*], h4⟩
    · obtain ⟨y, h2, e⟩ := e
      split at e <;> obtain ⟨o, h3, h4⟩ := last _ _ _ e <;> exact ⟨[], y, o, if_neg ‹_›, h2, by first | rwa [if_pos ‹_›] | rwa [if_neg ‹_›], h4⟩
  obtain ⟨p, y, o, h1, h2, h3, h4, rfl⟩ := key
  refine ⟨p, own, rfl, ?_, y, h2, ?_⟩
  · split at h1
    · rw [if_pos ‹_›]; exact images_form h1
    · rw [if_neg ‹_›]; cases h1; rfl
  split at h3
  · rw [if_pos ‹_›]
    refine ⟨o, images_form h3, ?_⟩
    split at h4
    · rw [if_pos ‹_›]; exact (roundingForms.2.2.2 _).2 o own h4
    · rw [if_neg ‹_›]; cases h4; rfl
  · rw [if_neg ‹_›]
    cases h3
    split at h4
    · exact List.eq_nil_of_length_eq_zero ((roundingForms.2.2.2 _).2 _ own h4).1
    · cases h4; rfl

theorem lates {A} {b : Mind} {r r'} (e : b.late A r = some ((), r')) : ∃ y s, Turns (b.LateIn A ·.2) b.layout.slots ((b.d.blank, []), r) y ∧
    Turns (fun g s t => ∃ e ∈ b.d.entries[g.1]?, e.side.elim (t = s) fun w => giveResidues w g.2 s = some ((), t)) y.1.2.reverse y.2 s ∧
    b.d.enter b.me true y.1.1 s = some ((), r') := by
  unfold Mind.late at e
  obtain ⟨⟨numbers, sides⟩, s, e1, e⟩ := run_bind.1 e
  obtain ⟨_, t, e2, e3⟩ := run_bind.1 e
  refine ⟨((numbers, sides), s), t, turns_fold (fun x s => (x, s)) ?_ e1, turns_for ?_ e2, e3⟩
  · rintro ⟨_, l⟩ - x s y t e
    unfold Mind.LateIn
    rcases hr : l.rounding with _ | ρ <;> simp only [hr, Option.elim] at e ⊢
    · cases e; rfl
    obtain ⟨z, u, e1, e⟩ := run_bind.1 e
    refine ⟨(z, u), turns_fold (fun x s => (x, s)) (fun run _ x s y t e => turns_fold (fun x s => (x, s)) ?_ e) e1, ?_⟩
    · rintro ⟨i, w⟩ m x s y t e
      simp only [run_bind, run_may, run_need, run_pure, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨points, own⟩, _, ⟨e, rfl⟩, _, _, ⟨-, -, rfl⟩, rfl, rfl⟩ := e
      exact led (z := (i, w)) e (List.mem_zipIdx_iff_getElem?.1 m) (x, _)
    obtain ⟨_, e2, e⟩ := Still.shown.run e
    cases e2
    obtain ⟨d, e2, e⟩ := (Still.may _).run e
    obtain ⟨D', e2, e3⟩ := Option.bind_eq_some_iff.1 (run_may.1 e2).1
    obtain ⟨g1, g2⟩ := (roundingForms.2.2.2 _).1 D' d e3
    refine ⟨D', e2, ?_⟩
    split at e
    · cases e
      rw [if_pos (List.eq_nil_of_length_eq_zero (by simp_all))]
    rename_i ne
    rw [if_neg fun c => ne (List.eq_nil_of_length_eq_zero (by rw [g1, c]; rfl))]
    simp only [run_bind, run_need, run_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, _, ⟨-, -, rfl⟩, n, _, e9, rfl, rfl⟩ := e
    refine ⟨_, ?_, fun i hi => ?_, rfl, absorbed e9⟩
    · simp; omega
    split
    · rw [← g2 i ‹_›, getElem!_pos _ i (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_take,
        getElem!_pos d i (by omega)]; ring
    · rw [getElem!_pos _ i (by simp; omega), List.getElem_append_right (by simp; omega)]; simp
  · rintro ⟨i, points⟩ - s t e
    simp only [run_bind, run_entry] at e
    obtain ⟨_, _, ⟨hi, e0⟩, e⟩ := e
    cases e0
    refine ⟨_, List.getElem?_eq_getElem hi, ?_⟩
    rcases hd : b.d.entries[i].side with _ | w <;> rw [hd] at e
    · cases e; rfl
    · exact e

theorem still_numbers (g : GateRun) (i) : Still (Mind.gateNumbers g i) :=
  (still_count _).bind fun _ => .foldlM (fun _ _ => (Still.entry _ _).bind fun _ => (Still.entry _ _).bind fun _ =>
    (Still.reads _ _).bind fun _ => (Still.need _).bind fun _ => .pure _) _ _

theorem gated {b : Mind} {r all r'} (e : b.gateSides r = some (all, r')) : Turns b.Gated b.layout.gates ([], r) (all, r') := by
  refine turns_fold (fun x s => (x, s)) ?_ e
  rintro g - x s y t e
  obtain ⟨mu, e1, e⟩ := (still_residues _ _).run e
  obtain ⟨_, e2, e⟩ := Still.shown.run e
  cases e2
  obtain ⟨S, e2, e⟩ := (Still.may _).run e
  obtain ⟨side, e3, e⟩ := (Still.may _).run e
  have a : Adds side mu 1 S := by simpa [Adds] using plus_cast (run_may.1 e3).1
  by_cases c : g.set.val.testBit b.me
  · simp only [c, if_true, run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, e4, rfl, rfl⟩ := e
    exact ⟨mu, _, _, S, (run_may.1 e2).1, e1, a, e4, rfl, by simp [c]⟩
  · simp only [c, if_false, Bool.false_eq_true] at e
    obtain ⟨V, e4, e⟩ := (still_numbers _ _).run e
    obtain ⟨points, e5, e⟩ := (Still.may _).run e
    simp only [run_bind, run_pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, _, e6, rfl, rfl⟩ := e
    exact ⟨mu, side, points, S, (run_may.1 e2).1, e1, a, e6, rfl, by
      rw [if_neg c]; exact ⟨V, e4, by simpa [Adds] using plus_cast (run_may.1 e5).1⟩⟩

end Refine.Yedoma.Proof.Forms
