import ExactSeeds.SlotBatch.Proof.Joined.RelabelTools
import ExactSeeds.SlotBatch.Statement.Ideal
/-! # What the preparation keeps of names, runs and passes -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Label
open Classical Function Common
open SeedEngine (Setting)
open SeedEngine.Setting (put user adversary)
open Prep (preparing)

variable {E : Setting} [E.Chosen] {s s' s'' : E.Func} {i : E.H} {n : ℕ} {rid : E.Dg}

/-- The first pass under the name fixed this digest and these points. -/
def First (s : E.Func) (rid : E.Dg) (a : E.Dg × E.Outs) : Prop := ∃ B, s.records rid = some B ∧ B.first = some a
/-- Digests of first passes are noted, and two names have two digests. -/
structure Apart (s : E.Func) : Prop where
  made : ∀ rid a, First s rid a → s.made a.1 ≠ none
  names : ∀ rid rid' a a', First s rid a → First s rid' a' → a.1 = a'.1 → rid = rid'
/-- Run `n` of party `i` is on the name `rid`, and no later start takes its number. -/
structure Owns (s : E.Func) (i : E.H) (n : ℕ) (rid : E.Dg) : Prop where
  old : n < s.count i ∨ (n = s.count i ∧ s.salt i = none)
  run : s.stand i n = .joined rid ∨ (∃ r, s.stand i n = .going rid r) ∨ s.stand i n = .over ∨
    ∃ out y, s.stand i n = .passed out ∧ First s rid (out.digest, y)
/-- The later state keeps all three. -/
structure Grows (s s' : E.Func) : Prop where
  first : ∀ rid a, First s rid a → First s' rid a
  apart : Apart s → Apart s'
  owns : ∀ i n rid, Owns s i n rid → Owns s' i n rid

theorem First.unique {a a' : E.Dg × E.Outs} (f : First s rid a) (f' : First s rid a') : a = a' := by
  obtain ⟨B, e, q⟩ := f
  obtain ⟨B', e', q'⟩ := f'
  obtain rfl := Option.some.inj (e.symm.trans e')
  exact Option.some.inj (q.symm.trans q')
theorem Owns.passed {out : E.Result} (o : Owns s i n rid) (e : s.stand i n = .passed out) : ∃ y, First s rid (out.digest, y) := by
  rcases o.run with q | ⟨_, q⟩ | q | ⟨_, y, q, f⟩ <;> rw [e] at q <;> cases q
  exact ⟨y, f⟩
theorem Grows.refl (s : E.Func) : Grows s s := ⟨fun _ _ => id, id, fun _ _ _ => id⟩
theorem Grows.trans (g : Grows s s') (g' : Grows s' s'') : Grows s s'' :=
  ⟨fun _ _ f => g'.first _ _ (g.first _ _ f), fun a => g'.apart (g.apart a), fun _ _ _ o => g'.owns _ _ _ (g.owns _ _ _ o)⟩

/-- First passes and digests stay, and each run keeps its number and its name or ends. -/
theorem Grows.of_runs (f : ∀ rid a, First s rid a ↔ First s' rid a) (m : s'.made = s.made)
    (old : ∀ i n, n < s.count i ∨ (n = s.count i ∧ s.salt i = none) → n < s'.count i ∨ (n = s'.count i ∧ s'.salt i = none))
    (run : ∀ i n rid, Owns s i n rid → s'.stand i n = s.stand i n ∨ (∃ r, s'.stand i n = .going rid r) ∨ s'.stand i n = .over) :
    Grows s s' where
  first rid a := (f rid a).1
  apart a := ⟨fun _ _ q => m ▸ a.made _ _ ((f _ _).2 q), fun _ _ _ _ q q' => a.names _ _ _ _ ((f _ _).2 q) ((f _ _).2 q')⟩
  owns i n rid o := ⟨old i n o.old, by
    rcases run i n rid o with e | e | e
    · rw [e]; exact o.run.imp_right (Or.imp_right (Or.imp_right fun ⟨out, y, q, p⟩ => ⟨out, y, q, (f _ _).1 p⟩))
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))⟩
theorem Grows.of_same (r : s'.records = s.records) (m : s'.made = s.made) (c : s'.count = s.count) (t : s'.salt = s.salt)
    (d : s'.stand = s.stand) : Grows s s' :=
  .of_runs (fun _ _ => by simp only [First, r]) m (fun _ _ => by rw [c, t]; exact id) fun _ _ _ _ => .inl (by rw [d])
theorem first_update {B : E.Record} (r : s'.records = update s.records rid (some B))
    (e : B.first = (s.records rid).bind (·.first)) (rid' a) : First s rid' a ↔ First s' rid' a := by
  simp only [First, r]
  by_cases q : rid' = rid
  · subst q
    simp only [update_self, Option.some.injEq, exists_eq_left', e, Option.bind_eq_some_iff]
  · rw [update_of_ne q]
theorem put_apply {β : Type} (x : E.H → ℕ → β) (i : E.H) (n : ℕ) (b : β) (j : E.H) (l : ℕ) :
    put x i n b j l = if j = i ∧ l = n then b else x j l := by
  unfold put
  by_cases p : j = i
  · subst p; by_cases q : l = n <;> simp [q]
  · simp [p]
/-- One run moves on or ends. -/
theorem Grows.of_put {x : E.Stand} (r : s'.records = s.records) (m : s'.made = s.made) (c : s'.count = s.count)
    (t : s'.salt = s.salt) (d : s'.stand = put s.stand i n x)
    (ok : x = .over ∨ ∃ rid r, x = .going rid r ∧ (s.stand i n = .joined rid ∨ ∃ r', s.stand i n = .going rid r')) : Grows s s' :=
  .of_runs (fun _ _ => by simp only [First, r]) m (fun _ _ => by rw [c, t]; exact id) fun j l rid' o => by
    rw [d, put_apply]
    split_ifs with q
    · obtain ⟨rfl, rfl⟩ := q
      rcases ok with rfl | ⟨rid, r, rfl, e | ⟨_, e⟩⟩
      · exact .inr (.inr rfl)
      all_goals
        rcases o.run with q | ⟨_, q⟩ | q | ⟨_, _, q, _⟩ <;> rw [e] at q <;> cases q
        exact .inr (.inl ⟨r, rfl⟩)
    · exact .inl rfl
theorem Grows.note {B B' : E.Record} (e : s.records rid = some B) (f : B'.first = B.first) : Grows s (s.note rid B') :=
  .of_runs (first_update rfl (by rw [e, f]; rfl)) rfl (fun _ _ => id) fun _ _ _ _ => .inl rfl

/-! ## The side of honest parties -/

variable (X : E.Profile)
theorem user_start (x : E.Name) (priv : E.Priv) : Leaves (fun y => Grows s y.2 ∧ y.2.count = s.count ∧
    ∀ rid n, y.1 = some (rid, n) → Owns y.2 i (s.count i) rid) (user X (.start i x priv) s) := by
  simp only [user]
  split
  · exact ⟨.refl s, rfl, fun _ _ e => nomatch e⟩
  split_ifs with fits
  swap
  · exact ⟨.refl s, rfl, fun _ _ e => nomatch e⟩
  have salt : s.salt i ≠ none := by rw [fits.2.1]; exact Option.some_ne_none _
  have old (j l) : l < s.count j ∨ (l = s.count j ∧ s.salt j = none) → l < s.count j ∨ (l = s.count j ∧ update s.salt i none j = none) :=
    Or.imp_right (And.imp_right fun q => by by_cases p : j = i <;> simp [p, q])
  refine leaves_seq.2 (leaves_call.2 fun rid => leaves_pure.2 ?_)
  split_ifs
  · refine ⟨.of_runs (first_update rfl ?_) rfl old fun j l rid' o => .inl ?_, rfl, fun _ _ e => ⟨.inr ⟨rfl, ?_⟩, .inl ?_⟩⟩
    · cases s.records rid <;> rfl
    · show put s.stand i (s.count i) _ j l = _
      rw [put_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact o.old.elim (lt_irrefl _) fun q => salt q.2
    · exact update_self ..
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
      show put s.stand i (s.count i) _ i (s.count i) = _
      rw [put_apply, if_pos ⟨rfl, rfl⟩]
  · exact ⟨.of_runs (fun _ _ => Iff.rfl) rfl old fun _ _ _ _ => .inl rfl, rfl, fun _ _ e => nomatch e⟩
theorem user_draw : Leaves (fun y => Grows s y.2 ∧ y.2.count = if y.1.isSome then update s.count i (s.count i + 1) else s.count)
    (user X (.draw i) s) := by
  simp only [user]
  split_ifs
  · refine leaves_map.2 (leaves_sample.2 fun a => ⟨.of_runs (fun _ _ => Iff.rfl) rfl (fun j l o => ?_) fun _ _ _ _ => .inl rfl, rfl⟩)
    by_cases p : j = i
    · subst p; left; simp only [update_self]; omega
    · simpa only [update_of_ne p] using o
  · exact ⟨.refl s, rfl⟩
theorem user_grows (c : E.User) : Leaves (fun y => Grows s y.2 ∧ ((∀ i, c ≠ .draw i) → y.2.count = s.count)) (user X c s) := by
  cases c with
  | start i x priv => exact leaves_mono (user_start X x priv) fun _ q => ⟨q.1, fun _ => q.2.1⟩
  | draw i => exact leaves_mono (user_draw X) fun _ q => ⟨q.1, fun n => (n i rfl).elim⟩
  | store | give | result | peek => exact ⟨.of_same rfl rfl rfl rfl rfl, fun _ => rfl⟩

/-! ## The side of the adversary -/

variable {N : ℕ} (M : E.Program → E.Matching) (L : Prep.Reading E N) (B : Batch.Program N) (A : Mat) (ρ : Rule)
theorem judge_pass {R : E.Record} {g : E.Dg} {y : E.Outs} {out : E.Result} {r : ℕ} {f} (e : s.records rid = some R)
    (d : s.stand i n = .going rid r) (ok : R.first.elim (s.made g = none) fun a => a.1 = g) (o : out.digest = g)
    (records : s'.records = update s.records rid (some { R with first := some (g, (R.first.map (·.2)).getD y) }))
    (stand : s'.stand = put s.stand i n (.passed out)) (made : s'.made = update s.made g (some f))
    (c : s'.count = s.count) (t : s'.salt = s.salt) : Grows s s' := by
  have now : First s' rid (g, (R.first.map (·.2)).getD y) := ⟨_, by rw [records, update_self], rfl⟩
  have other (rid' a) (q : rid' ≠ rid) : First s' rid' a ↔ First s rid' a := by simp only [First, records, update_of_ne q]
  have first (rid' a) (p : First s rid' a) : First s' rid' a := by
    by_cases q : rid' = rid
    · subst q
      obtain ⟨R', e', p⟩ := p
      obtain rfl := Option.some.inj (e.symm.trans e')
      rw [p] at ok now
      obtain rfl : a.1 = g := ok
      exact now
    · exact (other _ _ q).2 p
  refine ⟨first, fun a => ?_, fun j l rid' w => ⟨by rw [c, t]; exact w.old, ?_⟩⟩
  · have alone (rid' b) (q : rid' ≠ rid) (p : First s rid' b) : b.1 ≠ g := by
      intro z
      rcases w : R.first with _ | b'
      · rw [w] at ok; exact a.made _ _ p (z ▸ ok)
      · rw [w] at ok; exact q (a.names _ _ _ _ p ⟨R, e, w⟩ (z.trans (Eq.symm ok)))
    refine ⟨fun rid' b p => ?_, fun r₁ r₂ b₁ b₂ p₁ p₂ z => ?_⟩
    · rw [made, update_apply]
      split_ifs with z
      · exact Option.some_ne_none _
      · exact a.made _ _ ((other _ _ fun q => z (by subst q; rw [p.unique now])).1 p)
    · by_cases q₁ : r₁ = rid <;> by_cases q₂ : r₂ = rid
      · rw [q₁, q₂]
      · subst q₁; rw [p₁.unique now] at z; exact (alone _ _ q₂ ((other _ _ q₂).1 p₂) z.symm).elim
      · subst q₂; rw [p₂.unique now] at z; exact (alone _ _ q₁ ((other _ _ q₁).1 p₁) z).elim
      · exact a.names _ _ _ _ ((other _ _ q₁).1 p₁) ((other _ _ q₂).1 p₂) z
  · rw [stand, put_apply]
    split_ifs with q
    · obtain ⟨rfl, rfl⟩ := q
      rcases w.run with q | ⟨_, q⟩ | q | ⟨_, _, q, _⟩ <;> rw [d] at q <;> cases q
      exact .inr (.inr (.inr ⟨out, _, rfl, o ▸ now⟩))
    · exact w.run.imp_right (Or.imp_right (Or.imp_right fun ⟨out, y, q, p⟩ => ⟨out, y, q, first _ _ p⟩))
theorem preparing_grows (c : Prep.Ask E ρ) (v) (nd : ∀ rid z named gives, c ≠ .draw rid z named gives) :
    Leaves (fun y => Grows s y.2.1 ∧ y.2.1.count = s.count) (preparing M L B A ρ c (s, v)) := by
  cases c with
  | hash z => exact leaves_map.2 (leaves_call.2 fun _ => ⟨.refl s, rfl⟩)
  | fix k => exact ⟨.of_same rfl rfl rfl rfl rfl, rfl⟩
  | points => exact ⟨.refl s, rfl⟩
  | look => exact ⟨.refl s, rfl⟩
  | draw rid z named gives => exact (nd _ _ _ _ rfl).elim
  | go i n =>
    simp only [preparing, adversary, map_pure, leaves_pure]
    split
    · rename_i rid d
      split
      · split_ifs
        · exact ⟨.of_put rfl rfl rfl rfl rfl (.inr ⟨_, _, rfl, .inl d⟩), rfl⟩
        · exact ⟨.refl s, rfl⟩
      · exact ⟨.refl s, rfl⟩
    · exact ⟨.refl s, rfl⟩
  | take i n =>
    simp only [preparing, leaves_pure]
    split
    · rename_i rid r d
      exact ⟨.of_put rfl rfl rfl rfl rfl (.inr ⟨_, _, rfl, .inr ⟨_, d⟩⟩), rfl⟩
    · exact ⟨.refl s, rfl⟩
  | spoil rid =>
    simp only [preparing, leaves_pure]
    split
    · rename_i R _ _ e _
      split_ifs
      · exact ⟨.note e rfl, rfl⟩
      · exact ⟨.refl s, rfl⟩
    · exact ⟨.refl s, rfl⟩
  | judge i n o =>
    have fail : Grows s { s with stand := put s.stand i n .over } := .of_put rfl rfl rfl rfl rfl (.inl rfl)
    simp only [preparing, leaves_pure]
    split
    · rename_i rid r g shown y d
      split
      · rename_i R _ _ e _
        split_ifs with ok
        · exact ⟨judge_pass e d ok.2.2 rfl rfl rfl rfl rfl rfl, rfl⟩
        · exact ⟨fail, rfl⟩
      · exact ⟨fail, rfl⟩
    · exact ⟨fail, rfl⟩
    · exact ⟨fail, rfl⟩
    · exact ⟨.refl s, rfl⟩
end ExactSeeds.SlotBatch.Joined.Proof.Label
