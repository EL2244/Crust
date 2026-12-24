import Refine.FrazilRobust.Proof.List.Base
import Refine.FrazilRobust.Statement.Rules
/-! # Marks under the steps on memory -/
noncomputable section
/-- The short names of the held batches. -/
def Refine.FrazilRobust.names (m : Refine.FrazilRobust.Shelf) : List Common.Bytes := m.map fun h => (Rust.bytes h.digest.val).take 8
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.stock (Held Ready Mark)
open Refine.Frazil.Shelf (alter_val)
variable {m m' : Shelf} {x y : Bytes} {b : ℕ}

/-! ## Finding a batch -/
theorem held_find (m : Shelf) (x : Bytes) : m.held x = m.find? fun h => x <+: bytes h.digest.val := by
  rw [Shelf.held, Shelf.batch, List.find?_eq_bind_findIdx?_getElem?]
theorem held_some {h} (e : m.held x = some h) : h ∈ m ∧ x <+: bytes h.digest.val := by
  rw [held_find] at e
  exact ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
theorem whole {h : Held} (hx : x.length = 64) (p : x <+: bytes h.digest.val) : bytes h.digest.val = x := (p.eq_of_length (by simp [hx])).symm
theorem take_eq {h : Held} (hx : 8 ≤ x.length) (p : x <+: bytes h.digest.val) : (bytes h.digest.val).take 8 = x.take 8 := by
  obtain ⟨t, e⟩ := p
  rw [← e, List.take_append_of_le_length hx]
theorem name_mem {h} (hx : 8 ≤ x.length) (e : m.held x = some h) : x.take 8 ∈ names m :=
  List.mem_map.2 ⟨h, (held_some e).1, take_eq hx (held_some e).2⟩
theorem held_none (hx : 8 ≤ x.length) (n : x.take 8 ∉ names m) : m.held x = none := by
  cases e : m.held x
  exacts [rfl, absurd (name_mem hx e) n]
theorem held_of (u : (names m).Nodup) (hx : 8 ≤ x.length) {h} (hm : h ∈ m) (p : x <+: bytes h.digest.val) : m.held x = some h := by
  cases e : m.held x with
  | none => rw [held_find, List.find?_eq_none] at e; exact absurd (by simpa using p) (e h hm)
  | some k =>
    obtain ⟨a, c⟩ := held_some e
    rw [List.inj_on_of_nodup_map u a hm ((take_eq hx c).trans (take_eq hx p).symm)]
theorem held_batch (e : m.batch x = some b) : m.held x = m[b]? := by rw [Shelf.held, e]; rfl
theorem batch_some (e : m.batch x = some b) : ∃ h, m[b]? = some h ∧ m.held x = some h :=
  have l := (List.findIdx?_eq_some_iff_getElem.1 e).1
  ⟨_, List.getElem?_eq_getElem l, by rw [held_batch e, List.getElem?_eq_getElem l]⟩
theorem batch_eq (e : m.batch x = some b) (e' : m.batch y = some b) (hx : x.length = 64) (hy : y.length = 64) : x = y := by
  obtain ⟨h, a, c⟩ := batch_some e
  obtain ⟨h', a', c'⟩ := batch_some e'
  cases a.symm.trans a'
  exact (whole hx (held_some c).2).symm.trans (whole hy (held_some c').2)
theorem batch_congr (e : m'.map (·.digest) = m.map (·.digest)) (x : Bytes) : m'.batch x = m.batch x := by
  have (m : Shelf) : m.batch x = (m.map (·.digest)).findIdx? fun d => x <+: bytes d.val := by rw [List.findIdx?_map]; rfl
  rw [this, this, e]
theorem digests_modify {f : Held → Held} (hf : ∀ h, (f h).digest = h.digest) (m : Shelf) (b : ℕ) : (m.modify b f).map (·.digest) = m.map (·.digest) :=
  List.ext_getElem? fun i => by
    simp only [List.getElem?_map, List.getElem?_modify, Option.map_eq_map, Option.map_map]
    congr 1; funext a; by_cases c : b = i <;> simp [c, hf]
theorem held_modify {f : Held → Held} (hf : ∀ h, (f h).digest = h.digest) (m : Shelf) (b : ℕ) (y : Bytes) :
    Shelf.held (m.modify b f) y = if m.batch y = some b then (m.held y).map f else m.held y := by
  rw [Shelf.held, batch_congr (digests_modify hf m b), Shelf.held]
  rcases m.batch y with _ | c
  · simp
  · by_cases e : b = c
    · simp [e]
    · simp [e, Ne.symm e]
theorem held_change {f : Held → Held} (hf : ∀ h, (f h).digest = h.digest) (hx : x.length = 64) (hy : y.length = 64) :
    (m.change x f).held y = if y = x then (m.held y).map f else m.held y := by
  unfold Shelf.change
  cases e : m.batch x with
  | none => split <;> simp_all [Shelf.held]
  | some b =>
    rw [Option.elim_some, held_modify hf]
    exact if_congr ⟨fun c => batch_eq c e hy hx, fun c => c ▸ e⟩ rfl rfl
theorem held_map {f : Held → Held} (hf : ∀ h, (f h).digest = h.digest) (m : Shelf) (y : Bytes) : Shelf.held (m.map f) y = (m.held y).map f := by
  rw [held_find, held_find, List.find?_map]; simp [Function.comp_def, hf]
theorem names_sub (s : m'.Sublist m) : (names m').Sublist (names m) := s.map _
theorem held_sub (u : (names m).Nodup) (s : m'.Sublist m) (hy : 8 ≤ y.length) : m'.held y = (m.held y).filter (· ∈ m') := by
  cases e : m'.held y with
  | some h => rw [held_of u hy (s.subset (held_some e).1) (held_some e).2]; simp [Option.filter, (held_some e).1]
  | none =>
    cases e' : m.held y with
    | none => rfl
    | some h =>
      have : h ∉ m' := fun c => by rw [held_of (u.sublist (names_sub s)) hy c (held_some e').2] at e; cases e
      simp [Option.filter, this]
theorem held_append (m : Shelf) (h : Held) (y : Bytes) : Shelf.held (m ++ [h]) y = (m.held y).or (Shelf.held [h] y) := by
  rw [held_find, held_find, held_find, List.find?_append]

/-! ## Marks -/
def aMark (h : Held) (i : ℕ) : Option Mark := h.attempts.val[i]?.join.map (·.mark)
def kMark (h : Held) (i : ℕ) : Option Mark := h.kits.val[i]?.join.map (·.2)
theorem attemptMark_eq (m : Shelf) (x : Ident) : m.attemptMark x = (m.held x.1).bind (aMark · x.2) := by
  simp [Shelf.attemptMark, Shelf.attempt, aMark, Option.map_bind, Function.comp_def]
theorem kitMark_eq (m : Shelf) (x : Ident) : m.kitMark x = (m.held x.1).bind (kMark · x.2) := by
  simp [Shelf.kitMark, Shelf.kit, kMark, Option.map_bind, Function.comp_def]
theorem aMark_to (k i h j) : aMark (attemptTo k i h) j = if j = i then (aMark h j).bind fun _ => k else aMark h j := by
  simp only [aMark, attemptTo, alter_val, List.getElem?_modify]
  rcases h.attempts.val[j]? with _ | _ | a <;> by_cases c : j = i <;> cases k <;> simp [c, eq_comm (a := i)]
theorem kMark_to (k i h j) : kMark (kitTo k i h) j = if j = i then (kMark h j).bind fun _ => k else kMark h j := by
  simp only [kMark, kitTo, alter_val, List.getElem?_modify]
  rcases h.kits.val[j]? with _ | _ | a <;> by_cases c : j = i <;> cases k <;> simp [c, eq_comm (a := i)]
/-- All that lists read of a batch. -/
def Seen (m : Shelf) (y : Ident) : Option Mark × Option Mark × Prop := (m.attemptMark y, m.kitMark y, m.FreeCoin y)
section
variable {x y : Ident} (hx : x.1.length = 64) (hy : y.1.length = 64) (k : Option Mark)
include hx hy
theorem markAttempt_seen : (m.markAttempt x k).attemptMark y = (if y = x then (m.attemptMark y).bind fun _ => k else m.attemptMark y) ∧
    (m.markAttempt x k).kitMark y = m.kitMark y ∧ ((m.markAttempt x k).FreeCoin y ↔ m.FreeCoin y) := by
  simp only [attemptMark_eq, kitMark_eq, Shelf.FreeCoin, Shelf.markAttempt, held_change (f := attemptTo k x.2) (fun _ => rfl) hx hy, Prod.ext_iff]
  rcases m.held y.1 with _ | h <;> by_cases c : y.1 = x.1 <;> simp [c, aMark_to, kMark, attemptTo.eq_1]
  simpa [attemptTo.eq_1] using aMark_to k x.2 h y.2
theorem markKit_seen : (m.markKit x k).attemptMark y = m.attemptMark y ∧
    (m.markKit x k).kitMark y = (if y = x then (m.kitMark y).bind fun _ => k else m.kitMark y) ∧ ((m.markKit x k).FreeCoin y ↔ m.FreeCoin y) := by
  simp only [attemptMark_eq, kitMark_eq, Shelf.FreeCoin, Shelf.markKit, held_change (f := kitTo k x.2) (fun _ => rfl) hx hy, Prod.ext_iff]
  rcases m.held y.1 with _ | h <;> by_cases c : y.1 = x.1 <;> simp [c, kMark_to, aMark, kitTo.eq_1]
  simpa [kitTo.eq_1] using kMark_to k x.2 h y.2
end
theorem join_count {α : Type} {l : List (Option α)} (h : l.countP (·.isSome) = 0) (i : ℕ) : l[i]?.join = none := by
  rcases e : l[i]? with _ | _ | a
  exacts [rfl, rfl, absurd (by simp) (List.countP_eq_zero.1 h _ (List.mem_of_getElem? e))]
theorem sweep_seen (u : (names m).Nodup) {y : Ident} (hy : 8 ≤ y.1.length) :
    m.sweep.attemptMark y = m.attemptMark y ∧ m.sweep.kitMark y = m.kitMark y ∧ (m.sweep.FreeCoin y ↔ m.FreeCoin y) := by
  simp only [attemptMark_eq, kitMark_eq, Shelf.FreeCoin, held_sub u (m' := m.sweep) List.filter_sublist hy]
  rcases e : m.held y.1 with _ | h
  · simp
  by_cases c : h ∈ m.sweep
  · simp [c, Option.filter]
  · have z : left h = [0, 0, 0] := by
      by_contra n; exact c (List.mem_filter.2 ⟨(held_some e).1, by simp [n]⟩)
    simp only [left, List.cons.injEq, and_true] at z
    have : h.coins.val[y.2]? ≠ some true := fun q => List.count_eq_zero.1 z.2.2 (List.mem_of_getElem? q)
    simp [c, aMark, kMark, join_count z.1, join_count z.2.1, this]

/-! ## Steps that keep the shape -/
/-- h' comes from h by marks and spending. -/
def Like (h h' : Held) : Prop := h'.digest = h.digest ∧ h'.source = h.source ∧ (∀ g, FitHeld g h → FitHeld g h') ∧
  ((∀ a ∈ h.attempts.val, a = none) → ∀ a ∈ h'.attempts.val, a = none)
def Thins (m m' : Shelf) : Prop := (names m').Sublist (names m) ∧ ∀ h' ∈ m', ∃ h ∈ m, Like h h'
theorem Like.refl (h : Held) : Like h h := ⟨rfl, rfl, fun _ => id, id⟩
theorem Thins.refl (m : Shelf) : Thins m m := ⟨.refl _, fun h hm => ⟨h, hm, .refl h⟩⟩
theorem Thins.trans {a b c : Shelf} (h : Thins a b) (h' : Thins b c) : Thins a c := ⟨h'.1.trans h.1, fun z hz =>
  have ⟨y, hy, p⟩ := h'.2 z hz
  have ⟨x, hx, q⟩ := h.2 y hy
  ⟨x, hx, p.1.trans q.1, p.2.1.trans q.2.1, fun g f => p.2.2.1 g (q.2.2.1 g f), fun n => p.2.2.2 (q.2.2.2 n)⟩⟩
theorem thins_sub (s : m'.Sublist m) : Thins m m' := ⟨names_sub s, fun h hm => ⟨h, s.subset hm, .refl h⟩⟩
theorem thins_sweep (m : Shelf) : Thins m m.sweep := thins_sub List.filter_sublist
theorem names_congr (e : m'.map (·.digest) = m.map (·.digest)) : names m' = names m := by
  simpa [names, Function.comp_def] using congrArg (List.map fun d : Digest => (bytes d.val).take 8) e
theorem thins_modify {f : Held → Held} (hd : ∀ h, (f h).digest = h.digest) (hf : ∀ h ∈ m[b]?, Like h (f h)) : Thins m (m.modify b f) := by
  refine ⟨(names_congr (digests_modify hd m b)) ▸ .refl _, fun h' hm => ?_⟩
  obtain ⟨i, e⟩ := List.getElem?_of_mem hm
  rw [List.getElem?_modify] at e
  obtain ⟨h, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  refine ⟨h, List.mem_of_getElem? e1, ?_⟩
  split
  · subst ‹b = i›; exact hf h e1
  · exact .refl h
theorem thins_change {f : Held → Held} (hd : ∀ h, (f h).digest = h.digest) (hf : ∀ h ∈ m.held x, Like h (f h)) : Thins m (m.change x f) := by
  unfold Shelf.change
  cases e : m.batch x with
  | none => exact .refl m
  | some b => exact thins_modify hd (held_batch e ▸ hf)
theorem thins_map {f : Held → Held} (hf : ∀ h, Like h (f h)) : Thins m (m.map f) :=
  ⟨names_congr (m' := m.map f) (m := m) (by simp [(hf _).1]) ▸ .refl _, fun _ hm => have ⟨h, a, e⟩ := List.mem_map.1 hm; ⟨h, a, e ▸ hf h⟩⟩
theorem mem_modify {α : Type} {l : List α} {i f a} (h : a ∈ l.modify i f) : a ∈ l ∨ ∃ c, l[i]? = some c ∧ a = f c := by
  obtain ⟨j, e⟩ := List.getElem?_of_mem h
  rw [List.getElem?_modify] at e
  obtain ⟨c, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  split
  · subst ‹i = j›; exact .inr ⟨c, e1, rfl⟩
  · exact .inl (List.mem_of_getElem? e1)
theorem like_attempt {h : Held} {k i} (c : k = none ∨ k ≠ some .Sent ∧ aMark h i ≠ some .Sent) : Like h (attemptTo k i h) := by
  refine ⟨rfl, rfl, fun g f => ⟨f.source, ⟨by simpa [attemptTo] using f.attempts.1, fun a ha => ?_⟩, f.kits, f.coins⟩, fun n a ha => ?_⟩
  · rcases mem_modify (alter_val .. ▸ ha) with q | ⟨_ | z, e, q⟩
    · exact f.attempts.2 a q
    · cases q
    · rcases k with _ | k <;> cases q
      have fz := f.attempts.2 z (List.mem_of_getElem? e)
      obtain ⟨c1, c2⟩ := c.resolve_left nofun
      have w := fz.w
      rw [if_neg (by simpa [aMark, e] using c2)] at w
      exact ⟨fz.data, by rwa [if_neg (by simpa using c1)]⟩
  · rcases mem_modify (alter_val .. ▸ ha) with q | ⟨z, e, q⟩
    · exact n a q
    · rw [q, n z (List.mem_of_getElem? e)]; rfl
theorem like_kit (h : Held) (k i) : Like h (kitTo k i h) := by
  refine ⟨rfl, rfl, fun g f => ⟨f.source, f.attempts, ⟨by simpa [kitTo] using f.kits.1, fun a ha => ?_⟩, f.coins⟩, id⟩
  rcases mem_modify (alter_val .. ▸ ha) with q | ⟨_ | z, e, q⟩
  · exact f.kits.2 a q
  · cases q
  · rcases k with _ | k <;> cases q
    exact f.kits.2 z (List.mem_of_getElem? e)
theorem like_coin (h : Held) (i) : Like h (coinSpent i h) :=
  ⟨rfl, rfl, fun _ f => ⟨f.source, f.attempts, f.kits, by simpa [coinSpent] using f.coins⟩, id⟩
theorem unsent_val (h : Held) : (unsentSpent h).attempts.val = h.attempts.val.map (·.filter (·.mark ≠ .Sent)) :=
  toVec_le (by simpa using h.attempts.property)
theorem like_unsent (h : Held) : Like h (unsentSpent h) := by
  refine ⟨rfl, rfl, fun g f => ⟨f.source, ⟨by rw [unsent_val, List.length_map]; exact f.attempts.1, fun a ha => ?_⟩, f.kits, f.coins⟩, fun n a ha => ?_⟩
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 (unsent_val h ▸ ha)
    exact f.attempts.2 a ((Option.filter_eq_some_iff.1 e).1 ▸ hz)
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 (unsent_val h ▸ ha)
    rw [← e, n z hz]; rfl
theorem thins_attempt {x : Ident} {k} (c : k = none ∨ k ≠ some .Sent ∧ m.attemptMark x ≠ some .Sent) : Thins m (m.markAttempt x k) :=
  thins_change (fun _ => rfl) fun h e => like_attempt (c.imp id fun c => ⟨c.1, by simpa [attemptMark_eq, Option.mem_def.1 e] using c.2⟩)
theorem thins_kit (m : Shelf) (x : Ident) (k) : Thins m (m.markKit x k) := thins_change (fun _ => rfl) fun h _ => like_kit h ..
theorem thins_spend (m : Shelf) (b kind i : ℕ) : Thins m (m.spend b kind i) := by
  unfold Shelf.spend
  split
  exacts [thins_modify (fun _ => rfl) fun _ _ => like_attempt (.inl rfl), thins_modify (fun _ => rfl) fun _ _ => like_kit ..,
    thins_modify (fun _ => rfl) fun _ _ => like_coin .., thins_sub (List.eraseIdx_sublist ..)]

theorem Thins.shelf {g} (t : Thins m m') (h : FitShelf g m) : FitShelf g m' := by
  refine ⟨le_trans (by simpa [names] using t.1.length_le) h.1, fun a ha => ?_, h.2.2.1.sublist t.1, fun a ha b hb e => ?_⟩
  · obtain ⟨z, hz, l⟩ := t.2 a ha; exact l.2.2.1 g (h.2.1 z hz)
  · obtain ⟨z, hz, l⟩ := t.2 a ha
    obtain ⟨w, hw, l'⟩ := t.2 b hb
    rw [l.2.1, l'.2.1] at e ⊢; exact h.2.2.2 z hz w hw e
theorem Thins.held (t : Thins m m') (u : (names m).Nodup) (hx : 8 ≤ x.length) {h'} (e : m'.held x = some h') : ∃ h, m.held x = some h ∧ Like h h' := by
  obtain ⟨h, a, l⟩ := t.2 h' (held_some e).1
  exact ⟨h, held_of u hx a (l.1 ▸ (held_some e).2), l⟩
theorem Thins.bench {A h} (t : Thins m m') (f : FitBench ⟨A, h, m⟩) : FitBench ⟨A, h, m'⟩ := by
  have u := f.shelf.2.2.1
  have tied (q : Bench.Tied ⟨A, h, m⟩) : Bench.Tied ⟨A, h, m'⟩ := fun x e =>
    have ⟨z, a, l⟩ := t.held u (by simp) e
    l.2.1.trans (q z a)
  refine ⟨t.shelf f.shelf, f.source, f.nonces, f.kits, f.audited, ?_⟩
  have s := f.stage
  have : m'.length ≤ m.length := by simpa [names] using t.1.length_le
  dsimp only at s ⊢
  split at s
  · exact ⟨s.1, by omega, s.2.2⟩
  · refine ⟨s.1, tied s.2.1, s.2.2.1, fun x e => ?_, s.2.2.2.2⟩
    obtain ⟨z, a, l⟩ := t.held u (by simp) e
    exact l.2.2.2 (s.2.2.2.1 z a)
  · exact ⟨tied s.1, s.2⟩
  · trivial

end Refine.FrazilRobust.Proof.Fits
