import Refine.Frazil.Statement.Party
import Refine.Frazil.Proof.Stock
/-! # Lookups and marks after a change of memory -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.stock (Held Ready Mark)
open Common (Bytes)

theorem held_eq_find (m : Store) (g : Bytes) : m.held g = m.find? fun h => g <+: bytes h.digest.val := by
  unfold Store.held Store.batch
  induction m with
  | nil => rfl
  | cons h m ih =>
    rw [List.findIdx?_cons, List.find?_cons]
    by_cases c : g <+: bytes h.digest.val
    · simp [c]
    · simp only [c, decide_false, Bool.false_eq_true, if_false, ← ih]
      cases List.findIdx? (fun h : Held => decide (g <+: bytes h.digest.val)) m <;> simp
theorem held_prefix {m : Store} {g h} (e : m.held g = some h) : g <+: bytes h.digest.val ∧ h ∈ m := by
  rw [held_eq_find] at e
  exact ⟨by simpa using List.find?_some e, List.mem_of_find?_eq_some e⟩
theorem whole_eq {g : Bytes} {h : Held} (hg : g.length = 64) (c : g <+: bytes h.digest.val) : g = bytes h.digest.val :=
  c.eq_of_length (by simp [hg])
theorem change_cons (h : Held) (m : Store) (g : Bytes) (f : Held → Held) :
    Store.change (h :: m) g f = if g <+: bytes h.digest.val then f h :: m else h :: Store.change m g f := by
  unfold Store.change Store.batch
  rw [List.findIdx?_cons]
  by_cases c : g <+: bytes h.digest.val
  · simp [c]
  · simp only [c, decide_false, Bool.false_eq_true, if_false]
    cases List.findIdx? (fun h : Held => decide (g <+: bytes h.digest.val)) m <;> simp
theorem held_cons (h : Held) (m : Store) (g : Bytes) : Store.held (h :: m) g = if g <+: bytes h.digest.val then some h else m.held g := by
  simp only [held_eq_find, List.find?_cons]
  by_cases c : g <+: bytes h.digest.val <;> simp [c]
/-- A change keeps the lookup of the same name, up to the change. -/
theorem held_change_self (m : Store) (g : Bytes) {f : Held → Held} (hf : ∀ h, (f h).digest = h.digest) :
    (m.change g f).held g = (m.held g).map f := by
  induction m with
  | nil => rfl
  | cons h m ih => by_cases c : g <+: bytes h.digest.val <;> simp [change_cons, held_cons, c, hf, ih]
theorem held_change_ne (m : Store) {g g' : Bytes} (hg : g.length = 64) (hg' : g'.length = 64) (ne : g' ≠ g) {f : Held → Held}
    (hf : ∀ h, (f h).digest = h.digest) : (m.change g f).held g' = m.held g' := by
  induction m with
  | nil => rfl
  | cons h m ih =>
    by_cases c : g <+: bytes h.digest.val
    · have c' : ¬ g' <+: bytes h.digest.val := fun c' => ne ((whole_eq hg' c').trans (whole_eq hg c).symm)
      simp [change_cons, held_cons, c, c', hf]
    · simp [change_cons, held_cons, c, ih]
/-- A reading that the change keeps is kept under each name. -/
theorem held_change_keep {α : Type} (r : Held → α) (m : Store) (g g' : Bytes) {f : Held → Held} (hf : ∀ h, (f h).digest = h.digest)
    (hr : ∀ h, r (f h) = r h) : ((m.change g f).held g').map r = (m.held g').map r := by
  induction m with
  | nil => rfl
  | cons h m ih =>
    by_cases c : g <+: bytes h.digest.val <;> by_cases c' : g' <+: bytes h.digest.val <;> simp [change_cons, held_cons, c, c', hf, hr, ih]

theorem attemptMark_eq (m : Store) (x : Ident) :
    m.attemptMark x = ((m.held x.1).map (·.attempts.val)).bind fun l => l[x.2]?.join.map (·.mark) := by
  unfold Store.attemptMark Store.attempt
  cases m.held x.1 <;> simp [Function.comp_def]
theorem kitMark_eq (m : Store) (x : Ident) : m.kitMark x = ((m.held x.1).map (·.kits.val)).bind fun l => l[x.2]?.join.map (·.2) := by
  unfold Store.kitMark Store.kit
  cases m.held x.1 <;> simp [Function.comp_def]
theorem freeCoin_iff (m : Store) (x : Ident) : m.FreeCoin x ↔ ((m.held x.1).map (·.coins.val)).bind (·[x.2]?) = some true := by
  unfold Store.FreeCoin
  cases m.held x.1 <;> simp

theorem attemptMark_markKit (m : Store) (x y : Ident) (k) : (m.markKit x k).attemptMark y = m.attemptMark y := by
  rw [attemptMark_eq, attemptMark_eq, Store.markKit, held_change_keep (·.attempts.val) m _ _ (by intro; rfl) (by intro; rfl)]
theorem kitMark_markAttempt (m : Store) (x y : Ident) (k) : (m.markAttempt x k).kitMark y = m.kitMark y := by
  rw [kitMark_eq, kitMark_eq, Store.markAttempt, held_change_keep (·.kits.val) m _ _ (by intro; rfl) (by intro; rfl)]
theorem attemptMark_coin (m : Store) (g i) (y : Ident) : (m.change g (coinSpent i)).attemptMark y = m.attemptMark y := by
  rw [attemptMark_eq, attemptMark_eq, held_change_keep (·.attempts.val) m _ _ (by intro; rfl) (by intro; rfl)]
theorem kitMark_coin (m : Store) (g i) (y : Ident) : (m.change g (coinSpent i)).kitMark y = m.kitMark y := by
  rw [kitMark_eq, kitMark_eq, held_change_keep (·.kits.val) m _ _ (by intro; rfl) (by intro; rfl)]
theorem freeCoin_markKit (m : Store) (x y : Ident) (k) : (m.markKit x k).FreeCoin y ↔ m.FreeCoin y := by
  rw [freeCoin_iff, freeCoin_iff, Store.markKit, held_change_keep (·.coins.val) m _ _ (by intro; rfl) (by intro; rfl)]
theorem freeCoin_markAttempt (m : Store) (x y : Ident) (k) : (m.markAttempt x k).FreeCoin y ↔ m.FreeCoin y := by
  rw [freeCoin_iff, freeCoin_iff, Store.markAttempt, held_change_keep (·.coins.val) m _ _ (by intro; rfl) (by intro; rfl)]
theorem freeCoin_spent (m : Store) (x : Ident) : ¬ (m.change x.1 (coinSpent x.2)).FreeCoin x := by
  rw [freeCoin_iff, held_change_self m _ (by intro; rfl)]
  cases m.held x.1 with
  | none => simp
  | some h => simp [coinSpent, List.getElem?_modify]

theorem attemptMark_markAttempt (m : Store) {x y : Ident} (hx : x.1.length = 64) (hy : y.1.length = 64) (k) :
    (m.markAttempt x k).attemptMark y = if y = x then (m.attemptMark x).bind fun _ => k else m.attemptMark y := by
  obtain ⟨g, i⟩ := x; obtain ⟨g', i'⟩ := y
  simp only [attemptMark_eq, Store.markAttempt]
  by_cases c : g' = g
  · subst c
    rw [held_change_self m _ (by intro; rfl)]
    cases m.held g' with
    | none => simp
    | some h =>
      by_cases d : i' = i
      · subst d
        simp only [Option.map_some, Option.bind_some, attemptTo, alter_val, List.getElem?_modify, if_true]
        rcases h.attempts.val[i']? with _ | _ | _ <;> cases k <;> simp
      · simp [attemptTo, List.getElem?_modify, d, Ne.symm d]
  · rw [held_change_ne m hx hy c (by intro; rfl), if_neg (by simp [c])]
theorem kitMark_markKit (m : Store) {x y : Ident} (hx : x.1.length = 64) (hy : y.1.length = 64) (k) :
    (m.markKit x k).kitMark y = if y = x then (m.kitMark x).bind fun _ => k else m.kitMark y := by
  obtain ⟨g, i⟩ := x; obtain ⟨g', i'⟩ := y
  simp only [kitMark_eq, Store.markKit]
  by_cases c : g' = g
  · subst c
    rw [held_change_self m _ (by intro; rfl)]
    cases m.held g' with
    | none => simp
    | some h =>
      by_cases d : i' = i
      · subst d
        simp only [Option.map_some, Option.bind_some, kitTo, alter_val, List.getElem?_modify, if_true]
        rcases h.kits.val[i']? with _ | _ | _ <;> cases k <;> simp
      · simp [kitTo, List.getElem?_modify, d, Ne.symm d]
  · rw [held_change_ne m hx hy c (by intro; rfl), if_neg (by simp [c])]

/-! ## The sweep -/
theorem held_sweep {m : Store} {g h} (e : m.held g = some h) (c : counts h ≠ [0, 0, 0]) : m.sweep.held g = some h := by
  induction m with
  | nil => simp [held_eq_find] at e
  | cons x m ih =>
    rw [held_cons] at e
    unfold Store.sweep at ih ⊢
    rw [List.filter_cons]
    split at e <;> rename_i d
    · obtain rfl := Option.some.inj e
      rw [if_pos (by simpa using c), held_cons, if_pos d]
    · split
      · rw [held_cons, if_neg d, ih e]
      · exact ih e
theorem counts_ne {T : Type} {l : List (Option T)} {i : ℕ} {a : T} (e : l[i]?.join = some a) : l.countP (·.isSome) ≠ 0 := by
  rw [ne_eq, List.countP_eq_zero]
  intro h
  rcases e' : l[i]? with _ | _ | b <;> simp [e'] at e
  exact h _ (List.mem_of_getElem? e') rfl
theorem attemptMark_sweep {m : Store} {x a} (e : m.attemptMark x = some a) : m.sweep.attemptMark x = some a := by
  rw [attemptMark_eq] at e ⊢
  rcases e' : m.held x.1 with _ | h <;> simp only [e', Option.map_none, Option.bind_none, reduceCtorEq, Option.map_some, Option.bind_some] at e
  obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 e
  rw [held_sweep e' fun c => counts_ne hb (by simpa [counts] using (List.cons.inj c).1)]
  exact e
theorem kitMark_sweep {m : Store} {x a} (e : m.kitMark x = some a) : m.sweep.kitMark x = some a := by
  rw [kitMark_eq] at e ⊢
  rcases e' : m.held x.1 with _ | h <;> simp only [e', Option.map_none, Option.bind_none, reduceCtorEq, Option.map_some, Option.bind_some] at e
  obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.1 e
  rw [held_sweep e' fun c => counts_ne hb (by simpa [counts] using (List.cons.inj (List.cons.inj c).2).1)]
  exact e
/-- No two batches have one digest. -/
def Apart (m : Store) : Prop := (m.map (·.digest)).Nodup
theorem Apart.unique {m : Store} (a : Apart m) {h h' : Held} (e : h ∈ m) (e' : h' ∈ m) (c : h.digest = h'.digest) : h = h' :=
  List.inj_on_of_nodup_map a e e' c
theorem held_sweep_sub {m : Store} (a : Apart m) {g h} (hg : g.length = 64) (e : m.sweep.held g = some h) : m.held g = some h := by
  obtain ⟨c, hm⟩ := held_prefix e
  have hm : h ∈ m := List.mem_of_mem_filter hm
  rcases e' : m.held g with _ | h'
  · rw [held_eq_find, List.find?_eq_none] at e'
    exact absurd (by simpa using c) (e' h hm)
  · obtain ⟨c', hm'⟩ := held_prefix e'
    rw [a.unique hm' hm (bytes_eq.1 ((whole_eq hg c').symm.trans (whole_eq hg c)))]
theorem sweep_reads {α : Type} {m : Store} (a : Apart m) {g : Bytes} (hg : g.length = 64) (r : Held → Option α) {v}
    (e : (m.sweep.held g).bind r = some v) : (m.held g).bind r = some v := by
  obtain ⟨h, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  rw [held_sweep_sub a hg e1]; exact e2
theorem attemptMark_sweep_eq {m : Store} (a : Apart m) {x : Ident} (hx : x.1.length = 64) : m.sweep.attemptMark x = m.attemptMark x := by
  ext v
  refine ⟨fun e => ?_, attemptMark_sweep⟩
  rw [attemptMark_eq, Option.bind_map] at e ⊢
  exact sweep_reads a hx _ e
theorem kitMark_sweep_eq {m : Store} (a : Apart m) {x : Ident} (hx : x.1.length = 64) : m.sweep.kitMark x = m.kitMark x := by
  ext v
  refine ⟨fun e => ?_, kitMark_sweep⟩
  rw [kitMark_eq, Option.bind_map] at e ⊢
  exact sweep_reads a hx _ e
theorem freeCoin_sweep {m : Store} (a : Apart m) {x : Ident} (hx : x.1.length = 64) (e : m.sweep.FreeCoin x) : m.FreeCoin x := by
  rw [freeCoin_iff, Option.bind_map] at e ⊢
  exact sweep_reads a hx _ e

/-! ## Folds of changes at single names -/
section
variable {α : Type} (M : Store → Ident → Option Mark) (T : Store → α → Store) (key : α → Ident) (val : α → Option Mark → Option Mark)
  (hT : ∀ s a y, (key a).1.length = 64 → y.1.length = 64 → M (T s a) y = if y = key a then val a (M s y) else M s y)
include hT
theorem fold_out (L : List α) (hL : ∀ a ∈ L, (key a).1.length = 64) (s : Store) {y : Ident} (hy : y.1.length = 64) (n : y ∉ L.map key) :
    M (L.foldl T s) y = M s y := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at n
    rw [List.foldl_cons, ih (fun b hb => hL b (.tail _ hb)) _ n.2, hT _ _ _ (hL a (.head _)) hy, if_neg n.1]
theorem fold_in (L : List α) (hL : ∀ a ∈ L, (key a).1.length = 64) (nd : (L.map key).Nodup) (s : Store) {a : α} (ha : a ∈ L) :
    M (L.foldl T s) (key a) = val a (M s (key a)) := by
  induction L generalizing s with
  | nil => cases ha
  | cons b L ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have hL' : ∀ c ∈ L, (key c).1.length = 64 := fun c hc => hL c (.tail _ hc)
    rw [List.foldl_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [fold_out M T key val hT L hL' _ (hL a ha) nd.1, hT _ _ _ (hL a ha) (hL a ha), if_pos rfl]
    · rw [ih hL' nd.2 _ ha', hT _ _ _ (hL b (.head _)) (hL a ha), if_neg fun e : key a = key b => nd.1 (e ▸ List.mem_map_of_mem ha')]
end
theorem fold_keep {α β : Type} (M : Store → β) (T : Store → α → Store) (hT : ∀ s a, M (T s a) = M s) (L : List α) (s : Store) :
    M (L.foldl T s) = M s := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih => rw [List.foldl_cons, ih, hT]

end Refine.Frazil.Holder
