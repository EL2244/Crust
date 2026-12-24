import Refine.Serac.Statement.Pool
import Refine.NunatakCores.Proof.Rules.Steps
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Ident Stand out out_concat out_length out_map out_subperm mem_out mem_out_of_ne out_before out_filter not_mem_out
  nodup_of_subperm subperm_map)
open Common (Bytes)

@[simp] theorem Kept.freed_id (s : Stand) (h : Kept) : (h.freed s).id = h.id := by unfold Kept.freed; split <;> rfl
@[simp] theorem Kept.freed_item (s : Stand) (h : Kept) : (h.freed s).item = h.item := by unfold Kept.freed; split <;> rfl
theorem Kept.freed_state (s : Stand) (h : Kept) : (h.freed s).state = if h.state = s then .free else h.state := by
  unfold Kept.freed; split <;> rfl
theorem Kept.freed_of_ne {s : Stand} {h : Kept} (hs : h.state ≠ s) : h.freed s = h := if_neg hs

section Sweeps
variable {μ α : Type}
/-- An invariant of a sweep, by the steps that are left and the place. -/
theorem sweep_ind {hit : μ → ℕ → Prop} {act : μ → ℕ → μ} (I : ℕ → ℕ → μ → Prop)
    (hact : ∀ n i m, I (n + 1) i m → hit m i → I n i (act m i)) (hskip : ∀ n i m, I (n + 1) i m → ¬ hit m i → I n (i + 1) m) :
    ∀ n i m, I n i m → ∃ j, I 0 j (sweep hit act n i m)
  | 0, i, _, h => ⟨i, h⟩
  | n + 1, i, m, h => by
    rw [sweep]
    split
    · exact sweep_ind I hact hskip n i _ (hact n i m h ‹_›)
    · exact sweep_ind I hact hskip n (i + 1) _ (hskip n i m h ‹_›)
theorem sweep_inv {hit : μ → ℕ → Prop} {act : μ → ℕ → μ} (I : μ → Prop)
    (hact : ∀ i m, I m → hit m i → I (act m i)) (n i : ℕ) (m : μ) (h : I m) : I (sweep hit act n i m) :=
  (sweep_ind (fun _ _ m => I m) (fun _ i m => hact i m) (fun _ _ _ h _ => h) n i m h).elim fun _ h => h
/-- A map that keeps the test and the act carries a sweep over. -/
theorem map_sweep {ν : Type} (g : μ → ν) {hit : μ → ℕ → Prop} {act : μ → ℕ → μ} {hit' : ν → ℕ → Prop} {act' : ν → ℕ → ν}
    (h1 : ∀ m i, hit' (g m) i ↔ hit m i) (h2 : ∀ m i, act' (g m) i = g (act m i)) :
    ∀ n i (m : μ), sweep hit' act' n i (g m) = g (sweep hit act n i m)
  | 0, _, _ => rfl
  | n + 1, i, m => by
    rw [sweep, sweep]
    by_cases c : hit m i
    · rw [if_pos c, if_pos ((h1 m i).2 c), h2, map_sweep g h1 h2]
    · rw [if_neg c, if_neg fun x => c ((h1 m i).1 x), map_sweep g h1 h2]
/-- A sweep whose act erases the entry of a list f m leaves no entry with the mark p and keeps the others. -/
theorem sweep_list (f : μ → List α) (p : α → Prop) {hit : μ → ℕ → Prop} {act : μ → ℕ → μ}
    (hhit : ∀ m i, hit m i ↔ ∃ a ∈ (f m)[i]?, p a) (hact : ∀ m i, hit m i → f (act m i) = out (f m) i) (m : μ) :
    let r := f (sweep hit act (f m).length 0 m)
    (∀ a ∈ r, ¬ p a) ∧ r.Perm ((f m).filter fun y => ¬ p y) := by
  obtain ⟨j, h1, h2, h3⟩ := sweep_ind (hit := hit) (act := act) (fun n i x => n + i = (f x).length ∧
      (∀ j < i, ∀ a ∈ (f x)[j]?, ¬ p a) ∧ ((f x).filter fun y => ¬ p y).Perm ((f m).filter fun y => ¬ p y)) (by
      rintro n i x ⟨h1, h2, h3⟩ c
      obtain ⟨a, ha, hp⟩ := (hhit x i).1 c
      rw [hact x i c]
      refine ⟨by rw [out_length]; omega, fun j hj => ?_, (out_filter ha _ (by simpa using hp)).trans h3⟩
      rw [out_before (by omega) hj]
      exact h2 j hj) (by
      rintro n i x ⟨h1, h2, h3⟩ c
      refine ⟨by omega, fun j hj a ha hp => ?_, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h2 j hj a ha hp
      · exact c ((hhit x j).2 ⟨a, ha, hp⟩)) (f m).length 0 m ⟨by simp, by simp, .refl _⟩
  have all : ∀ a ∈ f (sweep hit act (f m).length 0 m), ¬ p a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact h2 i (by omega) _ (List.getElem?_eq_getElem hi)
  exact ⟨all, by rwa [List.filter_eq_self.2 fun a ha => by simpa using all a ha] at h3⟩
theorem without_perm (hit : α → Prop) (l : List α) : (without hit l).Perm (l.filter (¬ hit ·)) :=
  (sweep_list id hit (fun _ _ => Iff.rfl) (fun _ _ _ => rfl) l).2
theorem without_subperm (hit : α → Prop) (l : List α) : (without hit l).Subperm l :=
  (without_perm hit l).subperm.trans List.filter_sublist.subperm
theorem lastOf_some {hit : α → Prop} {l : List α} {i : ℕ} (h : lastOf hit l = some i) : ∃ x ∈ l[i]?, hit x := by
  have := List.mem_of_getLast? h
  simpa using (List.mem_filter.1 this).2
theorem lastOf_none {hit : α → Prop} {l : List α} (h : lastOf hit l = none) : ∀ x ∈ l, ¬ hit x := by
  intro x hx c
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have : i ∈ (List.range l.length).filter fun j => ∃ y ∈ l[j]?, hit y := by simp [hi, c]
  rw [List.getLast?_eq_none_iff.1 h] at this
  simp at this
theorem lastOf_lt {hit : α → Prop} {l : List α} {i : ℕ} (h : lastOf hit l = some i) : i < l.length :=
  (lastOf_some h).elim fun _ e => (List.getElem?_eq_some_iff.1 e.1).1
end Sweeps

namespace Memory
variable {φ : Type} {m : Memory φ}
theorem find_some {x : Ident} {i : ℕ} (h : m.find x = some i) : ∃ k ∈ m.items[i]?, k.id = x := lastOf_some h
theorem find_none {x : Ident} (h : m.find x = none) : x ∉ m.names := fun hx => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  exact lastOf_none h k hk rfl
theorem pool_some {g : Bytes} {i : ℕ} (h : m.pool g = some i) : ∃ x ∈ m.pools[i]?, x.1 = g := lastOf_some h
theorem kit_some {s : Bytes} {k i : ℕ} (h : m.kit s k = some i) : ∃ x ∈ m.kits[i]?, x.1.2 = k ∧ x.1.1.take 8 = s := by
  obtain ⟨hi, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨_, List.getElem?_eq_getElem hi, by simpa using h1⟩
theorem attempt_some {s : Bytes} {k i : ℕ} (h : m.attempt s k = some i) : ∃ a ∈ m.attempts[i]?, a.key.2 = k ∧ s <+: a.key.1 := by
  obtain ⟨hi, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨_, List.getElem?_eq_getElem hi, by simpa using h1⟩
theorem attempt_none {s : Bytes} {k : ℕ} (h : m.attempt s k = none) : ∀ a ∈ m.attempts, ¬ (a.key.2 = k ∧ s <+: a.key.1) := by
  intro a ha
  simpa using List.findIdx?_eq_none_iff.1 h a ha
theorem close_eq {i : ℕ} {a : Opened φ} (h : m.attempts[i]? = some a) :
    m.close i = ⟨m.items.map (Kept.freed (.bound a.key)), m.kits, m.pools, out m.attempts i⟩ := by simp [close, h]
theorem close_none {i : ℕ} (h : m.attempts[i]? = none) : m.close i = m := by simp [close, h]
theorem closeHolder_cases (m : Memory φ) (s : Stand) : m.closeHolder s = m ∨ ∃ i, m.closeHolder s = m.close i := by
  cases s with
  | bound x =>
    cases h : m.attempt x.1 x.2 with
    | none => left; simp [closeHolder, h]
    | some i => right; exact ⟨i, by simp [closeHolder, h]⟩
  | _ => left; rfl
theorem drop_eq {i : ℕ} {h : Kept} (e : m.items[i]? = some h) : m.drop i = (m.erase i).closeHolder h.state := by simp [drop, e]
theorem drop_none {i : ℕ} (e : m.items[i]? = none) : m.drop i = m := by simp [drop, e]
theorem bound_some {i part j : ℕ} (e : m.bound i part = some j) : ∃ a h, m.attempts[i]? = some a ∧ a.names[part]? = some h.id ∧
    m.find h.id = some j ∧ m.items[j]? = some h ∧ h.state = .bound a.key := by
  simp only [bound, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at e
  obtain ⟨a, ha, x, hx, hj, h, hh, hs⟩ := e
  obtain ⟨k, hk, rfl⟩ := find_some hj
  obtain rfl : k = h := by simpa [Option.mem_def.1 hh] using (Option.mem_def.1 hk).symm
  exact ⟨a, k, ha, hx, hj, hh, hs⟩
theorem spend_some {i part : ℕ} {h : Kept} {m' : Memory φ} (e : m.spend i part = some (h, m')) :
    ∃ a j, m.attempts[i]? = some a ∧ a.names[part]? = some h.id ∧ m.bound i part = some j ∧ m.items[j]? = some h ∧
      h.state = .bound a.key ∧ m' = m.erase j := by
  simp only [spend, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨j, hj, k, hk, rfl, rfl⟩ := e
  obtain ⟨a, h, e1, e2, -, e4, e5⟩ := bound_some hj
  obtain rfl : h = k := by simpa [hk] using e4.symm
  exact ⟨a, j, e1, e2, hj, hk, e5, rfl⟩
/-- The sweep of dropNamed over the items. -/
def dropItems (m : Memory φ) (x : Ident) : Memory φ :=
  sweep (fun m i => ∃ h ∈ m.items[i]?, h.id.1.take 8 = x.1 ∧ h.id.2 = x.2) drop m.items.length 0 m
end Memory

end Refine.Serac
