import Refine.Serac.Statement.Once
import Refine.Serac.Proof.Rules
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical Memory
open Refine.NunatakCores (Ident Stand out out_map mem_out mem_out_of_ne not_mem_out)
open Common (Bytes)

variable {φ : Type} {j : ℕ} {m m' : Memory φ} {w : Option order.Order}
theorem Memory.Apart.same (hm : m.Apart) {h k : Kept} (a : h ∈ m.items) (b : k ∈ m.items) (e : h.id = k.id) : h = k :=
  List.inj_on_of_nodup_map hm.1 a b e
theorem Memory.Apart.sameKey (hm : m.Apart) {a b : Opened φ} (x : a ∈ m.attempts) (y : b ∈ m.attempts) (e : a.key = b.key) : a = b :=
  List.inj_on_of_nodup_map hm.2.2.2.1 x y e

namespace Tidy
theorem empty : Tidy j ({} : Memory φ) none :=
  ⟨by simp [Apart, names, keys], by simp, by simp, by simp, by simp, by simp⟩
/-- A step that erases or frees keeps Tidy if it keeps the attempts of bound items, and what the order in work names. -/
theorem below (t : Tidy j m w) (b : Below (· = .free) m m')
    (hb : ∀ h ∈ m'.items, ∀ a ∈ m.attempts, h.state = .bound a.key → a ∈ m'.attempts)
    (hk : w = none ∨ (∀ h ∈ m.items, h.state = .locked → h ∈ m'.items) ∧ m.pools ⊆ m'.pools) : Tidy j m' w := by
  refine ⟨b.apart (by simp) t.apart, fun a ha h hh part e => ?_, fun h hh x e => ?_, fun h hh e => ?_, fun o ho x hx => ?_, fun o ho n g e => ?_⟩
  · obtain ⟨k, hk, e1, e2, -⟩ := b.items h hh
    rw [e2]
    exact t.serve a (b.subset ha) k hk part (e1 ▸ e)
  · obtain ⟨k, hk, e1, -, s | s⟩ := b.items h hh
    · obtain ⟨a, ha, rfl, c⟩ := t.bound k hk x (s ▸ e)
      exact ⟨a, hb h hh a ha e, rfl, e1 ▸ c⟩
    · simp [e] at s
  · obtain ⟨k, hk, e1, -, s | s⟩ := b.items h hh
    · exact e1 ▸ t.locked k hk (s ▸ e)
    · simp [e] at s
  · obtain ⟨k, c, e⟩ := t.held o ho x hx
    rcases hk with rfl | hk
    · cases ho
    · exact ⟨k, hk.1 k c e.2.1, e⟩
  · obtain ⟨β, c⟩ := t.pool o ho n g e
    rcases hk with rfl | hk
    · cases ho
    · exact ⟨β, hk.2 c⟩
theorem close (t : Tidy j m w) (i : ℕ) : Tidy j (m.close i) w := by
  cases c : m.attempts[i]? with
  | none => rwa [close_none c]
  | some a =>
    refine t.below (close_below m i) (fun h hh b hb e => ?_) (.inr ⟨fun h hh e => ?_, ?_⟩) <;> rw [close_eq c] at *
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hh
      refine mem_out_of_ne c hb ?_
      rintro rfl
      rw [Kept.freed_state] at e
      split at e <;> simp_all
    · exact List.mem_map.2 ⟨h, hh, Kept.freed_of_ne (by simp [e])⟩
theorem closeHolder (t : Tidy j m w) (s : Stand) : Tidy j (m.closeHolder s) w := by
  rcases m.closeHolder_cases s with e | ⟨i, e⟩ <;> rw [e]
  exacts [t, t.close i]
theorem erase (t : Tidy j m w) {i : ℕ} {h : Kept} (e : m.items[i]? = some h) (s : h.state ≠ .locked) : Tidy j (m.erase i) w :=
  t.below (erase_below m i) (fun _ _ _ a _ => a) (.inr ⟨fun _ hk c => mem_out_of_ne e hk fun d => s (d ▸ c), fun _ x => x⟩)
theorem kit (t : Tidy j m w) (i : ℕ) : Tidy j { m with kits := out m.kits i } w :=
  t.below (kit_below m i) (fun _ _ _ a _ => a) (.inr ⟨fun _ x _ => x, fun _ x => x⟩)
theorem spend (t : Tidy j m w) {i part : ℕ} {h : Kept} (e : m.spend i part = some (h, m')) : Tidy j m' w := by
  obtain ⟨a, k, -, -, -, e1, e2, rfl⟩ := spend_some e
  exact t.erase e1 (by simp [e2])
theorem closeFlights (t : Tidy j m w) : Tidy j m.closeFlights w := sweep_inv (Tidy j · w) (fun i _ h _ => h.close i) _ _ _ t
theorem unlocked (t : Tidy j m none) {h : Kept} (hh : h ∈ m.items) : h.state ≠ .locked := fun e => by simpa using t.locked h hh e
theorem dropNamed (t : Tidy j m none) (x : Ident) : Tidy j (m.dropNamed x) none := by
  have s : Tidy j (m.dropItems x) none ∧ (m.dropItems x).kits = m.kits ∧ (m.dropItems x).pools = m.pools := by
    refine sweep_inv (fun y : Memory φ => Tidy j y none ∧ y.kits = m.kits ∧ y.pools = m.pools) ?_ _ _ _ ⟨t, rfl, rfl⟩
    rintro i y ⟨a, b, c⟩ ⟨h, hh, -⟩
    rw [drop_eq hh]
    refine ⟨(a.erase hh (a.unlocked (List.mem_of_getElem? hh))).closeHolder _, ?_⟩
    rcases (y.erase i).closeHolder_cases h.state with e | ⟨k, e⟩ <;> rw [e]
    · exact ⟨b, c⟩
    · cases d : (y.erase i).attempts[k]? with
      | none => rw [close_none d]; exact ⟨b, c⟩
      | some a => rw [close_eq d]; exact ⟨b, c⟩
  refine s.1.below ⟨fun h hh => ⟨h, hh, rfl, rfl, .inl rfl⟩, .refl _, .refl _, ?_, ?_⟩ (fun _ _ _ a _ => a) (.inl rfl)
  · rw [s.2.1]; exact without_subperm _ _
  · rw [s.2.2]; exact without_subperm _ _
theorem fail (t : Tidy j m w) : Tidy j m.fail none := by
  have p := fun h (hh : h ∈ m.fail.items) => List.mem_filter.1 ((without_perm (·.state = .locked) m.items).subset hh)
  exact ⟨(fail_below (ok := fun _ => False) m).apart (by simp) t.apart, fun a ha h hh => t.serve a ha h (p h hh).1,
    fun h hh => t.bound h (p h hh).1, fun h hh e => by simpa [e] using (p h hh).2, by simp, by simp⟩
/-- With no item owed, the batch may end. -/
theorem idle (t : Tidy j m w) (e : ∀ o ∈ w, named o = []) : Tidy j m none :=
  ⟨t.apart, t.serve, t.bound, fun h hh c => by
    obtain ⟨o, ho, d⟩ := t.locked h hh c
    simp [e o ho, owed] at d, by simp, by simp⟩
theorem map {ψ : Type} (g : φ → ψ) : Tidy j (m.map g) w ↔ Tidy j m w := by
  refine ⟨fun t => ⟨(map_apart m g).1 t.apart, fun a ha => t.serve _ (List.mem_map_of_mem ha), fun h hh x e => ?_, t.locked, t.held, t.pool⟩,
    fun t => ⟨(map_apart m g).2 t.apart, fun a ha => ?_, fun h hh x e => ?_, t.locked, t.held, t.pool⟩⟩
  · obtain ⟨a, ha, c⟩ := t.bound h hh x e
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨b, hb, c⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact t.serve b hb
  · obtain ⟨a, ha, c⟩ := t.bound h hh x e
    exact ⟨_, List.mem_map_of_mem ha, c⟩

/-! ## Lock -/
theorem lock_names (m : Memory φ) (l : List ℕ) : (m.lock l).names = m.names ∧ (m.lock l).pools = m.pools := by
  induction l generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons i l ih =>
    rw [lock_cons, (ih _).1, (ih _).2]
    unfold lockOne
    cases m.items[i]? with
    | none => exact ⟨rfl, rfl⟩
    | some h =>
      refine ⟨(put_names ..).trans (closeHolder_names ..), ?_⟩
      change (m.closeHolder h.state).pools = _
      rcases m.closeHolder_cases h.state with e | ⟨k, e⟩ <;> rw [e]
      cases d : m.attempts[k]? with
      | none => rw [close_none d]
      | some a => rw [close_eq d]
/-- The part of Tidy that each single lock keeps. -/
def Locking (N : Ident → Prop) (m : Memory φ) : Prop :=
  (∀ h ∈ m.items, ∀ x, h.state = .bound x → ∃ a ∈ m.attempts, a.key = x ∧ h.id ∈ a.names) ∧ ∀ h ∈ m.items, h.state = .locked → N h.id
theorem Locking.close {N} (t : Locking N m) (i : ℕ) : Locking N (m.close i) := by
  cases c : m.attempts[i]? with
  | none => rwa [close_none c]
  | some a =>
    rw [close_eq c]
    refine ⟨fun h hh x e => ?_, fun h hh e => ?_⟩ <;> obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hh <;> rw [Kept.freed_state] at e <;> split at e
    · cases e
    · obtain ⟨b, hb, rfl, d⟩ := t.1 k hk x e
      exact ⟨b, mem_out_of_ne c hb (by rintro rfl; contradiction), rfl, by simpa using d⟩
    · cases e
    · simpa using t.2 k hk e
theorem Locking.lock {N} (l : List ℕ) (t : Locking N m) (hl : ∀ i ∈ l, ∀ x ∈ m.names[i]?, N x) : Locking N (m.lock l) := by
  induction l generalizing m with
  | nil => exact t
  | cons i l ih =>
    refine ih (m := m.lockOne i) ?_ fun k hk => (lock_names m [i]).1.symm ▸ hl k (List.mem_cons_of_mem _ hk)
    unfold lockOne
    cases c : m.items[i]? with
    | none => exact t
    | some h =>
      have u : Locking N (m.closeHolder h.state) := by
        rcases m.closeHolder_cases h.state with e | ⟨k, e⟩ <;> rw [e]
        exacts [t, t.close k]
      refine ⟨fun k hk x e => ?_, fun k hk e => ?_⟩ <;> rcases mem_put hk with d | ⟨y, d, rfl⟩
      · exact u.1 k d x e
      · cases e
      · exact u.2 k d e
      · refine hl i List.mem_cons_self _ ?_
        rw [← closeHolder_names m h.state, names, List.getElem?_map, Option.mem_def.1 d]
        rfl
theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r →
    (∀ a ∈ l, ∃ b ∈ r, f a = some b) ∧ ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], _, e => by cases e; simp
  | a :: l, _, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, e2, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨u, v⟩ := mapM_mem e2
    simp only [List.forall_mem_cons]
    exact ⟨⟨⟨b, List.mem_cons_self, e1⟩, fun x hx => (u x hx).imp fun _ y => ⟨List.mem_cons_of_mem _ y.1, y.2⟩⟩,
      ⟨a, List.mem_cons_self, e1⟩, fun x hx => (v x hx).imp fun _ y => ⟨List.mem_cons_of_mem _ y.1, y.2⟩⟩
theorem lock (t : Tidy j m none) {o : order.Order} {l : List ℕ} (e : m.admits (named o) o.signers.val j = some l)
    (hp : ∀ n g, o.task = .Nonces n (some g) → ∃ β, (bytes g.val, o.signers.val, β) ∈ m.pools) : Tidy j (m.lock l) (some o) := by
  obtain ⟨u, v⟩ := mapM_mem e
  simp only [Option.filter_eq_some_iff, decide_eq_true_eq] at u v
  have b := lock_below m l
  have k := Locking.lock (N := (· ∈ (owed (named o) o.signers.val j).map (·.1))) l ⟨t.bound, fun h hh c => (t.unlocked hh c).elim⟩ fun i hi x hx => by
    obtain ⟨y, hy, c, -⟩ := v i hi
    obtain ⟨h, d, e⟩ := find_some c
    rw [names, List.getElem?_map, Option.mem_def.1 d] at hx
    cases hx
    exact List.mem_map.2 ⟨y, hy, e.symm⟩
  refine ⟨b.apart (by simp) t.apart, fun a ha h hh part c => ?_, k.1, fun h hh c => ⟨o, rfl, k.2 h hh c⟩, fun o' ho x hx => ?_, fun o' ho n g c => ?_⟩
  · obtain ⟨y, hy, e1, e2, -⟩ := b.items h hh
    rw [e2]
    exact t.serve a (b.subset ha) y hy part (e1 ▸ c)
  · cases ho
    obtain ⟨i, hi, c, h, d, e1, e2, -⟩ := u x hx
    obtain ⟨y, d', e3⟩ := find_some c
    cases (Option.mem_def.1 d).symm.trans d'
    exact ⟨_, List.mem_of_getElem? (lock_spec t.apart l d (.inl hi)).1, e3, rfl, e1, e2⟩
  · cases ho
    rw [(lock_names m l).2]
    exact hp n g c
end Tidy

end Refine.Serac
