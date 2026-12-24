import Refine.NunatakCores.Proof.Rules.Pass
import Refine.NunatakCores.Proof.Rules.Map
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Classical
open Common (Bytes)

namespace Memory
variable {φ : Type} {m : Memory φ}
theorem close_key (hm : m.Apart) {i : ℕ} {a : Opened φ} (h : m.attempts[i]? = some a) : a.key ∉ (m.close i).keys := by
  rw [close_eq h]
  simp only [keys, ← out_map]
  exact not_mem_out (by simp [h]) hm.2.1
/-- An item stays as it is, unless the attempt to which it is bound is closed. -/
theorem close_keeps (hm : m.Apart) (i : ℕ) {j : ℕ} {h : Kept} (e : m.items[j]? = some h) :
    (m.close i).items[j]? = some h ∨ ∃ y, h.state = .bound y ∧ y ∉ (m.close i).keys ∧ (m.close i).items[j]? = some { h with state := .free } := by
  cases c : m.attempts[i]? with
  | none => rw [close_none c]; exact .inl e
  | some a =>
    by_cases s : h.state = .bound a.key
    · exact .inr ⟨_, s, close_key hm c, by rw [close_eq c]; simp [e, Kept.freed, s]⟩
    · left; rw [close_eq c]; simp [e, Kept.freed_of_ne s]
theorem closeHolder_keeps (hm : m.Apart) (s : Stand) {j : ℕ} {h : Kept} (e : m.items[j]? = some h) :
    (m.closeHolder s).items[j]? = some h ∨
      ∃ y, h.state = .bound y ∧ y ∉ (m.closeHolder s).keys ∧ (m.closeHolder s).items[j]? = some { h with state := .free } := by
  rcases m.closeHolder_cases s with c | ⟨i, c⟩ <;> rw [c]
  exacts [.inl e, close_keeps hm i e]
theorem closeHolder_key (hm : m.Apart) {y : Ident} (hy : y.1.length = 64) : y ∉ (m.closeHolder (.bound y)).keys := by
  have same : ∀ a ∈ m.attempts, a.key.2 = y.2 → y.1 <+: a.key.1 → a.key = y := fun a ha e1 e2 =>
    Prod.ext (e2.eq_of_length (hy.trans (hm.2.2.1 _ (List.mem_map_of_mem ha)).symm)).symm e1
  simp only [closeHolder]
  cases c : m.attempt y.1 y.2 with
  | none =>
    intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact attempt_none c a ha ⟨rfl, List.prefix_rfl⟩
  | some i =>
    obtain ⟨a, ha, e1, e2⟩ := attempt_some c
    rw [← same a (List.mem_of_getElem? ha) e1 e2]
    exact close_key hm ha
theorem closeHolder_names (m : Memory φ) (s : Stand) : (m.closeHolder s).names = m.names := by
  rcases m.closeHolder_cases s with c | ⟨i, c⟩ <;> rw [c]
  cases e : m.attempts[i]? with
  | none => rw [close_none e]
  | some a => rw [close_eq e]; simp [names, Function.comp_def]

theorem closeFlights_spec (m : Memory φ) : m.closeFlights.attempts.Perm (m.attempts.filter (·.flight.isNone)) ∧ m.closeFlights.items =
    m.items.map fun h => if ∃ a ∈ m.attempts, a.flight.isSome ∧ h.state = .bound a.key then { h with state := .free } else h := by
  let g (A : List (Opened φ)) (h : Kept) : Kept := if ∃ a ∈ A, a.flight.isSome ∧ h.state = .bound a.key then { h with state := .free } else h
  have r := m.closeFlights_ready
  obtain ⟨h1, h2⟩ := sweep_inv (hit := fun (m : Memory φ) i => ∃ a ∈ m.attempts[i]?, a.flight.isSome) (act := close)
    (fun x => (x.attempts.filter (·.flight.isNone)).Perm (m.attempts.filter (·.flight.isNone)) ∧
      x.items.map (g x.attempts) = m.items.map (g m.attempts)) (by
      rintro i x ⟨h1, h2⟩ ⟨a, ha, hf⟩
      rw [close_eq ha]
      refine ⟨(out_filter ha _ (by simpa using hf)).trans h1, ?_⟩
      rw [← h2, List.map_map]
      refine List.map_congr_left fun h _ => ?_
      by_cases s : h.state = .bound a.key
      · simp only [Function.comp, Kept.freed, if_pos s, g]
        rw [if_pos (show ∃ b ∈ x.attempts, b.flight.isSome ∧ h.state = .bound b.key from ⟨a, List.mem_of_getElem? ha, hf, s⟩)]
        simp
      · simp only [Function.comp, Kept.freed_of_ne s, g]
        refine if_congr ⟨fun ⟨b, c, d⟩ => ⟨b, mem_out c, d⟩, fun ⟨b, c, d⟩ => ⟨b, mem_out_of_ne ha c ?_, d⟩⟩ rfl rfl
        rintro rfl
        exact s d.2) m.attempts.length 0 m ⟨.refl _, rfl⟩
  refine ⟨?_, Eq.trans ?_ h2⟩
  · rwa [List.filter_eq_self.2 fun a ha => by simp [r a ha]] at h1
  · conv_lhs => rw [← List.map_id m.closeFlights.items]
    refine List.map_congr_left fun h _ => (if_neg ?_).symm
    rintro ⟨a, ha, hf, -⟩
    simp [r a ha] at hf

/-- A sweep over the items, whose act erases the entry, leaves no entry with the mark p and keeps the others. -/
theorem sweep_items {β : Type} (f : Kept → β) (p : β → Prop) {hit : Memory φ → ℕ → Prop} {act : Memory φ → ℕ → Memory φ}
    (hhit : ∀ m i, hit m i ↔ ∃ h ∈ m.items[i]?, p (f h)) (hact : ∀ m i, hit m i → (act m i).items.map f = out (m.items.map f) i)
    (m : Memory φ) : let r := sweep hit act m.items.length 0 m
      (∀ h ∈ r.items, ¬ p (f h)) ∧ (r.items.map f).Perm ((m.items.map f).filter fun y => ¬ p y) := by
  obtain ⟨j, h1, h2, h3⟩ := sweep_ind (hit := hit) (act := act) (fun n i x => n + i = (x.items.map f).length ∧
      (∀ j < i, ∀ a ∈ (x.items.map f)[j]?, ¬ p a) ∧ ((x.items.map f).filter fun y => ¬ p y).Perm ((m.items.map f).filter fun y => ¬ p y)) (by
      rintro n i x ⟨h1, h2, h3⟩ c
      obtain ⟨a, ha, hp⟩ := (hhit x i).1 c
      rw [hact x i c]
      refine ⟨by rw [out_length]; omega, fun j hj => ?_, (out_filter (a := f a) (by simp [Option.mem_def.1 ha]) _ (by simpa using hp)).trans h3⟩
      rw [out_before (by omega) hj]
      exact h2 j hj) (by
      rintro n i x ⟨h1, h2, h3⟩ c
      refine ⟨by omega, fun j hj a ha hp => ?_, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h2 j hj a ha hp
      · rw [Option.mem_def, List.getElem?_map] at ha
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 ha
        exact c ((hhit x j).2 ⟨k, hk, hp⟩)) m.items.length 0 m ⟨by simp, by simp, .refl _⟩
  have all : ∀ a ∈ (sweep hit act m.items.length 0 m).items.map f, ¬ p a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact h2 i (by omega) _ (List.getElem?_eq_getElem hi)
  exact ⟨fun h hh => all _ (List.mem_map_of_mem hh), by rwa [List.filter_eq_self.2 fun a ha => by simpa using all a ha] at h3⟩
theorem fail_spec (m : Memory φ) : m.fail.items.Perm (m.items.filter (·.state ≠ .locked)) ∧ m.fail.attempts = m.attempts := by
  refine ⟨by simpa [fail] using (sweep_items id (·.state = .locked) (act := erase) (fun _ _ => Iff.rfl) (fun _ _ _ => by simp [erase]) m).2, ?_⟩
  exact sweep_inv (act := erase) (fun x => x.attempts = m.attempts) (fun _ _ h _ => h) _ _ _ rfl
theorem dropNamed_spec (hm : m.Apart) (x : Ident) : (m.dropNamed x).names.Perm (m.names.filter fun y => ¬ (x.1 <+: y.1 ∧ y.2 = x.2)) ∧
    ∀ h ∈ m.items, x.1 <+: h.id.1 → h.id.2 = x.2 → ∀ y, h.state = .bound y → y ∉ (m.dropNamed x).keys := by
  obtain ⟨a, b⟩ := sweep_items (φ := φ) (·.id) (fun y => x.1 <+: y.1 ∧ y.2 = x.2) (act := drop) (fun _ _ => Iff.rfl) (fun z i ⟨h, hh, _⟩ => by
    rw [drop_eq hh, out_map]
    exact closeHolder_names ..) m
  refine ⟨by convert b <;> rfl, fun h hh e1 e2 y hy => ?_⟩
  refine (sweep_inv (hit := fun (m : Memory φ) i => ∃ h ∈ m.items[i]?, x.1 <+: h.id.1 ∧ h.id.2 = x.2) (act := drop)
    (fun z => z.Apart ∧ (y ∉ z.keys ∨ h ∈ z.items)) ?_ m.items.length 0 m ⟨hm, .inr hh⟩).2.resolve_right fun c => a h c ⟨e1, e2⟩
  rintro i z ⟨hz, c⟩ ⟨k, hk, -⟩
  refine ⟨(drop_below z i).apart (by simp) hz, c.elim (fun c => .inl fun d => c ((drop_below z i).keys.subset d)) fun c => ?_⟩
  have hz' : (z.erase i).Apart := (erase_below (ok := fun _ => False) z i).apart (by simp) hz
  rw [drop_eq hk]
  by_cases s : h = k
  · subst s
    rw [hy]
    exact .inl (closeHolder_key hz' (hz.2.2.2 h c y hy))
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem (mem_out_of_ne hk c s)
    rcases closeHolder_keeps hz' k.state hj with d | ⟨y', d1, d2, -⟩
    · exact .inr (List.mem_of_getElem? d)
    · obtain rfl : y = y' := by simpa [hy] using d1
      exact .inl d2

theorem lockOne_spec (hm : m.Apart) (i : ℕ) {j : ℕ} {h : Kept} (e : m.items[j]? = some h) : ∃ s,
    (m.lockOne i).items[j]? = some { h with state := s } ∧ (i = j ∨ h.state = .locked → s = .locked) ∧
    ∀ y, h.state = .bound y → y ∉ (m.lockOne i).keys ∨ i ≠ j ∧ s = h.state := by
  unfold lockOne
  cases c : m.items[i]? with
  | none => exact ⟨h.state, e, fun d => d.elim (fun d => by simp [d, e] at c) id, fun y _ => .inr ⟨fun d => by simp [d, e] at c, rfl⟩⟩
  | some k =>
    have keep := closeHolder_keeps hm k.state e
    by_cases d : i = j
    · subst d
      obtain rfl : k = h := by simpa [e] using c.symm
      refine ⟨.locked, by rcases keep with t | ⟨_, -, -, t⟩ <;> simp [put, t], fun _ => rfl, fun y hy => .inl ?_⟩
      have := closeHolder_key hm (hm.2.2.2 k (List.mem_of_getElem? e) y hy)
      rwa [← hy] at this
    · rcases keep with t | ⟨y, t1, t2, t⟩
      · exact ⟨h.state, by simp [put, t, d], fun u => u.resolve_left d, fun _ _ => .inr ⟨d, rfl⟩⟩
      · refine ⟨.free, by simp [put, t, d], fun u => by simpa [t1] using u.resolve_left d, fun y' hy => .inl ?_⟩
        obtain rfl : y = y' := by simpa [hy] using t1.symm
        exact t2
theorem lock_spec (hm : m.Apart) (places : List ℕ) {j : ℕ} {h : Kept} (e : m.items[j]? = some h) (hj : j ∈ places ∨ h.state = .locked) :
    (m.lock places).items[j]? = some { h with state := .locked } ∧ ∀ y, h.state = .bound y → y ∉ (m.lock places).keys := by
  induction places generalizing m h with
  | nil =>
    have s : h.state = .locked := by simpa using hj
    exact ⟨by rw [← s]; exact e, fun y hy => by simp [s] at hy⟩
  | cons i l ih =>
    obtain ⟨s, a, b, c⟩ := lockOne_spec hm i e
    obtain ⟨u, v⟩ := ih ((lockOne_below m i).apart (by simp) hm) a (by
      rcases hj with hj | hj
      · exact (List.mem_cons.1 hj).symm.imp_right fun d => b (.inl d.symm)
      · exact .inr (b (.inr hj)))
    exact ⟨u, fun y hy => (c y hy).elim (fun d t => d ((lock_below _ l).keys.subset t)) fun d => v y (d.2.trans hy)⟩

theorem pass_apart (hm : m.Apart) (o : items.Order) (made : items.Made) (hg : ∀ x ∈ m.names ++ m.keys, x.1 ≠ bytes made.digest.val)
    (hn : (made.items.val.map (·.1)).Nodup) : (m.pass o made).Apart := by
  obtain ⟨a, -, l, s, e, -⟩ := pass_spec m o made
  have len : (bytes made.digest.val).length = 64 := by simp
  refine ⟨nodup_of_subperm a.names ?_, ?_, fun x hx => ?_, fun h hh x hx => ?_⟩
  · simp only [names, List.map_append, brought, List.map_map]
    refine List.nodup_append.2 ⟨hm.1, ?_, fun x hx y hy c => ?_⟩
    · rw [List.map_reverse, List.nodup_reverse]
      refine List.Nodup.of_map (·.2) ?_
      rw [List.map_map]
      have := hn.map (f := fun u : Usize => u.val) fun _ _ c => UScalar.eq_of_val_eq c
      rwa [List.map_map] at this
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact hg x (List.mem_append_left _ hx) (c ▸ rfl)
  · simp only [keys, e, List.map_append, List.map_map]
    refine List.nodup_append.2 ⟨hm.2.1, ?_, fun x hx y hy c => ?_⟩
    · refine List.Nodup.of_map (·.2) ?_
      rw [List.map_map]
      refine List.Nodup.sublist (s.map (·.2)) ?_
      rw [List.map_reverse, List.nodup_reverse, List.zipIdx_map_snd]
      exact List.nodup_range'
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact hg x (List.mem_append_right _ hx) (c ▸ rfl)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    rcases pass_attempts m o made b hb with c | ⟨z, -, rfl⟩
    exacts [hm.2.2.1 _ (List.mem_map_of_mem c), len]
  · obtain ⟨k, c, -, -, d⟩ := pass_items m o made h hh
    rcases d with d | d | ⟨-, n, -, -, d⟩
    · rcases c with c | ⟨z, -, rfl⟩
      · exact hm.2.2.2 k c x (d ▸ hx)
      · simp [hx] at d
    · simp [hx] at d
    · obtain rfl : x = (bytes made.digest.val, n) := by simpa [hx] using d
      exact len
end Memory
open Memory

theorem spentOnce_holds : SpentOnce := by
  intro φ m hm
  refine ⟨fun i part h m' e => ?_, fun i => ⟨(close_below m i).shrinks (by simp) hm, (drop_below m i).shrinks (by simp) hm⟩,
    fun x => (dropNamed_below m x).shrinks (by simp) hm, (closeFlights_below m).shrinks (by simp) hm,
    (fail_below (ok := fun _ => False) m).shrinks (by simp) hm, fun l => (lock_below m l).shrinks (by simp) hm,
    fun o made => ⟨fun x hx => ?_, fun a ha => ?_, pass_apart hm o made⟩⟩
  · have s := (spend_below (ok := fun _ => False) e).shrinks (by simp) hm
    obtain ⟨a, j, e1, e2, -, e3, e4, rfl⟩ := spend_some e
    refine ⟨List.mem_of_getElem? e3, ?_, s, a, e1, e2, e4⟩
    simp only [names, erase, ← out_map]
    exact not_mem_out (by simp [e3]) hm.1
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, c | ⟨z, -, rfl⟩, d, -⟩ := pass_items m o made h hh
    · exact .inl (d ▸ List.mem_map_of_mem c)
    · exact .inr (d ▸ rfl)
  · rcases pass_attempts m o made a ha with c | ⟨z, -, rfl⟩
    exacts [.inl c, .inr ⟨rfl, rfl, rfl⟩]

theorem leaves_holds : Leaves := by
  intro φ m hm
  refine ⟨fun i a ha => ⟨close_key hm ha, fun h hh => ?_⟩, (closeFlights_spec m).1, (closeFlights_spec m).2, dropNamed_spec hm, fail_spec m,
    fun l i hi h e => lock_spec hm l e (.inl hi), fun o made => ⟨(pass_spec m o made).2.1, fun hg _ a ha e => ?_⟩⟩
  · rw [close_eq ha] at hh
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hh
    rw [Kept.freed_state]
    split
    · simp
    · assumption
  · obtain ⟨-, -, l, -, e', c⟩ := pass_spec m o made
    rw [e'] at ha
    rcases List.mem_append.1 ha with d | d
    · exact (hg _ (List.mem_append_right _ (List.mem_map_of_mem d)) e).elim
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 d
      exact ⟨(c x hx).1, rfl, (c x hx).2⟩

end Refine.NunatakCores
