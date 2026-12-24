import Refine.Yedoma.Proof.Batch.RoundParts
import Refine.Yedoma.Proof.Layout.Facts
/-! # The parts of attempts are there, and their images return -/
namespace Refine.Yedoma.Proof.Batch.Round
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

open profile (Kind)
omit X

/-- The places of named parts. -/
theorem places_at (l : List (Named × Kind)) : let x := l.foldl (init := (([], 0) : List (ℕ × ℕ) × ℕ)) fun x y => match y.1 with
      | .new i => (x.1 ++ [(side y.2, i)], x.2)
      | .carried _ => (x.1 ++ [(2, x.2)], x.2 + 1)
    let cs : List (Name × Kind) := l.filterMap fun | (.carried x, k) => some (x, k) | _ => none
    x.1.length = l.length ∧ x.2 = cs.length ∧ ∀ (j : ℕ) k, (∀ i, l[j]? = some (Named.new i, k) → x.1[j]? = some (side k, i)) ∧
      ∀ y, l[j]? = some (Named.carried y, k) → ∃ n : ℕ, x.1[j]? = some (2, n) ∧ cs[n]? = some (y, k) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l z ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨z, kz⟩ := z
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.filterMap_append]
    generalize l.foldl _ _ = x at *
    generalize l.filterMap _ = cs at *
    have old (j : ℕ) (hj : j < l.length) (w : ℕ × ℕ) : (x.1 ++ [w])[j]? = x.1[j]? := List.getElem?_append_left (by omega)
    have new (w : ℕ × ℕ) : (x.1 ++ [w])[l.length]? = some w := by rw [← h1]; simp
    have split (j : ℕ) {v} (e : (l ++ [(z, kz)])[j]? = some v) : j < l.length ∧ l[j]? = some v ∨ j = l.length ∧ v = (z, kz) := by
      by_cases hj : j < l.length
      · exact .inl ⟨hj, by rwa [List.getElem?_append_left hj] at e⟩
      · obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 e
        have : j = l.length := by simp at hj'; omega
        subst this; simp
    cases z with
    | new i =>
      refine ⟨by simp [h1], by simpa using h2, fun j k => ⟨fun i' e => ?_, fun y e => ?_⟩⟩
      · rcases split j e with ⟨hj, e⟩ | ⟨rfl, e'⟩
        · rw [old j hj]; exact (h3 j k).1 i' e
        · cases e'; exact new _
      · rcases split j e with ⟨hj, e⟩ | ⟨rfl, e'⟩
        · rw [old j hj]; simpa using (h3 j k).2 y e
        · cases e'
    | carried y' =>
      refine ⟨by simp [h1], by simp [h2], fun j k => ⟨fun i' e => ?_, fun y e => ?_⟩⟩
      · rcases split j e with ⟨hj, e⟩ | ⟨rfl, e'⟩
        · rw [old j hj]; exact (h3 j k).1 i' e
        · cases e'
      · rcases split j e with ⟨hj, e⟩ | ⟨rfl, e'⟩
        · obtain ⟨n, e1, e2⟩ := (h3 j k).2 y e
          exact ⟨n, by rw [old j hj, e1], by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e2).1, e2]⟩
        · cases e'; exact ⟨_, new _, by simp [h2]⟩

variable {b : Mind} (ho : b.o.Formed) (hs : Shaped b) (hf : NamesNew b.o → Full b)
include ho hs hf
theorem part_fits {a i : ℕ} {k : Kind} (ha : a < b.o.attempts.length) (hi : i = 0 ∧ k = .Kept ∨ i = 1 ∧ k = .Fresh) :
    ∃ h ∈ b.part a i, h.Fits b.p k := by
  obtain ⟨⟨l3, l0, l1⟩, hc⟩ := hs
  obtain ⟨z, e⟩ : ∃ z, b.o.named[2 * a + i]? = some (z, k) := by
    rw [Order.named, flat_two _ (by simp) _ _ _ (by omega), List.getElem?_eq_getElem ha]
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hz := List.mem_of_getElem? e
  have P := (places_at b.o.named).2.2 (2 * a + i) k
  have at' (j : ℕ) (hj : j < 3) : b.held[j]? = some b.held[j]! := by rw [getElem!_pos b.held j (by omega)]; simp
  cases z with
  | new j =>
    have e1 : b.o.places[2 * a + i]? = _ := P.1 j e
    have hj := ho.range _ hz
    have F := hf ⟨_, hz, j, rfl⟩
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hj : j < b.held[0]!.length := by rw [l0]; simpa [Order.news] using hj
      exact ⟨_, by simp only [Mind.part, Option.bind_eq_bind, Option.bind_some, e1, side, at' 0 (by omega)]; exact List.getElem?_eq_getElem hj,
        F.1 _ (List.getElem_mem hj)⟩
    · have hj : j < b.held[1]!.length := by rw [l1]; simpa [Order.news] using hj
      exact ⟨_, by simp only [Mind.part, Option.bind_eq_bind, Option.bind_some, e1, side, at' 1 (by omega)]; exact List.getElem?_eq_getElem hj,
        F.2 _ (List.getElem_mem hj)⟩
  | carried y =>
    obtain ⟨n, e1, e2⟩ := P.2 y e
    have e1 : b.o.places[2 * a + i]? = _ := e1
    obtain ⟨hn, e2⟩ := List.getElem?_eq_some_iff.1 (show b.o.carried[n]? = _ from e2)
    have hn' : n < b.held[2]!.length := by rw [hc.length_eq]; exact hn
    have := hc.get hn' hn
    simp only [List.get_eq_getElem, e2] at this
    exact ⟨_, by simp only [Mind.part, Option.bind_eq_bind, Option.bind_some, e1, at' 2 (by omega)]; exact List.getElem?_eq_getElem hn', this⟩
theorem images_some (A) {first count : ℕ} {f : Held → Option (List ℕ)} (ha : first + count ≤ b.o.attempts.length)
    (hv : ∀ h k, h.Fits b.p k → ∃ u ∈ f h, Residues q (shape k).places u) : ∃ l ∈ b.images A first count f, Residues q (count * 1536) l := by
  induction count generalizing first with
  | zero => exact ⟨[], rfl, rfl, nofun⟩
  | succ n ih =>
    obtain ⟨l, e, hl⟩ := ih (first := first + 1) (by omega)
    obtain ⟨m, em, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨x, ex, hx⟩ := part_fits ho hs hf (a := first) (by omega) (.inl ⟨rfl, rfl⟩)
    obtain ⟨y, ey, hy⟩ := part_fits ho hs hf (a := first) (by omega) (.inr ⟨rfl, rfl⟩)
    obtain ⟨u, eu, hu⟩ := hv x _ hx
    obtain ⟨v, ev, hv⟩ := hv y _ hy
    obtain ⟨w, ew⟩ : ∃ w, times A u v = some w := ⟨_, given_eq.2 ⟨⟨hu, hv⟩, rfl⟩⟩
    have hw := times_facts ew
    refine ⟨w ++ m.flatten, ?_, by rw [List.length_append, hw.1, hl.1]; omega, fun z hz => (List.mem_append.1 hz).elim (hw.2 z) (hl.2 z)⟩
    simp only [Option.mem_def] at ex ey eu ev
    simp only [Option.bind_eq_bind] at em
    simp [Mind.images, List.range'_succ, List.mapM_cons, ex, ey, eu, ev, ew, em]

end Refine.Yedoma.Proof.Batch.Round
