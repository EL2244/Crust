import Refine.SeedEngine.Statement.Run
/-! # A run: pads stream by stream, and place by place -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
namespace Padding
open Party (padded)
variable (T : ℕ → Tape) (L : ℕ → ℕ) (me : ℕ)

/-- The streams with the numbers I in turn, each over all places. Stream i is that of holder L i. -/
def many (I : List ℕ) (steps : List Step) (v : List Vec) (pos : ℕ → ℕ) : Option (List Vec) :=
  I.foldlM (init := v) fun v i => padded (T i) (L i) (me < L i) steps v (pos i)
/-- One stream at one place. -/
def once (s : Step) (a : Vec × (ℕ → ℕ)) (i : ℕ) : Option (Vec × (ℕ → ℕ)) :=
  if Sends s (L i) then ((nextVec (T i) (a.2 i) s.ring s.count.val).filter (·.2 ≤ 2 ^ 56)).map fun π =>
    (a.1.move (me < L i) π.1, update a.2 i π.2) else some a
variable {T L me}

theorem padded_length {t l plus} : ∀ {steps : List Step} {v w : List Vec} {i}, v.length = steps.length →
    padded t l plus steps v i = some w → w.length = steps.length
  | [], [], w, i, _, e => by simp [padded] at e; simp [← e]
  | s :: rest, u :: more, w, i, h, e => by
    have h : more.length = rest.length := by simpa using h
    rw [padded] at e
    split at e
    · obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      simp [padded_length h e']
    · obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      simp [padded_length h e']

theorem padded_skip {t l plus} : ∀ {steps : List Step} {v : List Vec} {i}, v.length = steps.length → (∀ s ∈ steps, ¬ Sends s l) →
    padded t l plus steps v i = some v
  | [], [], i, _, _ => by simp [padded]
  | s :: rest, u :: more, i, h, n => by
    rw [padded, if_neg (n s (by simp)), padded_skip (by simpa using h) fun s hs => n s (by simp [hs])]; rfl

theorem many_cons (i I steps v pos) : many T L me (i :: I) steps v pos =
    (padded (T i) (L i) (me < L i) steps v (pos i)).bind fun w => many T L me I steps w pos := by
  simp [many, List.foldlM_cons]

theorem many_congr {I steps pos pos'} (h : ∀ i ∈ I, pos i = pos' i) : ∀ v, many T L me I steps v pos = many T L me I steps v pos' := by
  induction I with
  | nil => intro v; rfl
  | cons i I ih =>
    intro v
    rw [many_cons, many_cons, h i (by simp)]
    exact Option.bind_congr fun w _ => ih (fun j hj => h j (by simp [hj])) w

theorem many_length {I steps pos} : ∀ {v w}, v.length = steps.length → many T L me I steps v pos = some w → w.length = steps.length := by
  induction I with
  | nil => intro v w h e; obtain rfl : v = w := by simpa [many] using e
           exact h
  | cons i I ih =>
    intro v w h e
    rw [many_cons] at e
    obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    exact ih (padded_length h e1) e2

theorem once_other {s} {I : List ℕ} {j} (hj : j ∉ I) : ∀ {a b : Vec × (ℕ → ℕ)}, I.foldlM (once T L me s) a = some b → b.2 j = a.2 j := by
  induction I with
  | nil => intro a b e; obtain rfl : a = b := by simpa using e
           rfl
  | cons i I ih =>
    intro a b e
    rw [List.foldlM_cons] at e
    obtain ⟨c, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    rw [ih (fun c => hj (by simp [c])) e2]
    unfold once at e1
    split at e1
    · obtain ⟨π, -, rfl⟩ := Option.map_eq_some_iff.1 e1
      exact update_of_ne (fun c => hj (by simp [c])) ..
    · obtain rfl := Option.some.inj e1
      rfl

/-- All streams serve the first place, and then the others. -/
theorem peel {s rest} {I : List ℕ} (nd : I.Nodup) : ∀ {u more pos w}, many T L me I (s :: rest) (u :: more) pos = some w →
    ∃ b more', I.foldlM (once T L me s) (u, pos) = some b ∧ many T L me I rest more b.2 = some more' ∧ w = b.1 :: more' := by
  induction I with
  | nil => intro u more pos w e; exact ⟨(u, pos), more, rfl, rfl, by simpa [many, eq_comm] using e⟩
  | cons i I ih =>
    intro u more pos w e
    obtain ⟨hi, nd⟩ := List.nodup_cons.1 nd
    rw [many_cons] at e
    obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    rw [padded] at e1
    have key : ∃ a m, once T L me s (u, pos) i = some a ∧ y = a.1 :: m ∧ padded (T i) (L i) (me < L i) rest more (a.2 i) = some m ∧
        ∀ j ∈ I, pos j = a.2 j := by
      unfold once
      split at e1 <;> rename_i c
      · obtain ⟨π, e0, e1⟩ := Option.bind_eq_some_iff.1 e1
        obtain ⟨m, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
        exact ⟨(u.move (me < L i) π.1, update pos i π.2), m, by rw [if_pos c, e0]; rfl, rfl, by simpa using e3,
          fun j hj => (update_of_ne (fun c : j = i => hi (c ▸ hj)) ..).symm⟩
      · obtain ⟨m, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
        exact ⟨(u, pos), m, if_neg c, rfl, e3, fun _ _ => rfl⟩
    obtain ⟨a, m, k1, rfl, k2, k3⟩ := key
    rw [many_congr k3] at e2
    obtain ⟨b, more', f1, f2, rfl⟩ := ih nd e2
    refine ⟨b, more', by rw [List.foldlM_cons, k1]; exact f1, ?_, rfl⟩
    rw [many_cons, once_other hi f1, k2]
    exact f2

/-- Holders that send none of the places change nothing. -/
theorem many_filter {steps pos} (q : ℕ → Bool) {I : List ℕ} (hq : ∀ i ∈ I, ¬ q i → ∀ s ∈ steps, ¬ Sends s (L i)) :
    ∀ {v}, v.length = steps.length → many T L me I steps v pos = many T L me (I.filter q) steps v pos := by
  induction I with
  | nil => intro v _; rfl
  | cons i I ih =>
    intro v h
    have ih := @ih fun j hj => hq j (by simp [hj])
    by_cases c : q i
    · rw [List.filter_cons_of_pos c, many_cons, many_cons]
      exact Option.bind_congr fun w e => ih (padded_length h e)
    · rw [List.filter_cons_of_neg c, many_cons, padded_skip h (hq i (by simp) c)]
      exact ih h

theorem many_append (I J steps v pos) : many T L me (I ++ J) steps v pos =
    (many T L me I steps v pos).bind fun w => many T L me J steps w pos := by
  simp [many, List.foldlM_append]

/-- The holders of a list, by their places in it. -/
theorem many_places (l : List ℕ) (steps v) : many T id me l steps v (fun _ => 0) =
    many (fun i => T l[i]!) (fun i => l[i]!) me (List.range l.length) steps v fun _ => 0 := by
  have : l = (List.range l.length).map (l[·]!) := List.ext_getElem (by simp) fun i h _ => by simp [h]
  conv_lhs => rw [this]
  simp only [many, List.foldlM_map, id]

end Padding
end Refine.SeedEngine.Batch.Proof
