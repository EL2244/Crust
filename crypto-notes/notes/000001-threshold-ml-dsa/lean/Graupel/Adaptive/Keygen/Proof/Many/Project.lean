import Graupel.Adaptive.Keygen.Statement.Many
import Graupel.Adaptive.Keygen.Proof.Net.Moves
/-! # Many key generations: the part of a world that one run of one party touches -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Many
open Classical Finset Function Common
open Moulin.Engine (Echo)
open Net (Seat Heard World Far Linked Tosses Opens root)
variable {N : ℕ} {h : Seat N} {m : ℕ}

/-! ## The new name of the run -/
set_option exponentiation.threshold 512 in
theorem renamed_twice (r : Heard N) : renamed N h m (renamed N h m r) = r := by
  simp only [renamed, update_self, Equiv.swap_apply_self, update_idem, update_eq_self]
theorem twice (d : Net.Digest N) : (d.map (renamed N h m)).map (renamed N h m) = d := by
  rw [List.map_map, show renamed N h m ∘ renamed N h m = id from funext renamed_twice, List.map_id]
set_option exponentiation.threshold 512 in
theorem renamed_nonce {r : Heard N} (e : r.nonces h = .inl m) : (renamed N h m r).nonces h = .inl 0 := by
  simp only [renamed, update_self, e, Equiv.swap_apply_left]
theorem Target.ne {d : Net.Digest N} (e : Target N h m d) : d ≠ [] := by rintro rfl; obtain ⟨_, ⟨⟩, -⟩ := e
theorem Target.last {d : Net.Digest N} (e : Target N h m d) : ∀ r ∈ (d.map (renamed N h m)).getLast?, r.nonces h = .inl 0 := by
  obtain ⟨r, last, nonce⟩ := e
  rw [List.getLast?_map, show d.getLast? = some r from last]
  rintro _ ⟨⟩; exact renamed_nonce nonce
theorem target_of {d : Net.Digest N} (ne : d ≠ []) (e : ∀ r ∈ d.getLast?, r.nonces h = .inl m) : Target N h m d :=
  ⟨d.getLast ne, List.getLast?_eq_some_getLast ne, e _ (List.getLast?_eq_some_getLast ne)⟩
theorem not_target {d : Net.Digest N} {i : ℕ} (ne : i ≠ m) (e : ∀ r ∈ d.getLast?, r.nonces h = .inl i) : ¬ Target N h m d :=
  fun ⟨r, last, nonce⟩ => ne (Sum.inl.inj ((e r last).symm.trans nonce))

theorem root_map (d : Net.Digest N) : root (d.map (renamed N h m)) = (root d).map (renamed N h m) := by
  rw [root, root, List.getLast?_map]; cases d.getLast? <;> rfl
theorem target_root {d : Net.Digest N} : Target N h m (root d) ↔ Target N h m d := by
  unfold Target root; cases d.getLast? <;> rfl

/-! ## The projection -/
variable (h m) in
def moved (a : Net.Run N) : Net.Run N := { a with dg := a.dg.map (renamed N h m) }
variable (h m) in
/-- The world with run m of h alone, and the tags of h on its digests. -/
def proj (b : Bool) (w : World N) : World N :=
  ⟨fun j => if j = h then (w.runs h)[m]?.toList.map (moved h m) else [],
    (w.tags.filter fun x => x.1 = h ∧ Target N h m x.2.2).map fun x => (x.1, x.2.1, x.2.2.map (renamed N h m)), w.tape, b⟩
variable (h m) in
def seen (τ : Tosses N) : Tosses N := fun z => if Target N h m (z.2.map (renamed N h m)) then τ (z.1, z.2.map (renamed N h m)) else none
variable {b : Bool} {w w' : World N} {τ τ' : Tosses N}
theorem seen_at {e d} (t : Target N h m d) : seen h m τ (e, d.map (renamed N h m)) = τ (e, d) := by
  unfold seen
  dsimp only
  rw [twice, if_pos t]
theorem seen_root {e d} (t : Target N h m d) : seen h m τ (e, root (d.map (renamed N h m))) = τ (e, root d) := by
  rw [root_map, seen_at (target_root.2 t)]
theorem seen_other {z y} (t : ¬ Target N h m z.2) : seen h m (update τ z y) = seen h m τ := funext fun u => by
  unfold seen
  split_ifs with q
  · exact update_of_ne (by rintro rfl; exact t q) ..
  · rfl
theorem seen_update {e d y} (t : Target N h m d) : seen h m (update τ (e, d) y) = update (seen h m τ) (e, d.map (renamed N h m)) y :=
  funext fun u => by
    by_cases q : u = (e, d.map (renamed N h m))
    · rw [q, seen_at t, update_self, update_self]
    · rw [update_of_ne q]
      unfold seen
      split_ifs
      · exact update_of_ne (fun f => q (by cases u; cases f; simp only [twice])) ..
      · rfl
theorem mem_proj {e d} (t : Target N h m d) : (h, e, d.map (renamed N h m)) ∈ (proj h m b w).tags ↔ (h, e, d) ∈ w.tags := by
  refine ⟨fun q => ?_, fun q => List.mem_map.2 ⟨_, List.mem_filter.2 ⟨q, decide_eq_true ⟨rfl, t⟩⟩, rfl⟩⟩
  obtain ⟨⟨j, e', d'⟩, q', f⟩ := List.mem_map.1 q
  simp only [Prod.mk.injEq] at f
  obtain ⟨rfl, rfl, f⟩ := f
  obtain rfl : d' = d := by rw [← twice (h := j) (m := m) d', f, twice]
  exact (List.mem_filter.1 q').1
theorem proj_run {a} (run : (w.runs h)[m]? = some a) : ((proj h m b w).runs h)[0]? = some (moved h m a) := by
  simp only [proj, if_true, run]; rfl
theorem proj_put {a e} (lt : m < (w.runs h).length) (t : ∀ e' ∈ e, Target N h m a.dg) :
    proj h m b (w.put h m a e) = (proj h m b w).put h 0 (moved h m a) e := by
  simp only [proj, World.put, update_self, if_true, List.getElem?_set_self lt, List.getElem?_eq_getElem lt, Net.World.mk.injEq, and_true]
  refine ⟨funext fun j => ?_, ?_⟩
  · by_cases q : j = h
    · subst q; simp
    · simp [q]
  · rcases e with _ | e
    · rfl
    · simp [t e rfl, moved]
theorem proj_put_other {j i a e} (q : ¬ (j = h ∧ i = m)) (t : j = h → ∀ e' ∈ e, ¬ Target N h m a.dg) :
    proj h m b (w.put j i a e) = proj h m b w := by
  simp only [proj, World.put, Net.World.mk.injEq, and_true]
  refine ⟨funext fun k => ite_congr rfl (fun _ => ?_) fun _ => rfl, ?_⟩
  · by_cases l : j = h
    · subst l; rw [update_self, List.getElem?_set_ne fun f => q ⟨rfl, f⟩]
    · rw [update_of_ne (Ne.symm l)]
  · rcases e with _ | e
    · rfl
    · by_cases l : j = h
      · simp [t l e rfl]
      · simp [l]
theorem proj_fresh (len : (w.runs h).length = m) : proj h m b (w.fresh h) = (proj h m b w).fresh h := by
  simp only [proj, World.fresh, update_self, if_true, Net.World.mk.injEq, and_true]
  funext j
  by_cases q : j = h
  · subst q; simp [← len, moved]
  · simp [q]
theorem proj_fresh_other {j} (q : ¬ (j = h ∧ (w.runs j).length = m)) : proj h m b (w.fresh j) = proj h m b w := by
  simp only [proj, World.fresh, Net.World.mk.injEq, and_true]
  refine funext fun k => ite_congr rfl (fun _ => ?_) fun _ => rfl
  by_cases l : j = h
  · subst l
    rw [update_self]
    rcases lt_or_ge m (w.runs j).length with u | u
    · rw [List.getElem?_append_left u]
    · have : (w.runs j).length < m := u.lt_of_ne fun f => q ⟨rfl, f⟩
      rw [List.getElem?_eq_none_iff.2 u, List.getElem?_eq_none_iff.2 (by simp; omega)]
  · rw [update_of_ne (Ne.symm l)]

/-! ## The relation -/
variable (h m) in
/-- The world w of the game with its tosses τ, the world w' of the layer with its private tosses τ', and the world W of the static
game. -/
structure Beside (w : World N) (τ : Tosses N) (w' : World N) (τ' : Tosses N) (W : Moulin.Engine.World (Far N h)) (b : Bool) : Prop where
  link : Linked h (seen h m τ') (proj h m b w) (seen h m τ) (proj h m b w') W
  tags : w'.tags = w.tags
  runs : ∀ j (i : ℕ), ¬ (j = h ∧ i = m) → (w'.runs j)[i]? = (w.runs j)[i]?
  len : ∀ j, (w'.runs j).length = (w.runs j).length
  nonce : ∀ (i : ℕ) (a : Net.Run N), (w.runs h)[i]? = some a → ∀ r ∈ a.dg.getLast?, r.nonces h = .inl i
  rest : ∀ z, ¬ Target N h m z.2 → τ' z = τ z
variable {W : Moulin.Engine.World (Far N h)} (near : Beside h m w τ w' τ' W b)
include near
theorem Beside.tape {j} (q : j ≠ h) : w'.tape j = w.tape j := (near.link.others j q).2
theorem Beside.others {j} (q : j ≠ h) : w'.runs j = w.runs j := List.ext_getElem? fun i => near.runs j i fun e => q e.1
theorem Beside.tagged_iff (C e d) : w'.Tagged C e d ↔ w.Tagged C e d := by simp only [World.Tagged, near.tags]
theorem Beside.opened_iff (C e d) : w'.Opened C e d ↔ w.Opened C e d := by simp only [World.Opened, World.Sent, near.tags]
/-- A toss on a first reply that names run m, and that h has not tagged, is private on both sides. -/
theorem Beside.free {e d} (g : Target N h m d) (none : ∀ d', (h, e, d') ∈ w.tags → root d' ≠ root d) :
    ¬ Net.Owned h (proj h m b w) (e, root (d.map (renamed N h m))) := fun ⟨d', tag, same⟩ => by
  have e' : root (d'.map (renamed N h m)) = root d := by rw [root_map, same, root_map, twice]
  exact none _ ((mem_proj (target_root.1 (e' ▸ target_root.2 g))).1 (by rwa [twice])) e'
theorem Beside.draw {e d} (g : Target N h m d) (sent : w.Sent h e m) (none : ∀ d', (h, e, d') ∈ w.tags → root d' ≠ root d) (y) :
    Beside h m w (update τ (e, root d) (some y)) w' (update τ' (e, root d) (some y)) W b := by
  refine { near with link := ?_, rest := fun u q => ?_ }
  · rw [seen_update (target_root.2 g), seen_update (target_root.2 g), ← root_map]
    refine near.link.draw (fun r last i nonce => ?_) (near.free g none) y
    obtain rfl : i = 0 := Sum.inl.inj (nonce.symm.trans (g.last r last))
    obtain ⟨d', tag, g'⟩ := sent
    obtain ⟨r', last'⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 (mt List.map_eq_nil_iff.1 (Target.ne g')))
    exact ⟨_, (mem_proj g').2 tag, r', last', Target.last g' r' last'⟩
  · have ne : u ≠ (e, root d) := by rintro rfl; exact q (target_root.2 g)
    simp only [update_of_ne ne, near.rest u q]
theorem Beside.takes_iff (C j i d e r) : w'.Takes C j i d e r ↔ w.Takes C j i d e r := by
  simp only [World.Takes, near.len, near.tagged_iff]
theorem Beside.toss {z y} (t : ¬ Target N h m z.2) : Beside h m w (update τ z y) w' (update τ' z y) W b :=
  { near with
    link := by rw [seen_other t, seen_other t]; exact near.link
    rest := fun u q => by
      by_cases e : u = z
      exacts [by subst e; simp only [update_self], by simp only [update_of_ne e, near.rest u q]] }
theorem Beside.tapes (j) (l l' : List ℕ) (e : j ≠ h → l = l') :
    Beside h m { w with tape := update w.tape j l } τ { w' with tape := update w'.tape j l' } τ' W b :=
  { near with link := { near.link with others := fun i q => ⟨(near.link.others i q).1, by
      show update w'.tape j l' i = update w.tape j l i
      by_cases f : i = j
      · subst f; simp only [update_self, e q]
      · simp only [update_of_ne f, near.tape q]⟩ } }
omit near in
theorem get_put (w : World N) (j i a e j' i') : ((w.put j i a e).runs j')[i']? =
    if j' = j ∧ i' = i ∧ i < (w.runs j).length then some a else (w.runs j')[i']? := by
  simp only [World.put]
  by_cases q : j' = j
  · subst q
    rw [update_self, List.getElem?_set]
    split_ifs <;> simp_all
  · simp [q]
omit near in
theorem length_put (w : World N) (j i a e j') : ((w.put j i a e).runs j').length = (w.runs j').length := by
  simp only [World.put]
  by_cases q : j' = j
  · subst q; simp
  · simp [q]
/-- The parts of the relation that a step of any run keeps. -/
theorem Beside.put {j i a a' e τ₂ W₂} (link : Linked h (seen h m τ') (proj h m b (w.put j i a e)) (seen h m τ₂) (proj h m b (w'.put j i a' e)) W₂)
    (dg : a'.dg = a.dg) (same : ¬ (j = h ∧ i = m) → a' = a) (nonce : j = h → ∀ r ∈ a.dg.getLast?, r.nonces h = .inl i)
    (rest : ∀ z, ¬ Target N h m z.2 → τ₂ z = τ z) : Beside h m (w.put j i a e) τ₂ (w'.put j i a' e) τ' W₂ b := by
  refine ⟨link, by simp only [World.put, dg, near.tags], fun j' i' q => ?_, fun j' => by simp only [length_put, near.len],
    fun i' a₂ run => ?_, fun z q => (near.rest z q).trans (rest z q).symm⟩
  · rw [get_put, get_put, near.len]
    split_ifs with f
    · rw [same fun u => q ⟨f.1.trans u.1, f.2.1.trans u.2⟩]
    · exact near.runs j' i' q
  · rw [get_put] at run
    split_ifs at run with f
    · cases run; exact f.2.1 ▸ nonce f.1.symm
    · exact near.nonce i' a₂ run
theorem Beside.put_other {j i a e} (q : ¬ (j = h ∧ i = m)) (nonce : j = h → ∀ r ∈ a.dg.getLast?, r.nonces h = .inl i) :
    Beside h m (w.put j i a e) τ (w'.put j i a e) τ' W b := by
  have t (l : j = h) (e') (_ : e' ∈ e) : ¬ Target N h m a.dg := not_target (fun f => q ⟨l, f⟩) (nonce l)
  exact near.put (by rw [proj_put_other q t, proj_put_other q t]; exact near.link) rfl (fun _ => rfl) nonce fun _ _ => rfl
theorem Beside.fresh {j W₂} (link : Linked h (seen h m τ') (proj h m b (w.fresh j)) (seen h m τ) (proj h m b (w'.fresh j)) W₂) :
    Beside h m (w.fresh j) τ (w'.fresh j) τ' W₂ b := by
  refine ⟨link, near.tags, fun j' i q => ?_, fun j' => ?_, fun i a run => ?_, near.rest⟩ <;> simp only [World.fresh] at *
  · by_cases f : j' = j
    · subst f
      simp only [update_self, List.getElem?_append, near.len, near.runs j' i q]
    · simp only [update_of_ne f, near.runs j' i q]
  · by_cases f : j' = j
    · subst f; simp only [update_self, List.length_append, near.len]
    · simp only [update_of_ne f, near.len]
  · by_cases f : h = j
    · subst f
      rw [update_self, List.getElem?_append] at run
      split_ifs at run
      · exact near.nonce i a run
      · cases List.mem_singleton.1 (List.mem_of_getElem? run); nofun
    · exact near.nonce i a (by rwa [update_of_ne f] at run)
theorem Beside.fresh_other {j} (q : ¬ (j = h ∧ (w.runs j).length = m)) : Beside h m (w.fresh j) τ (w'.fresh j) τ' W b :=
  near.fresh (by rw [proj_fresh_other q, proj_fresh_other (near.len j ▸ q)]; exact near.link)
/-- Run m in the game, in the layer and in the static game. -/
theorem Beside.own {a} (run : (w.runs h)[m]? = some a) : ∃ a' b', (w'.runs h)[m]? = some a' ∧ a'.dg = a.dg ∧ W.runs[0]? = some b' ∧
    Net.Triple h (proj h m b w).tags 0 (moved h m a) (moved h m a') b' := by
  obtain ⟨x, b', run', far, twin⟩ := near.link.each 0 _ (proj_run run)
  obtain ⟨a', e⟩ : ∃ a', (w'.runs h)[m]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (near.len h ▸ (List.getElem?_eq_some_iff.1 run).1)⟩
  cases (proj_run e).symm.trans run'
  exact ⟨a', b', e, by rw [← twice (h := h) (m := m) a'.dg, ← twice (h := h) (m := m) a.dg]; exact congrArg _ twin.dg, far, twin⟩
end Graupel.Adaptive.Keygen.Many
