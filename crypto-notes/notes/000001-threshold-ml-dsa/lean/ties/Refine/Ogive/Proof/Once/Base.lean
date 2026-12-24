import Refine.Ogive.Statement.Once
/-! # What each call keeps of pools, lists and live attempts -/
noncomputable section
namespace Refine.Ogive.Single
open Classical Common

theorem bind_ok {α β : Type} {x : Step α} {f : α → Step β} {y : β} : (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [bind, Except.bind]
theorem need_ok {p : Prop} {w : Why} {u : Unit} : need p w = .ok u ↔ p := by unfold need; split <;> simp [*]
theorem must_ok {α : Type} {w : Why} {o : Option α} {a : α} : must w o = .ok a ↔ o = some a := by cases o <;> simp [must]
theorem pure_ok {α : Type} {a b : α} : (pure a : Step α) = .ok b ↔ a = b := by simp [pure, Except.pure]
theorem pool_ok {K : Keeper} {id : Bytes} {n : ℕ} (h : K.pool id = .ok n) : n < K.pools.length ∧ K.pools[n]!.id = id := by
  obtain ⟨hn, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 (must_ok.1 h)
  exact ⟨hn, by rw [getElem!_pos K.pools n hn]; simpa using h1⟩
theorem takeOut_some {α : Type} {l : List α} {p : α → Prop} {x : α} {rest : List α} (h : takeOut l p = some (x, rest)) :
    l.find? (p ·) = some x ∧ rest = l.eraseP (p ·) ∧ x ∈ l ∧ p x ∧ l.Perm (x :: rest) := by
  obtain ⟨y, h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  refine ⟨h1, rfl, List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1, ?_⟩
  clear h h2
  induction l with
  | nil => simp at h1
  | cons a l ih =>
    by_cases k : p a
    · simp [k] at h1 ⊢; rw [h1]
    · rw [List.find?_cons_of_neg (by simpa using k)] at h1
      rw [List.eraseP_cons_of_neg (by simpa using k)]
      exact ((ih h1).cons a).trans (List.Perm.swap _ _ _)

/-- What each open list keeps. -/
structure Sound (form : Form) (l : Listing) : Prop where
  done : l.done ≤ l.attempts.length
  stage : ∀ k ∈ l.stage.places, k < l.done
  chain : ∀ b ∈ l.chain.places, b.k < l.done
  three : form = .three → l.chain.places = []
  released : l.last = .released → form = .three
structure Base (K : Keeper) : Prop where
  ids : (K.pools.map (·.id)).Nodup
  named : ∀ p ∈ K.pools, p.id ∈ K.named
  links : K.s.g.τ.form = .three → ∀ p ∈ K.pools, p.link = none
  lists : ∀ l ∈ K.lists, Sound K.s.g.τ.form l
/-- The pool of x was kept, and its counter f has passed the number of x. -/
def Old (f : Pool → ℕ) (K : Keeper) (x : Bytes × ℕ) : Prop := x.1 ∈ K.named ∧ ∀ p ∈ K.pools, p.id = x.1 → x.2 < f p
/-- A call keeps the signer and Base, moves no counter back, makes the attempts new live and takes the attempts gone away. -/
structure Goes (K K' : Keeper) (new gone : List (Bytes × ℕ)) : Prop where
  s : K'.s = K.s
  base : Base K'
  next : ∀ x, Old (·.next) K x → Old (·.next) K' x
  counter : ∀ x, Old (·.counter) K x → Old (·.counter) K' x
  live : ∀ x, K'.live.count x + gone.count x ≤ K.live.count x + new.count x

theorem live_count (K : Keeper) (x) : K.live.count x =
    (K.blocks.flatMap Block.ids).count x + (K.free.map Attempt.id).count x + (K.lists.flatMap Listing.ids).count x := by
  simp only [Keeper.live, List.count_append]
theorem count_sub {α : Type} {a b : List α} (f : α → List (Bytes × ℕ)) (h : a.Sublist b) (x) : (a.flatMap f).count x ≤ (b.flatMap f).count x :=
  (h.flatMap f).count_le x
theorem count_perm {α : Type} {a : List α} {y : α} {rest : List α} (f : α → List (Bytes × ℕ)) (h : a.Perm (y :: rest)) (x) :
    (a.flatMap f).count x = (f y).count x + (rest.flatMap f).count x := by
  rw [(h.flatMap_right f).count_eq, List.flatMap_cons, List.count_append]

/-- A call that leaves pools and names as they are. -/
theorem Goes.same {K K' : Keeper} {new gone} (h : Base K) (hs : K'.s = K.s) (hp : K'.pools = K.pools) (hn : K'.named = K.named)
    (hl : ∀ l ∈ K'.lists, Sound K.s.g.τ.form l) (hc : ∀ x, K'.live.count x + gone.count x ≤ K.live.count x + new.count x) :
    Goes K K' new gone :=
  ⟨hs, ⟨hp ▸ h.ids, by rw [hp, hn]; exact h.named, by rw [hs, hp]; exact h.links, by rw [hs]; exact hl⟩,
    fun x k => by unfold Old; rw [hp, hn]; exact k, fun x k => by unfold Old; rw [hp, hn]; exact k, hc⟩
theorem Goes.refl {K : Keeper} (h : Base K) : Goes K K [] [] := .same h rfl rfl rfl h.lists fun _ => le_rfl
/-- A call that replaces pool n by y. -/
theorem Goes.set {K K' : Keeper} {new gone} {n : ℕ} {y : Pool} (h : Base K) (hs : K'.s = K.s) (hn : n < K.pools.length)
    (hp : K'.pools = K.pools.set n y) (hm : K'.named = K.named) (id : y.id = K.pools[n]!.id) (h1 : K.pools[n]!.next ≤ y.next)
    (h2 : K.pools[n]!.counter ≤ y.counter) (h3 : K.s.g.τ.form = .three → y.link = K.pools[n]!.link)
    (hl : ∀ l ∈ K'.lists, Sound K.s.g.τ.form l) (hc : ∀ x, K'.live.count x + gone.count x ≤ K.live.count x + new.count x) :
    Goes K K' new gone := by
  rw [getElem!_pos K.pools n hn] at id h1 h2 h3
  have mem := List.getElem_mem hn
  have cases (p) (k : p ∈ K'.pools) : p ∈ K.pools ∨ p = y := by rw [hp] at k; exact List.mem_or_eq_of_mem_set k
  refine ⟨hs, ⟨?_, fun p k => ?_, fun f p k => ?_, by rw [hs]; exact hl⟩, fun x k => ⟨hm ▸ k.1, fun p m e => ?_⟩,
    fun x k => ⟨hm ▸ k.1, fun p m e => ?_⟩, hc⟩
  · rw [hp, List.map_set, id, ← List.getElem_map (fun p : Pool => p.id) (h := by simpa using hn), List.set_getElem_self]; exact h.ids
  · rw [hm]; rcases cases p k with k | rfl
    · exact h.named p k
    · rw [id]; exact h.named _ mem
  · rw [hs] at f; rcases cases p k with k | rfl
    · exact h.links f p k
    · rw [h3 f]; exact h.links f _ mem
  · rcases cases p m with m | rfl
    · exact k.2 p m e
    · exact (k.2 _ mem (id ▸ e)).trans_le h1
  · rcases cases p m with m | rfl
    · exact k.2 p m e
    · exact (k.2 _ mem (id ▸ e)).trans_le h2
theorem Goes.trans {K K' K'' : Keeper} {new gone} (a : Goes K K' new gone) (b : Goes K' K'' [] []) : Goes K K'' new gone :=
  ⟨b.s.trans a.s, b.base, fun x k => b.next x (a.next x k), fun x k => b.counter x (a.counter x k),
    fun x => by have := a.live x; have := b.live x; simp only [List.count_nil] at *; omega⟩
theorem Goes.trans' {K K' K'' : Keeper} {new gone} (a : Goes K K' [] []) (b : Goes K' K'' new gone) : Goes K K'' new gone :=
  ⟨b.s.trans a.s, b.base, fun x k => b.next x (a.next x k), fun x k => b.counter x (a.counter x k),
    fun x => by have := a.live x; have := b.live x; simp only [List.count_nil] at *; omega⟩

variable {K : Keeper}
theorem forget_goes (h : Base K) (id : Bytes) : Goes K (K.forget id) [] [] := by
  have sub : (K.forget id).pools.Sublist K.pools := List.eraseP_sublist
  refine ⟨rfl, ⟨h.ids.sublist (sub.map _), fun p k => h.named p (sub.subset k), fun f p k => h.links f p (sub.subset k),
    fun l k => h.lists l (List.mem_of_mem_filter k)⟩, fun x k => ⟨k.1, fun p m => k.2 p (sub.subset m)⟩,
    fun x k => ⟨k.1, fun p m => k.2 p (sub.subset m)⟩, fun x => ?_⟩
  have a := count_sub Block.ids (List.filter_sublist (l := K.blocks) (p := fun y => y.pool ≠ id)) x
  have b := ((List.filter_sublist (l := K.free) (p := fun y => y.pool ≠ id)).map Attempt.id).count_le x
  have c := count_sub Listing.ids (List.filter_sublist (l := K.lists) (p := fun y => ¬ y.Reads id)) x
  simp only [live_count, Keeper.forget, List.count_nil] at *; omega
theorem keep_goes (h : Base K) (a : Pool) (ha : a.link = none) : Goes K (K.keep a).1 [] [] := by
  unfold Keeper.keep
  split
  · rename_i k
    have fresh (x : Bytes × ℕ) (m : x.1 ∈ K.named) : a.id ≠ x.1 := fun e => k.2.2.1 (e ▸ m)
    refine ⟨rfl, ⟨?_, fun p m => ?_, fun f p m => ?_, h.lists⟩, fun x o => ⟨by simp [o.1], fun p m e => ?_⟩,
      fun x o => ⟨by simp [o.1], fun p m e => ?_⟩, fun x => le_rfl⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨h.ids, by simp, fun u m v n e => ?_⟩
      obtain ⟨p, m', rfl⟩ := List.mem_map.1 m
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at n
      exact k.2.2.1 (n ▸ e ▸ h.named p m')
    · rcases List.mem_append.1 m with m | m
      · simp [h.named p m]
      · simp [List.mem_singleton.1 m]
    · rcases List.mem_append.1 m with m | m
      · exact h.links f p m
      · rw [List.mem_singleton.1 m, ha]
    · rcases List.mem_append.1 m with m | m
      · exact o.2 p m e
      · exact absurd (List.mem_singleton.1 m ▸ e) (fresh x o.1)
    · rcases List.mem_append.1 m with m | m
      · exact o.2 p m e
      · exact absurd (List.mem_singleton.1 m ▸ e) (fresh x o.1)
  · exact .refl h
/-- Fewer lists, blocks or free attempts. -/
theorem less_goes (h : Base K) {b f l} (hb : b.Sublist K.blocks) (hf : f.Sublist K.free) (hl : l.Sublist K.lists) :
    Goes K { K with blocks := b, free := f, lists := l } [] [] := by
  refine .same h rfl rfl rfl (fun y k => h.lists y (hl.subset k)) fun x => ?_
  have := count_sub Block.ids hb x; have := (hf.map Attempt.id).count_le x; have := count_sub Listing.ids hl x
  simp only [live_count, List.count_nil] at *; omega
end Refine.Ogive.Single
