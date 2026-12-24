import Refine.Serac.Proof.Armed.Carry
/-! # The pass of a batch -/
noncomputable section
namespace Refine.Serac.Proof.Armed
open Aeneas Aeneas.Std Rust serac Classical
open serac.coordinator (Coordinator Want)
open Refine.NunatakCores (Ident Stand Due out)
open Refine.NunatakCores.Proof.Armed (out_perm nodup_parts place_inj places_inj)
open Common (Bytes)

variable {c : Coordinator} {b : Board}

/-- A part of an attempt: the number of the attempt, whether it is void, the carried name if any, the name and the part. -/
abbrev Job := (ℕ × Bool) × (Option Ident × Ident) × ℕ
def Job.id (j : Job) : Ident := j.2.1.2
def run (g : Bytes) (b : Board) (j : Job) : Board := Board.hold (g, j.1.1) j.1.2 b j.2

theorem modify_mem {l : List Known} (hn : (l.map (·.id)).Nodup) {i : ℕ} {k : Known} (hk : l[i]? = some k) (t : Stand) :
    ((l.modify i fun h => { h with state := t }).map (·.id)).Nodup ∧
      ∀ h, h ∈ l.modify i (fun h => { h with state := t }) ↔ (h ∈ l ∧ h.id ≠ k.id) ∨ h = { k with state := t } := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  rw [List.modify_eq_set_get _ hi]
  have p := List.set_perm_cons_eraseIdx hi ({ l.get ⟨i, hi⟩ with state := t } : Known)
  have o := out_mem hn hk
  have q := out_perm l i hi
  refine ⟨(p.map _).nodup_iff.2 ?_, fun h => ?_⟩
  · exact (((List.getElem_cons_eraseIdx_perm hi).map (·.id)).nodup_iff.2 hn :)
  · rw [p.mem_iff, List.mem_cons, ← q.mem_iff, o.2, or_comm]; rfl

/-- One part, on items among which k has the part's name once it is held. -/
theorem hold_spec (g : Bytes) (b : Board) (j : Job) (k : Known) (hk : k.id = j.id)
    (hn : b.ids.Nodup) (old : j.2.1.1 ≠ none → k ∈ b.items) (new : j.2.1.1 = none → j.id ∉ b.ids ∧ k = ⟨j.id, j.2.2, .free, none, none'⟩) :
    ∃ l sp, run g b j = { b with items := l, spent := sp } ∧ (l.map (·.id)).Nodup ∧ ∀ h, h ∈ l ↔ (h ∈ b.items ∧ h.id ≠ j.id) ∨
      (¬ (j.1.2 = true ∧ 0 < j.2.2) ∧ h = { k with state := if j.1.2 then .free else .bound (g, j.1.1) }) := by
  unfold run Board.hold
  dsimp only
  generalize h₁ : (if j.2.1.1 = none then ({ b with items := _ } : Board) else b) = b₁
  have : ∃ l₁, b₁ = { b with items := l₁ } ∧ (l₁.map (·.id)).Nodup ∧ k ∈ l₁ ∧ ∀ h, h ∈ l₁ ∧ h.id ≠ j.id ↔ h ∈ b.items ∧ h.id ≠ j.id := by
    subst h₁
    split
    · rename_i e
      obtain ⟨x, y⟩ := new e
      refine ⟨_, rfl, ?_, by rw [y]; exact List.mem_append_right _ (List.mem_singleton_self _), fun h => ?_⟩
      · rw [List.map_append, List.nodup_append]
        exact ⟨hn, by simp, fun a ma z mz i => x (by simp only [List.map_cons, List.map_nil, List.mem_singleton] at mz; rw [Job.id, ← mz, ← i]; exact ma)⟩
      · simp only [List.mem_append, List.mem_singleton]
        exact ⟨fun ⟨m, i⟩ => ⟨m.resolve_right fun z => i (by rw [z]; rfl), i⟩, fun ⟨m, i⟩ => ⟨.inl m, i⟩⟩
    · rename_i e
      exact ⟨_, rfl, hn, old e, fun _ => .rfl⟩
  obtain ⟨l₁, rfl, n₁, m₁, w₁⟩ := this
  cases e : placeOf l₁ j.2.1.2 with
  | none => exact absurd hk (lastOf_none e k m₁)
  | some i =>
    obtain ⟨k', x, y⟩ := lastOf_some e
    obtain rfl : k' = k := same_of_id n₁ (List.mem_of_getElem? x) m₁ (y.trans hk.symm)
    simp only [Option.elim]
    split
    · rename_i v
      obtain ⟨n, w⟩ := out_mem n₁ x
      refine ⟨_, _, rfl, n, fun h => ?_⟩
      rw [w, hk, w₁]; simp only [v, and_self, not_true, false_and, or_false]
    · rename_i v
      obtain ⟨n, w⟩ := modify_mem n₁ x (if j.1.2 then .free else .bound (g, j.1.1))
      refine ⟨_, b.spent, rfl, n, fun h => ?_⟩
      rw [w, hk, w₁]; simp only [v, not_false_iff, true_and]

/-- A part is carried and locked, or a new block with the digest of the batch. -/
def Good (g : Bytes) (l : List Known) (j : Job) : Prop :=
  (j.2.1.1 ≠ none → Has l j.id j.2.2 .locked) ∧ (j.2.1.1 = none → j.id.1 = g ∧ j.2.2 ≠ 0)

theorem jobs_spec (g : Bytes) (b : Board) (hn : b.ids.Nodup) (fresh : ∀ x ∈ b.ids, x.1 ≠ g) (J : List Job) (once : (J.map Job.id).Nodup)
    (good : ∀ j ∈ J, Good g b.items j) : ∃ l sp, J.foldl (run g) b = { b with items := l, spent := sp } ∧ (l.map (·.id)).Nodup ∧
      (∀ h ∈ b.items, h.id ∉ J.map Job.id → h ∈ l) ∧
      (∀ h ∈ l, (h ∈ b.items ∨ h.id ∈ J.map Job.id) ∧
        ((∃ k ∈ b.items, h.id = k.id ∧ h.part = k.part ∧ h.sums = k.sums) ∨ h.id.1 = g ∧ h.part ≠ 0)) ∧
      ∀ j ∈ J, j.1.2 = false → Has l j.id j.2.2 (.bound (g, j.1.1)) := by
  induction J using List.reverseRecOn with
  | nil => exact ⟨b.items, b.spent, rfl, hn, fun _ m _ => m, fun h m => ⟨.inl m, .inl ⟨h, m, rfl, rfl, rfl⟩⟩, by simp⟩
  | append_singleton J j ih =>
    rw [List.map_append, List.nodup_append] at once
    have away : j.id ∉ J.map Job.id := fun m => once.2.2 _ m _ (by simp) rfl
    obtain ⟨l, sp, e, n, keep, back, bound⟩ := ih once.1 fun i m => good i (List.mem_append_left _ m)
    obtain ⟨old, new⟩ := good j (by simp)
    obtain ⟨k, ik, pk, ko, kn, kg⟩ : ∃ k : Known, k.id = j.id ∧ k.part = j.2.2 ∧ (j.2.1.1 ≠ none → k ∈ l) ∧
        (j.2.1.1 = none → j.id ∉ l.map (·.id) ∧ k = ⟨j.id, j.2.2, .free, none, none'⟩) ∧ (k ∈ b.items ∨ k.id.1 = g ∧ k.part ≠ 0) := by
      by_cases v : j.2.1.1 = none
      · refine ⟨_, rfl, rfl, fun x => absurd v x, fun _ => ⟨fun m => ?_, rfl⟩, .inr (new v)⟩
        obtain ⟨h, mh, i⟩ := List.mem_map.1 m
        rcases (back h mh).1 with x | x
        · exact fresh _ (List.mem_map_of_mem x) (i ▸ (new v).1)
        · exact away (i ▸ x)
      · obtain ⟨k, m, x, y, -⟩ := old v
        exact ⟨k, x, y, fun _ => keep k m (x ▸ away), fun z => absurd z v, .inl m⟩
    obtain ⟨l', sp', e', n', w⟩ := hold_spec g { b with items := l, spent := sp } j k ik n ko kn
    refine ⟨l', sp', by rw [List.foldl_append, e, List.foldl_cons, List.foldl_nil, e'], n', fun h m x => ?_, fun h m => ?_, fun i m v => ?_⟩
    · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, not_or] at x
      exact (w h).2 (.inl ⟨keep h m x.1, x.2⟩)
    · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
      rcases (w h).1 m with ⟨x, y⟩ | ⟨-, rfl⟩
      · exact ⟨(back h x).1.imp_right .inl, (back h x).2⟩
      · exact ⟨.inr (.inr ik), kg.imp (fun z => ⟨k, z, rfl, rfl, rfl⟩) id⟩
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨h, x, y⟩ := bound i m v
        exact ⟨h, (w h).2 (.inl ⟨x, fun z => away (z ▸ y.1 ▸ List.mem_map_of_mem m)⟩), y⟩
      · rw [List.mem_singleton.1 m] at v ⊢
        exact ⟨_, (w _).2 (.inr ⟨by simp [v], rfl⟩), ik, pk, by simp [v]⟩

/-- All parts of all attempts. -/
def jobs (names : List (List (Option Ident))) (g : Bytes) (seen : List (Bool × List ℕ)) : List Job := seen.zipIdx.flatMap fun a =>
  ((names[a.2]!.zip (namesOf names g a.2)).zipIdx).map ((a.2, a.1.1), ·)

theorem getD_eq (names : List (List (Option Ident))) (k : ℕ) : names.getD k [] = names[k]! := by
  simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl

theorem mem_jobs {names g seen} {j : Job} : j ∈ jobs names g seen ↔ (∃ a, seen[j.1.1]? = some a ∧ a.1 = j.1.2) ∧
    (names[j.1.1]!)[j.2.2]? = some j.2.1.1 ∧ j.id = j.2.1.1.getD (g, j.1.1 * (names[j.1.1]!.length - 1) + j.2.2 - 1) := by
  obtain ⟨⟨k, v⟩, ⟨x, y⟩, i⟩ := j
  simp only [jobs, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?, Job.id, namesOf, getD_eq]
  constructor
  · rintro ⟨⟨a, k'⟩, m, ⟨⟨x', y'⟩, i'⟩, u, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    simp only [List.getElem?_zip_eq_some, List.getElem?_mapIdx] at u m
    refine ⟨⟨a, m, rfl⟩, u.1, ?_⟩
    have := u.2; rw [u.1] at this; simpa using this.symm
  · rintro ⟨⟨a, m, rfl⟩, u, rfl⟩
    refine ⟨(a, k), m, ((x, _), i), ?_, ⟨rfl, rfl⟩, rfl⟩
    simp only [List.getElem?_zip_eq_some, List.getElem?_mapIdx, u]; simp

theorem zipIdx_nodup {α : Type} (l : List α) : (l.zipIdx.map (·.2)).Nodup := by
  rw [show (fun x : _ × ℕ => x.2) = Prod.snd from rfl, List.zipIdx_map_snd]; exact List.nodup_range'

theorem jobs_nodup (names g seen) : (jobs names g seen).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => (List.Nodup.of_map _ (zipIdx_nodup _)).map fun x y e => by simpa using e, ?_⟩
  refine (List.pairwise_map.1 (zipIdx_nodup seen)).imp fun {a a'} d j m m' => d ?_
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
  obtain ⟨_, -, e⟩ := List.mem_map.1 m'
  simpa using (congrArg (·.1.1) e).symm

theorem attempts_spec (T : Tracked c b) {w : coordinator.Work} (hw : w ∈ b.work) (g : Bytes) (seen : List (Bool × List ℕ))
    (count : seen.length = (named w.order).length) (fresh : Fresh b g) (n' : Counts) :
    let b' := seen.zipIdx.foldl (fun b a => (((named w.order)[a.2]!.zip (namesOf (named w.order) g a.2)).zipIdx).foldl
      (Board.hold (g, a.2) a.1.1) b) { b with work := none }
    let b'' : Board := { b' with
      ready := ((seen.zipIdx.filter (!·.1.1)).map fun a => ⟨(g, a.2), namesOf (named w.order) g a.2, a.1.2⟩).reverse ++ b.ready, counts := n' }
    Tracked c b'' ∧ ∀ x ∈ b''.ids ++ b''.kits, x ∈ b.ids ++ b.kits ∨ x.1 = g := by
  obtain ⟨nd, rows, -⟩ := T.work w hw
  set names := named w.order
  set n := stages c.group.profile
  have items : ∀ x ∈ b.ids, x.1 ≠ g := fun x m => fresh x (by simp [m])
  have inside : ∀ j ∈ jobs names g seen, names[j.1.1]! ∈ names := fun j m => by
    obtain ⟨⟨a, e, -⟩, -⟩ := mem_jobs.1 m
    have : j.1.1 < names.length := count ▸ (List.getElem?_eq_some_iff.1 e).1
    simp [this]
  have good : ∀ j ∈ jobs names g seen, Good g b.items j := fun j m => by
    obtain ⟨-, p, i⟩ := mem_jobs.1 m
    refine ⟨fun v => ?_, fun v => ⟨by rw [i, v]; rfl, fun z => (rows _ (inside j m)).2.1 ?_⟩⟩
    · obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 v
      rw [e] at p i
      exact i ▸ (rows _ (inside j m)).2.2 _ _ p
    · rw [z, v] at p
      rw [List.getElem!_eq_getElem?_getD, p]; rfl
  have once : ((jobs names g seen).map Job.id).Nodup := by
    refine (jobs_nodup _ _ _).map_on fun j m j' m' e => ?_
    obtain ⟨⟨a, ea, va⟩, p, i⟩ := mem_jobs.1 m
    obtain ⟨⟨a', ea', va'⟩, p', i'⟩ := mem_jobs.1 m'
    have clash : ∀ j ∈ jobs names g seen, ∀ j' ∈ jobs names g seen, j.id = j'.id → j.2.1.1 = none → j'.2.1.1 = none := fun j m j' m' e v => by
      by_contra v'
      obtain ⟨h, mh, x, -⟩ := (good j' m').1 v'
      exact items _ (List.mem_map_of_mem mh) (by rw [x, ← e]; exact ((good j m).2 v).1)
    have same : j.1.1 = j'.1.1 ∧ j.2.2 = j'.2.2 := by
      by_cases v : j.2.1.1 = none
      · have v' := clash j m j' m' e v
        rw [i, i', v, v', (rows _ (inside j m)).1, (rows _ (inside j' m')).1] at e
        have x := (List.getElem?_eq_some_iff.1 p).1
        have x' := (List.getElem?_eq_some_iff.1 p').1
        rw [(rows _ (inside j m)).1] at x; rw [(rows _ (inside j' m')).1] at x'
        have y := ((good j m).2 v).2
        have y' := ((good j' m').2 v').2
        simp only [Option.getD_none, Prod.mk.injEq, true_and, Nat.add_sub_cancel_left] at e
        have e : n * j.1.1 + (j.2.2 - 1) = n * j'.1.1 + (j'.2.2 - 1) := by rw [Nat.mul_comm n, Nat.mul_comm n]; omega
        have d := congrArg (· / n) e
        simp only [Nat.mul_add_div (show 0 < n by omega), Nat.div_eq_of_lt (show j.2.2 - 1 < n by omega),
          Nat.div_eq_of_lt (show j'.2.2 - 1 < n by omega)] at d
        have d : j.1.1 = j'.1.1 := by omega
        exact ⟨d, by rw [d] at e; omega⟩
      · obtain ⟨x, ex⟩ := Option.ne_none_iff_exists'.1 v
        obtain ⟨x', ex'⟩ := Option.ne_none_iff_exists'.1 fun v' => v (clash j' m' j m e.symm v')
        rw [ex] at p i; rw [ex'] at p' i'
        have : x = x' := by simpa [i, i'] using e
        subst this
        exact places_inj _ nd _ _ _ _ x p p'
    obtain ⟨⟨k, v⟩, ⟨x, y⟩, u⟩ := j
    obtain ⟨⟨k', v'⟩, ⟨x', y'⟩, u'⟩ := j'
    obtain ⟨rfl, rfl⟩ : k = k' ∧ u = u' := same
    simp only [Job.id] at *
    rw [ea] at ea'; rw [p] at p'; cases ea'; cases p'
    rw [← va, ← va', e]
  obtain ⟨l, sp, e, nl, keep, back, bound⟩ := jobs_spec g { b with work := none } T.apart.1 items _ once good
  have e' : seen.zipIdx.foldl (fun b a => ((names[a.2]!.zip (namesOf names g a.2)).zipIdx).foldl (Board.hold (g, a.2) a.1.1) b)
      { b with work := none } = { b with items := l, spent := sp, work := none } := by
    rw [← e, jobs, List.foldl_flatMap]; simp only [List.foldl_map]; rfl
  dsimp only
  rw [e']
  set new : List Due := (seen.zipIdx.filter (!·.1.1)).map fun a => ⟨(g, a.2), namesOf names g a.2, a.1.2⟩ with hnew
  have isNew : ∀ d ∈ new, ∃ a k, seen[k]? = some a ∧ a.1 = false ∧ d.key = (g, k) ∧ d.names = namesOf names g k := fun d m => by
    obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
    obtain ⟨x, y⟩ := List.mem_filter.1 ma
    exact ⟨a.1, a.2, List.mem_zipIdx_iff_getElem?.1 x, by simpa using y, rfl, rfl⟩
  refine ⟨⟨⟨nl, T.apart.2.1, ?_⟩, fun a m i hi si => ?_, fun k => ⟨fun h m z => ?_, (T.sums k).pools, (T.sums k).flights⟩, by simp⟩, fun x m => ?_⟩
  · have : ∀ p : List (Due × ℕ), p = new.reverse.map (·, 0) ++ b.pending → (p.map (·.1.key)).Nodup := by
      rintro _ rfl
      rw [List.map_append, List.nodup_append]
      refine ⟨?_, T.apart.2.2, fun x m y m' i => ?_⟩
      · rw [List.map_map, List.map_reverse, List.nodup_reverse, hnew, List.map_map]
        refine List.Nodup.of_map Prod.snd ?_
        rw [List.map_map]
        exact (List.filter_sublist.map _).nodup (zipIdx_nodup seen)
      · obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
        obtain ⟨d', md', rfl⟩ := List.mem_map.1 md
        obtain ⟨-, k, -, -, key, -⟩ := isNew d' (List.mem_reverse.1 md')
        exact fresh y (List.mem_append_right _ m') (by rw [← i]; exact congrArg Prod.fst key)
    exact this _ (by simp [Board.pending, Board.flights])
  · have m : a ∈ new.reverse.map (·, 0) ++ b.pending := by simpa [Board.pending, Board.flights] using m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
      obtain ⟨x, k, ex, v, key, e⟩ := isNew d (List.mem_reverse.1 md)
      have hk : k < names.length := count ▸ (List.getElem?_eq_some_iff.1 ex).1
      have ln : names[k]!.length = 1 + n := (rows _ (by simp [hk])).1
      have hi' : i < names[k]!.length := by omega
      have := bound ((k, false), ((names[k]!)[i], d.names[i]!), i) (mem_jobs.2 ⟨⟨x, ex, v⟩, by simp, ?_⟩) rfl
      · simpa only [Job.id, key] using this
      · simp only [Job.id, e, namesOf, getD_eq]
        rw [getElem!_pos _ i (by simpa using hi'), List.getElem_mapIdx]
    · obtain ⟨h, mh, z⟩ := T.finds a m i hi si
      refine ⟨h, keep h mh fun u => ?_, z⟩
      obtain ⟨j, mj, ej⟩ := List.mem_map.1 u
      by_cases v : j.2.1.1 = none
      · exact items _ (List.mem_map_of_mem mh) (ej ▸ ((good j mj).2 v).1)
      · simpa using (has_same T.apart.1 ((good j mj).1 v) ⟨h, mh, ej.symm, z.2⟩).2
  · rcases (back h m).2 with ⟨h', m', -, p, s⟩ | x
    · exact s ▸ (T.sums k).nonces h' m' (p ▸ z)
    · exact absurd z x.2
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨h, mh, rfl⟩ := List.mem_map.1 m
      rcases (back h mh).2 with ⟨h', m', i, -⟩ | x
      · exact .inl (List.mem_append_left _ (i ▸ List.mem_map_of_mem m'))
      · exact .inr x.1
    · exact .inl (List.mem_append_right _ m)

end Refine.Serac.Proof.Armed
