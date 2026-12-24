import Refine.NunatakCores.Proof.Armed.Carry
/-! # The pass of a batch -/
noncomputable section
namespace Refine.NunatakCores.Proof.Armed
open Aeneas Aeneas.Std Rust nunatak_cores Classical
open nunatak_cores.coordinator (Coordinator)
open Common (Bytes)

variable {c : Coordinator} {b : Board}

/-- A part of an attempt: the number of the attempt, whether it is void, the carried name if any, the name and the part. -/
abbrev Job := (ℕ × Bool) × (Option Ident × Ident) × ℕ
def Job.id (j : Job) : Ident := j.2.1.2
def run (rid : Bytes) (s : items.Seen) (b : Board) (j : Job) : Board := Board.hold rid s j.1.1 j.1.2 b j.2
def gOf (s : items.Seen) (x : Ident) : Bytes := ((s.g.val.find? (·.1.val = x.2)).map (bytes ·.2.val)).getD []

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
theorem hold_spec (rid : Bytes) (s : items.Seen) (b : Board) (j : Job) (k : Known) (hk : k.id = j.id)
    (hn : b.ids.Nodup) (old : j.2.1.1 ≠ none → k ∈ b.items) (new : j.2.1.1 = none → j.id ∉ b.ids ∧ k = ⟨j.id, rid, j.2.2, gOf s j.id, .free⟩) :
    ∃ l sp, run rid s b j = { b with items := l, spent := sp } ∧ (l.map (·.id)).Nodup ∧ ∀ h, h ∈ l ↔ (h ∈ b.items ∧ h.id ≠ j.id) ∨
      (¬ (j.1.2 = true ∧ 0 < j.2.2) ∧ h = { k with state := if j.1.2 then .free else .bound (bytes s.digest.val, j.1.1) }) := by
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
  split
  · rename_i v
    obtain ⟨l, sp, g, e, ⟨n, w⟩, -⟩ := spend_spec { b with items := l₁ } n₁ j.2.1.2 []
    refine ⟨l, sp, by rw [e], n, fun h => ?_⟩
    rw [w]; simp only [v, and_self, not_true, false_and, or_false]; exact w₁ h
  · rename_i v
    cases e : placeOf l₁ j.2.1.2 with
    | none => exact absurd hk (placeOf_none e k m₁)
    | some i =>
      obtain ⟨k', x, y⟩ := placeOf_some e
      have : k' = k := same_of_id n₁ (List.mem_of_getElem? x) m₁ (y.trans hk.symm)
      subst this
      obtain ⟨n, w⟩ := modify_mem n₁ x (if j.1.2 then .free else .bound (bytes s.digest.val, j.1.1))
      refine ⟨_, b.spent, rfl, n, fun h => ?_⟩
      rw [w, hk, w₁]; simp only [v, not_false_iff, true_and]

/-- A part is carried and locked, or new with the digest of the batch. -/
def Good (s : items.Seen) (l : List Known) (j : Job) : Prop :=
  (j.2.1.1 ≠ none → Has l j.id j.2.2 .locked) ∧ (j.2.1.1 = none → j.id.1 = bytes s.digest.val ∧ (j.2.2 = 0 → Rounding (gOf s j.id)))

theorem jobs_spec (rid : Bytes) (s : items.Seen) (b : Board) (hn : b.ids.Nodup) (fresh : ∀ x ∈ b.ids, x.1 ≠ bytes s.digest.val)
    (nonces : ∀ h ∈ b.items, h.part = 0 → Rounding h.g) (J : List Job) (once : (J.map Job.id).Nodup) (good : ∀ j ∈ J, Good s b.items j) :
    ∃ l sp, J.foldl (run rid s) b = { b with items := l, spent := sp } ∧ (l.map (·.id)).Nodup ∧
      (∀ h ∈ b.items, h.id ∉ J.map Job.id → h ∈ l) ∧
      (∀ h ∈ l, (h ∈ b.items ∧ h.id ∉ J.map Job.id) ∨ (h.id ∈ J.map Job.id ∧ (h.id ∈ b.ids ∨ h.id.1 = bytes s.digest.val) ∧
        (h.part = 0 → Rounding h.g) ∧ ∀ y, h.state = .bound y → y.1 = bytes s.digest.val)) ∧
      ∀ j ∈ J, j.1.2 = false → Has l j.id j.2.2 (.bound (bytes s.digest.val, j.1.1)) := by
  induction J using List.reverseRecOn with
  | nil => exact ⟨b.items, b.spent, rfl, hn, fun _ m _ => m, fun _ m => .inl ⟨m, by simp⟩, by simp⟩
  | append_singleton J j ih =>
    rw [List.map_append, List.nodup_append] at once
    have away : j.id ∉ J.map Job.id := fun m => once.2.2 _ m _ (by simp) rfl
    obtain ⟨l, sp, e, n, keep, back, bound⟩ := ih once.1 fun i m => good i (List.mem_append_left _ m)
    obtain ⟨old, new⟩ := good j (by simp)
    obtain ⟨k, ik, pk, ko, kn, kr, kg⟩ : ∃ k : Known, k.id = j.id ∧ k.part = j.2.2 ∧ (j.2.1.1 ≠ none → k ∈ l) ∧
        (j.2.1.1 = none → j.id ∉ l.map (·.id) ∧ k = ⟨j.id, rid, j.2.2, gOf s j.id, .free⟩) ∧ (k.part = 0 → Rounding k.g) ∧
        (k.id ∈ b.ids ∨ k.id.1 = bytes s.digest.val) := by
      by_cases v : j.2.1.1 = none
      · refine ⟨_, rfl, rfl, fun x => absurd v x, fun _ => ⟨fun m => ?_, rfl⟩, (new v).2, .inr (new v).1⟩
        obtain ⟨h, mh, i⟩ := List.mem_map.1 m
        rcases back h mh with x | x
        · exact fresh _ (List.mem_map_of_mem x.1) (i ▸ (new v).1)
        · exact away (i ▸ x.1)
      · obtain ⟨k, m, x, y, -⟩ := old v
        exact ⟨k, x, y, fun _ => keep k m (x ▸ away), fun z => absurd z v, nonces k m, .inl (List.mem_map_of_mem m)⟩
    obtain ⟨l', sp', e', n', w⟩ := hold_spec rid s { b with items := l, spent := sp } j k ik n ko kn
    refine ⟨l', sp', by rw [List.foldl_append, e, List.foldl_cons, List.foldl_nil, e'], n', fun h m x => ?_, fun h m => ?_, fun i m v => ?_⟩
    · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, not_or] at x
      exact (w h).2 (.inl ⟨keep h m x.1, x.2⟩)
    · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, not_or]
      rcases (w h).1 m with ⟨x, y⟩ | ⟨-, rfl⟩
      · rcases back h x with z | z
        · exact .inl ⟨z.1, z.2, y⟩
        · exact .inr ⟨.inl z.1, z.2⟩
      · refine .inr ⟨.inr ik, kg, kr, fun y z => ?_⟩
        dsimp only at z
        split at z <;> cases z
        rfl
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨h, x, y⟩ := bound i m v
        exact ⟨h, (w h).2 (.inl ⟨x, fun z => away (z ▸ y.1 ▸ List.mem_map_of_mem m)⟩), y⟩
      · rw [List.mem_singleton.1 m] at v ⊢
        exact ⟨_, (w _).2 (.inr ⟨by simp [v], rfl⟩), ik, pk, by simp [v]⟩

/-- All parts of all attempts. -/
def jobs (o : items.Order) (s : items.Seen) : List Job := s.attempts.val.zipIdx.flatMap fun a =>
  (((named o)[a.2]!.zip (namesOf o (bytes s.digest.val) a.2)).zipIdx).map ((a.2, a.1.1), ·)

theorem namesOf_length (o : items.Order) (g : Bytes) (k : ℕ) : (namesOf o g k).length = (named o)[k]!.length := by
  simp [namesOf, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl

theorem jobs_ids (o : items.Order) (s : items.Seen) :
    (jobs o s).map Job.id = s.attempts.val.zipIdx.flatMap fun a => namesOf o (bytes s.digest.val) a.2 := by
  simp only [jobs, List.map_flatMap, List.map_map]
  congr 1; funext a
  have : (Job.id ∘ fun x => ((a.2, a.1.1), x)) = Prod.snd ∘ Prod.fst := rfl
  rw [this, ← List.map_map, List.zipIdx_map_fst, List.map_snd_zip (by rw [namesOf_length])]

theorem mem_jobs {o : items.Order} {s : items.Seen} {j : Job} : j ∈ jobs o s ↔ (∃ a, s.attempts.val[j.1.1]? = some a ∧ a.1 = j.1.2) ∧
    ((named o)[j.1.1]!)[j.2.2]? = some j.2.1.1 ∧ j.id = j.2.1.1.getD (bytes s.digest.val, j.1.1 * (named o)[j.1.1]!.length + j.2.2) := by
  obtain ⟨⟨k, v⟩, ⟨x, y⟩, i⟩ := j
  have e : ∀ k, (named o).getD k [] = (named o)[k]! := fun k => by simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
  simp only [jobs, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?, Job.id, namesOf, e]
  constructor
  · rintro ⟨⟨a, k'⟩, m, ⟨⟨x', y'⟩, i'⟩, u, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    simp only [List.getElem?_zip_eq_some, List.getElem?_mapIdx] at u m
    refine ⟨⟨a, m, rfl⟩, u.1, ?_⟩
    have := u.2; rw [u.1] at this; simpa using this.symm
  · rintro ⟨⟨a, m, rfl⟩, u, rfl⟩
    refine ⟨(a, k), m, ((x, _), i), ?_, ⟨rfl, rfl⟩, rfl⟩
    simp only [List.getElem?_zip_eq_some, List.getElem?_mapIdx, u]; simp

theorem place_inj : ∀ (a : List (Option Ident)), a.reduceOption.Nodup → ∀ (i j : ℕ) x, a[i]? = some (some x) → a[j]? = some (some x) → i = j
  | [], _ => by simp
  | y :: a, h => by
    have mem : ∀ (i : ℕ) x, a[i]? = some (some x) → x ∈ a.reduceOption := fun i x e => List.reduceOption_mem_iff.2 (List.mem_of_getElem? e)
    have rest : a.reduceOption.Nodup := by
      cases y
      · simpa using h
      · exact (List.nodup_cons.1 (by simpa only [List.reduceOption_cons_of_some] using h)).2
    have first : ∀ (j : ℕ) x, y = some x → a[j]? = some (some x) → False := fun j x e q => by
      subst e
      exact (List.nodup_cons.1 (by simpa only [List.reduceOption_cons_of_some] using h)).1 (mem j x q)
    rintro (_ | i) (_ | j) x p q
    · rfl
    · exact (first j x (by simpa using p) (by simpa using q)).elim
    · exact (first i x (by simpa using q) (by simpa using p)).elim
    · rw [place_inj a rest i j x (by simpa using p) (by simpa using q)]

theorem places_inj : ∀ (L : List (List (Option Ident))), L.flatten.reduceOption.Nodup → ∀ (k k' i i' : ℕ) x,
    (L[k]!)[i]? = some (some x) → (L[k']!)[i']? = some (some x) → k = k' ∧ i = i'
  | [], _ => fun _ _ _ _ _ h => by cases h
  | a :: L, h => by
    rw [List.flatten_cons, List.reduceOption_append, List.nodup_append] at h
    have mem : ∀ (k i : ℕ) x, (L[k]!)[i]? = some (some x) → x ∈ L.flatten.reduceOption := fun k i x e => by
      refine List.reduceOption_mem_iff.2 (List.mem_flatten.2 ⟨L[k]!, ?_, List.mem_of_getElem? e⟩)
      by_cases hk : k < L.length
      · simp [hk]
      · rw [getElem!_neg L k hk] at e; cases e
    have here : ∀ (i : ℕ) x, a[i]? = some (some x) → x ∈ a.reduceOption := fun i x e => List.reduceOption_mem_iff.2 (List.mem_of_getElem? e)
    rintro (_ | k) (_ | k') i i' x p q <;> simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at p q
    · exact ⟨rfl, place_inj a h.1 i i' x p q⟩
    · exact (h.2.2 x (here i x p) x (mem k' i' x q) rfl).elim
    · exact (h.2.2 x (here i' x q) x (mem k i x p) rfl).elim
    · obtain ⟨rfl, rfl⟩ := places_inj L h.2.1 k k' i i' x p q
      exact ⟨rfl, rfl⟩

theorem jobs_nodup (o : items.Order) (s : items.Seen) : (jobs o s).Nodup := by
  have z : ∀ {α : Type} (l : List α), (l.zipIdx.map (·.2)).Nodup := fun l => by
    rw [show (fun x : _ × ℕ => x.2) = Prod.snd from rfl, List.zipIdx_map_snd]; exact List.nodup_range'
  refine List.nodup_flatMap.2 ⟨fun a _ => (List.Nodup.of_map _ (z _)).map fun x y e => by simpa using e, ?_⟩
  refine (List.pairwise_map.1 (z s.attempts.val)).imp fun {a a'} d j m m' => d ?_
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
  obtain ⟨_, -, e⟩ := List.mem_map.1 m'
  simpa using (congrArg (·.1.1) e).symm

theorem pass_spec (T : Tracked c b) {w : coordinator.Work} (hw : w ∈ b.work) (s : items.Seen) (fit : FitSeen w.order s) (fresh : Fresh b w.order s) :
    Tracked c (b.pass w s) ∧ ∀ x ∈ (b.pass w s).ids, x ∈ b.ids ∨ x.1 = bytes s.digest.val := by
  obtain ⟨len, nd, locked⟩ := T.work w hw
  set g := bytes s.digest.val with hg
  set n := c.group.profile.stages.val
  have inside : ∀ j ∈ jobs w.order s, (named w.order)[j.1.1]! ∈ named w.order ∧ (named w.order)[j.1.1]? = some (named w.order)[j.1.1]! := fun j m => by
    obtain ⟨⟨a, e, -⟩, -⟩ := mem_jobs.1 m
    have : j.1.1 < (named w.order).length := fit.count ▸ (List.getElem?_eq_some_iff.1 e).1
    simp [this]
  have good : ∀ j ∈ jobs w.order s, Good s b.items j := fun j m => by
    obtain ⟨-, p, i⟩ := mem_jobs.1 m
    refine ⟨fun v => ?_, fun v => ⟨by rw [i, v]; rfl, fun z => ?_⟩⟩
    · obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 v
      rw [e] at p i
      exact locked (j.id, j.2.2) (mem_carriedAt.2 ⟨_, (inside j m).1, by rw [p, i]; rfl⟩)
    · obtain ⟨y, my, iy⟩ := fresh.nonces (_, j.1.1) (List.mem_zipIdx_iff_getElem?.2 (inside j m).2) (by rw [← z, p, v])
      unfold gOf
      cases e : s.g.val.find? (·.1.val = j.id.2) with
      | none => exact absurd (List.find?_eq_none.1 e y my) (by simp [iy, i, v, z])
      | some u => exact fresh.roundings u (List.mem_of_find?_eq_some e)
  have once : ((jobs w.order s).map Job.id).Nodup := by
    refine (jobs_nodup _ _).map_on fun j m j' m' e => ?_
    obtain ⟨⟨a, ea, va⟩, p, i⟩ := mem_jobs.1 m
    obtain ⟨⟨a', ea', va'⟩, p', i'⟩ := mem_jobs.1 m'
    have clash : ∀ j ∈ jobs w.order s, ∀ j' ∈ jobs w.order s, j.id = j'.id → j.2.1.1 = none → j'.2.1.1 = none := fun j m j' m' e v => by
      by_contra v'
      obtain ⟨h, mh, x, -⟩ := (good j' m').1 v'
      exact fresh.items _ (List.mem_map_of_mem mh) (by rw [x, ← e]; exact ((good j m).2 v).1)
    have same : j.1.1 = j'.1.1 ∧ j.2.2 = j'.2.2 := by
      by_cases v : j.2.1.1 = none
      · have v' := clash j m j' m' e v
        rw [i, i', v, v', len _ (inside j m).1, len _ (inside j' m').1] at e
        have x := (List.getElem?_eq_some_iff.1 p).1
        have x' := (List.getElem?_eq_some_iff.1 p').1
        rw [len _ (inside j m).1] at x; rw [len _ (inside j' m').1] at x'
        simp only [Option.getD_none, Prod.mk.injEq, true_and] at e
        have d := congrArg (· / (1 + n)) e
        simp only [Nat.mul_comm _ (1 + n), Nat.mul_add_div (show 0 < 1 + n by omega), Nat.div_eq_of_lt x, Nat.div_eq_of_lt x'] at d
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
  obtain ⟨l, sp, e, nl, keep, back, bound⟩ := jobs_spec (bytes w.rid.val) s b T.apart.1 fresh.items T.nonces.1 _ once good
  have e' : s.attempts.val.zipIdx.foldl (fun b a => (((named w.order)[a.2]!.zip (namesOf w.order g a.2)).zipIdx).foldl
      (Board.hold (bytes w.rid.val) s a.2 a.1.1) b) b = { b with items := l, spent := sp } := by
    rw [← e, jobs, List.foldl_flatMap]; simp only [List.foldl_map]; rfl
  unfold Board.pass
  dsimp only
  rw [← hg, e', ← jobs_ids]
  set new : List Due := (s.attempts.val.zipIdx.filter (!·.1.1)).map fun a => ⟨(g, a.2), namesOf w.order g a.2, nats a.1.2.val⟩ with hnew
  have isNew : ∀ d ∈ new, ∃ a k, s.attempts.val[k]? = some a ∧ a.1 = false ∧ d.key = (g, k) ∧ d.names = namesOf w.order g k := fun d m => by
    obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
    obtain ⟨x, y⟩ := List.mem_filter.1 ma
    exact ⟨a.1, a.2, List.mem_zipIdx_iff_getElem?.1 x, by simpa using y, rfl, rfl⟩
  refine ⟨⟨⟨nl, ?_⟩, fun a m i hi si => ?_, ⟨fun h m => ?_, T.nonces.2⟩, by simp, fun x hx h m u y z => ?_⟩, fun x m => ?_⟩
  · have : ∀ p : List (Due × ℕ), p = new.reverse.map (·, 0) ++ b.pending → (p.map (·.1.key)).Nodup := by
      rintro _ rfl
      rw [List.map_append, List.nodup_append]
      refine ⟨?_, T.apart.2, fun x m y m' i => ?_⟩
      · rw [List.map_map, List.map_reverse, List.nodup_reverse, hnew, List.map_map]
        have z : (s.attempts.val.zipIdx.map (·.2)).Nodup := by
          rw [show (fun x : _ × ℕ => x.2) = Prod.snd from rfl, List.zipIdx_map_snd]; exact List.nodup_range'
        refine List.Nodup.of_map Prod.snd ?_
        rw [List.map_map]
        exact (List.filter_sublist.map _).nodup z
      · obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m'
        obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
        obtain ⟨d', md', rfl⟩ := List.mem_map.1 md
        obtain ⟨-, k, -, -, key, -⟩ := isNew d' (List.mem_reverse.1 md')
        exact fresh.attempts a ma (by rw [← i]; exact congrArg Prod.fst key)
    exact this _ (by simp [Board.pending, Board.flights])
  · have m : a ∈ new.reverse.map (·, 0) ++ b.pending := by simpa [Board.pending, Board.flights] using m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
      obtain ⟨x, k, ex, v, key, names⟩ := isNew d (List.mem_reverse.1 md)
      have hk : k < (named w.order).length := fit.count ▸ (List.getElem?_eq_some_iff.1 ex).1
      have ln : (named w.order)[k]!.length = 1 + n := len _ (by simp [hk])
      have hi' : i < (named w.order)[k]!.length := by omega
      have := bound ((k, false), (((named w.order)[k]!)[i], d.names[i]!), i) (mem_jobs.2 ⟨⟨x, ex, v⟩, by simp, ?_⟩) rfl
      · simpa only [Job.id, key] using this
      · have e : (named w.order).getD k [] = (named w.order)[k]! := by simp [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
        simp only [Job.id, names, namesOf, e]
        rw [getElem!_pos _ i (by simpa using hi'), List.getElem_mapIdx]
    · obtain ⟨h, mh, z⟩ := T.finds a m i hi si
      refine ⟨h, keep h mh fun u => ?_, z⟩
      obtain ⟨j, mj, ej⟩ := List.mem_map.1 u
      by_cases v : j.2.1.1 = none
      · exact fresh.items _ (List.mem_map_of_mem mh) (ej ▸ ((good j mj).2 v).1)
      · simpa using (has_same T.apart.1 ((good j mj).1 v) ⟨h, mh, ej.symm, z.2⟩).2
  · rcases back h m with x | x
    · exact T.nonces.1 h x.1
    · exact x.2.2.1
  · cases hx
    rcases back h m with x | x
    · exact absurd u x.2
    · exact x.2.2.2 y z
  · obtain ⟨h, mh, rfl⟩ := List.mem_map.1 m
    rcases back h mh with x | x
    · exact .inl (List.mem_map_of_mem x.1)
    · exact x.2.1

end Refine.NunatakCores.Proof.Armed
