import MoulinHelped.Proof.CallWalkWp
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
variable {G : Setup} {k : Kit G} {g : Fix'} {m m' : CoordRuns G} {z z' : St G} {l : Link G}

variable (k g) in
def Says (x : ByteMove G) (z : St G) (w : Option Bytes) (z' : St G) : Prop := match x with
  | .start i d => Makes k g (.start i d) z w z' | .reply e a b => Makes k g (.reply e a b) z w z'
  | .abort e => Makes k g (.abort e) z w z' | .sign e d => Makes k g (.sign e d) z w z' | _ => w = none ∧ z' = z
def Le (m m' : CoordRuns G) : Prop := m.1 ⊆ m'.1 ∧ m.2 ⊆ m'.2
theorem Le.refl (m : CoordRuns G) : Le m m := ⟨fun _ h => h, fun _ h => h⟩
theorem Le.trans {m'' : CoordRuns G} (h : Le m m') (h' : Le m' m'') : Le m m'' := ⟨List.Subset.trans h.1 h'.1, Subset.trans h.2 h'.2⟩
variable (k g) in
def Keeps (c : List ℕ) (P : St G → Prop) : Prop := ∀ z z', Good k g z → Grown g z z' → (∀ e ∈ c, Spared e z z') → P z → P z'
def Heard (t : Task G) (opens : Bool) (w said : Party G → Option Bytes) (m : CoordRuns G) : Prop :=
  ∀ j ∈ t.parties, (w j = none ∧ j ∈ m.2 ∨ j ∈ G.corrupt ∨ w j = said j) ∧ (opens → said j = none → j ∈ m.2)
def Right (t : Task G) (y : Finding G) (m : CoordRuns G) (S : Finset (Party G) := t.parties) : Prop :=
  y.Sound t.committee G.corrupt (G.corrupt ∪ m.2) (if y.misfit.isSome then t.afterCommit.partyList else S.sort (· ≤ ·))
def Over (t : Task G) (S : Finset (Party G)) : Prop := t.parties ⊆ S ∧ S ⊆ G.members t.committee
theorem Batch.over {t : Task G} (b : Batch t) : Over t t.parties := ⟨Subset.refl _, b.1.1⟩
def visit (x : ByteMove G) : Coordinator G (Option Bytes × ℕ) := do
  let c ← count
  let w : Option Bytes ← match x with
    | .start i d => move (.start i d) | .reply e a b => move (.reply e a b) | .abort e => move (.abort e)
    | .sign e d => move (.sign e d) | _ => pure none
  let c' ← count
  modify fun s => (s.1 ++ List.Ico c c', s.2)
  pure (w, c)
variable (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include F ok law hz
theorem says_frame {x : ByteMove G} {w} (h : Says k g x z w z') : Good k g z' ∧ Grown g z z' ∧ ∀ c, ¬ Holds [c] x → Spared c z z' := by
  have go {x : ByteMove G} {y} (h : Makes k g x z y z') : Good k g z' ∧ Grown g z z' ∧ ∀ c, ¬ Holds [c] x → Spared c z z' :=
    ⟨good_steady F ok law x z y z' hz h, F.frames G k g ok law x z y z' hz h⟩
  cases x <;> first
    | exact go h
    | (obtain ⟨-, rfl⟩ := h; exact ⟨hz, .refl _, fun _ _ l u => ⟨u, by rcases l.runBelow with e | e <;> first | rfl | exact ⟨rfl, rfl⟩⟩⟩)
omit F law hz

variable {w said : Party G → Option Bytes} {fits : Party G → Bytes → Prop} {opens : Bool} {j : Party G}
def Blames (t : Task G) (j : Party G) (x : Option Bytes) (S : Finset (Party G) := t.parties) : Prop :=
  ∃ i ∈ S.erase j ∩ G.corrupt, x = some (le 1 (t.number i))
omit ok in
theorem Blames.mono {t : Task G} {x S S'} (h : Blames t j x S) (e : S ⊆ S') : Blames t j x S' :=
  h.imp fun _ u => ⟨inter_subset_inter (erase_subset_erase _ e) (Subset.refl _) u.1, u.2⟩
variable {S : Finset (Party G)}
omit ok in
theorem blamed_spec {d i} (h : complainedOf l j d (S.sort (· ≤ ·)) = some i) : i ∈ S ∧ i ≠ j ∧ d = le 1 (l.task.number i) := by
  have a := List.mem_of_find?_eq_some h
  replace a := (List.Nodup.mem_erase_iff (sort_nodup ..)).1 a
  exact ⟨(mem_sort _).1 a.2, a.1, by simpa using List.find?_some h⟩
omit ok in
theorem blamed_long {d} (h : d.length ≠ 1) : complainedOf l j d (S.sort (· ≤ ·)) = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => h (by rw [(blamed_spec e).2.2]; simp [le])
theorem le_number {t : Task G} (b : Batch t) {i i' : Party G} (h : i ∈ G.members t.committee) (h' : i' ∈ G.members t.committee)
    (e : le 1 (t.number i) = le 1 (t.number i')) : i = i' := by
  obtain ⟨S, key, K, rfl⟩ : ∃ S key K, t = .batch S key K := by cases t <;> first | exact ⟨_, _, _, rfl⟩ | cases b.2
  have p := (ok.1.1 i).2; have p' := (ok.1.1 i').2
  have : G.point i = G.point i' := by
    simp only [le, Task.number, Task.receivers, notMem_empty, if_false, List.range_one, List.map_singleton, pow_zero, Nat.div_one,
      List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat] at e
    omega
  exact (ok.1.2 _).1.injOn h h' this
theorem pairs_right (b : Batch l.task) (ov : Over l.task S) (h : Heard l.task opens w said m) (hs : ∀ j ∈ l.task.parties \ G.corrupt, ∀ d, said j = some d →
    Blames l.task j (some d) S ∨ d.length ≠ 1) :
    ∀ e ∈ (sortMessages l w fits (S.sort (· ≤ ·))).disputes, #e = 2 ∧ e ⊆ (S.sort (· ≤ ·)).toFinset ∧ ¬ Disjoint e G.corrupt := by
  intro e he
  obtain ⟨j, hj, he⟩ := List.mem_filterMap.1 he
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 he
  obtain ⟨d, hd, hi⟩ := Option.bind_eq_some_iff.1 hi
  obtain ⟨a1, a2, a3⟩ := blamed_spec hi
  refine ⟨card_pair a2.symm, (sort_toFinset S (· ≤ ·)).symm ▸ insert_subset (ov.1 (mem_olds.1 hj)) (singleton_subset_iff.2 a1), fun n => ?_⟩
  rw [disjoint_insert_left, disjoint_singleton_left] at n
  rcases (h j (mem_olds.1 hj)).1 with u | u | u
  · rw [u.1] at hd; cases hd
  · exact n.1 u
  rcases hs j (mem_sdiff.2 ⟨mem_olds.1 hj, n.1⟩) d (u.symm.trans hd) with ⟨i', m1, e⟩ | u
  · obtain ⟨m1, m2⟩ := mem_inter.1 m1
    exact n.2 (le_number ok b (ov.2 (mem_of_mem_erase m1)) (ov.2 a1) ((Option.some.inj e).symm.trans a3) ▸ m2)
  · rw [blamed_long u] at hi; cases hi
omit ok in
theorem taken_none {S} (n : ¬ (sortMessages l w fits S).Nonempty) (hj : j ∈ l.task.parties) : ∃ d, w j = some d ∧ complainedOf l j d S = none ∧ fits j d := by
  simp only [Finding.Nonempty, sortMessages, not_or, ne_eq, not_not, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff] at n
  obtain ⟨n1, n2, n3, -⟩ := n
  have m := mem_olds.2 hj
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (by simpa using n3 j m)
  have e : complainedOf l j d S = none := by simpa [hd] using n2 j m
  exact ⟨d, hd, e, by simpa [hd, e] using n1 j m⟩
omit ok in
theorem taken_honest (h : Heard l.task opens w said m) (n : ¬ (sortMessages l w fits (S.sort (· ≤ ·))).Nonempty) (hj : j ∈ l.task.parties \ G.corrupt) :
    w j = said j ∧ said j ≠ none ∧ ¬ Blames l.task j (said j) S := by
  obtain ⟨a, b⟩ := mem_sdiff.1 hj
  obtain ⟨d, e, u, -⟩ := taken_none n a
  have : w j = said j := ((h j a).1.resolve_left fun v => by rw [v.1] at e; cases e).resolve_left b
  refine ⟨this, by rw [← this, e]; nofun, fun ⟨i, m1, e'⟩ => ?_⟩
  have m2 := mem_erase.1 (mem_inter.1 m1).1
  refine List.find?_eq_none.1 u i ((List.Nodup.mem_erase_iff (sort_nodup ..)).2 ⟨m2.1, (mem_sort _).2 m2.2⟩) ?_
  simpa using Option.some.inj (e.symm.trans (this.trans e'))
end MoulinHelped.ByteBlame.Road
