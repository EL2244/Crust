import Twins.VerifierVariants
/-! The number k of cells of one native verifier. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {D E : L T}

theorem size_le_add (h : D <:+ E) {n} (l : E.length ≤ D.length + n) : S.size E ≤ S.size D + n := by
  obtain ⟨F, rfl⟩ := h
  have := List.countP_le_length (p := fun p : T.C × T.V => decide (S.cls p.1 ≠ .free)) (l := F)
  simp only [size, List.countP_append, List.length_append] at *
  omega
/-- every run adds at most n cells -/
def Len {α} (P : P T α) (n : ℕ) : Prop := ∀ D r E, Ends P D r E → E.length ≤ D.length + n
theorem Len.ret {α} {a : α} : Len (T := T) (.ret a) 0 := fun _ _ _ x => by cases x; rfl
theorem Len.fail {α n} : Len (T := T) (α := α) .fail n := fun _ _ _ x => by cases x; simp
theorem Len.le {α} {P : P T α} {n m} (h : Len P n) (l : n ≤ m) : Len P m :=
  fun D r E x => (h D r E x).trans (by omega)
theorem Len.bind {α β} {P : P T α} {f : α → Sys.P T β} {n m} (a : Len P n) (b : ∀ x, Len (f x) m) :
    Len (P.bind f) (n + m) := fun D r E x => by
  rcases x.of_bind with y | ⟨_, _, y, z⟩
  · have := a _ _ _ y; omega
  · have := a _ _ _ y; have := b _ _ _ _ z; omega
theorem Len.test {p : Prop} : Len (T := T) (test p) 0 := fun _ _ _ x => by rw [test_ends x]; rfl
theorem Len.test_bind {α} {p : Prop} {f : Unit → P T α} {n} (h : p → Len (f ()) n) : Len ((LazyTwins.test p).bind f) n :=
  fun D r E x => by
    rcases x.of_test with ⟨-, rfl⟩ | ⟨a, y⟩
    exacts [by simp, h a _ _ _ y]
theorem Len.ask {k e} : Len (S.ask k e) 1 := fun _ _ _ x => by
  rcases ask_adds x with rfl | ⟨_, _, -, -, rfl⟩ <;> simp
theorem Len.key {κ d} : Len (S.key κ d) 1 := fun _ _ _ x => by
  unfold Sys.key at x
  split at x
  · cases x with
    | old _ y => cases y; simp
    | new _ y => cases y; simp
  · cases x; simp
theorem Len.stm {κ i rk r a} : Len (S.stm κ i rk r a) 1 := by
  unfold Sys.stm; split_ifs
  exacts [Len.ret.le (by omega), Len.ask.bind fun _ => .ret]
theorem Len.chain {k d ms} : Len (S.chain k d ms) ms.length := by
  induction ms with
  | nil => exact .ret
  | cons m ms ih => exact ih.bind fun _ => Len.ask.bind fun _ => .ret
theorem Len.path {k d c bs ss} : Len (S.path k d c bs ss) (bs.length + 1) := by
  induction bs generalizing ss with
  | nil => unfold Sys.path; exact .ask
  | cons b bs ih =>
    cases ss with
    | nil => exact .fail
    | cons s ss => exact ih.bind fun _ => .ask

/-- openings: one root call a level, one call a height on each path -/
theorem Len.opns {k d u} (l : List (ℕ × ℕ × List Bool)) : Len (each (S.opn k d u) l)
    ((l.map (·.1)).toFinset.card + (l.map fun q => q.2.2.length + 1).sum) := by
  let miss (J : Finset ℕ) (D : L T) := J.filter fun j => ∀ c ∈ S.enc k (.root d (u.caps j)), get D c = none
  have anti : ∀ J {α} {P : P T α} {D r E}, Ends P D r E → miss J E ⊆ miss J D := fun J _ _ D _ E x j m => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 m
    refine Finset.mem_filter.2 ⟨a, fun c e => ?_⟩
    cases g : get D c with
    | none => rfl
    | some v => have := b c e; rw [x.keep c v g] at this; cases this
  have root : ∀ J j, j ∈ J → ∀ {D r E}, Ends (S.ask k (.root d (u.caps j))) D r E →
      E.length + (miss J E).card ≤ D.length + (miss J D).card := fun J j m D r E x => by
    rcases ask_adds x with rfl | ⟨c, v, e, n, rfl⟩
    · rfl
    · have : (miss J ((c, v) :: D)).card < (miss J D).card := Finset.card_lt_card ⟨anti J x, fun s => by
        have := (Finset.mem_filter.1 (s (Finset.mem_filter.2 ⟨m, fun c' e' => by
          cases e.symm.trans e'; exact n⟩))).2 c e
        simp [get] at this⟩
      simp only [List.length_cons]; omega
  suffices ∀ J : Finset ℕ, (∀ q ∈ l, q.1 ∈ J) → ∀ D r E, Ends (each (S.opn k d u) l) D r E →
      E.length ≤ D.length + (miss J D).card + (l.map fun q => q.2.2.length + 1).sum from fun D r E x => by
    have := this (l.map (·.1)).toFinset (fun q m => List.mem_toFinset.2 (List.mem_map_of_mem m)) D r E x
    have : (miss (l.map (·.1)).toFinset D).card ≤ _ := Finset.card_filter_le _ _
    omega
  intro J hJ
  induction l with
  | nil => intro D r E x; cases x; simp
  | cons q l ih =>
    obtain ⟨m, hJ⟩ := List.forall_mem_cons.1 hJ
    have one : ∀ {D r E}, Ends (S.opn k d u q) D r E →
        E.length + (miss J E).card ≤ D.length + (miss J D).card + (q.2.2.length + 1) := fun x => by
      rcases x.of_bind with y | ⟨_, _, y, z⟩
      · have := root J _ m y; omega
      · have := root J _ m y
        have := (Len.path.bind fun _ => .test) _ _ _ z
        have := Finset.card_le_card (anti J z)
        omega
    intro D r E x
    simp only [List.map_cons, List.sum_cons]
    rcases x.of_bind with y | ⟨_, _, y, z⟩
    · have := one y; omega
    · have := one y; have := ih hJ _ _ _ z; omega

/-- **k**: key, header, steps, one root a level, and the paths. -/
theorem adds {k} (h : ∀ i t, 2 + (S.len i + 1) + (((S.qs i t).map (·.1)).toFinset.card +
    ((S.qs i t).map fun q => q.2.2.length + 1).sum) ≤ k) : S.Adds k := fun u D r E x => by
  refine size_le_add x.suf (Len.le (n := 1 + (1 + (S.len u.id + 1 + (k - (2 + (S.len u.id + 1)))))) ?_ ?_ D r E x)
  · refine Len.key.bind fun _ => Len.stm.bind fun _ => .test_bind fun e => (Len.chain.le e.1.le).bind fun o => ?_
    refine Len.le (Len.bind (m := 0) (Len.opns _) fun _ => Len.test_bind fun _ => ?_) ?_
    · exact .ret
    · have := h u.id o.2; omega
  · have := h u.id []; omega
end LazyTwins.Sys
