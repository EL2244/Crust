import Refine.Ogive.Proof.Once.Blocks
/-! # The steps on an open list -/
noncomputable section
namespace Refine.Ogive.Single
open Classical Common
variable [Shake] {K : Keeper} (φ : Fns)

/-- A step on a list either passes on the list that the request names, or takes at most this list away. -/
theorem onList_cases {α : Type} (h : Base K) (b : Bytes) (step : Keeper → Listing → Step (Keeper × α)) :
    ((K.onList b step).2.isOk = false ∧ Goes K (K.onList b step).1 [] []) ∨ ∃ l rest r, K.listOf b = some l ∧ K.lists.Perm (l :: rest) ∧
      step { K with lists := rest } l = .ok ((K.onList b step).1, r) ∧ (K.onList b step).2.isOk = true := by
  unfold Keeper.onList
  split
  · exact .inl ⟨rfl, .refl h⟩
  split
  · exact .inl ⟨rfl, .refl h⟩
  rename_i l rest e
  obtain ⟨-, er, -, -, perm⟩ := takeOut_some e
  split
  · rename_i K' r k
    exact .inr ⟨l, rest, r, by rw [Keeper.listOf, e]; rfl, perm, k, rfl⟩
  · exact .inl ⟨rfl, less_goes h (.refl _) (.refl _) (er ▸ List.eraseP_sublist)⟩
theorem Base.here {l rest} (h : Base K) (perm : K.lists.Perm (l :: rest)) :
    Sound K.s.g.τ.form l ∧ ∀ y ∈ rest, Sound K.s.g.τ.form y :=
  ⟨h.lists l (perm.symm.subset (by simp)), fun y m => h.lists y (perm.symm.subset (by simp [m]))⟩
theorem sound_snoc {f : Form} {rest : List Listing} {l : Listing} (h : ∀ y ∈ rest, Sound f y) (k : Sound f l) : ∀ y ∈ rest ++ [l], Sound f y :=
  fun y m => (List.mem_append.1 m).elim (h y) fun m => List.mem_singleton.1 m ▸ k
theorem ids_open {l : Listing} (h : l.last ≠ .released) : l.ids = l.attempts.map Attempt.id := by rw [Listing.ids, if_neg h]
theorem count_split (l : List Attempt) (k : ℕ) (x) :
    ((l.take k).map Attempt.id).count x + ((l.drop k).map Attempt.id).count x = (l.map Attempt.id).count x := by
  rw [← List.count_append, ← List.map_append, List.take_append_drop]
theorem found_lt {α : Type} {a n : ℕ} {f : ℕ → Option α} {y : ℕ × α}
    (m : y ∈ (List.range' a n).filterMap fun k => (f k).map (k, ·)) : y.1 < a + n := by
  obtain ⟨k, hk, e⟩ := List.mem_filterMap.1 m
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (List.mem_range'_1.1 hk).2

theorem claim_ok {ρ p} {x y : Stage} {told claimed count} (e : x.claim φ ρ p told claimed count = .ok y) : y.places = x.places := by
  simp only [Stage.claim, bind_ok, pure_ok] at e
  obtain ⟨-, -, rfl⟩ := e; rfl
theorem reopen_ok {g a} {l l' : Listing} {rest} (e : l.reopen φ g a rest = .ok l') : l'.attempts = l.attempts ∧ l'.done = l.done ∧
    l'.chain = l.chain ∧ l'.pool = l.pool := by
  unfold Listing.reopen at e
  split at e <;> simp only [bind_ok, pure_ok] at e
  · obtain ⟨_, -, rfl⟩ := e; simp
  · obtain ⟨-, -, -, -, rfl⟩ := e; simp
theorem score_goes (h : Base K) (b : Bytes) : Goes K (K.score φ b).1 [] [] ∧ (K.kitsTaken φ (.score b)).Nodup ∧
    ∀ x ∈ K.kitsTaken φ (.score b), ¬ Old (·.counter) K x ∧ Old (·.counter) (K.score φ b).1 x := by
  simp only [Keeper.kitsTaken]
  rcases onList_cases h b _ with ⟨e, g⟩ | ⟨l, rest, r, -, perm, e, ok⟩
  · rw [Keeper.score, e]; exact ⟨g, by simp, by simp⟩
  rw [← Keeper.score] at e ok
  rw [ok, if_pos rfl]
  simp only [bind_ok, need_ok, pure_ok, Prod.mk.injEq] at e
  obtain ⟨n, hn, -, -, -, f, l', re, -, fit, e, -⟩ := e
  obtain ⟨hn, id⟩ := pool_ok hn
  obtain ⟨s1, s2⟩ := h.here perm
  obtain ⟨r1, r2, r3, r4⟩ := reopen_ok φ re
  have mem : K.pools[n]! ∈ K.pools := by rw [getElem!_pos K.pools n hn]; exact List.getElem_mem hn
  have g : Goes K (K.score φ b).1 [] [] := by
    rw [← e]
    refine .set h rfl hn rfl rfl rfl le_rfl (fit.2.2.1.trans (Nat.le_add_right _ _)) (fun _ => rfl) (sound_snoc s2 ⟨fit.2.1, fun k m => ?_,
      fun y m => ?_, fun t => ?_, by simp⟩) fun x => ?_
    · obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
      exact found_lt m'
    · have := s1.chain y (r3 ▸ m); show y.k < l'.done + _; omega
    · show l'.chain.places = []; rw [r3]; exact s1.three t
    · have := count_perm Listing.ids perm x
      rw [ids_open f.2, ← r1] at this
      simp only [live_count, List.count_nil, List.flatMap_append, List.count_append, List.flatMap_cons, List.flatMap_nil, Listing.ids,
        reduceCtorEq, if_false, enter] at this ⊢
      omega
  refine ⟨g, ?_, ?_⟩ <;> rw [← e] <;> simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.elim_some]
  · exact List.nodup_range.map fun i j k => by simpa using k
  · intro x m
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
    have p : (enter φ K.s.g K.pools[n]! { l' with stage := { l'.stage with pb := asked φ l'.stage.pb b } } (num b 16 1) (num b 17 2)).2.pool =
      K.pools[n]!.id := r4.trans id.symm
    have c := fit.2.2.1
    refine ⟨fun o => absurd (o.2 _ mem p.symm) (by simp only at c ⊢; omega), p ▸ h.named _ mem, fun y m k => ?_⟩
    have ids := g.base.ids
    rw [← e] at ids
    have : y = _ := List.inj_on_of_nodup_map ids m (List.mem_set hn _) (k.trans p)
    have := List.mem_range.1 hj
    subst y
    simp only [enter, List.length_map] at this ⊢
    omega

theorem called_mem {l : List Attempt} {k : ℕ} (h : k < l.length) : (l[k]!).id ∈ (l.take (k + 1)).map Attempt.id :=
  List.mem_map_of_mem (by rw [getElem!_pos l k h]; exact List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩)
theorem release_goes (h : Base K) (b : Bytes) : Goes K (K.release φ b).1 [] (K.spent φ (.release b)) ∧
    K.called φ (.release b) ⊆ K.spent φ (.release b) := by
  simp only [Keeper.spent, Keeper.called, Keeper.calls]
  rcases onList_cases h b _ with ⟨e, g⟩ | ⟨l, rest, r, f, perm, e, ok⟩
  · rw [Keeper.release, e]; exact ⟨g, by simp⟩
  rw [← Keeper.release] at e ok
  rw [ok, if_pos rfl, f]
  simp only [bind_ok, need_ok, pure_ok, Prod.mk.injEq] at e
  obtain ⟨n, -, -, -, -, fit, x, cl, e, -⟩ := e
  obtain ⟨s1, s2⟩ := h.here perm
  have lt : l.stage.places[num b 16 1 - 1]! < l.attempts.length := by
    rw [getElem!_pos _ _ (by omega)]; exact (s1.stage _ (List.getElem_mem _)).trans_le s1.done
  refine ⟨?_, by simpa using called_mem lt⟩
  rw [← e]
  refine .same h rfl rfl rfl (sound_snoc s2 ⟨s1.done, by simp [Stage.new], s1.chain, s1.three, fun _ => fit.1⟩) fun y => ?_
  have := count_perm Listing.ids perm y
  have := count_split l.attempts (l.stage.places[num b 16 1 - 1]! + 1) y
  rw [ids_open (by rw [fit.2.1]; simp)] at *
  simp only [live_count, List.count_nil, List.flatMap_append, List.count_append, List.flatMap_cons, List.flatMap_nil, Listing.ids,
    if_true, claim_ok φ cl, Option.map_some, Option.elim_some] at *
  omega
theorem reclaim_goes (h : Base K) (b : Bytes) : Goes K (K.reclaim b).1 [] [] := by
  rcases onList_cases h b _ with ⟨-, g⟩ | ⟨l, rest, r, -, perm, e, -⟩
  · exact g
  rw [← Keeper.reclaim] at e
  simp only [bind_ok, need_ok, pure_ok, Prod.mk.injEq] at e
  obtain ⟨-, -, -, f, -, -, e, -⟩ := e
  rw [← e]
  refine .same h rfl rfl rfl (h.here perm).2 fun y => ?_
  have := count_perm Listing.ids perm y
  rw [Listing.ids, if_pos f] at this
  simp only [live_count, List.count_nil, List.map_append, List.count_append] at *
  omega

theorem walk_places (g x link) (l : Listing) (s : ℕ) (z : List ((ℕ × Pick) × ℕ)) (y : Walk) (B : ℕ) (h1 : ∀ b ∈ y.places, b.k < B)
    (h2 : ∀ u ∈ z, u.1.1 < B) : ∀ b ∈ (z.foldl (walk φ g x link l s) y).places, b.k < B := by
  induction z generalizing y with
  | nil => exact h1
  | cons u z ih =>
    refine ih _ (fun b m => ?_) fun v m => h2 v (by simp [m])
    obtain ⟨⟨k, p⟩, t⟩ := u
    rcases List.mem_append.1 m with m | m
    · exact h1 b m
    · rw [List.mem_singleton.1 m]; exact h2 ((k, p), t) (by simp)
theorem flags_goes (h : Base K) (b : Bytes) : Goes K (K.flags φ b).1 [] [] := by
  rcases onList_cases h b _ with ⟨-, g⟩ | ⟨l, rest, r, -, perm, e, -⟩
  · exact g
  rw [← Keeper.flags] at e
  simp only [bind_ok, need_ok, must_ok] at e
  obtain ⟨n, hn, link, lk, -, -, -, fit, e⟩ := e
  obtain ⟨hn, -⟩ := pool_ok hn
  obtain ⟨s1, s2⟩ := h.here perm
  have two : K.s.g.τ.form ≠ .three := fun t => by
    have := h.links t K.pools[n]! (by rw [getElem!_pos K.pools n hn]; exact List.getElem_mem hn)
    exact absurd (this.symm.trans lk) (by simp)
  obtain ⟨first, e1, e⟩ : ∃ first : Listing × Bytes, (first.1.attempts = l.attempts ∧ first.1.done = l.done ∧ first.1.stage = l.stage ∧
      first.1.chain.places = l.chain.places) ∧ (K.flags φ b).1 = { K with lists := rest ++
        [{ (bodies φ K.s.g K.pools[n]! link first.1 (num b 17 1)).1 with last := .tested }] } := by
    split at e <;> simp only [bind_ok, pure_ok, Prod.mk.injEq] at e
    · obtain ⟨first, e1, e, -⟩ := e
      refine ⟨first, ?_, e.symm⟩
      simp only [openChain, bind_ok, pure_ok] at e1
      obtain ⟨-, -, rfl⟩ := e1; simp
    · obtain ⟨first, rfl, e, -⟩ := e
      exact ⟨_, by simp, e.symm⟩
  obtain ⟨a1, a2, a3, a4⟩ := e1
  rw [e]
  refine .same h rfl rfl rfl (sound_snoc s2 ⟨?_, fun k m => ?_, ?_, fun t => absurd t two, by simp⟩) fun y => ?_
  · show first.1.done + _ ≤ first.1.attempts.length; rw [a1, a2]; exact fit.2.2.1
  · have := s1.stage k (a3 ▸ m); show k < first.1.done + _; omega
  · refine walk_places φ _ _ _ _ _ _ _ _ (fun y m => ?_) fun u m => found_lt (List.fst_mem_of_mem_zipIdx m)
    have := s1.chain y (a4 ▸ m); show y.k < first.1.done + _; omega
  · have := count_perm Listing.ids perm y
    rw [ids_open fun t => two (s1.released t), ← a1] at this
    simp only [live_count, List.count_nil, List.flatMap_append, List.count_append, List.flatMap_cons, List.flatMap_nil, Listing.ids,
      reduceCtorEq, if_false, bodies] at this ⊢
    omega
theorem call_goes (h : Base K) (b : Bytes) : Goes K (K.call b).1 [] (K.spent φ (.call b)) ∧ K.called φ (.call b) ⊆ K.spent φ (.call b) := by
  simp only [Keeper.spent, Keeper.called, Keeper.calls]
  rcases onList_cases h b _ with ⟨e, g⟩ | ⟨l, rest, r, f, perm, e, ok⟩
  · rw [Keeper.call, e]; exact ⟨g, by simp⟩
  rw [← Keeper.call] at e ok
  rw [ok, if_pos rfl, f]
  simp only [bind_ok, need_ok, must_ok, pure_ok, Prod.mk.injEq] at e
  obtain ⟨n, -, -, -, y, fy, -, -, e, -⟩ := e
  obtain ⟨s1, s2⟩ := h.here perm
  have my := List.mem_of_find?_eq_some fy
  have ky : y.k = num b 16 1 := by simpa using List.find?_some fy
  have lt : num b 16 1 < l.attempts.length := ky ▸ (s1.chain y my).trans_le s1.done
  refine ⟨?_, by simpa using called_mem lt⟩
  rw [← e]
  refine .same h rfl rfl rfl s2 fun x => ?_
  have := count_perm Listing.ids perm x
  have := count_split l.attempts (num b 16 1 + 1) x
  rw [ids_open fun t => by rw [s1.three (s1.released t)] at my; simp at my] at *
  simp only [live_count, List.count_nil, List.map_append, List.count_append, Option.map_some, Option.elim_some] at *
  omega
end Refine.Ogive.Single
