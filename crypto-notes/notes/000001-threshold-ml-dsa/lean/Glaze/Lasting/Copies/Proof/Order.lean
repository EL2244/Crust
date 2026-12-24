import Glaze.Lasting.Copies.Proof.Sync

/-! # One move keeps both games in step -/

namespace Glaze.Lasting.Copies

variable {Mem File Coins : Type} {σ : Shape} {κ : Code Mem File Coins} {coins : Hist → ℕ → Coins} {s : State Mem File}
  {g : Ghost Mem} {π : Plain Mem File}

theorem below_first {h : Hist} {c : ℕ} {t : Task} {r : ℕ} (b : h.Below ⟨c, t, r, []⟩) : h = ⟨c, t, r, []⟩ :=
  b.eq_of_length (Nat.zero_le _)

theorem below_push {h H : Hist} {x : List ℕ} (b : h.Below (H.push x)) : h = H.push x ∨ h.Below H := by
  rcases List.suffix_cons_iff.1 b.2.2.2 with e | e
  · exact .inl (b.eq_of_length (by rw [e]))
  · exact .inr ⟨b.1, b.2.1, b.2.2.1, e⟩

theorem Sync.startPool (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) {t : Task} {r : ℕ} {m : Mem} (ht : t.pool ≠ none) :
    Sync σ κ coins ⟨{ s.log with count := s.log.count + 1, entries := ⟨s.log.count + 1, t, r, []⟩ :: s.log.entries }, s.files,
      s.procs ++ [⟨⟨s.log.count + 1, t, r, []⟩, 0, .ready false, m⟩]⟩
      (Function.update g (s.log.count + 1) (some (⟨s.log.count + 1, t, r, []⟩, m))) π := by
  refine ⟨S.store, S.file, S.marks, S.setups, fun n h => ⟨(S.named n h).1.trans (Nat.le_succ _), (S.named n h).2⟩, S.unnamed,
    fun c h => (S.noted c h).trans (Nat.le_succ _), fun c ρ e => ?_, fun c H m₀ e hn => ?_, fun c H m₀ e h b => ?_, fun p hp => ?_⟩
  · have ne : c ≠ s.log.count + 1 := fun h => by simp [h, S.fresh G] at e
    refine (S.runs c ρ e).frame (Function.update_of_ne ne ..) (.inl rfl) (fun _ _ _ _ => id) (Nat.le_succ _) (fun _ _ => id)
      (fun H m₀ n eg h m => h ((List.mem_cons.1 m).resolve_left ?_)) fun _ _ h => ⟨h, Finset.Subset.refl _⟩
    rintro rfl
    exact ne (G.bound _ _ _ eg).1.symm
  · by_cases h : c = s.log.count + 1
    · subst h
      obtain ⟨rfl, -⟩ : _ = H ∧ m = m₀ := by simpa using e
      exact absurd hn ht
    · exact S.begun c H m₀ (by rwa [Function.update_of_ne h] at e) hn
  · by_cases h' : c = s.log.count + 1
    · subst h'
      obtain ⟨rfl, -⟩ : _ = H ∧ m = m₀ := by simpa using e
      exact .inl (below_first b)
    · exact S.prior c H m₀ (by rwa [Function.update_of_ne h'] at e) h b
  · rcases List.mem_append.1 hp with hp | hp
    · exact S.procs p hp
    · obtain rfl := List.mem_singleton.1 hp
      simp

theorem Sync.startSetup (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) {t : Task} {r : ℕ} (ht : t.pool = none)
    (cap : s.log.setups < σ.cap) (hn : s.log.name = none) :
    Sync σ κ coins ⟨{ s.log with
        count := s.log.count + 1
        entries := ⟨s.log.count + 1, t, r, []⟩ :: s.log.entries
        setups := s.log.setups + 1
        note := some (s.log.count + 1) }, s.files,
      s.procs ++ [⟨⟨s.log.count + 1, t, r, []⟩, 0, .ready false, κ.load s.log.setups t none⟩]⟩
      (Function.update g (s.log.count + 1) (some (⟨s.log.count + 1, t, r, []⟩, κ.load s.log.setups t none)))
      ([Ask.start (s.log.count + 1) t, .step (0, ⟨s.log.count + 1, t, r, []⟩)].foldl (Plain.move σ κ coins) π) := by
  have hs : π.store = none := by simpa [hn] using S.store
  have st : π.move σ κ coins (.start (s.log.count + 1) t) = { π with
      setups := π.setups + 1
      runs := Function.update (endAll false π.runs) (s.log.count + 1) (some ⟨t, [], [], some (κ.load s.log.setups t none)⟩) } := by
    simp [Plain.move, S.fresh G, ht, hs, S.setups, cap]
  have k : σ.place ⟨s.log.count + 1, t, r, []⟩ 0 = .free := by simp [Shape.place_zero, ht]
  obtain ⟨ρ', e', P, N, l⟩ := step_run (σ := σ) (κ := κ) (coins := coins) (H := ⟨s.log.count + 1, t, r, []⟩)
    (m₀ := κ.load s.log.setups t none) (π := π.move σ κ coins (.start (s.log.count + 1) t))
    (ρ := ⟨t, [], [], some (κ.load s.log.setups t none)⟩) (by simp [st]) ⟨rfl, by simp, by simp, by simp⟩
    ⟨fun _ => rfl, fun h => absurd .zero h⟩ .zero (y := (0, ⟨s.log.count + 1, t, r, []⟩)) rfl (by simp [k]) (by simp [k])
  simp only [List.length_nil, k, reduceCtorEq, if_false] at e' l
  rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, e', st]
  refine S.update (c := s.log.count + 1) (ρ' := ρ') (runs := endAll false π.runs) (by simp) (endAll_shown _ _)
    (by simp [shown_none (S.fresh G)]) (fun _ h => Function.update_of_ne h ..) (fun c ρ h => by simp [endAll, h])
    S.store S.file S.marks (by simp [S.setups]) (by simp [hn]) S.unnamed (by simp)
    ⟨_, _, Function.update_self .., P, fun h => ?_, fun _ => N, by omega, by simp [ht]⟩ (fun c ρ ne e => ?_)
    (fun H m e h b => ?_) (mem_concat_or (by simp))
  · simp [l, Hist.calls, callsOf] at h
  · obtain ⟨ρ₀, e₀, hρ⟩ := endAll_some e
    have dead : ∀ H m₀, g c = some (H, m₀) → ¬ Live { s.log with
        count := s.log.count + 1
        entries := ⟨s.log.count + 1, t, r, []⟩ :: s.log.entries
        setups := s.log.setups + 1
        note := some (s.log.count + 1) } H := fun H m₀ eg h => by
      have := G.bound _ _ _ eg
      unfold Live at h
      cases hp : H.task.pool <;> simp [hp, hn] at h
      omega
    refine (S.runs c ρ₀ e₀).frame (Function.update_of_ne ne ..) (hρ.imp And.right fun h => ⟨h.2, fun H m₀ eg _ => dead H m₀ eg⟩)
      (fun H m₀ eg _ h => absurd h (dead H m₀ eg)) (Nat.le_succ _) (fun n h _ => by simp; omega)
      (fun H m₀ n eg h m => h ((List.mem_cons.1 m).resolve_left ?_)) fun _ _ h => ⟨h, Finset.Subset.refl _⟩
    rintro rfl
    exact ne (G.bound _ _ _ eg).1.symm
  · obtain ⟨rfl, -⟩ : _ = H ∧ κ.load s.log.setups t none = m := by simpa using e
    exact .inl (below_first b)

theorem Sync.take (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) {i : ℕ} {x : List ℕ} {p : Proc Mem} (hp : s.procs[i]? = some p)
    (e : p.phase = .ready false) (hl : p.place = p.h.calls.length) (hm : p.h ∈ s.log.entries) :
    Sync σ κ coins ⟨{ s.log with entries := p.h.push x :: s.log.entries.filter (·.count ≠ p.h.count) }, s.files,
      s.procs.set i { p with h := p.h.push x }⟩ (Function.update g p.h.count ((g p.h.count).map fun y => (p.h.push x, y.2)))
      ((frees σ (p.h.push x) ((p.h.push x).calls.drop p.place) p.place).foldl (Plain.move σ κ coins) π) := by
  obtain ⟨m, eg⟩ := G.entry _ hm
  have b := p.h.below_push x
  have le := (S.procs p (List.mem_of_getElem? hp) (by simp [e])).1
  have pos := p.h.calls_pos
  cases hr : π.runs p.h.count with
  | none => simp [shown_none hr] at le; omega
  | some ρ =>
    obtain ⟨H', m', eg', P, -, N, one, pool⟩ := S.runs _ _ hr
    obtain ⟨rfl, rfl⟩ : p.h = H' ∧ m = m' := by simpa [eg] using eg'
    rw [shown_some hr] at le
    have eq : p.place = ρ.shown.length := le_antisymm le (hl ▸ P.le)
    have : ∃ ρ', (frees σ (p.h.push x) ((p.h.push x).calls.drop p.place) p.place).foldl (Plain.move σ κ coins) π =
        { π with runs := Function.update π.runs p.h.count (some ρ') } ∧ Past σ κ coins (p.h.push x) m ρ' ∧
        (Live s.log p.h → Now σ κ coins (p.h.push x) m ρ') ∧ Eager σ κ coins (p.h.push x) m ρ' ∧ ρ.shown.length ≤ ρ'.shown.length ∧
        ∀ j, ρ.shown.length ≤ j → j < ρ'.shown.length → σ.place (p.h.push x) j = .free := by
      cases ht : p.h.task.pool with
      | some y =>
        have live : Live s.log p.h := by simpa [Live, ht] using (pool y.1 y.2 ht).2.2.1 hm
        obtain ⟨ρ', e', P', N', r⟩ := frees_run (H := p.h.push x) _ π ρ rfl hr (P.push b) ((N live).push P b)
        exact ⟨ρ', eq ▸ e', P', fun _ => N', r⟩
      | none =>
        have nf : ρ.shown.length < (p.h.push x).calls.length → σ.place (p.h.push x) ρ.shown.length ≠ .free := fun h k => by
          have := (Shape.place_setup (h := p.h.push x) ht).2 k h
          omega
        refine ⟨ρ, ?_, P.push b, fun live => (N live).push P b, fun h _ => nf h, le_rfl, by omega⟩
        rw [Plain.runs_self hr, eq]
        cases hd : (p.h.push x).calls.drop ρ.shown.length with
        | nil => rfl
        | cons y ys => rw [frees, if_neg (nf (List.getElem?_eq_some_iff.1 (drop_cons hd).1).1), List.foldl_nil]
    obtain ⟨ρ', e', P', N', E', le', fr⟩ := this
    rw [e']
    refine S.update (c := p.h.count) (ρ' := ρ') (runs := π.runs) rfl (fun _ => rfl) (by rwa [shown_some hr])
      (fun _ h => Function.update_of_ne h ..) (fun _ ρ h => ⟨ρ, h⟩) S.store S.file S.marks S.setups S.named S.unnamed S.noted
      ⟨p.h.push x, m, by simp [eg], P', E', N', by omega, fun n S' hn => ?_⟩ (fun c ρ ne e => ?_) (fun H m₀ e h b' => ?_)
      (mem_set_or fun _ => ⟨rfl, by dsimp only; omega, by simp [e]⟩)
    · obtain ⟨a1, a2, a3, a4⟩ := pool n S' hn
      refine ⟨a1, a2, fun _ => a3 hm, fun h j hj k => ?_⟩
      by_cases hj' : j < ρ.shown.length
      · rw [b.outAt m (by omega)]
        exact a4 h j hj' ((b.place σ (by omega)).symm.trans k)
      · simp [fr j (by omega) hj] at k
    · refine (S.runs c ρ e).frame (Function.update_of_ne ne ..) (.inl rfl) (fun _ _ _ _ => id) le_rfl (fun _ _ => id)
        (fun H m₀ n eg h m => h (List.mem_filter.1 ((List.mem_cons.1 m).resolve_left ?_)).1) fun _ _ h => ⟨h, Finset.Subset.refl _⟩
      rintro rfl
      exact ne (G.bound _ _ _ eg).1.symm
    · obtain ⟨rfl, -⟩ : p.h.push x = H ∧ m = m₀ := by simpa [eg] using e
      exact (below_push b').imp_right fun h => by have := h.length_le; omega

theorem Sync.name (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) {i : ℕ} {p : Proc Mem} (hp : s.procs[i]? = some p)
    (e : p.phase = .filed) (note : s.log.note = some p.h.count) (hn : s.log.name = none) :
    Sync σ κ coins { s.put i { p with phase := .ended } with log := { s.log with name := some p.h.count, note := none } } g
      ((deliver σ π.shown p.h p.place).foldl (Plain.move σ κ coins) π) := by
  have hm := List.mem_of_getElem? hp
  have fits := (G.procs p hm).fits
  simp only [Fits, e] at fits
  obtain ⟨hl, k, hf⟩ := fits
  have ht : p.h.task.pool = none := by
    by_contra h
    exact Shape.place_pool (Option.isSome_iff_ne_none.2 h) k
  have le := (S.procs p hm (by simp [e])).1
  obtain ⟨H, m₀, eg, bl, -⟩ := G.procs p hm
  obtain ⟨ρ, hr⟩ := S.begun _ _ _ eg (bl.2.1 ▸ ht)
  obtain ⟨H', m', eg', P, E, N, one, -⟩ := S.runs _ _ hr
  obtain ⟨rfl, rfl⟩ : H = H' ∧ m₀ = m' := by simpa [eg] using eg'
  have eq : p.place = (π.shown p.h.count).length := by
    refine le_antisymm le (not_lt.1 fun lt => ?_)
    rw [shown_some hr] at lt
    exact (P.shown _ lt).2 ((bl.place σ hl).trans k)
  obtain ⟨m', eg'', a2, al⟩ := S.last G hm (by simp [e]) hl eq
  obtain ⟨rfl, rfl⟩ : H = p.h ∧ m₀ = m' := by simpa [eg] using eg''
  obtain ⟨y, ys, ed⟩ := List.exists_cons_of_ne_nil (l := p.h.calls.drop p.place) (by simpa using hl)
  have hs : π.store = none := by simpa [hn] using S.store
  simp only [deliver, ed, ← eq, if_true]
  rw [shown_some hr] at eq
  rw [if_neg (by omega), List.nil_append]
  rw [eq] at ed k al a2 ⊢
  rw [store_run hr P (N (by simpa [Live, ht] using note)) al ed k hs]
  refine S.update (c := p.h.count) (ρ' := { ρ with mem := none }) (runs := π.runs) rfl (fun _ => rfl) (by rw [shown_some hr])
    (fun _ _ => rfl) (fun _ ρ h => ⟨ρ, h⟩) rfl (fun n f h => ?_) (S.unnamed hn).symm S.setups
    (fun n h => ⟨by obtain rfl : p.h.count = n := by simpa using h
                    exact S.noted _ note, rfl⟩) (by simp) (by simp)
    ⟨p.h, m₀, eg, P.ended, E, by simp [Live, ht], one, by simp [ht]⟩ (fun c ρ ne e => ?_)
    (fun H m e h b => (S.prior _ H m e h b).imp_right fun l => by rwa [shown_some hr] at l) (mem_set_or fun h => absurd rfl h)
  · obtain ⟨rfl, rfl⟩ : p.h.count = n ∧ κ.file (memAt κ coins p.h m₀ ρ.shown.length) = f := by simpa using h
    rw [← a2]
    exact hf
  · refine (S.runs c ρ e).frame rfl (.inl rfl) (fun H m eg h live => ?_) le_rfl (by simp) (fun H m n eg h hm => ?_) fun n h h' => ?_
    · unfold Live at live
      cases hp : H.task.pool with
      | none => simp [hp] at live
      | some y => exact absurd (note.trans (by simpa [hp] using live)) (h y.1 y.2 hp)
    · simp [h hm] at hn
    · exact absurd (note.trans h') h

theorem Sync.drop (S : Sync σ κ coins s g π) :
    Sync σ κ coins { s with log := { s.log with name := none, marks := ∅, version := s.log.version + 1, entries := [] } } g
      ([Ask.drop].foldl (Plain.move σ κ coins) π) := by
  have hs : ∀ c, ([Ask.drop].foldl (Plain.move σ κ coins) π).shown c = π.shown c := endAll_shown _ _
  refine ⟨rfl, by simp [Plain.move], rfl, S.setups, by simp, by simp, S.noted, fun c ρ e => ?_, fun c H m₀ e ht => ?_,
    fun c H m₀ e h b => hs c ▸ S.prior c H m₀ e h b, fun p hp => hs _ ▸ S.procs p hp⟩
  · obtain ⟨ρ₀, e₀, hρ⟩ := endAll_some e
    refine (S.runs c ρ₀ e₀).frame rfl (hρ.imp And.right fun h => ⟨h.2, fun H m₀ _ ht live => ?_⟩) (fun H m₀ _ _ live => ?_) le_rfl
      (fun _ _ => id) (by simp) (by simp)
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (ht ▸ h.1)
      simp [Live, hy] at live
    · unfold Live at live ⊢
      cases hp : H.task.pool <;> simp_all
  · obtain ⟨ρ, hρ⟩ := S.begun c H m₀ e ht
    simp [Plain.move, endAll, hρ]

/-- One move keeps the invariant, and the plain game has shown the result of each call that the move reads. -/
theorem Sync.step {s' : State Mem File} {ev : Event} {as : List Ask} {g' : Ghost Mem} (S : Sync σ κ coins s g π)
    (G : Good σ κ coins s g) (D : Does σ (κ.local coins) π.shown s g s' ev as g') :
    Sync σ κ coins s' g' (as.foldl (Plain.move σ κ coins) π) := by
  have low : ∀ {i : ℕ} {p : Proc Mem}, s.procs[i]? = some p → p.phase ≠ .ended → p.place ≤ (π.shown p.h.count).length :=
    fun hp he => (S.procs _ (List.mem_of_getElem? hp) he).1
  cases D with
  | nothing => exact S
  | startPool t r n S' f ht hf => exact S.startPool G (by simp [ht])
  | startSetup t r ht cap hn => exact S.startSetup G ht cap hn
  | take i x p hp e hl hm => exact S.take G hp e hl hm
  | ends i p hp => exact S.same rfl (fun _ => id) (fun _ _ => id) (mem_set_or fun h => absurd rfl h)
  | finish i p hp e =>
    refine S.same rfl (fun _ => id) (fun _ _ => id) (mem_set_or fun _ => ⟨S.delivered G (List.mem_of_getElem? hp) e, ?_⟩)
    dsimp only
    split_ifs <;> simp
  | clear i p b hp e hl k a =>
    cases b with
    | false => refine (S.pass G hp (by simp [e]) hl a (.inl k) (v := s.log.version) ?_ ?_ ?_).1 <;> simp [k]
    | true =>
      have := (G.procs p (List.mem_of_getElem? hp)).fits
      simp [Fits, e, k] at this
  | read i p b hp e hl k a =>
    exact S.same rfl (fun _ => id) (fun _ _ => id) (mem_set_or fun _ => ⟨low (p := p) hp (by simp [e]), by simp⟩)
  | file i p b hp e hl k =>
    refine S.same rfl (fun _ => id) (fun n f hf => ?_) (mem_set_or fun _ => ⟨low (p := p) hp (by simp [e]), by simp⟩)
    by_cases h : n = p.h.count
    · subst h
      rw [G.file_same (List.mem_of_getElem? hp) (by simp [e]) hl k hf]
      exact Function.update_self ..
    · exact (Function.update_of_ne h ..).trans hf
  | write i p hp e hm =>
    have := (G.procs p (List.mem_of_getElem? hp)).fits
    simp only [Fits, e] at this
    obtain ⟨hl, k, n, S', ht, hn, hd⟩ := this
    refine (S.pass G hp (by simp [e]) hl ((admits_pool ht).2 ⟨hn, hd⟩) (.inr k) (v := s.log.version + 1) ?_ ?_ ?_).1 <;> simp [k]
  | again i p a b c hp e => exact S.same rfl (fun _ => id) (fun _ _ => id) (mem_set_or fun _ => ⟨low (p := p) hp (by simp [e]), by simp⟩)
  | name i p hp e note hn => exact S.name G hp e note hn
  | copy p hp => exact S.same rfl (fun _ => id) (fun _ _ => id) (mem_concat_or (S.procs p hp))
  | resume h n S' ht hm a => exact S.same rfl (fun _ => id) (fun _ _ => id) (mem_concat_or (by simp))
  | close c => exact S.same rfl (fun _ m => (List.mem_filter.1 m).1) (fun _ _ => id) fun _ => .inl
  | drop => exact S.drop

theorem Sync.first (dealt : Option File) :
    Sync σ κ coins (.first dealt) (fun _ => none) ⟨dealt.map fun f => (0, f), ∅, 0, fun _ => none⟩ := by
  refine ⟨by cases dealt <;> rfl, fun n f h => ?_, rfl, rfl, fun n h => ?_, fun _ => rfl, by simp [State.first], by simp, by simp,
    by simp, by simp [State.first]⟩
  · cases dealt <;> simp_all [State.first]
  · cases dealt <;> simp_all [State.first]

end Glaze.Lasting.Copies
