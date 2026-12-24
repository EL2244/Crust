import Glaze.Lasting.Copies.Proof.Does

/-! # One chain for each count -/

namespace Glaze.Lasting.Copies

variable {Mem File Coins : Type}

/-- What the phase of a process says about its next call. -/
def Fits (σ : Shape) (κ : Code Mem File Coins) (files : ℕ → Option File) (p : Proc Mem) : Prop :=
  match p.phase with
  | .ready again => again = true → p.place < p.h.calls.length ∧ σ.place p.h p.place = .digits
  | .read nm mk _ => p.place < p.h.calls.length ∧ σ.place p.h p.place = .digits ∧
      ∃ n S, p.h.task.pool = some (n, S) ∧ nm = some n ∧ Disjoint S mk
  | .filed => p.place < p.h.calls.length ∧ σ.place p.h p.place = .store ∧ files p.h.count = some (κ.file p.mem)
  | .cleared => p.place < p.h.calls.length ∧ σ.place p.h p.place ≠ .store
  | .ended => True

/-- A process lies on the chain of its count. -/
def Held (σ : Shape) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins) (files : ℕ → Option File) (g : Ghost Mem)
    (p : Proc Mem) : Prop :=
  ∃ H m₀, g p.h.count = some (H, m₀) ∧ p.h.Below H ∧ p.place ≤ p.h.calls.length ∧ p.mem = memAt κ coins p.h m₀ p.place ∧
    (p.phase ≠ .ended → Alive κ coins σ p.h m₀ p.place) ∧ Fits σ κ files p

/-- The invariant of game L. -/
structure Good (σ : Shape) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins) (s : State Mem File) (g : Ghost Mem) : Prop where
  bound : ∀ c H m₀, g c = some (H, m₀) → H.count = c ∧ 1 ≤ c ∧ c ≤ s.log.count
  pool : ∀ c H m₀ n S, g c = some (H, m₀) → H.task.pool = some (n, S) → ∃ f, s.files n = some f ∧ m₀ = κ.load c H.task (some f)
  entry : ∀ h ∈ s.log.entries, ∃ m₀, g h.count = some (h, m₀)
  files : ∀ c f, s.files c = some f → c = 0 ∨ ∃ H m₀ i, g c = some (H, m₀) ∧ i < H.calls.length ∧ σ.place H i = .store ∧
    Alive κ coins σ H m₀ i ∧ f = κ.file (memAt κ coins H m₀ i)
  procs : ∀ p ∈ s.procs, Held σ κ coins s.files g p

/-- The record of counts only grows. -/
def Ghost.Le (g g' : Ghost Mem) : Prop := ∀ c H m₀, g c = some (H, m₀) → ∃ H', g' c = some (H', m₀) ∧ H.Below H'

theorem Ghost.Le.refl (g : Ghost Mem) : g.Le g := fun _ H _ e => ⟨H, e, .refl _⟩

theorem Ghost.Le.trans {a b c : Ghost Mem} (h : a.Le b) (h' : b.Le c) : a.Le c := fun n H m e => by
  obtain ⟨H', e', l⟩ := h n H m e
  obtain ⟨H'', e'', l'⟩ := h' n H' m e'
  exact ⟨H'', e'', l.trans l'⟩

variable {σ : Shape} {κ : Code Mem File Coins} {coins : Hist → ℕ → Coins} {s : State Mem File} {g : Ghost Mem}

theorem Held.mono {files files' : ℕ → Option File} {g' : Ghost Mem} {p : Proc Mem} (h : Held σ κ coins files g p) (l : g.Le g')
    (hf : ∀ n f, files n = some f → files' n = some f) : Held σ κ coins files' g' p := by
  obtain ⟨H, m₀, e, b, a1, a2, a3, a4⟩ := h
  obtain ⟨H', e', b'⟩ := l _ _ _ e
  refine ⟨H', m₀, e', b.trans b', a1, a2, a3, ?_⟩
  unfold Fits at a4 ⊢
  split <;> simp_all

theorem Good.fresh (G : Good σ κ coins s g) : g (s.log.count + 1) = none := by
  cases e : g (s.log.count + 1) with
  | none => rfl
  | some y => have := G.bound _ y.1 y.2 e; omega

theorem Good.le_start (G : Good σ κ coins s g) (y : Option (Hist × Mem)) : g.Le (Function.update g (s.log.count + 1) y) :=
  fun c H m₀ e => ⟨H, by rw [Function.update_of_ne (by have := G.bound _ _ _ e; omega), e], .refl _⟩

theorem Good.le_take (G : Good σ κ coins s g) {h : Hist} (hm : h ∈ s.log.entries) (x : List ℕ) :
    g.Le (Function.update g h.count ((g h.count).map fun y => (h.push x, y.2))) := fun c H m₀ e => by
  by_cases hc : c = h.count
  · subst hc
    obtain ⟨m, e'⟩ := G.entry h hm
    obtain ⟨rfl, rfl⟩ : H = h ∧ m₀ = m := by simpa [e] using e'
    exact ⟨H.push x, by simp [e], H.below_push x⟩
  · exact ⟨H, by rw [Function.update_of_ne hc, e], .refl _⟩

theorem Good.same (G : Good σ κ coins s g) {s' : State Mem File} (hc : s'.log.count = s.log.count)
    (he : s'.log.entries ⊆ s.log.entries) (hf : s'.files = s.files)
    (hp : ∀ q ∈ s'.procs, q ∈ s.procs ∨ Held σ κ coins s.files g q) : Good σ κ coins s' g :=
  ⟨hc ▸ G.bound, hf ▸ G.pool, fun h m => G.entry h (he m), hf ▸ G.files,
    fun q m => hf ▸ (hp q m).elim (G.procs q) id⟩

theorem mem_set_or {α : Type} {P : α → Prop} {l : List α} {i : ℕ} {q : α} (h : P q) : ∀ x ∈ l.set i q, x ∈ l ∨ P x :=
  fun x m => (List.mem_or_eq_of_mem_set m).imp_right fun e : x = q => e ▸ h

theorem mem_concat_or {α : Type} {P : α → Prop} {l : List α} {q : α} (h : P q) : ∀ x ∈ l ++ [q], x ∈ l ∨ P x :=
  fun x m => (List.mem_append.1 m).imp_right fun e => (List.mem_singleton.1 e : x = q) ▸ h

/-- A second write of a store file writes the same. -/
theorem Good.file_same (G : Good σ κ coins s g) {p : Proc Mem} (hp : p ∈ s.procs) (he : p.phase ≠ .ended)
    (hl : p.place < p.h.calls.length) (k : σ.place p.h p.place = .store) {f : File} (hf : s.files p.h.count = some f) :
    f = κ.file p.mem := by
  obtain ⟨H, m₀, e, b, -, a2, a3, -⟩ := G.procs p hp
  rcases G.files _ _ hf with h0 | ⟨H', m', i, e', hi, k', al, rfl⟩
  · have := G.bound _ _ _ e; omega
  · obtain ⟨rfl, rfl⟩ : H = H' ∧ m₀ = m' := by simpa [e] using e'
    have al' := (b.alive m₀ hl.le).2 (a3 he)
    have k'' := (b.place σ hl).trans k
    obtain rfl : i = p.place := by
      rcases lt_trichotomy i p.place with h | h | h
      · exact absurd k' (al' i h).2
      · exact h
      · exact absurd k'' (al _ h).2
    rw [a2, b.memAt m₀ hl.le]

theorem Good.start (G : Good σ κ coins s g) {s' : State Mem File} {t : Task} {r : ℕ} {m : Mem}
    (hc : s'.log.count = s.log.count + 1) (he : s'.log.entries = ⟨s.log.count + 1, t, r, []⟩ :: s.log.entries)
    (hf : s'.files = s.files) (hp : s'.procs = s.procs ++ [⟨⟨s.log.count + 1, t, r, []⟩, 0, .ready false, m⟩])
    (hm : ∀ n S, t.pool = some (n, S) → ∃ f, s.files n = some f ∧ m = κ.load (s.log.count + 1) t (some f)) :
    Good σ κ coins s' (Function.update g (s.log.count + 1) (some (⟨s.log.count + 1, t, r, []⟩, m))) := by
  have old : ∀ c y, g c = some y → Function.update g (s.log.count + 1) (some (⟨s.log.count + 1, t, r, []⟩, m)) c = some y :=
    fun c y e => by rw [Function.update_of_ne (by have := G.bound _ y.1 y.2 e; omega), e]
  refine ⟨fun c H m₀ e => ?_, fun c H m₀ n S e hn => ?_, fun h hh => ?_, fun c f e => ?_, fun p m => ?_⟩
  · by_cases h : c = s.log.count + 1
    · subst h
      obtain ⟨rfl, -⟩ : _ = H ∧ m = m₀ := by simpa using e
      simp [hc]
    · have := G.bound c H m₀ (by rwa [Function.update_of_ne h] at e); omega
  · rw [hf]
    by_cases h : c = s.log.count + 1
    · subst h
      obtain ⟨rfl, rfl⟩ : _ = H ∧ m = m₀ := by simpa using e
      exact hm n S hn
    · exact G.pool c H m₀ n S (by rwa [Function.update_of_ne h] at e) hn
  · rw [he] at hh
    rcases List.mem_cons.1 hh with rfl | hh
    · exact ⟨m, by simp⟩
    · exact (G.entry h hh).imp fun _ e => old _ _ e
  · rw [hf] at e
    exact (G.files c f e).imp_right fun ⟨H, m₀, i, e, r⟩ => ⟨H, m₀, i, old _ _ e, r⟩
  · rw [hf]
    rw [hp] at m
    rcases List.mem_append.1 m with m | m
    · exact (G.procs p m).mono (G.le_start _) fun _ _ => id
    · obtain rfl := List.mem_singleton.1 m
      exact ⟨_, _, Function.update_self .., .refl _, Nat.zero_le _, rfl, fun _ => .zero, by simp [Fits]⟩

theorem Good.take (G : Good σ κ coins s g) {i : ℕ} {x : List ℕ} {p : Proc Mem} (hp : s.procs[i]? = some p)
    (e : p.phase = .ready false) (hm : p.h ∈ s.log.entries) :
    Good σ κ coins ⟨{ s.log with entries := p.h.push x :: s.log.entries.filter (·.count ≠ p.h.count) }, s.files,
      s.procs.set i { p with h := p.h.push x }⟩
      (Function.update g p.h.count ((g p.h.count).map fun y => (p.h.push x, y.2))) := by
  obtain ⟨m, eg⟩ := G.entry _ hm
  have new : Function.update g p.h.count ((g p.h.count).map fun y => (p.h.push x, y.2)) p.h.count = some (p.h.push x, m) := by
    simp [eg]
  have b := p.h.below_push x
  refine ⟨fun c H m₀ e => ?_, fun c H m₀ n S e hn => ?_, fun h hh => ?_, fun c f e => ?_, fun q hq => ?_⟩
  · by_cases h : c = p.h.count
    · subst h
      obtain ⟨rfl, -⟩ : p.h.push x = H ∧ m = m₀ := by simpa [eg] using e
      exact G.bound _ p.h _ eg
    · exact G.bound c H m₀ (by rwa [Function.update_of_ne h] at e)
  · by_cases h : c = p.h.count
    · subst h
      obtain ⟨rfl, rfl⟩ : p.h.push x = H ∧ m = m₀ := by simpa [eg] using e
      exact G.pool _ p.h _ n S eg hn
    · exact G.pool c H m₀ n S (by rwa [Function.update_of_ne h] at e) hn
  · rcases List.mem_cons.1 hh with rfl | hh
    · exact ⟨m, new⟩
    · obtain ⟨hh, hc⟩ := List.mem_filter.1 hh
      exact (G.entry h hh).imp fun _ e => by rw [Function.update_of_ne (by simpa using hc), e]
  · refine (G.files c f e).imp_right fun ⟨H, m₀, j, e, hj, k, al, ef⟩ => ?_
    obtain ⟨H', e', b'⟩ := G.le_take hm x _ _ _ e
    exact ⟨H', m₀, j, e', hj.trans_le b'.length_le, (b'.place σ hj).trans k, (b'.alive m₀ hj.le).2 al, by rw [b'.memAt m₀ hj.le, ef]⟩
  · rcases List.mem_or_eq_of_mem_set hq with hq | rfl
    · exact (G.procs q hq).mono (G.le_take hm x) fun _ _ => id
    · obtain ⟨H, m₀, e', -, a1, a2, a3, -⟩ := G.procs p (List.mem_of_getElem? hp)
      obtain ⟨rfl, rfl⟩ : H = p.h ∧ m₀ = m := by simpa [e'] using eg
      exact ⟨_, m₀, new, .refl _, a1.trans b.length_le, a2.trans (b.memAt m₀ a1).symm,
        fun h => (b.alive m₀ a1).2 (a3 h), by simp [Fits, e]⟩

theorem Held.phase {files : ℕ → Option File} {p : Proc Mem} (h : Held σ κ coins files g p) (he : p.phase ≠ .ended) {φ : Phase}
    (hf : Fits σ κ files { p with phase := φ }) : Held σ κ coins files g { p with phase := φ } := by
  obtain ⟨H, m₀, e, b, a1, a2, a3, -⟩ := h
  exact ⟨H, m₀, e, b, a1, a2, fun _ => a3 he, hf⟩

theorem Held.ended {files : ℕ → Option File} {p : Proc Mem} (h : Held σ κ coins files g p) :
    Held σ κ coins files g { p with phase := .ended } := by
  obtain ⟨H, m₀, e, b, a1, a2, -, -⟩ := h
  exact ⟨H, m₀, e, b, a1, a2, fun h => absurd rfl h, trivial⟩

theorem Held.fits {files : ℕ → Option File} {p : Proc Mem} (h : Held σ κ coins files g p) : Fits σ κ files p := by
  obtain ⟨_, _, -, -, -, -, -, h⟩ := h
  exact h

/-- A call that shows its result lies inside the requests and is not the last step of a set-up. -/
theorem Held.shows {files : ℕ → Option File} {p : Proc Mem} (h : Held σ κ coins files g p)
    (e : p.phase = .cleared ∨ ∃ b, p.phase = .ready b ∧ p.place < p.h.calls.length ∧ σ.place p.h p.place = .free) :
    p.phase ≠ .ended ∧ p.place < p.h.calls.length ∧ σ.place p.h p.place ≠ .store := by
  have := h.fits
  rcases e with e | ⟨b, e, hl, k⟩
  · simp only [Fits, e] at this
    exact ⟨by simp [e], this⟩
  · exact ⟨by simp [e], hl, by simp [k]⟩

theorem admits_pool {l : Log} {h : Hist} {n : ℕ} {S : Finset ℕ} (e : h.task.pool = some (n, S)) :
    l.admits rules h = true ↔ l.name = some n ∧ Disjoint S l.marks := by simp [Log.admits, e]

theorem admits_setup {l : Log} {h : Hist} (e : h.task.pool = none) : l.admits rules h = true ↔ l.note = some h.count := by
  simp [Log.admits, e]

theorem Good.step {shown : ℕ → List Shown} {s' : State Mem File} {ev : Event} {as : List Ask} {g' : Ghost Mem}
    (G : Good σ κ coins s g) (D : Does σ (κ.local coins) shown s g s' ev as g') : Good σ κ coins s' g' := by
  have held : ∀ {i p}, s.procs[i]? = some p → Held σ κ coins s.files g p := fun hp => G.procs _ (List.mem_of_getElem? hp)
  cases D with
  | nothing => exact G
  | startPool t r n S f ht hf =>
    refine G.start rfl rfl rfl rfl fun n' S' e => ⟨f, ?_, rfl⟩
    obtain ⟨rfl, -⟩ : n = n' ∧ S = S' := by simpa [ht] using e
    exact hf
  | startSetup t r ht _ _ => exact G.start rfl rfl rfl rfl fun n' S' e => by simp [ht] at e
  | take i x p hp e _ hm => exact G.take hp e hm
  | ends i p hp => exact G.same rfl (fun _ => id) rfl (mem_set_or (held hp).ended)
  | finish i p hp e =>
    refine G.same rfl (fun _ => id) rfl (mem_set_or ?_)
    obtain ⟨he, hl, k⟩ := (held hp).shows e
    obtain ⟨H, m₀, eg, b, -, a2, a3, -⟩ := held hp
    rw [answer_eq a2]
    refine ⟨H, m₀, eg, b, hl, rfl, fun h => (a3 he).succ ?_ k, ?_⟩
    · by_contra hg
      simp [hg] at h
    · unfold Fits
      dsimp only
      split_ifs <;> simp
  | clear i p b hp e hl k _ =>
    exact G.same rfl (fun _ => id) rfl (mem_set_or ((held hp).phase (by simp [e]) ⟨hl, by simp [k]⟩))
  | read i p b hp e hl k ok =>
    refine G.same rfl (fun _ => id) rfl (mem_set_or ((held hp).phase (by simp [e]) ⟨hl, k, ?_⟩))
    cases ht : p.h.task.pool with
    | none => exact absurd k (Shape.place_setup ht).1
    | some y => exact ⟨y.1, y.2, rfl, (admits_pool ht).1 ok⟩
  | file i p b hp e hl k =>
    have mono : ∀ n f, s.files n = some f → Function.update s.files p.h.count (some (κ.file p.mem)) n = some f := fun n f hf => by
      by_cases h : n = p.h.count
      · subst h
        rw [G.file_same (List.mem_of_getElem? hp) (by simp [e]) hl k hf, Function.update_self]
      · rw [Function.update_of_ne h, hf]
    refine ⟨G.bound, fun c H m₀ n S eg hn => (G.pool c H m₀ n S eg hn).imp fun f h => ⟨mono _ _ h.1, h.2⟩, G.entry,
      fun c f hf => ?_, fun q hq => ?_⟩
    · by_cases h : c = p.h.count
      · subst h
        obtain ⟨H, m₀, eg, bl, -, a2, a3, -⟩ := held hp
        refine .inr ⟨H, m₀, p.place, eg, hl.trans_le bl.length_le, (bl.place σ hl).trans k,
          (bl.alive m₀ hl.le).2 (a3 (by simp [e])), ?_⟩
        rw [bl.memAt m₀ hl.le, ← a2]
        simpa [Code.local] using hf.symm
      · exact G.files c f (by simpa [h] using hf)
    · rcases List.mem_or_eq_of_mem_set hq with hq | rfl
      · exact (G.procs q hq).mono (.refl _) mono
      · exact ((held hp).mono (.refl _) mono).phase (by simp [e]) ⟨hl, k, Function.update_self ..⟩
  | write i p hp e _ =>
    have := (held hp).fits
    simp only [Fits, e] at this
    exact G.same rfl (fun _ => id) rfl (mem_set_or ((held hp).phase (by simp [e]) ⟨this.1, by simp [this.2.1]⟩))
  | again i p a b c hp e =>
    have := (held hp).fits
    simp only [Fits, e] at this
    exact G.same rfl (fun _ => id) rfl (mem_set_or ((held hp).phase (by simp [e]) fun _ => ⟨this.1, this.2.1⟩))
  | name i p hp _ _ _ => exact G.same rfl (fun _ => id) rfl (mem_set_or (held hp).ended)
  | copy p hp => exact G.same rfl (fun _ => id) rfl (mem_concat_or (G.procs p hp))
  | resume h n S ht hm _ =>
    refine G.same rfl (fun _ => id) rfl (mem_concat_or ?_)
    obtain ⟨m₀, eg⟩ := G.entry h hm
    obtain ⟨f, hf, rfl⟩ := G.pool _ _ _ n S eg ht
    exact ⟨h, _, eg, .refl _, Nat.zero_le _, by simp [hf, memAt, Code.local], fun _ => .zero, by simp [Fits]⟩
  | close c => exact G.same rfl (fun _ m => (List.mem_filter.1 m).1) rfl fun _ => .inl
  | drop => exact G.same rfl (fun _ m => absurd m List.not_mem_nil) rfl fun _ => .inl

/-- What one move adds: to the record of counts, to the entries, to the values that processes hold, and to what has shown. -/
structure Adds (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins) (s : State Mem File) (g : Ghost Mem) (s' : State Mem File)
    (ev : Event) (g' : Ghost Mem) : Prop where
  le : g.Le g'
  new : ∀ h ∈ s'.log.entries, h ∈ s.log.entries ∨ ¬ ∃ H m₀, g h.count = some (H, m₀) ∧ h.Below H
  stood : ∀ p ∈ s'.procs, p.h ∈ s'.log.entries ∨ ∃ q ∈ s.procs, q.h = p.h
  last : ∀ c H m₀, g' c = some (H, m₀) → H ∈ s'.log.entries ∨ g c = some (H, m₀)
  showed : ∀ h i o, ev = .showed h i o →
    ∃ H m₀, g h.count = some (H, m₀) ∧ h.Below H ∧ i < h.calls.length ∧ o = outAt κ coins h m₀ i

theorem Good.adds {shown : ℕ → List Shown} {s' : State Mem File} {ev : Event} {as : List Ask} {g' : Ghost Mem}
    (G : Good σ κ coins s g) (D : Does σ (κ.local coins) shown s g s' ev as g') : Adds κ coins s g s' ev g' := by
  have put : ∀ {i p q} {l : List Hist}, s.procs[i]? = some p → p.h = Proc.h q →
      ∀ p' ∈ s.procs.set i q, p'.h ∈ l ∨ ∃ q ∈ s.procs, q.h = p'.h := fun hp e p' m =>
    .inr ((List.mem_or_eq_of_mem_set m).elim (fun m => ⟨p', m, rfl⟩) fun e' => ⟨_, List.mem_of_getElem? hp, e' ▸ e⟩)
  have start : ∀ {t r m} {s' : State Mem File}, s'.log.entries = ⟨s.log.count + 1, t, r, []⟩ :: s.log.entries →
      s'.procs = s.procs ++ [⟨⟨s.log.count + 1, t, r, []⟩, 0, .ready false, m⟩] →
      Adds κ coins s g s' .quiet (Function.update g (s.log.count + 1) (some (⟨s.log.count + 1, t, r, []⟩, m))) := by
    intro t r m s' he hp
    refine ⟨G.le_start _, fun h hh => ?_, fun p m => ?_, fun c H m₀ e => ?_, by simp⟩
    · rw [he] at hh
      rcases List.mem_cons.1 hh with rfl | hh
      · exact .inr (by simp [G.fresh])
      · exact .inl hh
    · rw [hp] at m
      rcases List.mem_append.1 m with m | m
      · exact .inr ⟨p, m, rfl⟩
      · obtain rfl := List.mem_singleton.1 m
        exact .inl (by simp [he])
    · by_cases h : c = s.log.count + 1
      · subst h
        obtain ⟨rfl, -⟩ : _ = H ∧ m = m₀ := by simpa using e
        exact .inl (by simp [he])
      · exact .inr (by rwa [Function.update_of_ne h] at e)
  cases D with
  | nothing => exact ⟨.refl _, fun _ => .inl, fun p m => .inr ⟨p, m, rfl⟩, fun _ _ _ => .inr, by simp⟩
  | startPool t r n S f ht hf => exact start rfl rfl
  | startSetup t r ht _ _ => exact start rfl rfl
  | take i x p hp e _ hm =>
    obtain ⟨m, eg⟩ := G.entry _ hm
    refine ⟨G.le_take hm x, fun h hh => ?_, fun q hq => ?_, fun c H m₀ e => ?_, by simp⟩
    · rcases List.mem_cons.1 hh with rfl | hh
      · refine .inr fun ⟨H, m₀, e', b⟩ => ?_
        obtain ⟨rfl, -⟩ : H = p.h ∧ m₀ = m := by simpa [show g p.h.count = _ from e'] using eg
        exact p.h.not_push_below x b
      · exact .inl (List.mem_filter.1 hh).1
    · rcases List.mem_or_eq_of_mem_set hq with hq | rfl
      · exact .inr ⟨q, hq, rfl⟩
      · exact .inl (List.mem_cons_self ..)
    · by_cases h : c = p.h.count
      · subst h
        obtain ⟨rfl, -⟩ : p.h.push x = H ∧ m = m₀ := by simpa [eg] using e
        exact .inl (List.mem_cons_self ..)
      · exact .inr (by rwa [Function.update_of_ne h] at e)
  | finish i p hp e =>
    refine ⟨.refl _, fun _ => .inl, put hp rfl, fun _ _ _ => .inr, fun h j o ev => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := Event.showed.inj ev
    have held := G.procs _ (List.mem_of_getElem? hp)
    obtain ⟨-, hl, -⟩ := held.shows e
    obtain ⟨H, m₀, eg, b, -, a2, -, -⟩ := held
    exact ⟨H, m₀, eg, b, hl, by rw [answer_eq a2]⟩
  | ends i p hp => exact ⟨.refl _, fun _ => .inl, put hp rfl, fun _ _ _ => .inr, by simp⟩
  | clear i p b hp => exact ⟨.refl _, fun _ => .inl, put hp rfl, fun _ _ _ => .inr, by simp⟩
  | read i p b hp => exact ⟨.refl _, fun _ => .inl, put hp rfl, fun _ _ _ => .inr, by simp⟩
  | file i p b hp => exact ⟨.refl _, fun _ => .inl, put hp rfl, fun _ _ _ => .inr, by simp⟩
  | write i p hp => exact ⟨.refl _, fun _ => .inl, put hp rfl, fun _ _ _ => .inr, by simp⟩
  | again i p a b c hp => exact ⟨.refl _, fun _ => .inl, put hp rfl, fun _ _ _ => .inr, by simp⟩
  | name i p hp => exact ⟨.refl _, fun _ => .inl, put hp rfl, fun _ _ _ => .inr, by simp⟩
  | copy p hp =>
    exact ⟨.refl _, fun _ => .inl, fun q m => .inr ((List.mem_append.1 m).elim (fun m => ⟨q, m, rfl⟩)
      fun m => ⟨p, hp, by rw [List.mem_singleton.1 m]⟩), fun _ _ _ => .inr, by simp⟩
  | resume h n S ht hm _ =>
    exact ⟨.refl _, fun _ => .inl, fun q m => (List.mem_append.1 m).symm.imp (fun m => by rw [List.mem_singleton.1 m]; exact hm)
      fun m => ⟨q, m, rfl⟩, fun _ _ _ => .inr, by simp⟩
  | close c => exact ⟨.refl _, fun _ m => .inl (List.mem_filter.1 m).1, fun p m => .inr ⟨p, m, rfl⟩, fun _ _ _ => .inr, by simp⟩
  | drop => exact ⟨.refl _, fun _ m => absurd m List.not_mem_nil, fun p m => .inr ⟨p, m, rfl⟩, fun _ _ _ => .inr, by simp⟩

theorem Good.first (dealt : Option File) : Good σ κ coins (.first dealt) fun _ => none :=
  ⟨by simp, by simp, by simp [State.first], fun c f e => .inl (by by_contra h; simp [State.first, h] at e), by simp [State.first]⟩

end Glaze.Lasting.Copies
