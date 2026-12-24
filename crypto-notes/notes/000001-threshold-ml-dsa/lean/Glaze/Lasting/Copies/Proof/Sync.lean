import Glaze.Lasting.Copies.Proof.Plain

/-! # Game L and the plain game under the reduction stay in step -/

namespace Glaze.Lasting.Copies

variable {Mem File Coins : Type}

/-- The log still names the store of the pool, or notes the set-up. -/
def Live (l : Log) (H : Hist) : Prop := H.task.pool.elim (l.note = some H.count) fun y => l.name = some y.1

/-- The plain process of count `c` follows the chain of this count. -/
def Tied (σ : Shape) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins) (l : Log) (g : Ghost Mem) (c : ℕ) (ρ : Run Mem) : Prop :=
  ∃ H m₀, g c = some (H, m₀) ∧ Past σ κ coins H m₀ ρ ∧ Eager σ κ coins H m₀ ρ ∧ (Live l H → Now σ κ coins H m₀ ρ) ∧
    1 ≤ ρ.shown.length ∧ ∀ n S, H.task.pool = some (n, S) → n ≤ l.count ∧ l.note ≠ some n ∧ (H ∈ l.entries → l.name = some n) ∧
      (l.name = some n → ∀ j < ρ.shown.length, σ.place H j = .digits → (outAt κ coins H m₀ j).failed ⊆ l.marks)

/-- The invariant that joins both games. -/
structure Sync (σ : Shape) (κ : Code Mem File Coins) (coins : Hist → ℕ → Coins) (s : State Mem File) (g : Ghost Mem)
    (π : Plain Mem File) : Prop where
  store : π.store.map Prod.fst = s.log.name
  file : ∀ n f, π.store = some (n, f) → s.files n = some f
  marks : π.marks = s.log.marks
  setups : π.setups = s.log.setups
  named : ∀ n, s.log.name = some n → n ≤ s.log.count ∧ s.log.note = none
  unnamed : s.log.name = none → s.log.marks = ∅
  noted : ∀ c, s.log.note = some c → c ≤ s.log.count
  runs : ∀ c ρ, π.runs c = some ρ → Tied σ κ coins s.log g c ρ
  begun : ∀ c H m₀, g c = some (H, m₀) → H.task.pool = none → ∃ ρ, π.runs c = some ρ
  prior : ∀ c H m₀, g c = some (H, m₀) → ∀ h : Hist, h.Below H → h = H ∨ h.calls.length ≤ (π.shown c).length
  procs : ∀ p ∈ s.procs, p.phase ≠ .ended →
    p.place ≤ (π.shown p.h.count).length ∧ (p.phase = .cleared → p.place < (π.shown p.h.count).length)

variable {σ : Shape} {κ : Code Mem File Coins} {coins : Hist → ℕ → Coins} {s : State Mem File} {g : Ghost Mem} {π : Plain Mem File}

theorem shown_some {c : ℕ} {ρ : Run Mem} (h : π.runs c = some ρ) : π.shown c = ρ.shown := by simp [Plain.shown, h]

theorem shown_none {c : ℕ} (h : π.runs c = none) : π.shown c = [] := by simp [Plain.shown, h]

theorem endAll_some {b : Bool} {runs : ℕ → Option (Run Mem)} {c : ℕ} {ρ : Run Mem} (h : endAll b runs c = some ρ) :
    ∃ ρ₀, runs c = some ρ₀ ∧ (ρ₀.task.pool.isSome ≠ b ∧ ρ = ρ₀ ∨ ρ₀.task.pool.isSome = b ∧ ρ = { ρ₀ with mem := none }) := by
  obtain ⟨ρ₀, e, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨ρ₀, e, ?_⟩
  split_ifs with k
  · exact .inr ⟨k, rfl⟩
  · exact .inl ⟨k, rfl⟩

theorem endAll_shown (b : Bool) (runs : ℕ → Option (Run Mem)) (c : ℕ) :
    (endAll b runs c).elim [] Run.shown = (runs c).elim [] Run.shown := by
  unfold endAll
  cases runs c with
  | none => rfl
  | some ρ => simp only [Option.map_some, Option.elim]; split_ifs <;> rfl

/-- A tied process stays tied if the log changes as stated. Its memory may go if it is no longer live. -/
theorem Tied.frame {l l' : Log} {g' : Ghost Mem} {c : ℕ} {ρ ρ' : Run Mem} (T : Tied σ κ coins l g c ρ) (hg : g' c = g c)
    (hρ : ρ' = ρ ∨ ρ' = { ρ with mem := none } ∧ ∀ H m₀, g c = some (H, m₀) → ρ.task = H.task → ¬ Live l' H)
    (live : ∀ H m₀, g c = some (H, m₀) → (∀ n S, H.task.pool = some (n, S) → l.note ≠ some n) → Live l' H → Live l H)
    (count : l.count ≤ l'.count) (note : ∀ n ≤ l.count, l.note ≠ some n → l'.note ≠ some n)
    (entry : ∀ H m₀ n, g c = some (H, m₀) → (H ∈ l.entries → l.name = some n) → H ∈ l'.entries → l'.name = some n)
    (marks : ∀ n, l.note ≠ some n → l'.name = some n → l.name = some n ∧ l.marks ⊆ l'.marks) : Tied σ κ coins l' g' c ρ' := by
  obtain ⟨H, m₀, e, P, E, N, one, pool⟩ := T
  have pool' : ∀ n S, H.task.pool = some (n, S) → n ≤ l'.count ∧ l'.note ≠ some n ∧ (H ∈ l'.entries → l'.name = some n) ∧
      (l'.name = some n → ∀ j < ρ.shown.length, σ.place H j = .digits → (outAt κ coins H m₀ j).failed ⊆ l'.marks) := fun n S hn => by
    obtain ⟨a, b, c', d⟩ := pool n S hn
    exact ⟨a.trans count, note n a b, entry H m₀ n e c', fun h j hj k => (d (marks n b h).1 j hj k).trans (marks n b h).2⟩
  rcases hρ with rfl | ⟨rfl, dead⟩
  · exact ⟨H, m₀, hg.trans e, P, E, fun h => N (live H m₀ e (fun n S hn => (pool n S hn).2.1) h), one, pool'⟩
  · exact ⟨H, m₀, hg.trans e, P.ended, E, fun h => absurd h (dead H m₀ e P.task), one, pool'⟩

theorem Sync.fresh (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) : π.runs (s.log.count + 1) = none := by
  cases e : π.runs (s.log.count + 1) with
  | none => rfl
  | some ρ =>
    obtain ⟨H, m₀, eg, -⟩ := S.runs _ _ e
    simp [G.fresh] at eg

/-- A move that asks nothing and changes no more of the log than to close entries. -/
theorem Sync.same (S : Sync σ κ coins s g π) {s' : State Mem File} {es : List Hist} (hl : s'.log = { s.log with entries := es })
    (he : es ⊆ s.log.entries) (hf : ∀ n f, s.files n = some f → s'.files n = some f)
    (hp : ∀ p ∈ s'.procs, p ∈ s.procs ∨ (p.phase ≠ .ended →
      p.place ≤ (π.shown p.h.count).length ∧ (p.phase = .cleared → p.place < (π.shown p.h.count).length))) :
    Sync σ κ coins s' g π := by
  refine ⟨hl ▸ S.store, fun n f e => hf n f (S.file n f e), hl ▸ S.marks, hl ▸ S.setups, hl ▸ S.named, hl ▸ S.unnamed, hl ▸ S.noted,
    fun c ρ e => ?_, S.begun, S.prior, fun p m => (hp p m).elim (S.procs p) id⟩
  rw [hl]
  exact (S.runs c ρ e).frame rfl (.inl rfl) (fun _ _ _ _ => id) le_rfl (fun _ _ => id) (fun _ _ _ _ h m => h (he m))
    fun _ _ h => ⟨h, Finset.Subset.refl _⟩

/-- A call that shows its result has been delivered. -/
theorem Sync.delivered (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) {p : Proc Mem} (hp : p ∈ s.procs)
    (e : p.phase = .cleared ∨ ∃ b, p.phase = .ready b ∧ p.place < p.h.calls.length ∧ σ.place p.h p.place = .free) :
    p.place < (π.shown p.h.count).length := by
  obtain ⟨he, hl, -⟩ := (G.procs p hp).shows e
  obtain ⟨le, lt⟩ := S.procs p hp he
  rcases e with e | ⟨b, -, -, k⟩
  · exact lt e
  · refine lt_of_le_of_ne le fun eq => ?_
    obtain ⟨H, m₀, eg, bl, -, -, al, -⟩ := G.procs p hp
    cases hr : π.runs p.h.count with
    | none =>
      rw [shown_none hr] at eq
      rw [show p.place = 0 from eq, Shape.place_zero] at k
      cases ht : p.h.task.pool with
      | none =>
        obtain ⟨ρ, hρ⟩ := S.begun _ _ _ eg (bl.2.1 ▸ ht)
        simp [hρ] at hr
      | some y => simp [ht] at k
    | some ρ =>
      obtain ⟨H', m', eg', -, E, -⟩ := S.runs _ _ hr
      obtain ⟨rfl, rfl⟩ : H = H' ∧ m₀ = m' := by simpa [eg] using eg'
      rw [shown_some hr] at eq
      exact E (eq ▸ hl.trans_le bl.length_le) (eq ▸ (bl.alive m₀ hl.le).2 (al he)) (eq ▸ (bl.place σ hl).trans k)

/-- The reduction repeats the true result of a call that has been delivered. -/
theorem Sync.repeat (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) {p : Proc Mem} (hp : p ∈ s.procs)
    (hl : p.place < p.h.calls.length) (lt : p.place < (π.shown p.h.count).length) :
    (π.shown p.h.count).getD p.place default = ((κ.local coins).answer p).1 := by
  obtain ⟨H, m₀, eg, bl, -, a2, -, -⟩ := G.procs p hp
  cases hr : π.runs p.h.count with
  | none => simp [shown_none hr] at lt
  | some ρ =>
    obtain ⟨H', m', eg', P, -⟩ := S.runs _ _ hr
    obtain ⟨rfl, rfl⟩ : H = H' ∧ m₀ = m' := by simpa [eg] using eg'
    rw [shown_some hr] at lt ⊢
    rw [answer_eq a2, List.getD_eq_getElem?_getD, (P.shown _ lt).1, bl.outAt m₀ hl]
    rfl

/-- A move that puts one new record in the place of the plain process of count `c`. -/
theorem Sync.update (S : Sync σ κ coins s g π) {s' : State Mem File} {g' : Ghost Mem} {π' : Plain Mem File} {c : ℕ} {ρ' : Run Mem}
    {runs : ℕ → Option (Run Mem)} (hr : π'.runs = Function.update runs c (some ρ'))
    (hs : ∀ c, (runs c).elim [] Run.shown = π.shown c) (le : (π.shown c).length ≤ ρ'.shown.length)
    (hg : ∀ c', c' ≠ c → g' c' = g c') (some_runs : ∀ c ρ, π.runs c = some ρ → ∃ ρ, runs c = some ρ)
    (store : π'.store.map Prod.fst = s'.log.name) (file : ∀ n f, π'.store = some (n, f) → s'.files n = some f)
    (marks : π'.marks = s'.log.marks) (setups : π'.setups = s'.log.setups)
    (named : ∀ n, s'.log.name = some n → n ≤ s'.log.count ∧ s'.log.note = none) (unnamed : s'.log.name = none → s'.log.marks = ∅)
    (noted : ∀ c, s'.log.note = some c → c ≤ s'.log.count) (new : Tied σ κ coins s'.log g' c ρ')
    (old : ∀ c' ρ, c' ≠ c → runs c' = some ρ → Tied σ κ coins s'.log g' c' ρ)
    (prior : ∀ H m₀, g' c = some (H, m₀) → ∀ h : Hist, h.Below H → h = H ∨ h.calls.length ≤ ρ'.shown.length)
    (procs : ∀ p ∈ s'.procs, p ∈ s.procs ∨ (p.phase ≠ .ended → p.h.count = c ∧
      p.place ≤ ρ'.shown.length ∧ (p.phase = .cleared → p.place < ρ'.shown.length))) : Sync σ κ coins s' g' π' := by
  have at_c : π'.shown c = ρ'.shown := shown_some (by simp [hr])
  have mono : ∀ c', (π.shown c').length ≤ (π'.shown c').length := fun c' => by
    by_cases h : c' = c
    · rw [h, at_c]; exact le
    · rw [← hs, Plain.shown, hr, Function.update_of_ne h]
  refine ⟨store, file, marks, setups, named, unnamed, noted, fun c' ρ e => ?_, fun c' H m₀ e ht => ?_, fun c' H m₀ e h b => ?_,
    fun p m he => ?_⟩
  · by_cases h : c' = c
    · subst h
      obtain rfl : ρ' = ρ := by simpa [hr] using e
      exact new
    · exact old c' ρ h (by rwa [hr, Function.update_of_ne h] at e)
  · by_cases h : c' = c
    · exact ⟨ρ', by simp [hr, h]⟩
    · obtain ⟨ρ, hρ⟩ := S.begun c' H m₀ (hg c' h ▸ e) ht
      rw [hr, Function.update_of_ne h]
      exact some_runs _ _ hρ
  · by_cases h' : c' = c
    · subst h'
      rw [at_c]
      exact prior H m₀ e h b
    · exact (S.prior c' H m₀ (hg c' h' ▸ e) h b).imp_right fun l => l.trans (mono _)
  · rcases procs p m with m | m
    · exact ⟨(S.procs p m he).1.trans (mono _), fun e => ((S.procs p m he).2 e).trans_le (mono _)⟩
    · obtain ⟨e, r⟩ := m he
      rw [e, at_c]
      exact r

/-- A process whose place the plain process has not passed holds the last value of its entry. -/
theorem Sync.last (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) {p : Proc Mem} (hp : p ∈ s.procs) (he : p.phase ≠ .ended)
    (hl : p.place < p.h.calls.length) (eq : p.place = (π.shown p.h.count).length) :
    ∃ m₀, g p.h.count = some (p.h, m₀) ∧ p.mem = memAt κ coins p.h m₀ p.place ∧ Alive κ coins σ p.h m₀ p.place := by
  obtain ⟨H, m₀, eg, bl, -, a2, al, -⟩ := G.procs p hp
  rcases S.prior _ _ _ eg _ bl with rfl | h
  · exact ⟨m₀, eg, a2, al he⟩
  · omega

theorem live_of_admits {l : Log} {h : Hist} (a : l.admits rules h = true) : Live l h ∧ Disjoint (h.task.pool.elim ∅ Prod.snd) l.marks := by
  unfold Live
  cases e : h.task.pool with
  | none => exact ⟨(admits_setup e).1 a, by simp⟩
  | some y => exact (admits_pool e).1 a

/-- The moment of a read or of a write of marks. The plain game may first start the pool. -/
theorem Sync.moment (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) {p : Proc Mem} (hp : p ∈ s.procs) (he : p.phase ≠ .ended)
    (hl : p.place < p.h.calls.length) (eq : p.place = (π.shown p.h.count).length) (a : s.log.admits rules p.h = true)
    (k : σ.place p.h p.place = .other ∨ σ.place p.h p.place = .digits) :
    ∃ ρ' m₀, (deliver σ π.shown p.h p.place).foldl (Plain.move σ κ coins) π = { π with
        marks := if σ.place p.h p.place = .digits then π.marks ∪ ((κ.local coins).answer p).1.failed else π.marks
        runs := Function.update π.runs p.h.count (some ρ') } ∧
      g p.h.count = some (p.h, m₀) ∧ Past σ κ coins p.h m₀ ρ' ∧ Now σ κ coins p.h m₀ ρ' ∧ Eager σ κ coins p.h m₀ ρ' ∧
      p.place < ρ'.shown.length ∧ ((κ.local coins).answer p).1 = outAt κ coins p.h m₀ p.place ∧
      (∀ j, p.place < j → j < ρ'.shown.length → σ.place p.h j = .free) ∧
      ∀ n S, p.h.task.pool = some (n, S) → ∀ j < p.place, σ.place p.h j = .digits → (outAt κ coins p.h m₀ j).failed ⊆ s.log.marks := by
  obtain ⟨m₀, eg, a2, al⟩ := S.last G hp he hl eq
  obtain ⟨live, hd⟩ := live_of_admits a
  rw [← S.marks] at hd
  have k' : σ.place p.h p.place ≠ .store := by rcases k with k | k <;> simp [k]
  obtain ⟨y, ys, e⟩ := List.exists_cons_of_ne_nil (l := p.h.calls.drop p.place) (by simpa using hl)
  simp only [deliver, e, ← eq, if_true, answer_eq a2]
  cases hr : π.runs p.h.count with
  | none =>
    have z : p.place = 0 := by simpa [shown_none hr] using eq
    cases ht : p.h.task.pool with
    | none =>
      obtain ⟨ρ, hρ⟩ := S.begun _ _ _ eg ht
      simp [hρ] at hr
    | some w =>
      obtain ⟨n, S'⟩ := w
      obtain ⟨f, hf, rfl⟩ := G.pool _ _ _ n S' eg ht
      have hn : s.log.name = some n := by simpa [Live, ht] using live
      obtain ⟨⟨n', f'⟩, hs, hn'⟩ := Option.map_eq_some_iff.1 (S.store.trans hn)
      obtain rfl : n' = n := hn'
      obtain rfl : f' = f := by simpa [hf] using (S.file _ _ hs).symm
      have st : π.move σ κ coins (.start p.h.count p.h.task) = { π with
          runs := Function.update π.runs p.h.count (some ⟨p.h.task, [], [], some (κ.load p.h.count p.h.task (some f'))⟩) } := by
        simp [Plain.move, hr, ht, hs]
      rw [z] at e k' al ⊢
      obtain ⟨ρ', e', P, N, E, lt, fr⟩ := moment_run (σ := σ) (κ := κ) (coins := coins) (H := p.h)
        (m₀ := κ.load p.h.count p.h.task (some f')) (π := π.move σ κ coins (.start p.h.count p.h.task))
        (ρ := ⟨p.h.task, [], [], some (κ.load p.h.count p.h.task (some f'))⟩) (by simp [st]) ⟨rfl, by simp, by simp, by simp⟩
        ⟨fun _ => rfl, fun h => absurd .zero h⟩ .zero e k' (by simpa [st] using hd)
      refine ⟨ρ', _, ?_, eg, P, N, E, lt, rfl, fr, by simp⟩
      simp only [List.length_nil] at e'
      rw [if_pos rfl, List.singleton_append, List.foldl_cons, e', st]
      simp
  | some ρ =>
    obtain ⟨H', m', eg', P, -, N, one, pool⟩ := S.runs _ _ hr
    obtain ⟨rfl, rfl⟩ : p.h = H' ∧ m₀ = m' := by simpa [eg] using eg'
    rw [shown_some hr] at eq
    rw [if_neg (by omega), List.nil_append]
    rw [eq] at e k' al ⊢
    obtain ⟨ρ', e', P', N', E', lt, fr⟩ := moment_run hr P (N live) al e k' hd
    exact ⟨ρ', m₀, e', eg, P', N', E', lt, rfl, fr, fun n S' hn => (pool n S' hn).2.2.2 (by simpa [Live, hn] using live)⟩

theorem deliver_nil {shown : ℕ → List Shown} {h : Hist} {i : ℕ} (ne : i ≠ (shown h.count).length) : deliver σ shown h i = [] := by
  unfold deliver
  split <;> simp [ne]

/-- A read or a write of marks passes. The new marks are those of the call if it is an act on digits. -/
theorem Sync.pass (S : Sync σ κ coins s g π) (G : Good σ κ coins s g) {i : ℕ} {p : Proc Mem} (hp : s.procs[i]? = some p)
    (he : p.phase ≠ .ended) (hl : p.place < p.h.calls.length) (a : s.log.admits rules p.h = true)
    (k : σ.place p.h p.place = .other ∨ σ.place p.h p.place = .digits) {s' : State Mem File} {v : ℕ}
    (hlog : s'.log = { s.log with
      marks := if σ.place p.h p.place = .digits then s.log.marks ∪ ((κ.local coins).answer p).1.failed else s.log.marks
      version := v })
    (hf : s'.files = s.files) (hps : s'.procs = s.procs.set i { p with phase := .cleared }) :
    Sync σ κ coins s' g ((deliver σ π.shown p.h p.place).foldl (Plain.move σ κ coins) π) ∧
      p.place < (((deliver σ π.shown p.h p.place).foldl (Plain.move σ κ coins) π).shown p.h.count).length := by
  have hm := List.mem_of_getElem? hp
  have sub : s.log.marks ⊆ s'.log.marks := by
    rw [hlog]; dsimp only; split_ifs
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl _
  have frame : ∀ c ρ, π.runs c = some ρ → Tied σ κ coins s'.log g c ρ := fun c ρ e =>
    (S.runs c ρ e).frame rfl (.inl rfl) (fun _ _ _ _ h => by rw [hlog] at h; exact h) (by simp [hlog]) (by simp [hlog])
      (by simp [hlog]) fun _ _ h => ⟨by simpa [hlog] using h, sub⟩
  have unnamed : s'.log.name = none → s'.log.marks = ∅ := fun h => by
    rw [hlog] at h ⊢
    dsimp only at h ⊢
    rw [if_neg, S.unnamed h]
    intro k
    cases ht : p.h.task.pool with
    | none => exact (Shape.place_setup ht).1 k
    | some y => simp [((admits_pool ht).1 a).1] at h
  by_cases eq : p.place = (π.shown p.h.count).length
  · obtain ⟨ρ', m₀, e, eg, P, N, E, lt, out, fr, old⟩ := S.moment G hm he hl eq a k
    rw [e]
    refine ⟨S.update (c := p.h.count) (ρ' := ρ') (runs := π.runs) rfl (fun _ => rfl) (by omega) (fun _ _ => rfl) (fun _ ρ h => ⟨ρ, h⟩)
      (by simpa [hlog] using S.store) (hf ▸ S.file) (by simp [hlog, S.marks]) (by simpa [hlog] using S.setups)
      (by simpa [hlog] using S.named) unnamed (by simpa [hlog] using S.noted)
      ⟨p.h, m₀, eg, P, E, fun _ => N, by omega, fun n S' hn => ?_⟩ (fun c ρ _ h => frame c ρ h)
      (fun H m e h b => (S.prior _ H m e h b).imp_right fun l => by omega) ?_, by simpa [Plain.shown] using lt⟩
    · have hn' := ((admits_pool hn).1 a).1
      refine ⟨by simpa [hlog] using (S.named n hn').1, by simp [hlog, (S.named n hn').2], fun _ => by simpa [hlog] using hn',
        fun _ j hj kj => ?_⟩
      rcases lt_trichotomy j p.place with h | rfl | h
      · exact (old n S' hn j h kj).trans sub
      · simp [hlog, kj, out]
      · simp [fr j h hj] at kj
    · rw [hps]
      exact mem_set_or fun _ => ⟨rfl, lt.le, fun _ => lt⟩
  · have lt := lt_of_le_of_ne (S.procs p hm he).1 eq
    rw [deliver_nil eq, List.foldl_nil]
    have same : s'.log.marks = s.log.marks := by
      rw [hlog]
      dsimp only
      split_ifs with kd
      · refine Finset.union_eq_left.2 ?_
        obtain ⟨H, m₀, eg, bl, -, a2, -, -⟩ := G.procs p hm
        cases hr : π.runs p.h.count with
        | none => simp [shown_none hr] at lt
        | some ρ =>
          obtain ⟨H', m', eg', -, -, -, -, pool⟩ := S.runs _ _ hr
          obtain ⟨rfl, rfl⟩ : H = H' ∧ m₀ = m' := by simpa [eg] using eg'
          cases ht : p.h.task.pool with
          | none => exact absurd kd (Shape.place_setup ht).1
          | some y =>
            rw [answer_eq a2, ← bl.outAt m₀ hl]
            exact (pool y.1 y.2 (bl.2.1 ▸ ht)).2.2.2 ((admits_pool ht).1 a).1 _ (shown_some hr ▸ lt) ((bl.place σ hl).trans kd)
      · rfl
    refine ⟨⟨by simpa [hlog] using S.store, hf ▸ S.file, same ▸ S.marks, by simpa [hlog] using S.setups, by simpa [hlog] using S.named,
      unnamed, by simpa [hlog] using S.noted, frame, S.begun, S.prior, fun q m => ?_⟩, lt⟩
    rw [hps] at m
    exact (mem_set_or (P := fun q : Proc Mem => q.phase ≠ .ended → q.place ≤ (π.shown q.h.count).length ∧
      (q.phase = .cleared → q.place < (π.shown q.h.count).length)) (q := { p with phase := .cleared })
      (fun _ => ⟨lt.le, fun _ => lt⟩) q m).elim (S.procs q) id

end Glaze.Lasting.Copies
