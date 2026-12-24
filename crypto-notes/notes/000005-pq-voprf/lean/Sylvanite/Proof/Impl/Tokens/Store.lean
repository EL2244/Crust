import Sylvanite.Proof.Impl.Tokens.Spent
/-! Double spending: what a store guarantees over insertions, failures and restarts. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

theorem val_ok {α} (a : α) : val (.ok a) = some a := by simp [val]

theorem val_of_spec {α} {x : Result α} {P : α → Prop} (h : WP.spec x P) : ∃ a, val x = some a ∧ P a := by
  obtain ⟨a, rfl, h'⟩ := WP.spec_imp_exists h
  exact ⟨a, val_ok a, h'⟩

def StoreOk (st : Store) : Prop := ∀ m ∈ st.mem, MemOk m st.disk

/-- The store will refuse the nonce under any expiry time up to `e`. -/
def Covered (st : Store) (n : Nonce) (e : U64) : Prop :=
  0 < e.val ∧ OnDisk st.disk n e ∧ ∀ m ∈ st.mem, InMem m n e

theorem storeOk_empty : StoreOk Store.empty := by simp [StoreOk, Store.empty]

theorem store_insert {st : Store} (h : StoreOk st) (n : Nonce) (e now : U64) (fs : List Fault) :
    ∃ r st', st.insert n e now fs = some (r, st') ∧ StoreOk st' ∧ (∀ x t, Covered st x t → Covered st' x t) ∧
      (r = .Ok () → Covered st' n e ∧ ∀ t, Covered st n t → t.val < e.val) := by
  rcases st with ⟨_ | m, d⟩
  · exact ⟨_, _, rfl, h, fun _ _ h => h, by simp⟩
  · obtain ⟨⟨r, m', d'⟩, h0, h1, h2, -, h4, -⟩ := val_of_spec (insert_spec m (d, fs) n e now (h m rfl))
    refine ⟨r, ⟨some m', d'.1⟩, by simp [Store.insert, h0], by simpa [StoreOk] using h1,
      fun x t ⟨a, b, c⟩ => ⟨a, (h2 x t a).1 b, by simpa using (h2 x t a).2 (c m rfl)⟩, fun hr => ?_⟩
    obtain ⟨a, b, c, -, f⟩ := h4 hr
    exact ⟨⟨a, b, by simpa using c⟩, fun t ⟨x, _, z⟩ => f t x (z m rfl)⟩

/-- What `m` holds after reading item `x`. -/
def Loaded (d : Disk) (m : spent.Spent) : U64 ⊕ U64 → Prop
  | .inl t => ∀ n, HasRec (d.bytes t) [] n → InLogs m.logs.val n t
  | .inr t => t ∈ d.marks → t.val ≤ m.dropped.val

theorem disk_load_spec (d : Disk) (m : spent.Spent) (h : MemOk m d) (x) : ∃ o, d.load m x = some o ∧
    ∀ m' ∈ o, MemOk m' d ∧ Loaded d m' x ∧ ∀ y, Loaded d m y → Loaded d m' y := by
  rcases x with t | t
  · simp only [Disk.load, toSlice]
    split_ifs with c
    · obtain ⟨⟨ok, m'⟩, h0, h1⟩ := val_of_spec (load_log_spec m d t (.from _ c) h)
      refine ⟨_, by simp only [h0]; rfl, ?_⟩
      cases ok
      · simp
      · obtain ⟨a, b, e, f⟩ := h1 rfl
        simp only [if_true, Option.mem_def, Option.some.injEq, forall_eq']
        refine ⟨a, by simpa [Loaded] using f, ?_⟩
        rintro (y | y) hy
        · exact fun n hn => let ⟨l, x, z⟩ := hy n hn; ⟨l, e l x, z⟩
        · simpa only [Loaded, b] using hy
    · exact ⟨none, rfl, by simp⟩
  · simp only [Disk.load]
    split_ifs with c
    · obtain ⟨m', h0, h1, h2⟩ := val_of_spec (load_mark_spec m t)
      refine ⟨some m', by simp [h0], ?_⟩
      simp only [Option.mem_def, Option.some.injEq, forall_eq']
      refine ⟨⟨h1 ▸ h.tables, h1 ▸ h.len, ?_⟩, fun _ => by omega, ?_⟩
      · rcases h.mark with z | ⟨u, hu, z⟩
        · exact .inr ⟨t, c, by omega⟩
        · rcases le_total u.val t.val with w | w
          · exact .inr ⟨t, c, by omega⟩
          · exact .inr ⟨u, hu, by omega⟩
      · rintro (y | y) hy
        · simpa only [Loaded, h1] using hy
        · exact fun a => by have := hy a; omega
    · exact ⟨some m, rfl, by simpa [Loaded, c] using h⟩

theorem loadAll_spec (d : Disk) (xs) (m : spent.Spent) (h : MemOk m d) : ∃ o, d.loadAll xs m = some o ∧
    ∀ m' ∈ o, MemOk m' d ∧ (∀ x ∈ xs, Loaded d m' x) ∧ ∀ y, Loaded d m y → Loaded d m' y := by
  induction xs generalizing m with
  | nil => exact ⟨some m, rfl, by simpa using h⟩
  | cons x xs ih =>
    obtain ⟨o, h0, h1⟩ := disk_load_spec d m h x
    rcases o with _ | m1
    · exact ⟨none, by simp [Disk.loadAll, h0], by simp⟩
    · obtain ⟨a, b, c⟩ := h1 m1 rfl
      obtain ⟨o, g0, g1⟩ := ih m1 a
      refine ⟨o, by simp [Disk.loadAll, h0, g0], fun m' hm => ?_⟩
      obtain ⟨a', b', c'⟩ := g1 m' hm
      exact ⟨a', List.forall_mem_cons.2 ⟨c' x b, b'⟩, fun y hy => c' y (c y hy)⟩

theorem OnDisk.crash {d n e} (h : OnDisk d n e) (junk) : OnDisk (d.crash junk) n e := by
  refine h.imp id fun ⟨a, i, b, c, f⟩ => ⟨a, i, b, by simpa [Disk.crash] using c, ?_⟩
  rw [← f]
  apply List.ext_getElem (by simp [Disk.crash])
  intro j h1 h2
  have : (32 * i + j) / 32 = i := by simp at h2; omega
  simp [Disk.crash, this, show i ∉ d.loose e from b]

theorem store_restart (st : Store) (how : Restart) :
    ∃ st', st.restart how = some st' ∧ StoreOk st' ∧ ∀ x t, Covered st x t → Covered st' x t := by
  set d := st.disk.crash how.junk with hd
  have h0 : MemOk ⟨how.key, 0#u64, .new _⟩ d := ⟨by simp, by simp, .inl rfl⟩
  obtain ⟨o, h1, h2⟩ := loadAll_spec d (d.logs.map Sum.inl ++ d.marks.map Sum.inr ++ how.last).dedup _ h0
  refine ⟨⟨o, d⟩, by simp only [Store.restart, spent.new, val_ok, Option.bind_some, ← hd, h1]; rfl,
    fun m hm => (h2 m hm).1, fun x t ⟨a, b, _⟩ => ⟨a, b.crash _, fun m hm => ?_⟩⟩
  have := (h2 m hm).2.1
  rcases b.crash how.junk with ⟨u, hu, b⟩ | ⟨b, c⟩
  · exact .inl (b.trans (this (.inr u) (by simp [hd, hu]) hu))
  · exact .inr (this (.inl t) (by simp [hd, b]) x (c.imp fun _ h => ⟨by simp, h.2⟩))

/-- No step panics, and a nonce is accepted again only under a later expiry time, whatever the clock and the
failures. -/
theorem spent_once (ops : List StoreOp) : ∃ s, storeRun ops (Store.empty, []) = some s ∧
    s.2.Pairwise fun later earlier => later.1 = earlier.1 → earlier.2.val < later.2.val := by
  suffices ∀ st (l : List (Nonce × U64)), StoreOk st → (∀ x ∈ l, Covered st x.1 x.2) →
      l.Pairwise (fun a b => a.1 = b.1 → b.2.val < a.2.val) → ∃ s, storeRun ops (st, l) = some s ∧
      s.2.Pairwise fun a b => a.1 = b.1 → b.2.val < a.2.val from this _ _ storeOk_empty (by simp) .nil
  induction ops with
  | nil => exact fun st l _ _ h => ⟨_, rfl, h⟩
  | cons op ops ih =>
    intro st l h1 h2 h3
    rcases op with ⟨n, e, now, fs⟩ | how
    · obtain ⟨r, st', a, b, c, f⟩ := store_insert h1 n e now fs
      simp only [storeRun, a, Option.bind_some]
      rcases r with ⟨⟨⟩⟩ | x
      · refine ih _ _ b (List.forall_mem_cons.2 ⟨(f rfl).1, fun x hx => c _ _ (h2 x hx)⟩) (.cons ?_ h3)
        rintro x hx (rfl : n = x.1)
        exact (f rfl).2 _ (h2 x hx)
      · exact ih _ _ b (fun x hx => c _ _ (h2 x hx)) h3
    · obtain ⟨st', a, b, c⟩ := store_restart st how
      simp only [storeRun, a, Option.bind_some]
      exact ih _ _ b (fun x hx => c _ _ (h2 x hx)) h3

end Sylvanite.Impl.Tok
