import Refine.Frazil.Statement.Owed
import Refine.Frazil.Proof.Coordinator.Books
import Refine.Frazil.Proof.Fit.Entries
import Refine.Frazil.Proof.List.Keeps
/-! # Runs of entries, and the calls that add to them -/
noncomputable section
namespace Refine.Frazil.Fit
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.Frazil.Proof Classical Holder Desk Desk.Proof
open frazil.profile (Profile)
open Common (Bytes)
variable {p : Profile} {g : key.Group} {b : Board}

theorem closing_entry {e : Bytes} (h : Closing p e) (m : Memory) (more : Bytes) :
    ¬ Last (e ++ more) ∧ ((m.entry p (e ++ more)).1 = .ok e.length ∨ (m.entry p (e ++ more)).1 = .error .Test) := by
  obtain ⟨x, w, ⟨n, key, hk, rfl⟩ | rfl | ⟨kind, hk, rfl⟩⟩ := h
  · obtain ⟨a1, -, -, -, a5, a6, -⟩ := entry_reads w (k := 2) (by omega) (le 1 n ++ key) more
    refine ⟨by rw [Last, a1]; omega, ?_⟩
    unfold Memory.entry
    simp only [a1, a5, a6, List.length_append, le_length, hk, if_true]
    rw [if_neg (by omega), show 11 + (1 + keyBytes p) = 12 + keyBytes p by omega]
    cases m.find _
    · exact .inl rfl
    · by_cases s : m.Shows p (entry 2 x (le 1 n ++ key) ++ more)
      · exact .inl (by simp [s])
      · exact .inr (by simp [s])
  · exact ⟨by rw [Last, (entry_reads w (k := 3) (by omega) [] more).1]; omega, .inl (by rw [(entries_holds p m x more w).2.1])⟩
  · exact ⟨by rw [Last, (entry_reads w (k := 4) (by omega) _ more).1]; omega, .inl (by rw [(entries_holds p m x more w).1 kind hk])⟩
theorem closing_more {e : Bytes} (h : Closing p e) (m : Memory) (more : Bytes) : m.entry p (e ++ more) = m.entry p e := by
  obtain ⟨x, w, ⟨n, key, hk, rfl⟩ | rfl | ⟨kind, hk, rfl⟩⟩ := h
  · have reads : ∀ more : Bytes, let b := entry 2 x (le 1 n ++ key) ++ more
        byteAt b 0 = 2 ∧ shortName (b.drop 1) = brief x ∧ byteAt b 11 = n % 256 ∧ (b.drop 12).take (keyBytes p) = key ∧
        b.length = 12 + keyBytes p + more.length := fun more => by
      obtain ⟨a1, a2, a3, a4, a5, -⟩ := entry_reads w (k := 2) (by omega) (le 1 n ++ key) more
      refine ⟨a1, a2, by rw [a3, le_one']; rfl, ?_, by rw [a5]; simp [hk]; omega⟩
      rw [show 12 = 11 + 1 from rfl, ← List.drop_drop, a4, le_one']
      exact List.take_left' hk
    obtain ⟨a1, a2, a3, a4, a5⟩ := reads more
    obtain ⟨b1, b2, b3, b4, b5⟩ := reads []
    rw [List.append_nil] at b1 b2 b3 b4 b5
    have s : m.Shows p (entry 2 x (le 1 n ++ key) ++ more) ↔ m.Shows p (entry 2 x (le 1 n ++ key)) := by
      unfold Memory.Shows
      rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
      simp
    unfold Memory.entry
    simp only [s, a1, a2, a3, a5, b1, b2, b3, b5, if_true]
    rw [if_neg (by omega), if_neg (show ¬ (4 < 2 ∨ _) by simp)]
  · have := (entries_holds p m x [] w).2.1
    simp only [List.append_nil] at this
    rw [(entries_holds p m x more w).2.1, this]
  · have := (entries_holds p m x [] w).1 kind hk
    simp only [List.append_nil] at this
    rw [(entries_holds p m x more w).1 kind hk, this]
theorem settles_holds : Settles := by
  intro p m n l rest h hn hr
  induction l generalizing m n with
  | nil => cases n <;> simp [Memory.settle, hr, Accepted]
  | cons e l ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨a, c⟩ := closing_entry (h e (by simp)) m (l.flatten ++ rest)
    rw [List.flatten_cons, List.append_assoc, Memory.settle, if_neg a, closing_more (h e (by simp))]
    rw [closing_more (h e (by simp))] at c
    have acc : Accepted p m (e :: l) ↔ (m.entry p e).1 ≠ .error .Test ∧ Accepted p (m.entry p e).2 l := Iff.rfl
    rw [List.foldl_cons]
    rcases q : m.entry p e with ⟨r, m'⟩
    rw [q] at c acc
    rcases c with c | c <;> cases c
    · have := ih m' n (fun x hx => h x (by simp [hx])) (by simpa using hn)
      simp only [List.drop_left]
      split <;> rename_i k
      · rwa [if_pos (acc.1 k).2] at this
      · rwa [if_neg fun u => k (acc.2 ⟨nofun, u⟩)] at this
    · rw [if_neg fun u => (acc.1 u).1 rfl]

/-- Each holder is owed a run. -/
def Runs (p : Profile) (o : List Bytes) : Prop := ∀ x ∈ o, ∃ n, Run p n x
theorem run_nil : Run p 0 [] := ⟨[], rfl, rfl, nofun⟩
theorem run_add {o e : Bytes} (h : ∃ n, Run p n o) (c : Closing p e) : ∃ n, Run p n (o ++ e) :=
  let ⟨_, l, _, e1, e2⟩ := h
  ⟨_, l ++ [e], rfl, by simp [e1], fun x hx => (List.mem_append.1 hx).elim (e2 x) fun k => List.mem_singleton.1 k ▸ c⟩
theorem Runs.all {o e} (h : Runs p o) (c : Closing p e) : Runs p (o.map (· ++ e)) := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact run_add (h y hy) c
theorem Runs.signers {e : ℕ → Bytes} : ∀ (L : List (ℕ × ℕ)) {o}, Runs p o → (∀ x ∈ L, Closing p (e x.2)) →
    Runs p (L.foldl (fun o x => o.modify x.1 (· ++ e x.2)) o)
  | [], _, h, _ => h
  | x :: L, o, h, c => Runs.signers L (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      rw [List.getElem_modify]
      split
      · exact run_add (h _ (List.getElem_mem _)) (c x (by simp))
      · exact h _ (List.getElem_mem _)) fun y hy => c y (by simp [hy])
theorem spend_runs (h : Runs p b.owed) (kind : ℕ) {x : Ident} (w : Whole x) : Runs p (b.spend kind x).owed ∧
    (b.spend kind x).attempts = b.attempts ∧ (b.spend kind x).kits = b.kits ∧ (b.spend kind x).coins = b.coins ∧ (b.spend kind x).run = b.run := by
  unfold Board.spend
  dsimp only
  cases b.batches[List.findIdx _ b.batches]?
  · exact ⟨h, rfl, rfl, rfl, rfl⟩
  · simp only [Option.elim]; split
    · exact ⟨h.all ⟨x, w, .inr (.inr ⟨3, le_rfl, rfl⟩)⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨h, rfl, rfl, rfl, rfl⟩
theorem ends_owing {f : Live} (k : ℕ) (h : Owing g { b with run := some f }) (hb : b.run = none) : Owing g (b.ends g f k) := by
  have named : Whole f.coin ∧ ∀ x ∈ f.positions, Whole x.1 ∧ (Three g.profile → Whole x.2) := by
    refine ⟨h.1 (2, f.coin) (by simp [Board.unspent]), fun x hx => ⟨h.1 (0, x.1) ?_, fun t => h.1 (1, x.2) ?_⟩⟩ <;>
      simp only [Board.unspent, Option.elim, List.mem_append, List.mem_cons, List.mem_flatMap] <;> exact .inr (.inr ⟨x, hx, by simp [*]⟩)
  have fold : ∀ (L : List ((Ident × Ident) × ℕ)) (c : Board) (masked : ℕ), (∀ x ∈ L, x.1 ∈ f.positions) → Runs g.profile c.owed →
      let c' := L.foldl (init := c) fun b x => let b := if x.2 < k then b.spend 0 x.1.1 else b
        if Three g.profile ∧ x.2 < masked then b.spend 1 x.1.2 else b
      Runs g.profile c'.owed ∧ c'.attempts = c.attempts ∧ c'.kits = c.kits ∧ c'.coins = c.coins ∧ c'.run = c.run := fun L => by
    induction L with
    | nil => exact fun _ _ _ r => ⟨r, rfl, rfl, rfl, rfl⟩
    | cons x L ih =>
      intro c masked hL r
      obtain ⟨w1, w2⟩ := named.2 _ (hL x (by simp))
      have one : ∃ c₁, (let b := if x.2 < k then c.spend 0 x.1.1 else c; if Three g.profile ∧ x.2 < masked then b.spend 1 x.1.2 else b) = c₁ ∧
          Runs g.profile c₁.owed ∧ c₁.attempts = c.attempts ∧ c₁.kits = c.kits ∧ c₁.coins = c.coins ∧ c₁.run = c.run := by
        have a := spend_runs r 0 w1
        refine ⟨_, rfl, ?_⟩
        dsimp only
        split_ifs with u v v
        · obtain ⟨q1, q2, q3, q4, q5⟩ := spend_runs a.1 1 (w2 u.1)
          exact ⟨q1, q2.trans a.2.1, q3.trans a.2.2.1, q4.trans a.2.2.2.1, q5.trans a.2.2.2.2⟩
        · exact spend_runs r 1 (w2 u.1)
        · exact a
        · exact ⟨r, rfl, rfl, rfl, rfl⟩
      obtain ⟨c₁, e, q1, q2, q3, q4, q5⟩ := one
      obtain ⟨t1, t2, t3, t4, t5⟩ := ih c₁ masked (fun y hy => hL y (by simp [hy])) q1
      rw [List.foldl_cons, e]
      exact ⟨t1, t2.trans q2, t3.trans q3, t4.trans q4, t5.trans q5⟩
  unfold Board.ends
  dsimp only
  obtain ⟨t1, t2, t3, t4, t5⟩ := fold f.positions.zipIdx.reverse { b with
      attempts := (f.positions.drop k).map Prod.fst ++ b.attempts
      kits := (if Three g.profile then (f.positions.drop (max k (f.named + f.asked))).map Prod.snd else []) ++ b.kits } (max k (f.named + f.asked))
    (fun x hx => List.fst_mem_of_mem_zipIdx (List.mem_reverse.1 hx)) h.2
  obtain ⟨q1, q2, q3, q4, q5⟩ := spend_runs t1 2 named.1
  refine ⟨fun x hx => ?_, q1⟩
  simp only [Board.unspent, q2, q3, q4, q5, t2, t3, t4, t5] at hx
  simp only [hb, Option.elim, List.append_nil, List.map_append, List.mem_append, List.mem_map] at hx
  have old : ∀ y, y ∈ b.attempts.map (0, ·) ∨ y ∈ b.kits.map (1, ·) ∨ y ∈ b.coins.map (2, ·) → Whole y.2 := fun y hy => h.1 y (by
    simp only [Board.unspent, List.mem_append]; tauto)
  rcases hx with ((⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
  · exact (named.2 y (List.mem_of_mem_drop hy)).1
  · exact old (0, y) (.inl (List.mem_map_of_mem hy))
  · split at hy
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact (named.2 z (List.mem_of_mem_drop hz)).2 ‹_›
    · cases hy
  · exact old (1, y) (.inr (.inl (List.mem_map_of_mem hy)))
  · exact old (2, y) (.inr (.inr (List.mem_map_of_mem hy)))
/-- T keys of the length of an accept key. -/
def Keyed (p : Profile) (keys : List Bytes) : Prop := keys.length = p.t.val ∧ ∀ k ∈ keys, k.length = keyBytes p
theorem show_owing {f : Live} {keys} (h : Owing g { b with run := some f }) (hb : b.run = none)
    (ht : ∀ t ∈ b.task, (rising t.1).length = g.profile.t.val) (k : Keyed g.profile keys) : Owing g (b.show g f keys) := by
  refine ends_owing _ ⟨h.1, Runs.signers (e := fun i => entry 2 f.coin (le 1 (f.opened - 1) ++ keys[i]!)) _ h.2 fun y hy =>
    ⟨f.coin, h.1 (2, f.coin) (by simp [Board.unspent]), .inl ⟨_, _, ?_, rfl⟩⟩⟩ hb
  have : y.2 < keys.length := by
    have := (List.mem_zipIdx' hy).1
    rcases e : b.task with _ | t <;> rw [e] at this
    · cases this
    · rwa [Option.elim_some, ht t e, ← k.1] at this
  rw [getElem!_pos keys _ this]; exact k.2 _ (List.getElem_mem _)
theorem close_owing {f : Live} (h : Owing g { b with run := some f }) (hb : b.run = none) (ht : ∀ t ∈ b.task, (rising t.1).length = g.profile.t.val)
    (hd : f.due ≠ [] → Keyed g.profile f.due) : Owing g (b.close g f) := by
  unfold Board.close
  split
  swap
  · exact show_owing h hb ht (hd ‹_›)
  exact ends_owing _ ⟨h.1, Runs.signers (e := fun _ => entry 3 f.coin []) _ h.2 fun _ _ => ⟨f.coin, h.1 (2, f.coin) (by simp [Board.unspent]), .inr (.inl rfl)⟩⟩ hb
/-- The first k entries of a run. -/
theorem ahead_run : ∀ (k : ℕ) (l : List Bytes), (∀ e ∈ l, Closing p e) → leading p k l.flatten = (l.take k).flatten.length
  | 0, _, _ => rfl
  | k + 1, [], _ => by simp [leading]
  | k + 1, e :: l, h => by
    have len : e ≠ [] ∧ (if ((e ++ l.flatten).getD 0 0).val = 2 then 12 + keyBytes p else if ((e ++ l.flatten).getD 0 0).val = 4 then 12 else 11) = e.length := by
      obtain ⟨x, w, ⟨n, key, hk, rfl⟩ | rfl | ⟨kind, hk, rfl⟩⟩ := h e (by simp)
      · obtain ⟨a1, -, -, -, -, a6, -⟩ := entry_reads w (k := 2) (by omega) (le 1 n ++ key) l.flatten
        exact ⟨by simp [entry, le_one'], by simp only [byteAt] at a1; rw [a1, a6]; simp [hk]; omega⟩
      · obtain ⟨a1, -, -, -, -, a6, -⟩ := entry_reads w (k := 3) (by omega) [] l.flatten
        exact ⟨by simp [entry, le_one'], by simp only [byteAt] at a1; rw [a1, a6]; simp⟩
      · obtain ⟨a1, -, -, -, -, a6, -⟩ := entry_reads w (k := 4) (by omega) (le 1 kind) l.flatten
        exact ⟨by simp [entry, le_one'], by simp only [byteAt] at a1; rw [a1, a6]; simp⟩
    rw [List.flatten_cons, leading, if_neg (by simp [len.1])]
    simp only [len.2, List.drop_left, ahead_run k l fun x hx => h x (by simp [hx]), List.take_succ_cons, List.flatten_cons, List.length_append]
/-- A message takes whole entries, at most 1,024, and whole entries stay. -/
theorem paid_run {o : Bytes} (h : ∃ n, Run p n o) : (∃ n ≤ 1024, Run p n (paid p o) ∧ (n < 1024 → unpaid p o = [])) ∧ ∃ n, Run p n (unpaid p o) := by
  obtain ⟨_, l, -, rfl, c⟩ := h
  have cut : l.flatten = (l.take 1024).flatten ++ (l.drop 1024).flatten := by rw [← List.flatten_append, List.take_append_drop]
  have e1 : paid p l.flatten = (l.take 1024).flatten := by
    rw [paid, ahead_run _ _ c]; exact (congrArg (List.take _) cut).trans List.take_left
  have e2 : unpaid p l.flatten = (l.drop 1024).flatten := by
    rw [unpaid, ahead_run _ _ c]; exact (congrArg (List.drop _) cut).trans List.drop_left
  refine ⟨⟨_, List.length_take_le .., ⟨_, rfl, e1, fun x hx => c x (List.mem_of_mem_take hx)⟩, fun lt => ?_⟩,
    _, _, rfl, e2, fun x hx => c x (List.mem_of_mem_drop hx)⟩
  rw [e2, List.drop_of_length_le (by simp at lt; omega)]; rfl
theorem paid_short {n} {o : Bytes} (le : n ≤ 1024) (h : Run p n o) : paid p o = o ∧ unpaid p o = [] := by
  obtain ⟨l, rfl, rfl, c⟩ := h
  rw [paid, unpaid, ahead_run _ _ c, List.take_of_length_le le]
  exact ⟨List.take_length, List.drop_length⟩
theorem send_runs {o : List Bytes} (h : Runs p o) (S : ℕ) : Runs p (afterPaying p S o) := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx
  split
  exacts [(paid_run (h _ (List.getElem_mem _))).2, h _ (List.getElem_mem _)]
/-- Each debt is kept, with more behind it. -/
def Grows (o o' : List Bytes) : Prop := ∀ j : ℕ, o[j]! <+: o'[j]!
theorem Grows.refl (o : List Bytes) : Grows o o := fun _ => List.prefix_rfl
theorem Grows.trans {a c d : List Bytes} (h : Grows a c) (k : Grows c d) : Grows a d := fun j => (h j).trans (k j)
theorem Grows.of {o o' : List Bytes} (h : ∀ j (hj : j < o.length), ∃ y ∈ o'[j]?, o[j] <+: y) : Grows o o' := fun j => by
  by_cases c : j < o.length
  · obtain ⟨y, hy, k⟩ := h j c
    rw [getElem!_pos o j c, List.getElem!_eq_getElem?_getD, Option.mem_def.1 hy]; exact k
  · rw [getElem!_neg o j c]; exact List.nil_prefix
theorem grows_all (o : List Bytes) (e : Bytes) : Grows o (o.map (· ++ e)) :=
  .of fun j hj => ⟨o[j] ++ e, by simp [hj], List.prefix_append ..⟩
theorem grows_signers {e : ℕ → Bytes} : ∀ (L : List (ℕ × ℕ)) (o), Grows o (L.foldl (fun o x => o.modify x.1 (· ++ e x.2)) o)
  | [], o => .refl o
  | x :: L, o => Grows.trans (.of fun j hj => ⟨(o.modify x.1 (· ++ e x.2))[j]'(by simpa using hj), List.getElem?_eq_getElem _, by
      rw [List.getElem_modify]; split
      exacts [List.prefix_append .., List.prefix_rfl]⟩) (grows_signers L _)
theorem spend_grows (kind : ℕ) (x : Ident) : Grows b.owed (b.spend kind x).owed := by
  unfold Board.spend
  dsimp only
  cases b.batches[List.findIdx _ b.batches]?
  · exact .refl _
  · simp only [Option.elim]; split
    exacts [grows_all _ _, .refl _]
theorem ends_grows (f : Live) (k : ℕ) : Grows b.owed (b.ends g f k).owed := by
  have fold : ∀ (L : List ((Ident × Ident) × ℕ)) (c : Board) (masked : ℕ), Grows c.owed (L.foldl (init := c) fun b x =>
      let b := if x.2 < k then b.spend 0 x.1.1 else b
      if Three g.profile ∧ x.2 < masked then b.spend 1 x.1.2 else b).owed := fun L => by
    induction L with
    | nil => exact fun _ _ => .refl _
    | cons x L ih =>
      intro c masked
      rw [List.foldl_cons]
      refine Grows.trans ?_ (ih _ masked)
      dsimp only
      split_ifs
      exacts [Grows.trans (spend_grows _ _) (spend_grows _ _), spend_grows _ _, spend_grows _ _, .refl _]
  unfold Board.ends
  dsimp only
  refine Grows.trans ?_ (spend_grows _ _)
  exact fold f.positions.zipIdx.reverse { b with
      attempts := (f.positions.drop k).map Prod.fst ++ b.attempts
      kits := (if Three g.profile then (f.positions.drop (max k (f.named + f.asked))).map Prod.snd else []) ++ b.kits } (max k (f.named + f.asked))
theorem owe_grows (e : ℕ → Bytes) : Grows b.owed (b.oweSigners e).owed := grows_signers _ _
theorem close_grows (f : Live) : Grows b.owed (b.close g f).owed := by
  unfold Board.close Board.show; split <;> exact Grows.trans (owe_grows _) (ends_grows _ _)
theorem show_grows (f : Live) (keys) : Grows b.owed (b.show g f keys).owed := by
  unfold Board.show; exact Grows.trans (owe_grows _) (ends_grows _ _)
theorem abandon_grows : Grows b.owed (b.abandon g).owed := by
  unfold Board.abandon
  rcases b.run with _ | f
  exacts [.refl _, close_grows (b := { b with run := none }) f]
theorem paid_led {o owed : List Bytes} (h : Runs p owed) (gr : Grows o owed) {S j : ℕ} (hj : j ∈ rising S) :
    ∃ n ≤ 1024, Run p n (paid p owed[j]!) ∧ o[j]! <+: paid p owed[j]! ++ (afterPaying p S owed)[j]! ∧ (n < 1024 → (afterPaying p S owed)[j]! = []) := by
  have e : (afterPaying p S owed)[j]! = unpaid p owed[j]! := by
    simp only [afterPaying, getElem!_def, List.getElem?_mapIdx, (mem_rising.1 hj).2, if_true]
    cases owed[j]? <;> simp [unpaid, default]
  have run : ∃ n, Run p n owed[j]! := by
    by_cases c : j < owed.length
    · rw [getElem!_pos owed j c]; exact h _ (List.getElem_mem c)
    · rw [getElem!_neg owed j c]; exact ⟨0, run_nil⟩
  obtain ⟨n, le, r, z⟩ := (paid_run run).1
  exact ⟨n, le, r, by rw [e, paid, unpaid, List.take_append_drop]; exact gr j, e ▸ z⟩
theorem send_led {o : List Bytes} {e : Bytes} (h : Runs g.profile b.owed) (gr : Grows o b.owed) (S : ℕ) :
    List.Forall₂ (fun j y => ∃ n ≤ 1024, ∃ u, Run g.profile n u ∧ o[j]! <+: u ++ (b.send g S e).2.owed[j]! ∧
      (n < 1024 → (b.send g S e).2.owed[j]! = []) ∧ y = u ++ e) (rising S) (b.send g S e).1 :=
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ hj => let ⟨n, le, r, k, z⟩ := paid_led h gr hj; ⟨n, le, _, r, k, z, rfl⟩)
theorem ends_index (f : Live) (k : ℕ) : (b.ends g f k).index = b.index := by
  have one (c : Board) (kind x) : (c.spend kind x).index = c.index := by rw [spend_eq]; split <;> [rfl; (split_ifs <;> rfl)]
  have fold (step : Board → (Ident × Ident) × ℕ → Board) (hs : ∀ c x, (step c x).index = c.index) (l : List _) : ∀ c, (l.foldl step c).index = c.index := by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => exact fun c => (ih _).trans (hs c a)
  unfold Board.ends
  dsimp only
  rw [one]
  exact fold _ (fun c x => by split_ifs <;> simp only [one]) _ _
theorem close_index (f : Live) : (b.close g f).index = b.index := by unfold Board.close Board.show; split <;> exact ends_index ..
theorem resume_led {c : Board} (h : Owing g c) (gr : Grows b.owed c.owed) (hi : c.index → Pulls g.profile 4) : Led g.profile b (c.resume g) := by
  unfold Board.resume
  split
  swap
  · rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  rename_i S μ task _
  dsimp only
  split
  · rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  split
  · rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  refine ⟨S, μ, fun _ => _, task, ?_, send_led (b := c.taken g _) h.2 gr _⟩
  cases e : c.index
  · exact ⟨by simp [formEntry, listEntry, le_one'], .inl ⟨fun _ => rfl, .inl (by simp [formEntry, listEntry, le_one', byteAt])⟩⟩
  · exact ⟨by simp [formEntry, le_one'], .inl ⟨fun _ => rfl, .inr ⟨hi e, rfl⟩⟩⟩
theorem resume_owing (h : Owing g b) : Owing g (b.resume g).2 := by
  have taken : ∀ k, ∀ x ∈ (b.taken g k).unspent g, x ∈ b.unspent g := fun k x hx => by
    simp only [Board.unspent, Board.taken, List.mem_append, List.mem_map] at hx ⊢
    rcases hx with ((⟨y, hy, e⟩ | ⟨y, hy, e⟩) | ⟨y, hy, e⟩) | hx
    · exact .inl (.inl (.inl ⟨y, List.mem_of_mem_drop hy, e⟩))
    · exact .inl (.inl (.inr ⟨y, by split at hy; exacts [List.mem_of_mem_drop hy, hy], e⟩))
    · exact .inl (.inr ⟨y, List.mem_of_mem_tail hy, e⟩)
    · exact .inr hx
  unfold Board.resume
  split
  swap
  · exact h
  rename_i run
  dsimp only
  split
  · exact h
  rename_i coin hc
  split
  · exact ⟨fun x hx => h.1 x (taken _ x hx), h.2⟩
  refine ⟨fun x hx => h.1 x ?_, send_runs h.2 _⟩
  simp only [Board.unspent, Option.elim, List.mem_append, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with hx | rfl | ⟨y, hy, hx⟩
  · exact taken _ x (by simp only [Board.unspent, List.mem_append]; exact .inl hx)
  · simp [Board.unspent, List.mem_of_mem_head? (Option.filter_eq_some_iff.1 hc).1]
  · obtain ⟨a, c⟩ := List.of_mem_zip (List.mem_of_mem_take hy)
    rcases hx with rfl | hx
    · simp [Board.unspent, a]
    · split at hx
      · rw [if_pos ‹_›] at c; obtain rfl := List.mem_singleton.1 hx; simp [Board.unspent, c]
      · cases hx
theorem abandon_owing (fit : FitBoard g.profile b) (h : Owing g b) : Owing g (b.abandon g) := by
  unfold Board.abandon
  rcases e : b.run with _ | f
  · exact h
  · exact close_owing (by rw [← e]; exact h) rfl (fun t ht => (fit.task t ht).2) fun z => ((fit_cases (fit.run f e).2).2.2.1 z).due

end Refine.Frazil.Fit
