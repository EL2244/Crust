import MoulinCores.Witness.Engine.First.Honest.BatchesLift

/-! # What the moves of batches change, and the memory of the first kind along them -/
noncomputable section
namespace MoulinCores.Run.First.Honest.Batches
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First
open SeedEngine.Setting hiding w B A E K F top deep star θ
open Run.Honest (Meet order)
variable {p : Profile} {F : Frame p} {panel : p.Crew → Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts}
  {H : Bytes → Out} {T : (z : Wire.First.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key}
  {b : F.Home ∅ C'} {f : (F.setting ∅ C').Func} {j : p.Party} {o : F.Order}

/-- The party has joined the name. -/
def Has (rid : F.Dg) (f : (F.setting ∅ C').Func) (l : p.Party) : Prop := ((f.records rid).bind (·.priv l)).isSome
theorem host_any (w) : ∃ y f', Run.Honest.host X.profile X.matching hash (.inl (.start j (.inl o) w)) f = .pure (y, f') ∧
    ∀ l, l ≠ j ∨ y = none → Has (hash (.name (.inl o))) f' l → Has (hash (.name (.inl o))) f l := by
  suffices ∃ u : Option (F.Dg × ℕ) × _, Run.Honest.host X.profile X.matching hash (.inl (.start j (.inl o) w)) f = .pure u ∧
      ∀ l, l ≠ j ∨ u.1 = none → Has (hash (.name (.inl o))) u.2 l → Has (hash (.name (.inl o))) f l from this.elim fun u h => ⟨u.1, u.2, h⟩
  simp only [Run.Honest.host, user]
  split
  · exact ⟨_, rfl, fun _ _ => id⟩
  split_ifs
  swap
  · exact ⟨_, rfl, fun _ _ => id⟩
  refine ⟨ite _ _ _, rfl, fun l hl => ?_⟩
  split_ifs at hl ⊢
  · have ne : l ≠ j := hl.resolve_right nofun
    simp only [Has, Func.note, update_self, Option.bind_some, update_of_ne ne]
    cases f.records (hash (.name (.inl o))) <;> simp
  · exact id
theorem join_facts {s s' : F.Front} (h : s.join N ∅ j o = some s') : s'.salts = s.salts ∧ s'.batch = s.batch ∧ s.desk.book.status j (s.number o) = .idle ∧
    s'.desk.book.status = update s.desk.book.status j (update (s.desk.book.status j) (s.number o) .joined) ∧
    ∃ l, s'.desk.book.requests = s.desk.book.requests ++ l := by
  have li : (s.list o).salts = s.salts ∧ (s.list o).batch = s.batch ∧ (s.list o).desk.book.status = s.desk.book.status ∧
      ∃ l, (s.list o).desk.book.requests = s.desk.book.requests ++ l := by
    unfold Frame.Front.list; split_ifs
    exacts [⟨rfl, rfl, rfl, [], by simp⟩, ⟨rfl, rfl, rfl, _, rfl⟩, ⟨rfl, rfl, rfl, _, rfl⟩]
  unfold Frame.Front.join at h
  dsimp only at h
  split_ifs at h with z
  cases h
  obtain ⟨l₁, l₂, l₃, l₄⟩ := li
  generalize s.list o = u at *
  have : u.desk.book.status j (s.number o) = .idle ∧ (u.local' N ∅ (.act (s.number o) (.join j))).2.requests = u.desk.book.requests ∧
      (u.local' N ∅ (.act (s.number o) (.join j))).2.status = update u.desk.book.status j (update (u.desk.book.status j) (s.number o) .joined) := by
    have z := z.1
    unfold Frame.Front.local' at z ⊢
    simp only [Book.step] at z ⊢
    cases hk : u.desk.book.key <;> cases hr : u.desk.book.requests[s.number o]? <;> simp only [hk, hr] at z ⊢ <;> try cases z
    simp only [Book.act] at z ⊢
    split_ifs at z ⊢ with g
    · exact ⟨g.2.1, rfl, rfl⟩
    · cases z
  exact ⟨l₁, l₂, l₃ ▸ this.1, l₃ ▸ this.2.2, l₄.imp fun _ e => this.2.1.trans e⟩
theorem base_start {r} (hr : r ∈ (base X N H hash key (.inr (.start j (.inl o))) (b, f)).support) :
    (r.2.1.toFront = b.toFront ∨ j ∈ p.signers o.crew ∧ b.join N ∅ j o = some r.2.1.toFront) ∧
    ∀ l, l ≠ j ∨ r.1 = none → Has (hash (.name (.inl o))) r.2.2 l → Has (hash (.name (.inl o))) f l := by
  rw [base, Run.Honest.step_turn, Frame.turn] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  split_ifs at hu with sg
  · split at hu
    · rw [mem_lawWith_pure.1 hu]; exact ⟨.inl rfl, fun _ _ => id⟩
    next s' js =>
    simp only [Run.Honest.plain_bind, Run.Honest.plain_port] at hu
    rw [show Run.Honest.plain H _ (sample _) = sample _ from via_sample .., lawWith_sample_seq, PMF.mem_support_bind_iff] at hu
    obtain ⟨y, -, hu⟩ := hu
    obtain ⟨a, f', e, h⟩ := host_any (X := X) (hash := hash) (f := f) (j := j) (o := o) fun a => image key.1.2 (y a)
    rw [lawWith_seq] at hu
    erw [lawWith_call, e, PMF.pure_bind] at hu
    cases a <;> rw [mem_lawWith_pure.1 hu]
    exacts [⟨.inl rfl, h⟩, ⟨.inr ⟨sg, js⟩, h⟩]
  · obtain ⟨a, f', e, h⟩ := host_any (X := X) (hash := hash) (f := f) (j := j) (o := o) 0
    rw [Run.Honest.plain_map, Run.Honest.plain_port, lawWith_map] at hu
    erw [lawWith_call, e, PMF.pure_map] at hu
    rw [(PMF.mem_support_pure_iff ..).1 hu]; exact ⟨.inl rfl, h⟩
theorem base_draw {r} (hr : r ∈ (base X N H hash key (.inr (.draw j)) (b, f)).support) : r.2.1.desk = b.desk ∧ r.2.1.orders = b.orders := by
  rw [base, Run.Honest.step_turn, Frame.turn] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  split_ifs at hu
  · rw [mem_lawWith_pure.1 hu]; exact ⟨rfl, rfl⟩
  · rw [Run.Honest.plain_map, lawWith_map] at hu
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
theorem base_engine {z r} (hr : r ∈ (base X N H hash key (.inr (.engine z)) (b, f)).support) : r.2.1 = b := by
  rw [base, Run.Honest.step_engine] at hr
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
theorem base_collect {m r} (hr : r ∈ (base X N H hash key (.inr (.collect j m)) (b, f)).support) : (¬ r.1 ∧ r.2.1 = b) ∨
    r.1 ∧ r.2.1.orders = b.orders ∧ ∃ n, b.runs j m = some n ∧ r.2.1.desk.book.status = update b.desk.book.status j (update (b.desk.book.status j) n .passed) := by
  rw [base, Run.Honest.step_turn, Frame.turn] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  split at hu
  · next n q e =>
    split_ifs at hu
    · rw [Run.Honest.plain_bind, mem_lawWith_seq] at hu
      obtain ⟨⟨_ | y, _⟩, -, hu⟩ := hu <;> rw [mem_lawWith_pure.1 hu]
      · exact .inl ⟨id, rfl⟩
      · obtain ⟨n', e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨_, -, e₂⟩ := Option.map_eq_some_iff.1 e₂
        cases e₂
        exact .inr ⟨trivial, rfl, _, e₁, rfl⟩
    · rw [mem_lawWith_pure.1 hu]; exact .inl ⟨id, rfl⟩
  · rw [mem_lawWith_pure.1 hu]; exact .inl ⟨id, rfl⟩

/-! ## The memory of the first kind -/
variable (c) in
/-- Before deposits and tests: signers help in no run, and passed batches are named. -/
structure Calm (χ : F.Weights) (B : Book p) (m : More F) : Prop where
  same : m.key = (dealt χ).named ∧ m.taken = ∅ ∧ m.checked = ∅ ∧ m.answered = ∅ ∧ m.deposited = ∅
  signers : ∀ j ∈ p.signers c, m.helps j = fun _ => none
  named : ∀ n, (m.named n = none ∨ m.named n = some fun _ => {}) ∧ ((∃ j, B.status j n = .passed) → m.named n = some fun _ => {})
variable {χ : F.Weights} {hp : p.Party → ℕ → Option F.Order} {os : List F.Order}
variable (c χ hp os) in
/-- No party joins. -/
def Quiet (b : F.Home ∅ C') (_ : (F.setting ∅ C').Func) (m : More F) : Prop := Calm c χ b.desk.book m ∧ m.helps = hp ∧ b.orders = os
theorem mem_lift {x s r} (h : r ∈ (step panel X N H T hash key x s).support) : r ∈ (lawWith (step panel X N H T hash key) (ask x) s).support := by
  rwa [ask, lawWith_call]
theorem lifts_draw (j) : Lifts panel X N H T hash key (Quiet c χ hp os) (.inr (.draw j)) := fun s f i r hr =>
  ⟨s.more, by rw [Quiet, (base_draw hr).1, (base_draw hr).2]; exact i, mem_lift (by rw [step_draw]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)⟩
theorem lifts_engine (z) : Lifts panel X N H T hash key (Quiet c χ hp os) (.inr (.engine z)) := fun s f i r hr =>
  ⟨s.more, by rw [base_engine hr]; exact i, mem_lift (by rw [step_engine]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)⟩
theorem lifts_collect (hj : j ∈ p.signers c) (m) :
    Lifts panel X N H T hash key (Quiet c χ hp os) (.inr (.collect j m)) := fun s f i r hr => by
  refine ⟨_, ?_, mem_lift (by
    rw [step_collect (by simp [More.helping, i.1.signers j hj])]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)⟩
  rcases base_collect hr with ⟨a, e⟩ | ⟨a, eo, n, e, st⟩
  · rw [if_neg a, e]; exact i
  rw [if_pos a, e]
  refine ⟨⟨i.1.same, i.1.signers, fun n' => ?_⟩, i.2.1, eo.trans i.2.2⟩
  have old := i.1.named n'
  by_cases z : n' = n
  · subst z
    have : (s.more.name n' fun _ => {}).named n' = some fun _ => {} := by rcases old.1 with y | y <;> simp [More.name, y]
    exact ⟨.inr this, fun _ => this⟩
  · simp only [Option.elim, More.name, update_of_ne z, st]
    refine ⟨old.1, fun ⟨l, hl⟩ => old.2 ⟨l, ?_⟩⟩
    by_cases y : l = j
    · subst y; simpa [z] using hl
    · simpa [y] using hl
variable (c hash χ hp o) in
/-- While parties join the request `o` in their run `n + 1`. -/
structure Joins (n : ℕ) (b : F.Home ∅ C') (f : (F.setting ∅ C').Func) (m : More F) : Prop where
  calm : Calm c χ b.desk.book m
  pool : ∀ j, Pooled b.toFront j o
  salts : ∀ j ∈ F.preparers c, b.salts j = n + 1
  old : ∀ j k, k ≠ n + 1 → m.helps j k = hp j k
  new : ∀ j ∉ p.signers c, Has (hash (.name (.inl o))) f j → m.helps j (n + 1) = some o
theorem lifts_start {n} (hc : o.crew = c) (hj : j ∈ F.preparers c) : Lifts panel X N H T hash key (Joins c hash o χ hp n) (.inr (.start j (.inl o))) :=
  fun s f i r hr => by
  refine ⟨_, ?_, mem_lift (by rw [step_start (i.pool j)]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)⟩
  obtain ⟨fr, has⟩ := base_start hr
  have front : Calm c χ r.2.1.desk.book s.more ∧ (∀ l, Pooled r.2.1.toFront l o) ∧ r.2.1.salts = s.base.salts := by
    rcases fr with e | ⟨sg, e⟩
    · rw [show r.2.1.desk = s.base.desk from congrArg (·.desk) e, e]; exact ⟨i.calm, i.pool, rfl⟩
    obtain ⟨e₁, e₂, idle, st, l', rq⟩ := join_facts e
    have keep (l k) : r.2.1.desk.book.status l k = .passed ↔ s.base.desk.book.status l k = .passed := by
      rw [st]
      by_cases y : l = j
      · subst y
        by_cases z : k = s.base.number o
        · subst z; simp [idle]
        · simp [z]
      · simp [y]
    refine ⟨⟨i.calm.same, i.calm.signers, fun k => by simp only [keep]; exact i.calm.named k⟩, fun l a a' => ?_, e₁⟩
    obtain ⟨k, q, q₁, q₂, q₃, q₄, q₅⟩ := i.pool l a a'
    exact ⟨k, q, by rw [poolOf, e₂]; exact q₁, by rw [rq, List.getElem?_append_left (List.getElem?_eq_some_iff.1 q₂).1]; exact q₂, q₃, q₄, (keep l k).2 q₅⟩
  by_cases z : Option.isSome r.1 ∧ j ∉ p.signers c
  · have e : s.more.start s.base.toFront j (.inl o) = { s.more with helps := update s.more.helps j (update (s.more.helps j) (n + 1) (some o)) } := by
      rw [More.start, if_neg (hc ▸ z.2), show s.base.toFront.salts j = _ from i.salts j hj]
    rw [if_pos z.1, e]
    refine ⟨⟨front.1.same, fun l hl => (update_of_ne (ne_of_mem_of_not_mem hl z.2) ..).trans (i.calm.signers l hl), front.1.named⟩, front.2.1,
      front.2.2 ▸ i.salts, fun l k hk => ?_, fun l hl h => ?_⟩ <;> by_cases y : l = j
    · subst y; simpa [hk] using i.old l k hk
    · simpa [y] using i.old l k hk
    · subst y; simp
    · simpa [y] using i.new l hl (has l (.inl y) h)
  · have e : (if Option.isSome r.1 then s.more.start s.base.toFront j (.inl o) else s.more) = s.more := by
      split_ifs with y
      exacts [if_pos (hc ▸ not_not.1 fun x => z ⟨y, x⟩), rfl]
    rw [e]
    refine ⟨front.1, front.2.1, front.2.2 ▸ i.salts, i.old, fun l hl h => i.new l hl (has l ?_ h)⟩
    by_cases y : l = j
    · exact .inr (Option.not_isSome_iff_eq_none.1 fun x => z ⟨x, y ▸ hl⟩)
    · exact .inl y

end MoulinCores.Run.First.Honest.Batches
