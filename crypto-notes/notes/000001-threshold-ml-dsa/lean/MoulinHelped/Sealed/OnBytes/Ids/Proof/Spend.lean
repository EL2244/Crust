import MoulinHelped.Proof.Programs.All
import MoulinHelped.Sealed.Proof.Inner.Base
/-! # A batch serves at most 32 attempts

In the game of Probed/Model/Game, under any hooks and any draws of streams and dithers, the attempts that are spent are at most 32 for each
batch that a least honest signer has started. -/
noncomputable section
namespace MoulinHelped.Spend
open Classical Finset Common MoulinMajority Shared.Games Moulin.Proof
open Moulin.Proof.Box (X)
variable {G : Setup} {O Q α β σ : Type} {R : Q → Type}

/-! ## Programs -/
theorem lbind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (hp : Leaves P p) (h : ∀ a, P a → Leaves P' (k a)) :
    Leaves P' (p >>= k) := by
  induction p with
  | ret a => exact h a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem lany (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem lmono {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem lmap {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (hp : Leaves P p) (h : ∀ a, P a → P' (f a)) : Leaves P' (f <$> p) := by
  rw [map_eq_pure_bind]; exact lbind hp h
theorem lall {P' : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, P' (f a)) : Leaves P' (f <$> p) := lmap (lany p) fun a _ => h a
theorem sum_set {f : α → ℕ} {l : List α} {c : ℕ} {a : α} (h : l[c]? = some a) (b : α) : ((l.set c b).map f).sum + f a = (l.map f).sum + f b := by
  induction l generalizing c with
  | nil => cases h
  | cons x l ih =>
    rcases c with _ | c
    · cases h; simp; omega
    · have := ih (c := c) h; simp at this ⊢; omega

/-- Each value with which the steps can end meets P. -/
def Ends (P : β → Prop) : PartySteps G O Q R β → Prop
  | .done b => P b | .fail => True | .send _ k => ∀ r l, Ends P (k r l) | .ask _ k => ∀ y, Ends P (k y)
theorem Ends.bind {P : α → Prop} {P' : β → Prop} {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (h : Ends P p)
    (hf : ∀ a, P a → Ends P' (f a)) : Ends P' (p >>= f) := by
  induction p with
  | done a => exact hf a h
  | fail => trivial
  | send _ _ ih => exact fun r l => ih r l (h r l)
  | ask _ _ ih => exact fun y => ih y (h y)
theorem Ends.any (p : PartySteps G O Q R α) : Ends (fun _ => True) p := by
  induction p with
  | done | fail => trivial
  | send _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem Ends.after {P' : β → Prop} (p : PartySteps G O Q R α) {f : α → PartySteps G O Q R β} (hf : ∀ a, Ends P' (f a)) : Ends P' (p >>= f) :=
  (Ends.any p).bind fun a _ => hf a
theorem ends_nil (p : PartySteps G O Q R α) : Ends (fun b : Option β => b = none) ((fun _ => none) <$> p) := Ends.after p fun _ => rfl
theorem assign_length : ∀ (c : List (Relation Affine)) n, (assign c n).1.length = c.length
  | [], _ => rfl
  | _ :: l, _ => congrArg (· + 1) (assign_length l _)
theorem ends_openings (P : Plan) (t : Task G) (i : Party G) {top} {last : β → Prop} (p : Program Affine β) :
    ∀ n s cl pr seen m x, p.Within top last n s cl pr → Ends (fun r => last r.1) (P.openings t i p n seen m x) := by
  induction p with
  | done b => exact fun _ _ _ _ _ _ _ h => h
  | fail => exact fun _ _ _ _ _ _ _ _ => trivial
  | step c k ih => exact fun n s cl pr seen m x h r _ => ih _ _ _ _ _ _ _ _ (h.2.2.2.2.2.2 _ (by simp [assign_length]))
/-- No attempt from 32 on is revealed. -/
def Told (f : ℕ → Option α) : Prop := ∀ τ, f τ ≠ none → τ < 32
theorem ends_party (hG : G.Ok) {t : Task G} (ok : t.Ok) (j : Party G) : Ends (fun κ => Told κ.revealed) (t.plan.party t j) := by
  have few : t.attempts ≤ 32 := by
    rcases t with _ | ⟨S, key, K, a, b, c⟩ | _
    exacts [Nat.zero_le _, ok.2.2.2.2.1, Nat.zero_le _]
  refine Ends.after _ fun _ => ?_
  split_ifs with h h'
  · refine Ends.after _ fun _ => Ends.after _ fun _ => Ends.after _ fun _ => Ends.after _ fun _ => Ends.after _ fun _ => Ends.after _ fun _ =>
      Ends.after _ fun _ τ u => ?_
    by_contra c
    exact u (by dsimp only; rw [if_neg (by omega)]; rfl)
  · refine Ends.after _ fun _ => Ends.after _ fun ⟨r, _⟩ => Ends.after _ fun _ => ?_
    refine (ends_openings _ t j _ _ _ _ _ _ _ _ ((planned G hG t ok (not_not.1 h)).within r.sum r)).bind fun _ u => ?_
    exact Ends.after _ fun _ => Ends.after _ fun _ τ v => (u.2 τ (Option.isSome_iff_ne_none.2 v)).1.trans_le few
  · exact Ends.after _ fun _ => Ends.after _ fun _ _ u => (u rfl).elim

/-! ## After the commit point -/
def Few (b : Option ReadyBatch) : Prop := ∀ p ∈ b, Told p.image
def left (p : ReadyBatch) : ℕ := #((range 32).filter (p.image · ≠ none))
theorem left_le (p : ReadyBatch) : left p ≤ 32 := (card_filter_le ..).trans (card_range _).le
/-- The attempts that a run holds, or can come to hold, at a least honest signer. -/
def cap (a : OnlineRun G) : ℕ := if a.transcript.task.IsSpender a.party then
  a.result.join.elim 0 left + if ∀ k ∈ a.wait, ∀ r l, Ends (· = none) (k r l) then 0 else 32 else 0
def Sane (s : State G) : Prop := ∀ a ∈ s.runs, Few a.result.join ∧ ∀ k ∈ a.wait, ∀ r l, Ends Few (k r l)
def used (s : State G) : ℕ := s.attemptsSpent + (s.runs.map cap).sum
def price (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) : ℕ := if a.transcript.task.IsSpender a.party ∧ ¬ Ends (· = none) p then 32 else 0
theorem few_nil (p : PostCommit G α) : Ends Few ((fun _ => none) <$> p) := Ends.after p fun _ _ m => nomatch m
theorem few_load (t : Task G) (j key word) {told} (h : Told told) : Ends Few (some <$> openMaskedKey t j key word told) := by
  have : Ends (fun p : ReadyBatch => Told p.image) (openMaskedKey t j key word told) := by
    unfold openMaskedKey
    refine Ends.after _ fun _ => Ends.after _ fun _ => ?_
    exact fun τ v => h τ fun c => v (by simp [c])
  refine this.bind fun p v => ?_
  rintro _ ⟨⟩; exact v
/-- The hooks pass calls on, add nothing before a step, and keep runs and counts under a pad. -/
structure Bare (η : Hooks G (Prog Q R)) : Prop where
  (lift : ∀ {α : Type} {P : α → Prop} {p : X α}, Leaves P p → Leaves P (η.lift p)) (before : ∀ a x s, η.before a x s = pure s)
  (pad : ∀ a f x s, Leaves (fun y => y.2.runs = s.runs ∧ y.2.attemptsSpent = s.attemptsSpent) (η.pad a f x s))
variable {η : Hooks G (Prog Q R)}
theorem Sane.set {s s' : State G} (h : Sane s) {c b} (e : s'.runs = s.runs.set c b) (hb : Few b.result.join ∧ ∀ k ∈ b.wait, ∀ r l, Ends Few (k r l)) :
    Sane s' := fun a m => (List.mem_or_eq_of_mem_set (e ▸ m)).elim (h a) (· ▸ hb)
theorem settle_late (hη : Bare η) (c : ℕ) (a : OnlineRun G) (w : a.wait = none) (p : PostCommit G (Option ReadyBatch)) :
    ∀ s : State G, s.runs[c]? = some a → Sane s → Ends Few p →
      Leaves (fun r => Sane r.2 ∧ used r.2 ≤ used s + price a p) (State.settle η c p s) := by
  induction p with
  | done b =>
    intro s ha h e
    have m : s.runs.modify c (·.ready b) = s.runs.set c { a with result := b.map some, own := (a.ready b).own } := by
      rw [List.modify_eq_set_getElem?, ha]; cases b <;> rfl
    refine ⟨h.set m ⟨by cases b; exacts [nofun, e], by simp [w]⟩, ?_⟩
    have := sum_set (f := cap) ha { a with result := b.map some, own := (a.ready b).own }
    have : cap { a with result := b.map some, own := (a.ready b).own } ≤ price a (.done b) := by
      simp only [cap, price, w, Ends]
      rcases b with _ | p
      · simp
      · have := left_le p; split_ifs <;> simp_all
    simp only [used, m]; omega
  | fail => exact fun s _ h _ => ⟨h, Nat.le_add_right ..⟩
  | ask x k ih =>
    intro s ha h e
    unfold State.settle
    rw [ha]
    refine lbind (P := fun y => y.2.runs = s.runs ∧ y.2.attemptsSpent = s.attemptsSpent) (hη.lift ?_) fun y u => ?_
    · cases x <;> first | exact lall _ fun _ => ⟨rfl, rfl⟩ | exact ⟨rfl, rfl⟩
    refine lmono (ih y.1 y.2 (u.1 ▸ ha) (fun b m => h b (u.1 ▸ m)) (e _)) fun r v => ⟨v.1, v.2.trans (Nat.add_le_add ?_ ?_)⟩
    · simp only [used, u.1, u.2, le_refl]
    · unfold price; split_ifs with x y
      exacts [le_rfl, (y ⟨x.1, fun z => x.2 (z _)⟩).elim, Nat.zero_le _, le_rfl]
  | send f k ih =>
    intro s ha h e
    unfold State.settle
    rw [ha]
    simp only [Option.elim, hη.before, pure_bind, ha, Option.getD_some]
    refine ⟨h.set rfl ⟨(h a (List.mem_of_getElem? ha)).1, by rintro _ ⟨⟩; exact e⟩, ?_⟩
    have := sum_set (f := cap) ha (a.send f (f.body a.own.2) k s.tags).1
    have : cap (a.send f (f.body a.own.2) k s.tags).1 ≤ cap a + price a (.send f k) := by
      by_cases L : a.transcript.task.IsSpender a.party <;> by_cases N : ∀ r l, Ends (· = none) (k r l) <;> simp only [cap, price, w, Ends, Run.send, L, N] <;> simp [N]
    simp only [used]; omega
theorem enter_late (hη : Bare η) (e : Entry G) (he : Told e.revealed) (s : State G) (h : Sane s) :
    Leaves (fun r => Sane r.2 ∧ used r.2 ≤ used s + if e.transcript.task.IsSpender e.party ∧ e.transcript.task.cap.1 = 1 then 32 else 0) (State.enter η e s) := by
  have go (own : OutputShares) (p : PostCommit G (Option ReadyBatch)) (u : Ends Few p) (u' : e.transcript.task.cap.1 ≠ 1 → Ends (· = none) p) :
      Leaves (fun r => Sane r.2 ∧ used r.2 ≤ used s + if e.transcript.task.IsSpender e.party ∧ e.transcript.task.cap.1 = 1 then 32 else 0)
        (State.settle η s.runs.length p { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, own), [], none, none⟩] }) := by
    refine lmono (settle_late hη _ ⟨e.party, e.transcript, (e.runNo, own), [], none, none⟩ rfl _ _ (by simp) (fun a m => ?_) u) fun r v =>
      ⟨v.1, v.2.trans (Nat.add_le_add ?_ ?_)⟩
    · exact (List.mem_append.1 m).elim (h a) fun m => by rw [List.mem_singleton.1 m]; exact ⟨nofun, nofun⟩
    · simp [used, cap]
    · unfold price; split_ifs with x z
      exacts [le_rfl, (x.2 (u' fun c => z ⟨x.1, c⟩)).elim, Nat.zero_le _, le_rfl]
  obtain ⟨j, ⟨t, past⟩, n₁, n₂, told, out⟩ := e
  cases t with
  | keygen => exact lbind (lall (P' := fun y : OutputShares × PostCommit G (Option ReadyBatch) => Ends Few y.2 ∧ Ends (· = none) y.2) _ fun _ =>
      ⟨few_nil _, ends_nil _⟩) fun y u => go _ _ u.1 fun _ => u.2
  | batch => exact go _ _ (few_load _ _ _ _ he) fun c => (c rfl).elim
  | reshare => exact go _ _ (few_nil _) fun _ => ends_nil _
theorem take_wait {H : Type} {a : Run G H O Q R β} {tags apart r p y} (h : a.take tags apart r p = some y) :
    ∃ k ∈ a.wait, ∀ q, y = .inr q → ∃ l, q = k r l := by
  unfold Run.take at h
  rcases hk : a.wait with _ | k
  · simp [hk] at h
  rcases hl : a.log.head? with _ | ⟨s, b⟩
  · simp [hk, hl] at h
  simp only [hk, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  refine ⟨k, rfl, fun q e => ?_⟩
  subst e
  have go {m : Option (Party G)} {l} (h : m.elim (.inr (k r l)) (fun j => .inl (.complaint j)) = (.inr q : Response G ⊕ _)) : ∃ l, q = k r l := by
    cases m <;> cases h
    exact ⟨_, rfl⟩
  split_ifs at h <;> exact go h
theorem fast_late (hη : Bare η) (c : ℕ) (x : Vals) (p : PostCommit G Unit) :
    ∀ s : State G, Sane s → Leaves (fun r => Sane r.2 ∧ used r.2 ≤ used s) (State.fastSettle η c x p s) := by
  induction p with
  | done | fail => exact fun s h => ⟨h, le_rfl⟩
  | ask z k ih =>
    intro s h
    unfold State.fastSettle
    rcases s.runs[c]? with _ | a
    · exact ⟨h, le_rfl⟩
    refine lbind (P := fun y => y.2.runs = s.runs ∧ y.2.attemptsSpent = s.attemptsSpent) (hη.lift ?_) fun y u => ?_
    · cases z <;> first | exact lall _ fun _ => ⟨rfl, rfl⟩ | exact ⟨rfl, rfl⟩
    exact lmono (ih y.1 y.2 fun b m => h b (u.1 ▸ m)) fun r v => ⟨v.1, v.2.trans (by simp only [used, u.1, u.2, le_refl])⟩
  | send f k ih =>
    intro s h
    unfold State.fastSettle
    rcases ha : s.runs[c]? with _ | a
    · exact ⟨h, le_rfl⟩
    refine lmap (hη.pad a f x s) fun ⟨v, s'⟩ u => ⟨h.set (b := { a with log := (f, { sum := v }) :: a.log }) (congrArg (List.set · c _) u.1) (h a (List.mem_of_getElem? ha)), ?_⟩
    have e : ((s.runs.set c { a with log := (f, { sum := v }) :: a.log }).map cap).sum + cap a = _ + cap a := sum_set (f := cap) ha _
    dsimp only at u
    simp only [used, u.1, u.2]; omega
/-- The start of a phase on the attempts ts moves them from the batch to the count. -/
theorem opened_late {s : State G} (h : Sane s) {c a pool} (ha : s.runs[c]? = some a) (hp : a.result = some (some pool)) {ts : List ℕ}
    (up : ts.Pairwise (· < ·)) (held : ∀ τ ∈ ts, pool.image τ ≠ none) (d : Transcript G) : let s' : State G := { s with
      attemptsSpent := s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0
      runs := s.runs.set c { a with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } ++ [⟨a.party, d, a.own, [], none, none⟩] }
    Sane s' ∧ used s' ≤ used s := by
  have sa := h a (List.mem_of_getElem? ha)
  have told : Told pool.image := sa.1 pool (by simp [hp])
  let rest : ReadyBatch := { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }
  let b : OnlineRun G := { a with result := some (some rest) }
  let n : OnlineRun G := ⟨a.party, d, a.own, [], none, none⟩
  have e := sum_set (f := cap) ha b
  have less : left rest + ts.length ≤ left pool := by
    have dis : Disjoint ((range 32).filter (rest.image · ≠ none)) ts.toFinset := disjoint_left.2 fun τ u v =>
      (mem_filter.1 u).2 (if_pos (List.mem_toFinset.1 v))
    rw [← List.toFinset_card_of_nodup (up.imp Nat.ne_of_lt), left, left, ← card_union_of_disjoint dis]
    refine card_le_card fun τ u => (mem_union.1 u).elim (fun u => mem_filter.2 ⟨(mem_filter.1 u).1, fun c => (mem_filter.1 u).2 (by simp [rest, c])⟩) fun u => ?_
    have := held τ (List.mem_toFinset.1 u)
    exact mem_filter.2 ⟨mem_range.2 (told τ this), this⟩
  refine ⟨fun x m => ?_, ?_⟩
  · rcases List.mem_append.1 m with m | m
    · refine (List.mem_or_eq_of_mem_set m).elim (h x) fun m => m ▸ ⟨?_, sa.2⟩
      rintro _ ⟨⟩ τ u
      exact told τ fun c => u (by simp [c])
    · rw [List.mem_singleton.1 m]; exact ⟨nofun, nofun⟩
  · have : cap b + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ cap a := by
      simp only [cap, b, hp, Option.join_some, Option.elim]; split_ifs <;> omega
    have : cap n = 0 := by simp [cap, n]
    simp only [used, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    change _ + _ + ((List.map cap (s.runs.set c b)).sum + cap n) ≤ _
    omega
theorem answer_late (hη : Bare η) (x : OnlineMove G) (s : State G) (h : Sane s) :
    Leaves (fun r => Sane r.2 ∧ used r.2 ≤ used s) (State.answer η x s) := by
  cases x with
  | ora z => exact lall _ fun _ => ⟨h, le_rfl⟩
  | look => exact ⟨h, le_rfl⟩
  | next c r p =>
    simp only [State.answer]
    split
    swap; · exact ⟨h, le_rfl⟩
    next a ha =>
    split
    swap; · exact ⟨h, le_rfl⟩
    next y hy =>
    obtain ⟨k, hk, hq⟩ := take_wait hy
    have sa := h a (List.mem_of_getElem? ha)
    let b : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
    have h' : Sane { s with runs := s.runs.set c b } := h.set rfl ⟨sa.1, nofun⟩
    have e := sum_set (f := cap) ha b
    rcases y with y | q
    · refine ⟨h', ?_⟩
      have : cap b ≤ cap a := by simp only [cap, b]; split_ifs <;> simp_all
      show _ + ((s.runs.set c b).map cap).sum ≤ used s
      simp only [used]; omega
    · obtain ⟨l, rfl⟩ := hq q rfl
      refine lmono (settle_late hη c b rfl _ _ (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) h' (sa.2 k hk r l)) fun y v => ⟨v.1, v.2.trans ?_⟩
      have : cap b + price b (k r l) ≤ cap a := by
        by_cases L : a.transcript.task.IsSpender a.party
        swap; · simp [cap, price, b, L]
        by_cases N : Ends (· = none) (k r l)
        · simp [cap, price, b, L, N]
        · have : ¬ ∀ k ∈ a.wait, ∀ r l, Ends (· = none) (k r l) := fun c => N (c k hk r l)
          simp only [cap, price, b, L, N, if_neg this]; simp
      show _ + ((s.runs.set c b).map cap).sum + price b (k r l) ≤ used s
      simp only [used]; omega
  | sign c ts msg =>
    simp only [State.answer]
    split
    swap; · exact ⟨h, le_rfl⟩
    next a ha =>
    split
    swap; · exact ⟨h, le_rfl⟩
    next pool hp =>
    generalize hm : s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) = met
    split
    swap; · exact ⟨h, le_rfl⟩
    next t =>
    subst hm
    have u := opened_late h ha hp t.2.1 t.2.2.1 ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩
    refine lmono (settle_late hη s.runs.length ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩ rfl _ _
      (by simp) u.1 (few_nil _)) fun y v => ⟨v.1, v.2.trans ?_⟩
    exact (Nat.add_le_add_left (if_neg fun c => c.2 (ends_nil _)).le _).trans u.2
  | fastSign c ts msg x =>
    simp only [State.answer]
    split
    swap; · exact ⟨h, le_rfl⟩
    next a ha =>
    split
    swap; · exact ⟨h, le_rfl⟩
    next pool hp =>
    generalize hm : s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) = met
    split
    swap; · exact ⟨h, le_rfl⟩
    next t =>
    subst hm
    have u := opened_late h ha hp t.2.1 t.2.2.1 ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩
    exact lmono (fast_late hη _ x _ _ u.1) fun y v => ⟨v.1, v.2.trans u.2⟩
  | fastNext c r x =>
    simp only [State.answer]
    split
    swap; · exact ⟨h, le_rfl⟩
    next a k e =>
    have ha : s.runs[c]? = some a := (Prod.mk.inj e).1
    refine lmono (fast_late hη c x _ _ (h.set rfl (h a (List.mem_of_getElem? ha)))) fun y v => ⟨v.1, v.2.trans ?_⟩
    have e : ((s.runs.set c { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }).map cap).sum + cap a = _ + cap a := sum_set (f := cap) ha _
    simp only [used]; omega
  | peek c r =>
    simp only [State.answer]
    split
    exacts [lall _ fun _ => ⟨h, le_rfl⟩, ⟨h, le_rfl⟩]
theorem probed_late (hη : Bare η) (x : OnlineMove G) (s : State G) (h : Sane s) :
    Leaves (fun r => Sane r.2 ∧ used r.2 ≤ used s) (State.answerProbed η x s) := by
  cases x
  case peek =>
    simp only [State.answerProbed]
    split
    exacts [lall _ fun _ => ⟨h, le_rfl⟩, ⟨h, le_rfl⟩]
  all_goals exact answer_late hη _ s h
end MoulinHelped.Spend
