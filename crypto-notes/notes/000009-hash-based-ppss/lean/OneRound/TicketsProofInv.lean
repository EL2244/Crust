import OneRound.TicketsProofBook

/-! Invariants of the bookkeeping, and what a step reads. -/

open scoped BigOperators Classical
open Finset

set_option linter.unusedSectionVars false

namespace OneRound.Tickets

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server W V Key : Type} [Fintype Server]
  [Fintype W] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] {T L B : ℕ}
  {F : Key → Input Server V T L → Alg Y V} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ W}
  {typed : I → D → W}

local notation "𝒢" => game B F M C word typed
local notation "Book'" => Book X Server W V Key C I T L

variable (v v' : Vals Y Server W V Key I T L)

def Book.met (b : Book') (c : C) : Option (Met Server V T L) := (b.client c).bind BClient.met

/-- A reply of line 1 from an honest server. -/
def Fine (session : Server → ℕ ⊕ C → Finset (Ticket Server T L)) (c : C) (k : Server) (S : Sets Server T)
    (p : Part V L) : Prop := (S, p.j) ∈ session k (.inr c) ∧ p.c = v.c (S, p.j) ∧ p.C = v.C

variable (M) in
def Fits (session : Server → ℕ ⊕ C → Finset (Ticket Server T L)) (c : C) (sent : Server → Option (Req Server V T L)) :
    BClient Server V I T L → Prop
  | .opened S => ∀ k req, sent k = some req → ∃ j, req = .salt S j
  | .again S _ first => (∀ k req, sent k = some req → ∃ j, req = .salt S j) ∧
      ∀ k ∉ M, ∀ p, first k = some p → Fine v session c k S p
  | .asked a _ m d => (∀ k, sent k = if k ∈ a.1.1.1 then some (.digest a.1 d) else none) ∧ d = v.digest a m
  | _ => True

variable (M) in
def Holds (session : Server → ℕ ⊕ C → Finset (Ticket Server T L)) (c : C) (a : Met Server V T L) : Prop :=
  (∀ k ∈ a.1.1.1, k ∉ M → a.1 ∈ session k (.inr c)) ∧ ∀ k, a.2 k ≠ none ↔ k ∈ a.1.1.1

variable (M) in
structure Inv (b : Book') : Prop where
  marked : ∀ k n z, z ∈ b.session k n → z ∈ (b.state k).1
  owner : ∀ k n n' z, z ∈ b.session k n → z ∈ b.session k n' → n = n'
  answered : ∀ k z d, (k, .digest z d, true) ∈ b.requests → ∃ n, z ∈ b.session k (.inl n)
  inbox : ∀ c k p, k ∉ M → b.inbox c k = some (some (.inl p)) →
    ∃ S j, b.sent c k = some (.salt S j) ∧ Fine v b.session c k S p
  fits : ∀ c now, b.client c = some now → Fits M v b.session c (b.sent c) now
  met : ∀ c a, b.met c = some a → Holds M b.session c a

theorem Inv.init : Inv M v (Book.init : Book') := by
  constructor <;> simp [Book.init, Book.met]

variable {v}

theorem subset_apply (b : Book') (k n a k' n') : b.session k' n' ⊆ (b.apply k n a).session k' n' := by
  simp only [Book.apply]
  by_cases hk : k' = k
  · subst hk
    by_cases hn : n' = n
    · subst hn; cases a <;> simp [Act.held]
    · simp [hn]
  · simp [hk]

theorem mem_apply {b : Book'} {k n a k' n' z} (h : z ∈ (b.apply k n a).session k' n') :
    z ∈ b.session k' n' ∨ k' = k ∧ n' = n ∧ ∃ e, a = .salt z e := by
  simp only [Book.apply] at h
  by_cases hk : k' = k
  · subst hk
    by_cases hn : n' = n
    · subst hn; cases a <;> simp_all [Act.held]
      rcases h with rfl | h <;> simp [*]
    · simp_all
  · simp_all

section
variable {s s' : Server → ℕ ⊕ C → Finset (Ticket Server T L)} (h : ∀ k n, s k n ⊆ s' k n)
include h

theorem Fine.mono {c k S} {p : Part V L} (f : Fine v s c k S p) : Fine v s' c k S p := ⟨h _ _ f.1, f.2⟩

theorem Fits.mono {c sent now} (f : Fits M v s c sent now) : Fits M v s' c sent now := by
  cases now <;> try exact f
  exact ⟨f.1, fun k hk p hp => (f.2 k hk p hp).mono h⟩

theorem Holds.mono {c} {a : Met Server V T L} (f : Holds M s c a) : Holds M s' c a :=
  ⟨fun k hk hM => h _ _ (f.1 k hk hM), f.2⟩
end

theorem Inv.apply {b : Book'} (h : Inv M v b) (k n req) : Inv M v (b.apply k n (b.act B k n req)) := by
  have sub := subset_apply b k n (b.act B k n req)
  have marks (k') : (b.state k').1 ⊆ ((b.apply k n (b.act B k n req)).state k').1 := by
    by_cases hk : k' = k
    · subst hk; cases b.act B k' n req <;> simp [Book.apply, Act.state]
    · simp [Book.apply, hk]
  refine ⟨fun k' n' z hz => ?_, fun k' n₁ n₂ z h₁ h₂ => ?_, fun k' z d hr => ?_, fun c k' p hk hp => ?_,
    fun c now hc => (h.fits c now hc).mono sub, fun c a ha => (h.met c a ha).mono sub⟩
  · rcases mem_apply hz with old | ⟨rfl, rfl, e, he⟩
    · exact marks _ (h.marked _ _ _ old)
    · simp [Book.apply, he, Act.state]
  · rcases mem_apply h₁ with o₁ | ⟨rfl, rfl, e, he⟩ <;> rcases mem_apply h₂ with o₂ | ⟨hk, rfl, e', he'⟩
    · exact h.owner _ _ _ _ o₁ o₂
    · subst hk; exact absurd (h.marked _ _ _ o₁) (act_salt he').2.2
    · exact absurd (h.marked _ _ _ o₂) (act_salt he).2.2
    · rfl
  · exact (h.answered k' z d hr).imp fun n hn => sub _ _ hn
  · obtain ⟨S, j, hs, f⟩ := h.inbox c k' p hk hp
    exact ⟨S, j, hs, f.mono sub⟩

theorem Inv.keep {b : Book'} (h : Inv M v b) (c k rep)
    (fine : ∀ p, k ∉ M → rep = some (.inl p) → ∃ S j, b.sent c k = some (.salt S j) ∧ Fine v b.session c k S p) :
    Inv M v (b.keep c k rep) := by
  refine ⟨h.marked, h.owner, h.answered, fun c' k' p hk hp => ?_, h.fits, h.met⟩
  simp only [Book.keep] at hp
  by_cases hc : c' = c
  · subst hc
    by_cases e : k' = k
    · subst e; exact fine p hk (by simpa using hp)
    · exact h.inbox _ _ p hk (by simpa [e] using hp)
  · exact h.inbox _ _ p hk (by simpa [hc] using hp)

theorem bdigest_met (a tried m) : (bdigest v a tried m).1.met = some a := by
  unfold bdigest; split_ifs <;> rfl

theorem bdigest_fits (s c a tried m) : Fits (C := C) M v s c (bdigest v a tried m).2.1 (bdigest v a tried m).1 := by
  unfold bdigest; split_ifs <;> simp [Fits]

theorem bagree_ok {s} {c : C} {S parts} (m) (fine : ∀ k ∉ M, ∀ p, parts k = some p → Fine v s c k S p) :
    Fits M v s c (bagree v S parts m).2.1 (bagree v S parts m).1 ∧
      ∀ a, (bagree v S parts m).1.met = some a → Holds M s c a := by
  unfold bagree
  split
  · next t ht =>
    refine ⟨bdigest_fits .., fun a ha => ?_⟩
    rw [bdigest_met] at ha
    cases ha
    have := chosen_spec ht
    refine ⟨fun k hk hM => ?_, fun k => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := this k hk
      exact (fine k hM p hp).1
    · by_cases hk : k ∈ S.1
      · obtain ⟨p, hp, -⟩ := this k hk
        simp [hk, hp]
      · simp [hk]
  · simp [Fits, BClient.met]

theorem Inv.parts {b : Book'} (h : Inv M v b) {c S} (hs : ∀ k req, b.sent c k = some req → ∃ j, req = .salt S j) :
    ∀ k ∉ M, ∀ p, (b.replies c k).bind Sum.getLeft? = some p → Fine v b.session c k S p := by
  intro k hk p hp
  have : b.inbox c k = some (some (.inl p)) := by
    unfold Book.replies at hp
    split_ifs at hp
    · simp at hp
    · simpa [Option.bind_eq_some_iff, Option.join_eq_some_iff] using hp
  obtain ⟨S', j, hj, f⟩ := h.inbox c k p hk this
  obtain ⟨j', e⟩ := hs k _ hj
  cases e
  exact f

theorem met_bnext {now : BClient Server V I T L} {a} (h : now.met = some a) (m replies) :
    (bnext M v now m replies).1.met = some a := by
  cases now <;> simp only [BClient.met, reduceCtorEq] at h
  · cases h; simp only [bnext]; split_ifs; · rfl
    split <;> rfl
  · cases h; exact bdigest_met ..
  · exact h

theorem Inv.next {b : Book'} (h : Inv M v b) {c now} (hc : b.client c = some now) (m) :
    Fits M v b.session c (bnext M v now m (b.replies c)).2.1 (bnext M v now m (b.replies c)).1 ∧
      ∀ a, (bnext M v now m (b.replies c)).1.met = some a → Holds M b.session c a := by
  have fits := h.fits c now hc
  have old (a) (ha : now.met = some a) (a') (ha' : (bnext M v now m (b.replies c)).1.met = some a') :
      Holds M b.session c a' := by
    rw [met_bnext ha] at ha'
    cases ha'
    exact h.met c a (by simp [Book.met, hc, ha])
  cases now with
  | fresh S =>
    refine ⟨fun k req hk => ?_, by simp [bnext, BClient.met]⟩
    simp only [bnext] at hk
    split_ifs at hk
    exact ⟨_, (Option.some.inj hk).symm⟩
  | opened S =>
    simp only [bnext]
    split_ifs
    · simp [Fits, BClient.met]
    · exact bagree_ok m (h.parts fits)
    · split
      · simp [Fits, BClient.met]
      · refine ⟨⟨fun k req hk => ?_, h.parts fits⟩, by simp [BClient.met]⟩
        simp only at hk
        split_ifs at hk
        exact ⟨_, (Option.some.inj hk).symm⟩
  | again S j first =>
    refine bagree_ok m fun k hk p hp => ?_
    split_ifs at hp
    exacts [fits.2 k hk p hp, h.parts fits.1 k hk p hp]
  | asked a tried m' d =>
    refine ⟨?_, old a rfl⟩
    simp only [bnext]
    split_ifs
    · trivial
    · split <;> trivial
  | failed a tried => exact ⟨bdigest_fits .., old a rfl⟩
  | done a => exact ⟨trivial, fun a' ha => old a' ha a' ha⟩

theorem Inv.step {b : Book'} (h : Inv M v b) (x : (𝒢).Move) : Inv M v (b.step v x).2 := by
  cases x with
  | query x _ => exact ⟨h.marked, h.owner, h.answered, h.inbox, h.fits, h.met⟩
  | request k n req =>
    simp only [Book.step]
    split_ifs
    · exact h
    have h' := h.apply (B := B) k (.inl n) req
    refine ⟨h'.marked, h'.owner, fun k' z d hr => ?_, h'.inbox, h'.fits, h'.met⟩
    rcases List.mem_cons.1 hr with e | old
    · obtain ⟨rfl, rfl, served⟩ : k' = k ∧ .digest z d = req ∧ _ := by simpa only [Prod.mk.injEq] using e
      refine ⟨n, subset_apply _ _ _ _ _ _ ?_⟩
      by_contra hz
      simp [Book.act, act, hz, Act.reply] at served
    · exact h'.answered k' z d old
  | start c S =>
    simp only [Book.step]
    split_ifs with hc
    · refine ⟨h.marked, h.owner, h.answered, h.inbox, fun c' now hn => ?_, fun c' a ha => ?_⟩
      · by_cases e : c' = c
        · subst e; obtain rfl : .fresh S = now := by simpa using hn
          trivial
        · exact h.fits c' now (by simpa [e] using hn)
      · by_cases e : c' = c
        · subst e; simp [Book.met, BClient.met] at ha
        · exact h.met c' a (by simpa [Book.met, e] using ha)
    · exact h
  | deliver c k =>
    simp only [Book.step]
    split
    · exact h
    next req hreq =>
    split_ifs
    · exact h
    refine (h.apply k (.inr c) req).keep c k _ fun p _ hp => ?_
    cases ha : b.act B k (.inr c) req with
    | refuse => simp [ha, Act.reply] at hp
    | answer z d => simp [ha, Act.reply] at hp
    | salt z e =>
      obtain ⟨⟨j, rfl⟩, -⟩ := act_salt ha
      obtain rfl : _ = p := by simpa [ha, Act.reply] using hp
      exact ⟨z.1, j, hreq, by simp [Book.apply, Act.held], rfl, rfl⟩
  | reply c k rep =>
    simp only [Book.step]
    split_ifs with hk
    · exact h.keep c k _ fun p hM => absurd hk.1 hM
    · exact h
  | refuse c k => exact h.keep c k _ (by simp)
  | advance c m =>
    simp only [Book.step]
    split
    · exact h
    next now hc =>
    split_ifs
    · exact h
    have := h.next hc m
    refine ⟨h.marked, h.owner, h.answered, fun c' k p hk hp => ?_, fun c' now' hn => ?_, fun c' a ha => ?_⟩ <;>
      by_cases e : c' = c
    · subst e; simp [Book.moved] at hp
    · simpa [Book.moved, e] using h.inbox c' k p hk (by simpa [Book.moved, e] using hp)
    · subst e
      obtain rfl : _ = now' := by simpa [Book.moved] using hn
      simpa [Book.moved] using this.1
    · simpa [Book.moved, e] using h.fits c' now' (by simpa [Book.moved, e] using hn)
    · subst e; exact this.2 a (by simpa [Book.moved, Book.met] using ha)
    · exact h.met c' a (by simpa [Book.moved, Book.met, e] using ha)

/-- Later in a run. -/
structure Book.Le (b b' : Book') : Prop where
  asked : b.asked ⊆ b'.asked
  requests : b.requests ⊆ b'.requests
  session : ∀ k n, b.session k n ⊆ b'.session k n
  met : ∀ c a, b.met c = some a → b'.met c = some a

theorem Book.Le.refl (b : Book') : b.Le b := ⟨List.Subset.refl _, List.Subset.refl _, fun _ _ => subset_rfl, fun _ _ => id⟩

theorem Book.Le.trans {a b c : Book'} (h : a.Le b) (h' : b.Le c) : a.Le c :=
  ⟨List.Subset.trans h.asked h'.asked, List.Subset.trans h.requests h'.requests,
    fun k n => (h.session k n).trans (h'.session k n),
    fun c a ha => h'.met c a (h.met c a ha)⟩

theorem Book.le_step (b : Book') (x : (𝒢).Move) : b.Le (b.step v x).2 := by
  have r := Book.Le.refl b
  cases x with
  | query x _ => exact ⟨List.subset_cons_self .., r.requests, r.session, r.met⟩
  | request k n req =>
    simp only [Book.step]
    split_ifs
    exacts [r, ⟨r.asked, List.subset_cons_self .., subset_apply _ _ _ _, r.met⟩]
  | start c S =>
    simp only [Book.step]
    split_ifs with hc
    · refine ⟨r.asked, r.requests, r.session, fun c' a ha => ?_⟩
      by_cases e : c' = c
      · subst e; simp [Book.met, hc] at ha
      · simpa [Book.met, e] using ha
    · exact r
  | deliver c k =>
    simp only [Book.step]
    split
    · exact r
    split_ifs
    exacts [r, ⟨r.asked, r.requests, subset_apply _ _ _ _, r.met⟩]
  | reply c k rep =>
    simp only [Book.step]
    split_ifs
    exacts [⟨r.asked, r.requests, r.session, r.met⟩, r]
  | refuse c k => exact ⟨r.asked, r.requests, r.session, r.met⟩
  | advance c m =>
    simp only [Book.step]
    split
    · exact r
    next now hc =>
    split_ifs
    · exact r
    refine ⟨r.asked, r.requests, r.session, fun c' a ha => ?_⟩
    by_cases e : c' = c
    · subst e
      simpa [Book.met, Book.moved] using met_bnext (by simpa [Book.met, hc] using ha) m _
    · simpa [Book.met, Book.moved, e] using ha

/-- The client `c` is about to run line 5. -/
def Book.Runs (b : Book') (c : C) (a : Met Server V T L) (m : I) (d : V) : Prop :=
  (∃ tried, b.client c = some (.asked a tried m d)) ∧ ¬ b.Waits c ∧
    ∀ k ∈ a.1.1.1, (b.replies c k).bind Sum.getRight? ≠ none

/-- The values that the run has read up to `b` are the same, results of line 5 apart. -/
structure Agree (b : Book') : Prop where
  C : v'.C = v.C
  c : v'.c = v.c
  pub : ∀ x, v'.ask (.pub x) = v.ask (.pub x)
  h₁ : ∀ p, .h₁ p ∈ b.asked → v'.ask (.h₁ p) = v.ask (.h₁ p)
  h₂ : ∀ p, .h₂ p ∈ b.asked → v'.ask (.h₂ p) = v.ask (.h₂ p)
  salt : ∀ k n z, z ∈ b.session k (.inl n) → v'.tab k (.inl z) = v.tab k (.inl z)
  answer : ∀ k z d, (k, .digest z d, true) ∈ b.requests → v'.tab k (.inr (z, d)) = v.tab k (.inr (z, d))
  digest : ∀ c a m, b.met c = some a → v'.digest a m = v.digest a m

variable {v'}

theorem Agree.mono {b b' : Book'} (h : Agree (v := v) v' b') (le : b.Le b') : Agree (v := v) v' b :=
  ⟨h.C, h.c, h.pub, fun x hx => h.h₁ x (le.asked hx), fun x hx => h.h₂ x (le.asked hx),
    fun k n z hz => h.salt k n z (le.session _ _ hz),
    fun k z d hr => h.answer k z d (le.requests hr), fun c a m ha => h.digest c a m (le.met c a ha)⟩

theorem bdigest_congr {a tried m} (h : v'.digest a m = v.digest a m) : bdigest v' a tried m = bdigest v a tried m := by
  simp [bdigest, h]

theorem bagree_congr {S parts m} (h : ∀ a, (bagree v S parts m).1.met = some a → v'.digest a m = v.digest a m) :
    bagree v' S parts m = bagree v S parts m := by
  unfold bagree at h ⊢
  split
  · next t ht => exact bdigest_congr (h _ (by simp [ht, bdigest_met]))
  · rfl

theorem step_congr {b : Book'} {x : (𝒢).Move} (h : Agree (v := v) v' (b.step v x).2)
    (accept : ∀ c m' a m d, x = .advance c m' → b.Runs c a m d →
      v'.accept a m d (corrupt M a.1.1 (b.replies c)) = v.accept a m d (corrupt M a.1.1 (b.replies c))) :
    b.step v' x = b.step v x := by
  cases x with
  | query x hx =>
    have : v'.ask x = v.ask x := by
      cases x with
      | pub x => exact h.pub x
      | h₁ p => exact h.h₁ p (List.mem_cons_self ..)
      | h₂ p => exact h.h₂ p (List.mem_cons_self ..)
      | prf => exact hx.elim
    simp only [Book.step, this]
  | request k n req =>
    simp only [Book.step] at h ⊢
    split_ifs at h ⊢ with hk
    · rfl
    have : (b.act B k (.inl n) req).reply (v'.tab k) v'.C v'.c = (b.act B k (.inl n) req).reply (v.tab k) v.C v.c := by
      cases ha : b.act B k (.inl n) req with
      | refuse => rfl
      | salt z e => simp [Act.reply, h.C, h.c, h.salt k n z (by simp [ha, Book.apply, Act.held])]
      | answer z d =>
        obtain rfl := (act_answer.1 ha).1
        simp [Act.reply, h.answer k z d (by simp [ha, Act.reply])]
    rw [this]
  | start c S => rfl
  | deliver c k => simp only [Book.step, h.C, h.c]
  | reply c k rep => rfl
  | refuse c k => rfl
  | advance c m =>
    simp only [Book.step] at h ⊢
    split
    · rfl
    next now hc =>
    simp only [hc] at h
    split_ifs at h ⊢ with hw
    · rfl
    have digest (a) (ha : (bnext M v now m (b.replies c)).1.met = some a) : v'.digest a m = v.digest a m :=
      h.digest c a m (by simpa [Book.met, Book.moved] using ha)
    have : bnext M v' now m (b.replies c) = bnext M v now m (b.replies c) := by
      cases now with
      | fresh S => rfl
      | opened S =>
        simp only [bnext] at digest ⊢
        split_ifs at digest ⊢
        exacts [rfl, bagree_congr digest, rfl]
      | again S j first => exact bagree_congr digest
      | asked a tried m' d =>
        simp only [bnext]
        split_ifs with hr
        · rfl
        · rw [accept c m a m' d rfl ⟨⟨_, hc⟩, hw, by simpa using hr⟩]
      | failed a tried => exact bdigest_congr (digest a (bdigest_met ..))
      | done a => rfl
    rw [this]

/-- The counts after a step do not depend on the values. -/
theorem within_congr (b : Book') (x : (𝒢).Move) (qS qH qU) :
    (b.step v' x).2.Within qS qH qU ↔ (b.step v x).2.Within qS qH qU := by
  cases x with
  | request k n req =>
    simp only [Book.step]
    split_ifs
    · rfl
    · cases b.act B k (.inl n) req <;> rfl
  | deliver c k =>
    simp only [Book.step]
    split
    · rfl
    · split_ifs <;> rfl
  | advance c m =>
    simp only [Book.step]
    split
    · rfl
    · split_ifs <;> rfl
  | _ => rfl

end OneRound.Tickets
