import OneRound.TicketsProofSim

/-! The events (i) to (iv), and the proof that without them the simulation is the game. -/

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
local notation "World'" => World Y W V Key D I T L M

variable (M) in
/-- The adversary has all parts of the salt of `z` that honest servers hold. -/
def Book.Exposed (b : Book') (z : Ticket Server T L) : Prop := ∀ k ∈ z.1.1, k ∉ M → ∃ n, z ∈ b.session k (.inl n)

variable (M) in
/-- All honest servers of `z` have answered the adversary at `d`. -/
def Book.Complete (b : Book') (z : Ticket Server T L) (d : V) : Prop :=
  ∀ k ∈ z.1.1, k ∉ M → (k, .digest z d, true) ∈ b.requests

variable (M B) in
/-- The request makes `(z, d)` complete. -/
def Book.Completes (b : Book') (k : Server) (n : ℕ) (z : Ticket Server T L) (d : V) : Prop :=
  k ∉ M ∧ b.act B k (.inl n) (.digest z d) = .answer z d ∧ ¬ b.Complete M z d ∧
    ∀ i ∈ z.1.1, i ∉ M → i = k ∨ (i, .digest z d, true) ∈ b.requests

variable (F word typed) (m₀ : I) (ω : World Y W V Key D I T L M)

/-- The input holds the parts of the salt of all honest servers. -/
def World.Salted (p : Salted Server W V T L) : Prop := ∀ k ∈ p.1.1.1, k ∉ M → p.2.1 k = some (ω.tab F k (.inl p.1))

/-- The digest of the set-up for a ticket on which an honest client passed line 3. -/
noncomputable def World.setupDigest (a : Met Server V T L) : V :=
  if ω.Prescribed F a then ω.e (a.1, m₀) else ω.H₁ (ω.point F word a.1)

/-- The first input of `H₂` in line 5. -/
noncomputable def World.unmasked (a : Met Server V T L) (d sum : V) : V :=
  if d = ω.setupDigest F word m₀ a then ω.s + ∑ k ∈ a.1.1.1 ∩ M, ω.tab F k (.inr (a.1, d)) - sum
  else ω.c a.1 - (∑ k ∈ a.1.1.1 \ M, ω.tab F k (.inr (a.1, d)) + sum)

def Bad₅ (b : Book') (a : Met Server V T L) (m : I) (d sum : V) : Prop :=
  (.h₂ (ω.unmasked F word m₀ a d sum, typed m ω.pw) ∉ b.asked ∧
    (ω.H₂ (ω.unmasked F word m₀ a d sum, typed m ω.pw)).1 = ω.CK.1) ∨
  (.h₁ (ω.point F word a.1) ∉ b.asked ∧ ω.H₁ (ω.point F word a.1) = d) ∨
  ω.s = ω.c a.1 - (∑ k ∈ a.1.1.1 \ M, ω.tab F k (.inr (a.1, d)) + sum)

def Bad (b : Book') : (𝒢).Move → Prop
  | .query (.h₁ p) _ => (¬ b.Exposed M p.1 ∧ ω.Salted F p) ∨
      (b.Exposed M p.1 ∧ .h₁ p ∉ b.asked ∧ p ≠ ω.point F word p.1 ∧ ω.H₁ p = ω.H₁ (ω.point F word p.1))
  | .query (.h₂ p) _ => ω.s = p.1 ∨ (.h₂ p ∉ b.asked ∧ (ω.H₂ p).1 = ω.CK.1)
  | .request k n (.digest z d) => b.Completes B M k n z d ∧
      ((∀ w, (.h₁ (z, salt (ω.tab F) z, w) ∈ b.asked ∧ ω.H₁ (z, salt (ω.tab F) z, w) = d) ↔ w = word ω.pw) ∨
        (.h₁ (ω.point F word z) ∉ b.asked ∧ ω.H₁ (ω.point F word z) = d))
  | .advance c _ => ∃ a m d, b.Runs c a m d ∧ Bad₅ F word typed m₀ ω b a m d (corrupt M a.1.1 (b.replies c))
  | _ => False

structure Good (b : Book') : Prop where
  salted : ∀ p, .h₁ p ∈ b.asked → ω.Salted F p → b.Exposed M p.1
  other : ∀ z w, .h₁ (z, salt (ω.tab F) z, w) ∈ b.asked → w ≠ word ω.pw →
    ω.H₁ (z, salt (ω.tab F) z, w) ≠ ω.H₁ (ω.point F word z)
  check : ∀ p, .h₂ p ∈ b.asked → ω.s ≠ p.1 ∧ (ω.H₂ p).1 ≠ ω.CK.1
  complete : ∀ z, ¬ b.Complete M z (ω.H₁ (ω.point F word z))

variable {F word typed m₀ ω}

theorem exists_honest (hM : #M < T) (S : Sets Server T) : ∃ k ∈ S.1, k ∉ M :=
  exists_mem_notMem_of_card_lt_card (by rwa [S.2])

theorem Good.init (hM : #M < T) : Good F word ω (Book.init : Book') := by
  refine ⟨by simp [Book.init], by simp [Book.init], by simp [Book.init], fun z h => ?_⟩
  obtain ⟨k, hk, hkM⟩ := exists_honest hM z.1
  simpa [Book.init] using h k hk hkM

theorem salted_salt (z w) : ω.Salted F (z, salt (ω.tab F) z, w) := fun k hk _ => by simp [salt, hk]

variable {v : Vals Y Server W V Key I T L}

theorem mem_asked {b : Book'} {x : (𝒢).Move} {y} (h : y ∈ (b.step v x).2.asked) : y ∈ b.asked ∨ ∃ hy, x = .query y hy := by
  cases x with
  | query x hx =>
    rcases List.mem_cons.1 h with rfl | h
    exacts [.inr ⟨hx, rfl⟩, .inl h]
  | request k n req => simp only [Book.step] at h; split_ifs at h <;> exact .inl h
  | start c S => simp only [Book.step] at h; split_ifs at h <;> exact .inl h
  | deliver c k =>
    simp only [Book.step] at h
    split at h
    · exact .inl h
    · split_ifs at h <;> exact .inl h
  | reply c k rep => simp only [Book.step] at h; split_ifs at h <;> exact .inl h
  | refuse c k => exact .inl h
  | advance c m =>
    simp only [Book.step] at h
    split at h
    · exact .inl h
    · split_ifs at h <;> exact .inl h

theorem mem_requests {b : Book'} {x : (𝒢).Move} {k z d} (h : (k, .digest z d, true) ∈ (b.step v x).2.requests) :
    (k, .digest z d, true) ∈ b.requests ∨
      ∃ n, x = .request k n (.digest z d) ∧ k ∉ M ∧ b.act B k (.inl n) (.digest z d) = .answer z d := by
  cases x with
  | query x hx => exact .inl h
  | request k' n req =>
    simp only [Book.step] at h
    split_ifs at h with hk
    · exact .inl h
    rcases List.mem_cons.1 h with e | h
    · obtain ⟨rfl, rfl, served⟩ : k = k' ∧ .digest z d = req ∧ _ := by simpa only [Prod.mk.injEq] using e
      refine .inr ⟨n, rfl, hk, ?_⟩
      simp only [Book.act, act] at served ⊢
      split_ifs at served ⊢
      · rfl
      · simp [Act.reply] at served
    · exact .inl h
  | start c S => simp only [Book.step] at h; split_ifs at h <;> exact .inl h
  | deliver c k =>
    simp only [Book.step] at h
    split at h
    · exact .inl h
    · split_ifs at h <;> exact .inl h
  | reply c k rep => simp only [Book.step] at h; split_ifs at h <;> exact .inl h
  | refuse c k => exact .inl h
  | advance c m =>
    simp only [Book.step] at h
    split at h
    · exact .inl h
    · split_ifs at h <;> exact .inl h

theorem completes_of_step {b : Book'} {x : (𝒢).Move} {z d} (old : ¬ b.Complete M z d) (h : (b.step v x).2.Complete M z d) :
    ∃ k n, x = .request k n (.digest z d) ∧ b.Completes B M k n z d := by
  obtain ⟨k, hk, hkM, miss⟩ : ∃ k ∈ z.1.1, k ∉ M ∧ (k, Req.digest z d, true) ∉ b.requests := by
    simpa [Book.Complete] using old
  obtain ⟨n, rfl, -, ha⟩ := (mem_requests (h k hk hkM)).resolve_left miss
  refine ⟨k, n, rfl, hkM, ha, old, fun i hi hiM => ?_⟩
  rcases mem_requests (h i hi hiM) with o | ⟨_, e, -⟩
  · exact .inr o
  · cases e; exact .inl rfl

theorem Good.step {b : Book'} (h : Good F word ω b) {x : (𝒢).Move} (fine : ¬ Bad F word typed m₀ ω b x) :
    Good F word ω (b.step v x).2 := by
  have le := b.le_step (v := v) x
  have exposed {z} (e : b.Exposed M z) : (b.step v x).2.Exposed M z :=
    fun k hk hM => (e k hk hM).imp fun n hn => le.session _ _ hn
  refine ⟨fun p hp s => exposed ?_, fun z w hp hw => ?_, fun p hp => ?_, fun z hz => ?_⟩
  · rcases mem_asked hp with o | ⟨_, rfl⟩
    · exact h.salted p o s
    · by_contra e
      exact fine (.inl ⟨e, s⟩)
  · by_cases o : Call.h₁ (z, salt (ω.tab F) z, w) ∈ b.asked
    · exact h.other z w o hw
    obtain ⟨_, rfl⟩ := (mem_asked hp).resolve_left o
    intro e
    by_cases ex : b.Exposed M z
    · exact fine (.inr ⟨ex, o, by simp [World.point, hw], e⟩)
    · exact fine (.inl ⟨ex, salted_salt z w⟩)
  · by_cases o : Call.h₂ p ∈ b.asked
    · exact h.check p o
    obtain ⟨_, rfl⟩ := (mem_asked hp).resolve_left o
    exact ⟨fun e => fine (.inl e), fun e => fine (.inr ⟨o, e⟩)⟩
  · obtain ⟨k, n, rfl, hc⟩ := completes_of_step (h.complete z) hz
    refine fine ⟨hc, ?_⟩
    by_cases o : Call.h₁ (ω.point F word z) ∈ b.asked
    · refine .inl fun w => ⟨fun hw => ?_, ?_⟩
      · by_contra e
        exact h.other z w hw.1 e hw.2
      · rintro rfl
        exact ⟨o, rfl⟩
    · exact .inr ⟨o, rfl⟩

section
variable (hM : #M < T) {b : Book X Server W V Key C I T L} (h : Inv M v b)
include hM h

theorem Inv.not_exposed {c a} (ha : b.met c = some a) : ¬ b.Exposed M a.1 := fun e => by
  obtain ⟨k, hk, hkM⟩ := exists_honest hM a.1.1
  obtain ⟨n, hn⟩ := e k hk hkM
  cases h.owner k _ _ _ hn ((h.met c a ha).1 k hk hkM)

theorem Inv.honest {c a} (ha : b.met c = some a) : b.honest a.1 = some a.2 := by
  cases e : b.honest a.1 with
  | none => exact absurd ⟨c, ha⟩ (chosen_eq_none.1 e a.2)
  | some u =>
    obtain ⟨c', hc'⟩ := chosen_spec e
    obtain ⟨k, hk, hkM⟩ := exists_honest hM a.1.1
    obtain rfl : c = c' := Sum.inr.inj (h.owner k _ _ _ ((h.met c a ha).1 k hk hkM) ((h.met c' _ hc').1 k hk hkM))
    rw [Option.some.inj (ha.symm.trans hc')]

end

theorem held_eq_salt {s} {c : C} {a : Met Server V T L} (h : Holds M s c a) :
    held M (ω.tab F) a = salt (ω.tab F) a.1 ↔ ω.Prescribed F a := by
  refine ⟨fun e k hk => by simpa [held, hk] using congrFun e k, fun e => funext fun k => ?_⟩
  by_cases hk : k ∈ M
  · simpa [held, hk] using e k hk
  · have := h.2 k
    by_cases hS : k ∈ a.1.1.1
    · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (this.2 hS)
      simp [held, salt, hk, hS, hu]
    · simp_all [held, salt]

variable (hM : #M < T) (right : typed m₀ = word) (new : ∀ m m' pw, typed m pw = typed m' pw → m = m')
  {τ : Book X Server W V Key C I T L} {ρ : World Y W V Key D I T L M} {real : Bool}
  (hρ : Programmed F word typed ω τ ρ real) (inv : Inv M (ω.sim F m₀) τ) (good : Good F word ω τ)

include hρ in
theorem Programmed.salt_eq (z) : Tickets.salt (ρ.tab F) z = Tickets.salt (ω.tab F) z := by
  funext k; simp only [Tickets.salt, hρ.salt]

include hρ in
theorem Programmed.held_eq (a) : held M (ρ.tab F) a = held M (ω.tab F) a := by
  funext k; simp only [held, hρ.salt]

include hM new hρ inv in
theorem Programmed.digest {c a} (ha : τ.met c = some a) (m) :
    ρ.H₁ (a.1, held M (ω.tab F) a, typed m ω.pw) = ω.e (a.1, m) := by
  rw [hρ.H₁]
  exact program_of_eq (ι₁_inj new) _ _ (by simp [ι₁, inv.honest hM ha])

include hM right new hρ inv in
theorem Programmed.setup_digest {c a} (ha : τ.met c = some a) :
    ρ.H₁ (ω.point F word a.1) = ω.setupDigest F word m₀ a := by
  have e := held_eq_salt (ω := ω) (F := F) (inv.met c a ha)
  unfold World.setupDigest
  split_ifs with hp
  · rw [← hρ.digest hM new inv ha m₀, e.2 hp, right]; rfl
  · rw [hρ.H₁]
    refine program_of_ne _ _ fun j hj => ?_
    obtain ⟨u, hu, e'⟩ := Option.map_eq_some_iff.1 hj
    simp only [World.point, Prod.mk.injEq] at e'
    obtain ⟨hz, hs, -⟩ := e'
    rw [hz, inv.honest hM ha] at hu
    cases hu
    exact hp (e.1 (by rw [← hs, hz]))

include hM hρ inv good in
theorem Programmed.c (z) : ω.s + ∑ k ∈ z.1.1, ρ.tab F k (.inr (z, ρ.H₁ (ω.point F word z))) = ω.c z := by
  refine hρ.sum z fun none => ?_
  have complete : τ.Complete M z (ρ.H₁ (ω.point F word z)) := fun k hk hkM => by
    simpa [hk] using chosen_eq_none.1 none ⟨k, mem_compl.2 hkM⟩
  cases e : τ.honest z with
  | some u =>
    obtain ⟨c, hc⟩ := chosen_spec e
    exact inv.not_exposed hM hc fun k hk hkM => inv.answered k z _ (complete k hk hkM)
  | none =>
    rw [hρ.H₁, program_of_ne] at complete
    · exact good.complete z complete
    · intro j hj
      obtain ⟨u, hu, e'⟩ := Option.map_eq_some_iff.1 hj
      obtain rfl : j.1 = z := congrArg Prod.fst e'
      simp [e] at hu

include hM hρ inv good in
theorem Programmed.real_c : (ρ.real F word typed real).c = ω.c := by
  funext z
  rw [← hρ.c hM inv good z]
  simp only [World.real, realVals, hρ.salt_eq, hρ.pw, hρ.s]
  rfl

include hρ in
theorem Programmed.real_C : q₂ (ρ.Q F) (ρ.s, word ρ.pw) = ρ.H₂ (ω.s, word ω.pw) := by rw [hρ.s, hρ.pw]; rfl

include hM new hρ inv good in
theorem Programmed.agree : Agree (v := ω.sim F m₀) (ρ.real F word typed real) τ := by
  refine ⟨(congrArg Prod.fst hρ.real_C).trans hρ.C, hρ.real_c hM inv good, fun x => congrFun hρ.O x, fun p hp => ?_,
    fun p hp => hρ.H₂ p fun e => (good.check p hp).1 (by rw [e]), fun k _ z _ => hρ.salt k z,
    fun k z d hr => hρ.answer k z d (.inr (.inl hr)), fun c a m ha => ?_⟩
  · change ρ.H₁ p = ω.H₁ p
    rw [hρ.H₁]
    refine program_of_ne _ _ fun j hj => ?_
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨c, hc⟩ := chosen_spec hu
    refine inv.not_exposed hM hc (good.salted _ hp fun k hk hkM => ?_)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (((inv.met c _ hc).2 k).2 hk)
    simp only at hy
    simp [held, hkM, hy]
  · change ρ.H₁ (a.1, held M (ρ.tab F) a, typed m ρ.pw) = ω.e (a.1, m)
    rw [hρ.held_eq, hρ.pw, hρ.digest hM new inv ha]

include hM right new hρ inv good in
theorem Programmed.accept {b : Book'} (hb : Inv M (ω.sim F m₀) b) (gb : Good F word ω b) (le : b.Le τ) {c a m d sum}
    (runs : b.Runs c a m d) (fine : ¬ Bad₅ F word typed m₀ ω b a m d sum) :
    (ρ.real F word typed real).accept a m d sum = (ω.sim F m₀).accept a m d sum := by
  obtain ⟨⟨tried, hc⟩, -⟩ := runs
  have met : b.met c = some a := by simp [Book.met, hc, BClient.met]
  have hd : d = ω.e (a.1, m) := (hb.fits c _ hc).2
  have setup := hρ.setup_digest hM right new inv (le.met c a met)
  have point : (ρ.real F word typed real).c a.1 - (∑ k ∈ a.1.1.1 \ M, ρ.tab F k (.inr (a.1, d)) + sum) =
      ω.unmasked F word m₀ a d sum := by
    rw [hρ.real_c hM inv good, World.unmasked]
    split_ifs with e
    · rw [← hρ.c hM inv good a.1, setup, ← e, ← sum_inter_add_sum_sdiff a.1.1.1 M,
        sum_congr rfl fun k hk => hρ.answer k a.1 d (.inl (mem_inter.1 hk).2)]
      abel
    · rw [sum_congr rfl fun k _ => hρ.answer k a.1 d (.inr (.inr (setup ▸ e)))]
  have lhs : (ρ.real F word typed real).accept a m d sum =
      if (ρ.H₂ (ω.unmasked F word m₀ a d sum, typed m ω.pw)).1 = ω.CK.1 then
        some (if real then (ρ.H₂ (ω.unmasked F word m₀ a d sum, typed m ω.pw)).2 else ρ.random) else none := by
    rw [← point, ← hρ.C, ← hρ.real_C, ← hρ.pw]
    rfl
  rw [lhs]
  simp only [Bad₅, not_or, not_and] at fine
  obtain ⟨fresh, digest, secret⟩ := fine
  simp only [World.sim]
  by_cases hy : (ω.unmasked F word m₀ a d sum, typed m ω.pw) = (ω.s, word ω.pw)
  · rw [hy, ite_eq_left hρ.C, hρ.K, ite_eq_left]
    obtain ⟨hs, hw⟩ := Prod.mk.inj hy
    obtain rfl : m = m₀ := new _ _ _ (by rw [hw, right])
    unfold World.unmasked at hs
    split_ifs at hs with e
    · have hp : ω.Prescribed F a := by
        by_contra hp
        rw [World.setupDigest, ite_eq_right hp] at e
        exact digest (fun o => hb.not_exposed hM met (gb.salted _ o (salted_salt _ _))) e.symm
      exact ⟨rfl, hp, by rw [add_sub_assoc, add_eq_left, sub_eq_zero] at hs; exact hs.symm⟩
    · exact absurd hs.symm secret
  · rw [hρ.H₂ _ hy, ite_eq_right, ite_eq_right]
    · rintro ⟨rfl, hp, rfl⟩
      exact hy (by simp [World.unmasked, World.setupDigest, hp, hd, right])
    · exact fun e => (gb.check _ (by_contra fun o => fresh o e)).2 e

variable (A : (game B F M C word typed).Adversary) (qS qH qU : ℕ)

/-- An event occurs in the simulation. -/
def Ever (m₀ : I) (ω : World') : Prop :=
  (A ω.CK.2 fun k => stored (ω.sim F m₀) ω.σ k).Ever (fun b x => Book.step (ω.sim F m₀) b x) (Book.Within qS qH qU)
    (Bad F word typed m₀ ω) .init

noncomputable def World.run (real : Bool) (ρ : World') : Bool × Book' :=
  book A qS qH qU (ρ.real F word typed real) ρ.σ (if real then (ρ.H₂ (ρ.s, word ρ.pw)).2 else ρ.random)

include hM right new in
theorem run_programmed (never : ¬ Ever A qS qH qU m₀ ω) (real) :
    (programmed F word typed ω (book A qS qH qU (ω.sim F m₀) ω.σ ω.CK.2).2 real).run A qS qH qU real =
      book A qS qH qU (ω.sim F m₀) ω.σ ω.CK.2 := by
  generalize hτ : (book A qS qH qU (ω.sim F m₀) ω.σ ω.CK.2).2 = τ
  have hρ := programmed_spec (F := F) (word := word) (typed := typed) (ω := ω) (τ := τ) real
  generalize programmed F word typed ω τ real = ρ at hρ
  obtain ⟨inv, good⟩ : Inv M (ω.sim F m₀) τ ∧ Good F word ω τ := hτ ▸ Alg.drive_inv
    (Good := fun b => Inv M (ω.sim F m₀) b ∧ Good F word ω b)
    (fun b x h _ fine => ⟨h.1.step x, h.2.step fine⟩) _ _ ⟨Inv.init _, Good.init hM⟩ never
  have agree := hρ.agree hM new inv good
  have := Alg.drive_rel (step' := fun b x => Book.step (ρ.real F word typed real) b x) (ok' := Book.Within qS qH qU)
    (R := fun b b' => b' = b ∧ Inv M (ω.sim F m₀) b ∧ Good F word ω b) Book.Le.refl (fun _ _ _ => Book.Le.trans)
    Book.le_step (by rintro b _ x ⟨rfl, -⟩; exact mt (within_congr ..).1) ?_ _ _ _ ⟨rfl, Inv.init _, Good.init hM⟩ never hτ
  · have stored : stored (ρ.real F word typed real) ρ.σ = stored (ω.sim F m₀) ω.σ := by
      funext k; simp only [Tickets.stored, agree.C, agree.c, hρ.σ]
    rw [World.run, book, stored, hρ.s, hρ.pw, hρ.K]
    exact Prod.ext this.1 this.2.1
  · rintro _ b x ⟨rfl, hb, gb⟩ ok fine le
    have e := step_congr (agree.mono le) fun c m' a m d hx runs => hρ.accept hM right new inv good hb gb
      ((Book.le_step b x).trans le) runs fun bad => fine (hx ▸ ⟨a, m, d, runs, bad⟩)
    simp only [e]
    exact ⟨trivial, ok, trivial, hb.step x, gb.step fine⟩

end OneRound.Tickets
