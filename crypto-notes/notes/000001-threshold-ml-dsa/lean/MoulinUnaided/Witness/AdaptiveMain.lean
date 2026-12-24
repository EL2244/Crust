import MoulinUnaided.Witness.AdaptiveRun
/-! # The whole run of the relay -/
noncomputable section
namespace MoulinUnaided.Adaptive.Witness
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinUnaided.Witness (table mem_unif pick0 pick_table mem_lazy accepts_table sig0 mem_then mem_true mem_of_eq)
variable {c : RS caps} {msg : Bytes}

/-- The commands of the run: each resharing goes from the first committee to the second, and one request is signed. -/
def Ok (msg : Bytes) : Command τ' → Prop
  | .reshare h new _ => h = h0 ∧ new = c1
  | .sign r => r = rq msg
  | _ => True
abbrev y0 : Key × Auth × Vec 5 ℤ := (key0, 0, dqOf 0 0)
def P0 : Pub := ⟨fun _ => none, fun _ => none, 0, fun _ => none, ∅⟩
def P1 (x : Keyed) : Pub := ⟨update (fun _ => none) 0 (some x), fun _ => none, (1, 0, 0), update (fun _ => none) 0 (some y0), ∅⟩
def P2 (x x' : Keyed) : Pub := ⟨update (P1 x).keyed 1 (some x'), fun _ => none, (1, 1, 0), update (P1 x).kept 1 (some y0), ∅⟩
def P3 (x x' : Keyed) (f : (ℕ → Part) × BatchShare) : Pub :=
  { P2 x x' with batch := update (fun _ => none) 0 (some ⟨1, {2, 3}, .small, 0, fun _ => pubDigits .small 0 0, f.1, f.2⟩), count := (1, 1, 1) }
theorem St.hold {ok bad R k P} (S : St ok c bad R k P) (o : ℕ) :
    c.shared.1.hold o = (P.keyed o).bind fun x => (P.kept o).map fun y => ⟨y.1, x.c⟩ := by rw [← S.pub]; rfl

theorem can_keygen (S : St (Ok msg) c ∅ 0 0 P0) : Can keygen c fun _ c' => ∃ x k, x.c = plain c0 ∧ St (Ok msg) c' {1} 2 k (P1 x) ∧
    k 0 ≤ 10 ∧ k 2 = 0 ∧ k 3 = 0 ∧ (0, 0) ∈ c'.shared.1.stored ∧ c'.log.Born h0 := by
  refine (can_agree S (by simp) (x := .keygen c0 (.keygen 0)) trivial (t := t0) (new := false) rfl (by simp [t0])).then fun _ c₁ ⟨S₁, U₁, s₁, a₁, w₁⟩ => ?_
  refine (can_agree S₁ (by simp) (x := .keygen c0 (.keygen 0)) trivial (t := t0) (new := false) rfl (by simp [t0])).then fun _ c₂ ⟨S₂, U₂, _, a₂, _⟩ => ?_
  refine (can_keying S₂ (t := t0) ⟨congrFun (congrArg Pub.keyed S₂.pub) 0, by decide, by decide, fun j hj _ => ?_,
    rfl, congrArg (·.count.1) S₂.pub⟩).then fun _ c₃ ⟨x, x1, x2, x3, S₃, U₃⟩ => ?_
  · rcases mem_insert.1 hj with rfl | hj
    · exact U₂.agreed (a₁ rfl)
    · exact mem_singleton.1 hj ▸ a₂ rfl
  have eo : x.old = none := x1
  refine (can_msg S₃ (i := 1) (by simp) (p := .first 0) rfl (T := {0, 1}) (by simp [Pub.set, Place.name, Place.ctx, t0, x2, c0]) (by simp)
    trivial le_rfl rfl (by simp [P0])).then fun _ c₄ ⟨S₄, U₄, _⟩ => ?_
  refine (can_fall S₄ (by simp)).then fun _ c₅ ⟨S₅, U₅⟩ => ?_
  refine (can_solo S₅ (sid := 0) (x := x) (by simp) (by simp) rfl x2 (by simp) rfl (by simp [P0]) (y := y0)
    (by rw [eo]; rfl)).then fun _ c₆ ⟨S₆, U₆, _⟩ => ?_
  have U := U₂.trans (U₃.trans (U₄.trans (U₅.trans U₆)))
  refine (can_store S₆ (by simp) (U.waits _ _ _ (w₁ (.inr rfl))) (by decide) (x := x) (y := y0) rfl
    ⟨x1, x2, x3, by simp [t0]⟩ rfl).mono fun _ c₇ ⟨S₇, U₇, st, nt⟩ =>
    ⟨x, _, x3, by simpa [P0, P1, t0, eo] using S₇, by simp, by simp, by simp, st,
      .inr ⟨0, by decide, 0, rfl, 0, _, (U.trans U₇).log.started s₁, nt⟩⟩

theorem can_reshare {x k} (xc : x.c = plain c0) (S : St (Ok msg) c {1} 2 k (P1 x)) (k0 : k 0 ≤ 10) (st : (0, 0) ∈ c.shared.1.stored) :
    Can reshare c fun a c' => a = true ∧ ∃ x', x'.c = plain c1 ∧ St (Ok msg) c' {1} 5 (update k 0 20) (P2 x x') ∧ Up c c' ∧
      (2, 1) ∈ c'.shared.1.stored ∧ (3, 1) ∈ c'.shared.1.stored ∧ c'.log.Started 0 2 (.reshare h0 c1 (.reshare 1 0 {0, 1} false)) ∧
      c'.log.Started 2 3 (.reshare h0 c1 (.reshare 1 0 {0, 1} true)) ∧ c'.log.Noted 2 3 (.key key0) := by
  have hold {c bad R k P} (S : St (Ok msg) c bad R k P) (e : P.keyed 0 = some x) (e' : P.kept 0 = some y0) :
      c.shared.1.hold 0 = some ⟨key0, plain c0⟩ := by rw [S.hold, e, e', ← xc]; rfl
  refine (can_agree S (by simp) (x := .reshare h0 c1 (.reshare 1 0 {0, 1} false)) ⟨rfl, rfl⟩ (t := t1) (new := false) rfl fun _ o ho => ?_).then fun _ c₁ ⟨S₁, U₁, s₁, a₁, _⟩ => ?_
  · cases ho; exact ⟨st, hold S rfl rfl⟩
  refine (can_agree S₁ (by simp) (x := .reshare h0 c1 (.reshare 1 0 {0, 1} true)) ⟨rfl, rfl⟩ (t := t1) (new := true) rfl (by simp)).then fun _ c₂ ⟨S₂, U₂, s₂, _, w₂⟩ => ?_
  refine (can_agree S₂ (by simp) (x := .reshare h0 c1 (.reshare 1 0 {0, 1} true)) ⟨rfl, rfl⟩ (t := t1) (new := true) rfl (by simp)).then fun _ c₃ ⟨S₃, U₃, _, _, w₃⟩ => ?_
  refine (can_keying S₃ (t := t1) ⟨congrFun (congrArg Pub.keyed S₃.pub) 1, by decide, by decide, fun j hj n => ?_,
    hold S₃ rfl rfl, ⟨subset_rfl, by decide⟩, by rw [show c₃.shared.1.count = _ from congrArg Pub.count S₃.pub]; exact Nat.zero_lt_one⟩).then
    fun _ c₄ ⟨x', x1, x2, x3, S₄, U₄⟩ => ?_
  · rcases mem_insert.1 hj with rfl | hj
    · exact (U₂.trans U₃).agreed (a₁ rfl)
    · exact absurd ((S₃.cor j).2 hj) n
  have eo : x'.old = some 0 := x1
  refine (can_solo S₄ (sid := 1) (x := x') (by simp) (by simp) rfl x2 k0 rfl (by simp [P1]) (y := y0)
    (by rw [eo]; rfl)).then fun _ c₅ ⟨S₅, U₅, l₅⟩ => ?_
  obtain ⟨ls, l₅⟩ := Option.isSome_iff_exists.1 l₅
  refine (can_look (.list 1 2) (r := (some (listing ls.1 (x'.dealt 2).2), c₅.shared)) ?_).then ?_
  · have : c₅.shared.1.keyed 1 = some x' := congrFun (congrArg Pub.keyed S₅.pub) 1
    rw [show c₅.shared = (c₅.shared.1, c₅.shared.2) from rfl]; simp only [answer, this, l₅]; exact (PMF.mem_support_pure_iff ..).2 rfl
  rintro _ _ ⟨rfl, rfl⟩
  have fits {c bad R k P} (S : St (Ok msg) c bad R k P) (e : P.keyed 0 = some x) (e' : P.kept 0 = some y0) : c.shared.1.Fits t1 x' :=
    ⟨x1, x2, x3, fun o ho => by cases ho; exact hold S e e'⟩
  refine (can_store S₅ (by simp) ((U₃.trans (U₄.trans U₅)).waits _ _ _ (w₂ (.inl rfl))) (by decide) (x := x') (y := y0) rfl
    (fits S₅ rfl rfl) rfl).then fun _ c₆ ⟨S₆, U₆, st₆, nt₆⟩ => ?_
  refine (can_store S₆ (by simp) ((U₄.trans (U₅.trans U₆)).waits _ _ _ (w₃ (.inl rfl))) (by decide) (x := x') (y := y0) rfl
    (fits S₆ rfl rfl) rfl).then fun _ c₇ ⟨S₇, U₇, st₇, _⟩ => .pure ?_
  have U := U₃.trans (U₄.trans (U₅.trans (U₆.trans U₇)))
  exact ⟨rfl, x', x3, by simpa [P1, P2, t1, eo] using S₇, U₁.trans (U₂.trans U), U₇.stored st₆, st₇, (U₂.trans U).log.started s₁,
    U.log.started s₂, U₇.log.noted nt₆⟩

theorem can_load {x x' k} (xc : x'.c = plain c1) (S : St (Ok msg) c {1} 5 k (P2 x x')) (k2 : k 2 = 0) (k3 : k 3 = 0)
    (s2 : (2, 1) ∈ c.shared.1.stored) (s3 : (3, 1) ∈ c.shared.1.stored) : Can load c fun _ c' => ∃ f k', St (Ok msg) c' {1} 7 k' (P3 x x' f) ∧
      k' 2 = 24 ∧ k' 3 = 24 ∧ Up c c' ∧ (2, Place.check 0 0 0) ∈ c'.shared.1.passed := by
  refine (can_batch S (h := ⟨key0, plain c1⟩) (by rw [S.hold, ← xc]; rfl) ⟨congrFun (congrArg Pub.batch S.pub) 0,
    by rw [show c.shared.1.count = _ from congrArg Pub.count S.pub]; exact Nat.zero_lt_one, subset_rfl, by decide⟩).then fun _ c₁ ⟨f, S₁, U₁⟩ => ?_
  replace S₁ : St (Ok msg) c₁ {1} 5 k (P3 x x' f) := S₁
  have e : (P3 x x' f).set (false, 0) = some {2, 3} := rfl
  have info {c bad R k} (S : St (Ok msg) c bad R k (P3 x x' f)) : c.shared.1.info 0 =
      some (1, ⟨key0, plain c1⟩, {2, 3}, .small, fun _ => pubDigits .small 0 0) := by
    rw [Board.info, show c.shared.1.batch 0 = _ from congrFun (congrArg Pub.batch S.pub) 0, ← xc]
    exact congrArg (Option.map _) (S.hold 1)
  have bf {c bad R k i} (S : St (Ok msg) c bad R k (P3 x x' f)) (h : (i, 1) ∈ c.shared.1.stored) : c.shared.1.Before i (.load 0) :=
    ⟨_, congrFun (congrArg Pub.batch S.pub) 0, h⟩
  have both {Q : ℕ → Prop} (a : Q 2) (b : Q 3) : ∀ j ∈ ({2, 3} : Finset ℕ), j ∉ ({1} : Finset ℕ) → Q j := fun j hj _ => by
    rcases mem_insert.1 hj with rfl | hj
    · exact a
    · exact mem_singleton.1 hj ▸ b
  refine (can_send S₁ (by simp) (fun _ z => by cases z; exact ⟨rfl, trivial⟩) (p := .load 0) (f := fun _ => [])
    (by simp only [act, info S₁]; rw [if_pos ⟨_, rfl, rfl, rfl, rfl⟩]) e (by simp) (bf S₁ (U₁.stored s2)) (by simp [k2])
    (congrArg Pub.begun S₁.pub) (by simp [P3, P2])).then fun _ c₂ ⟨S₂, U₂, a₂, _⟩ => ?_
  refine (can_send S₂ (by simp) (fun _ z => by cases z; exact ⟨rfl, trivial⟩) (p := .load 0) (f := fun _ => [])
    (by simp only [act, info S₂]; rw [if_pos ⟨_, rfl, rfl, rfl, rfl⟩]) e (by simp) (bf S₂ (U₂.stored (U₁.stored s3))) (by simp [k3])
    (congrArg Pub.begun S₂.pub) (by simp [P3, P2])).then fun _ c₃ ⟨S₃, U₃, a₃, _⟩ => ?_
  refine (can_msg S₃ (by simp) (p := .check 0 0 0) rfl e (by simp) (U₃.sent a₂) (by simp [base, Place.ctx]) rfl (by simp [P3, P2])).then
    fun _ c₄ ⟨S₄, U₄, a₄⟩ => ?_
  refine (can_msg S₄ (by simp) (p := .check 0 0 0) rfl e (by simp) (U₄.sent a₃) (by simp [base, Place.ctx]) rfl (by simp [P3, P2])).then
    fun _ c₅ ⟨S₅, U₅, a₅⟩ => ?_
  refine (can_guess S₅ (by simp) (p := .check 0 0 0) rfl e (by simp) (both (U₅.sent a₄) a₅) (by simp)).then
    fun _ c₆ ⟨S₆, U₆, a₆, z₆, _⟩ => ?_
  refine (can_guess S₆ (by simp) (p := .check 0 0 0) rfl e (by simp) (both (U₆.sent (U₅.sent a₄)) (U₆.sent a₅)) (by simp)).then
    fun _ c₇ ⟨S₇, U₇, a₇, _, m₇, v₇⟩ => ?_
  obtain ⟨v, a₆⟩ := Option.isSome_iff_exists.1 a₆
  refine (can_pass S₇ (by simp) (p := .check 0 0 0) rfl e (by simp) (both ⟨U₇.sent (U₆.sent (U₅.sent a₄)), by simp [U₇.counted _ _ _ a₆]⟩
    ⟨U₇.sent (U₆.sent a₅), a₇⟩) (by rw [← z₆]; simp only [Board.tally, U₇.counted _ _ _ a₆, a₆, m₇, v₇]) (L := c₇.shared.1.listed)
    (K := c₇.shared.1.kept) rfl fun _ => id).mono fun _ c₈ ⟨S₈, U₈, a₈, _⟩ => ?_
  rw [show c₇.shared.1.kept = _ from congrArg Pub.kept S₇.pub] at S₈
  exact ⟨f, _, S₈, by simp [base, Place.ctx], by simp [base, Place.ctx],
    U₁.trans (U₂.trans (U₃.trans (U₄.trans (U₅.trans (U₆.trans (U₇.trans U₈)))))), a₈⟩

theorem via_oracle {α : Type} (q : Prog Oracle Oracle.Answer α) (c : RS caps) :
    lawWith (realHost caps table) (q.via oracle) c = (fixed table q).map (·, c) := by
  induction q with
  | ret a => simp only [Prog.via, lawWith, fixed, PMF.pure_map]
  | draw p k ih => simp only [Prog.via, lawWith, fixed, ih, PMF.map_bind]
  | ask x k ih =>
    show lawWith _ (oracle x >>= fun r => (k r).via oracle) _ = _
    rw [lawWith_seq, oracle, lawWith_call]
    exact (PMF.pure_bind ..).trans (ih _)
theorem can_plain {α : Type} {q : Prog Oracle Oracle.Answer α} {o : α} (h : fixed table q = .pure o) :
    Can (q.via oracle) c fun a c' => a = o ∧ c' = c :=
  ⟨(o, c), by rw [via_oracle, h, PMF.pure_map]; exact (PMF.mem_support_pure_iff ..).2 rfl, rfl, rfl⟩
attribute [local irreducible] pick in
theorem pick_is (w : Digits) : fixed table (Core.pickOn call key0 msg w) = .pure (some (pick0 w)) := by
  rw [Hop.fixed_eval table (noDraw_pickOn (ask := call) (fun z => noDraw_call z) key0 msg w), Core.pickOn, Hop.eval_bind, Hop.eval_bind]
  exact congrArg _ (pick_table ..)
attribute [local irreducible] Core.pickOn pick0 in
theorem pickAt_is (w : Digits) : pickAt table key0 msg w = some (pick0 w) := by
  have := (pick_pure (g := table) key0 msg w).choose_spec.symm.trans (pick_is w)
  exact (PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_pure_iff ..).2 rfl)
attribute [local irreducible] Core.pickOn in
theorem can_sign {x x' f k} (xc : x'.c = plain c1) (S : St (Ok msg) c {1} 7 k (P3 x x' f)) (k2 : k 2 = 24) (k3 : k 3 = 24)
    (ps : (2, Place.check 0 0 0) ∈ c.shared.1.passed) : Can (sign msg) c fun a c' => a = true ∧ Up c c' ∧
      (∃ k P, St (Ok msg) c' {3, 1} 8 k P) ∧ Sent c'.log 2 (rq msg) := by
  let P4 : Pub := { P3 x x' f with begun := {(0, 0)} }
  have e : P4.set (false, 0) = some {2, 3} := rfl
  have info {c bad R k G} (S : St (Ok msg) c bad R k { P3 x x' f with begun := G }) : c.shared.1.info 0 =
      some (1, ⟨key0, plain c1⟩, {2, 3}, .small, fun _ => pubDigits .small 0 0) := by
    rw [Board.info, show c.shared.1.batch 0 = _ from congrFun (congrArg Pub.batch S.pub) 0, ← xc]
    exact congrArg (Option.map _) (S.hold 1)
  have only {Q : ℕ → Prop} (a : Q 2) : ∀ j ∈ ({2, 3} : Finset ℕ), j ∉ ({3, 1} : Finset ℕ) → Q j := fun j hj n => by
    rcases mem_insert.1 hj with rfl | hj
    · exact a
    · exact absurd (by simp [mem_singleton.1 hj]) n
  refine (can_send S (by simp) (fun _ z => by cases z; exact ⟨rfl, rfl⟩) (p := .one (req msg)) (f := fun ok => if ok then [.token ()] else [])
    (by simp only [act, rq, info (G := ∅) S]; rw [if_pos ⟨_, rfl, rfl, rfl⟩]; rfl) e (by simp) ps (by simp [k2, base, Place.ctx])
    (G := {(0, 0)}) (by simp only [Board.begins, show c.shared.1.begun = ∅ from congrArg Pub.begun S.pub]; rfl) (by simp)).then
    fun _ c₁ ⟨S₁, U₁, a₁, l₁⟩ => ?_
  have sent : Sent c₁.log 2 (rq msg) := l₁ ▸ ⟨7, ⟨(), _, List.mem_cons_self⟩, _, (), _, List.mem_cons_self, by simp⟩
  refine (can_read S₁ (p := .one (req msg)) rfl e).then ?_; rintro y₀ _ ⟨rfl, r₀⟩
  have early : y₀.join.isSome = false := by
    by_contra z
    have := S₁.sent 3 _ (r₀.1 ((Bool.not_eq_false _).mp z) 3 (by simp) (by simp))
    simp [k3, base, Place.ctx] at this
  refine (can_fall S₁ (by simp)).then fun _ c₂ ⟨S₂, U₂⟩ => ?_
  refine (can_read S₂ (p := .one (req msg)) rfl e).then ?_; rintro y₁ _ ⟨rfl, r₁⟩
  have pk := pickAt_is (msg := msg) (unpack 0 + pubDigits .small 0 0)
  have pi := pick_is (msg := msg) (unpack 0 + pubDigits .small 0 0)
  generalize pick0 (unpack 0 + pubDigits .small 0 0) = p at pk pi
  refine (can_msg S₂ (by simp) (p := .two (req msg) 0 p) (by simp only [act, req, info S₂, Option.elim, pk]) e (by simp) (U₂.sent a₁)
    (by simp [base, Place.ctx]) rfl (by simp)).then fun _ c₃ ⟨S₃, U₃, a₃⟩ => ?_
  refine (can_oracle _).then ?_; rintro _ _ ⟨rfl, rfl⟩
  refine (can_plain pi).then ?_; rintro _ _ ⟨rfl, rfl⟩
  refine (can_read S₃ (p := .two (req msg) 0 p) rfl e).then ?_; rintro y₂ _ ⟨rfl, r₂⟩
  refine (can_msg S₃ (by simp) (p := .three (req msg) 0 p 0) rfl e (by simp) a₃ (by simp [base, Place.ctx]) rfl (by simp)).then
    fun _ c₄ ⟨S₄, U₄, a₄⟩ => ?_
  refine (can_read S₄ (p := .three (req msg) 0 p 0) rfl e).then ?_; rintro y₃ _ ⟨rfl, r₃⟩
  refine (can_send S₄ (by simp) (fun _ z => by cases z) (p := .four (req msg) 0 p 0 0) (f := fun ok => if ok then [.release p.ct] else [])
    rfl e (by simp) a₄ (by simp [base, Place.ctx]) (congrArg Pub.begun S₄.pub) (by simp)).then fun _ c₅ ⟨S₅, U₅, a₅, _⟩ => ?_
  refine (can_read S₅ (p := .four (req msg) 0 p 0 0) rfl e).then ?_; rintro y₄ _ ⟨rfl, r₄⟩
  have U := U₂.trans (U₃.trans (U₄.trans U₅))
  refine .pure ⟨?_, U₁.trans U, ⟨_, _, S₅⟩, let ⟨n, s1, s2⟩ := sent; ⟨n, U.log.started s1, U.log.noted s2⟩⟩
  simp [early, r₁.2 (only (U₂.sent a₁)), r₂.2 (only a₃), r₃.2 (only a₄), r₄.2 (only a₅)]

/-- The end of the run. -/
structure Ended (msg : Bytes) (w : Log (scheme caps)) : Prop where
  cor : ∀ j, w.Corrupt j ↔ j = 1 ∨ j = 3
  ok : ∀ i run t, w.Started i run t → Ok msg t
  born : w.Born h0
  old : w.Started 0 2 (.reshare h0 c1 (.reshare 1 0 {0, 1} false))
  new : w.Started 2 3 (.reshare h0 c1 (.reshare 1 0 {0, 1} true)) ∧ w.Noted 2 3 (.key key0)
  sent : Sent w 2 (rq msg)
theorem can_walk (S : St (Ok msg) c ∅ 0 0 P0) : Can (walk msg) c fun a c' => a = true ∧ Ended msg c'.log := by
  refine (can_keygen S).then fun _ c₁ ⟨x, k, xc, S₁, k0, k2, k3, st, born⟩ => ?_
  refine (can_reshare xc S₁ k0 st).then ?_; rintro _ c₂ ⟨rfl, x', xc', S₂, U₂, s2, s3, o, n1, n2⟩
  refine (can_load xc' S₂ (by simpa using k2) (by simpa using k3) s2 s3).then fun _ c₃ ⟨f, k', S₃, k2', k3', U₃, ps⟩ => ?_
  refine (can_sign xc' S₃ k2' k3' ps).then ?_; rintro _ c₄ ⟨rfl, U₄, ⟨_, _, S₄⟩, sent⟩
  have U := U₃.trans U₄
  refine .pure ⟨rfl, fun j => (S₄.cor j).trans (by simp only [mem_insert, mem_singleton]; exact or_comm), fun i r t h => (S₄.runs i r t h).2, ?_, U.log.started o,
    ⟨U.log.started n1, U.log.noted n2⟩, sent⟩
  obtain f | ⟨a, m, i, e, run, aux, s1, s2⟩ := born
  · exact f.elim
  · exact .inr ⟨a, m, i, e, run, aux, (U₂.trans U).log.started s1, (U₂.trans U).log.noted s2⟩

variable {w : Log (scheme caps)}
theorem honest_iff' (h : Holding τ') (c : ℕ) : (model caps).Honest w h c ↔ ¬ w.Corrupt c := by
  simp [Model.Honest, Log.Party, model, Model.adaptive, Model.static, scheme]
/-- One party of each committee fell. -/
theorem Ended.one (E : Ended msg w) {h : Holding τ'} (e : h = h0 ∨ h = h1) {P : ℕ → Prop} {i : DecidablePred P}
    (hP : ∀ j, P j → w.Corrupt j) : #(@filter _ P i h.com.parties) ≤ 1 := by
  rcases e with rfl | rfl
  · refine (card_le_card (t := {1}) fun j hj => ?_).trans (by simp)
    have := (E.cor j).1 (hP j (mem_filter.1 hj).2); have := (mem_filter.1 hj).1; simp [h0, c0] at *; omega
  · refine (card_le_card (t := {3}) fun j hj => ?_).trans (by simp)
    have := (E.cor j).1 (hP j (mem_filter.1 hj).2); have := (mem_filter.1 hj).1; simp [h1, c1] at *; omega
theorem two {h : Holding τ'} (e : h = h0 ∨ h = h1) : h.com.T = 2 := by rcases e with rfl | rfl <;> rfl
theorem Ended.moves (E : Ended msg w) {h new} (e : h = h0 ∨ h = h1) (a : (model caps).Agreed w true h new) : (⟨h.key, new⟩ : Holding τ') = h1 := by
  by_contra n
  obtain ⟨aux, a⟩ := a
  refine absurd (le_trans a (E.one e fun j p => p.elim (fun ⟨i, _, run, s⟩ => ?_) fun p => ?_)) (by rw [two e]; decide)
  · obtain ⟨rfl, rfl⟩ := E.ok _ _ _ s; exact absurd rfl n
  · exact by_contra fun z => p ((honest_iff' ..).2 z)
theorem Ended.protects (E : Ended msg w) : (model caps).Protects w true h0 := by
  refine ⟨E.born, fun h r => ?_⟩
  have e : h = h0 ∨ h = h1 := by
    induction r with
    | first => exact .inl rfl
    | next _ a ih => exact .inr (E.moves ih a)
  exact ⟨lt_of_le_of_lt (E.one e fun j p => by_contra fun z => p ((honest_iff' ..).2 z)) (by rw [two e]; decide),
    (E.one e fun j p => by_contra fun z => p ((honest_iff' ..).2 z)).trans (by show 1 ≤ h.com.T - 1; rw [two e])⟩
theorem Ended.line (E : Ended msg w) : (model caps).Line w true h0 h1 := by
  refine Model.Line.next (h := h0) (new := c1) (c' := 2) .first ⟨.reshare 1 0 {0, 1} false, ?_⟩ (by decide) ⟨2, rfl, 3, _, E.new⟩
  refine le_trans (by decide : 2 ≤ #({0, 1} : Finset ℕ)) (card_le_card fun j hj => mem_filter.2 ⟨hj, ?_⟩)
  rcases mem_insert.1 hj with rfl | hj
  · exact .inl ⟨0, rfl, 2, E.old⟩
  · exact .inr fun z => (honest_iff' ..).1 z ((E.cor j).2 (.inl (mem_singleton.1 hj)))
theorem Ended.fresh (E : Ended msg w) {msg' : Bytes} (ne : msg' ≠ msg) (sig : Sig) : (model caps).New w (Sent w) false 4 ⟨h0, msg', sig⟩ := by
  intro h l
  have e : h = h0 ∨ h = h1 := by
    induction l with
    | first => exact .inl rfl
    | next _ a _ _ ih => exact .inr (E.moves ih a)
  rintro ⟨r, ⟨-, em⟩, en, -⟩
  refine absurd (le_trans en (E.one e fun j p => p.elim (fun ⟨run, s, _⟩ => ?_) fun p => ?_)) (by rw [two e]; decide)
  · have : r = rq msg := E.ok _ _ _ s
    subst this; exact absurd em.symm ne
  · exact by_contra fun z => p ((honest_iff' ..).2 z)
theorem Ended.signed (E : Ended msg w) (sig : Sig) : ¬ (model caps).New w (Sent w) false 4 ⟨h0, msg, sig⟩ := fun N => by
  have did (j : ℕ) (hj : j ∈ ({2, 3} : Finset ℕ)) : Sent w j (rq msg) ∨ w.Corrupt j := by
    rcases mem_insert.1 hj with rfl | hj
    · exact .inl E.sent
    · exact .inr ((E.cor j).2 (.inr (mem_singleton.1 hj)))
  refine N h1 E.line ⟨rq msg, ⟨rfl, rfl⟩, ?_, fun j hj c => (did j hj).resolve_right ((honest_iff' ..).1 c), fun z => by cases z⟩
  exact le_trans (by decide : 2 ≤ #({2, 3} : Finset ℕ)) (card_le_card fun j hj => mem_filter.2
    ⟨hj, (did j hj).imp id fun c z => (honest_iff' ..).1 z c⟩)

theorem adv_pos {α : Type} {A : Adversary (scheme caps) α} {goal : Goal (scheme caps) α}
    (h : ∀ i c, St (Ok msg) c ∅ 0 0 P0 → Can (A i) c fun a c' => True ∈ (fixed table (goal a c')).support) : 0 < chance goal A := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) ?_ _ fun _ _ e => by cases e
  obtain ⟨r, hr, z⟩ := h _ ⟨⟨(), (∅ : Finset ℕ).toList.map .corrupt⟩, fun _ => (), .empty, 0⟩
    ⟨by simp [Log.Corrupt], by simp [Log.Started], fun _ _ e => e.elim, fun _ _ e => (by cases e), rfl, fun _ _ _ e => (by cases e)⟩
  refine MoulinUnaided.Witness.mem_bind 0 MoulinUnaided.Witness.zero_key (mem_then r ?_ z)
  have fs {Q₁ β σ : Type} {R₁ : Q₁ → Type} (h : (x : Q₁) → σ → Prog Oracle Oracle.Answer (R₁ x × σ)) (p : Prog Q₁ R₁ β) (s : σ) :
      fixed table (p.serve h s) = lawWith (fun x s => fixed table (h x s)) p s := by
    induction p generalizing s with
    | ret a => rfl
    | draw d k ih => simp only [Prog.serve, fixed, lawWith, ih]
    | ask x k ih => exact (Hop.fixed_bind table _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
  exact (fs ..).symm ▸ hr
theorem valid (msg' : Bytes) : fixed table ((scheme caps).verify () key0 msg' (sig0 0)) = .pure True :=
  (Hop.fixed_eval table (p := (scheme caps).verify () key0 msg' (sig0 0)) fun _ _ _ _ _ => trivial).trans
    (congrArg _ (eq_true ((Hop.eval_bind table (call (Oracle.expandA _)) _).mpr (accepts_table msg' table (call <| Oracle.hash ·) (fun _ => rfl) _ 0))))
theorem can_forge {msg' : Bytes} {i} (S : St (Ok msg) c ∅ 0 0 P0) :
    Can (forger msg msg' i) c fun f c' => f = ⟨h0, msg', sig0 0⟩ ∧ Ended msg c'.log := by
  refine (can_walk S).then fun _ c₁ ⟨_, E⟩ => (can_oracle _).then ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact .pure ⟨rfl, E⟩

theorem runs : Runs := fun msg => adv_pos (msg := msg) fun _ _ S => (can_walk S).mono fun _ _ ⟨a, E⟩ =>
  mem_true ⟨a, E.protects, E.line, E.cor, E.sent⟩
theorem forges : Forges := fun msg msg' ne => adv_pos (msg := msg) fun _ _ S => (can_forge S).mono fun _ _ ⟨e, E⟩ => by
  subst e
  exact mem_then True (mem_then True (mem_of_eq (valid msg')) (mem_true ⟨trivial, E.protects⟩)) (mem_true ⟨trivial, E.fresh ne _⟩)
theorem counts : Counts := fun msg => adv_pos (msg := msg) fun _ _ S => (can_forge S).mono fun _ _ ⟨e, E⟩ => by
  subst e
  exact mem_then True (mem_then True (mem_of_eq (valid msg)) (mem_true ⟨trivial, E.protects⟩)) (mem_true ⟨trivial, E.signed _⟩)
end MoulinUnaided.Adaptive.Witness
