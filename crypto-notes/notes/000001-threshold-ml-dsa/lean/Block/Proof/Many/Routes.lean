import Block.Proof.Many.Tied
/-! # The three ways in which the reduction takes a step -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {x : Command τ ⊕ In} {s : Option ℕ} {w u : Cfg G Q} {r : Config (scheme Q)} {σ : Type}
  {ρ : Res × World Keys}

theorem runs_other {st : ℕ → Machine} {m j k} (e : Edit s n (st i) m) (h : ¬ (j = i ∧ k = n)) : (update st i m j).runs k = (st j).runs k := by
  by_cases e' : j = i
  · subst e'; rw [update_self]; exact e.2 k fun e'' => h ⟨rfl, e''⟩
  · rw [update_of_ne e']
theorem Near.heads {P st} {z : World σ} (N : Near P w st z) (l) : Near P w st (z.1, { z.2 with heads := l }) :=
  ⟨N.part, N.prep, fun o p => ⟨(N.board o p).1, (N.board o p).2, (N.board o p).3, (N.board o p).4⟩, N.offer, N.leave⟩
theorem started_old {j k c} (h : ¬ (j = i ∧ k = n)) (a : (next w i n x ρ).log.Started j k c) : w.log.Started j k c :=
  (started_add.1 a).resolve_right fun e => h ⟨e.1, e.2.1⟩
theorem noted_old {j k y} (h : ¬ (j = i ∧ k = n)) (a : (next w i n x ρ).log.Noted j k y) : w.log.Noted j k y :=
  (noted_add.1 a).resolve_right fun e => h ⟨e.1, e.2.1⟩
theorem Runs.now (R : Runs w.log i n x s) {c} (a : (next w i n x ρ).log.Started i n c) : session c = s :=
  R.within c ((started_add.1 a).symm.imp (·.2.2) id)
variable (H : Tied bad g w u r) (R : Runs w.log i n x s) (d : Did G Q bad i n x s (w.state i) w.shared ρ)
include d in
theorem free_iff {o} : Free g ρ.2.1 o ↔ Free g w.shared.1 o := forall₂_congr fun _ _ => d.ours.not
include H R d
/-- The step runs on the copy alone. -/
theorem Tied.copy (hs : ∀ sid, s = some sid → ¬ Ours g w.shared.1 sid) (nj : ¬ Joins x) {ρ' : Res × World Keys} {V}
    (E : Ends w.shared.1.1.named i s n (w.state i) (u.state i) V ρ.1 ρ'.1)
    (I : InStep (all G Q bad) (all G Q bad) s (Reads s w.shared.1.1) w.shared u.shared ρ.2 ρ'.2) :
    Tied bad g (next w i n x ρ) (next u i n x ρ') r := by
  have T := H.tidy.next R d
  have quiet (o) (e : s = some o) (f : Free g w.shared.1 o) :
      ρ.1.1.2 = [] ∧ ρ.1.2 = w.state i ∧ ρ.2.1 = w.shared.1 ∧ BoardCell o w.shared.2 ρ.2.2 := by
    have z : ρ.2.1.1.drawn o = none := by_contra fun z => by
      have a := d.ours.1 (T.rooted o z)
      exact f _ (fun e' => hs o e (e' ▸ a)) a
    have := d.still o e (d.undrawn z) z
    exact ⟨this.1, this.2.1.resolve_right fun h => nj h.1, this.2.2⟩
  refine ⟨T, ?_, (H.unear.step E.2.1 I).mono fun o h => h ∘ d.ours.2, I.right.named.trans (H.unamed.trans I.left.named.symm),
    I.right.count.trans (H.ucount.trans I.left.count.symm), ?_, fun j h => ?_, fun o h => ?_, fun j k h => ?_,
    (H.rnear.aside d fun o e f => (quiet o e f).2).mono fun o => (free_iff d).1, d.moved.count ▸ H.rcount, H.rheads,
    H.rkey.trans (by rw [← d.key]; rfl), fun j k h => ?_, H.rcorrupt, fun j k c a => started_add.2 (.inl (H.rstarted j k c a)),
    fun j k y a => noted_add.2 (.inl (H.rnoted j k y a)), fun j k c sid st sc f => ?_,
    fun j k y a => let ⟨c, o, b⟩ := H.rours j k y a; ⟨c, o, started_add.2 (.inl b.1), b.2.1, d.ours.2 b.2.2⟩,
    I.right.coins.trans (H.ucoins.trans I.left.coins.symm), H.rcoins.trans_eq (congrArg List.length d.moved.coins.symm)⟩
  · simp only [next, H.ulog, E.1]
  · obtain ⟨l, a, b⟩ := I.heads; exact b.trans (H.uheads ▸ a.symm)
  · have : ρ'.2.1.2.key = u.shared.1.2.key := I.drew.elim (fun y => by rw [y.2.1]) fun ⟨_, _, _, _, _, _, _, _, _, y⟩ => by rw [y]; rfl
    exact (congrArg (·.getD j 0) this).trans ((H.ukey j h).trans (by rw [← d.key]))
  · have old := H.unumber o (h.imp (· ∘ d.ours.2) (d.moved.named ▸ id))
    show ρ'.2.1.2.number o = ρ.2.1.2.number o
    rcases I.drew with y | ⟨v, t, N, e, nm, _, _, _, y, y'⟩
    · rw [y.1, y.2.1]; exact old
    · rw [y, y']
      by_cases c : o = v
      · subst c; simp only [all, update_self]
        refine H.unumber _ (.inl ?_)
        cases ot : t.old; exacts [hs _ e, fun a => hs _ e (.next nm ot a)]
      · simp only [all, update_of_ne c]; exact old
  · by_cases e : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := e; rw [next_self, next_self]; exact E.2.1.run
    · exact (runs_other E.2.1.right e).trans ((H.uruns j k fun c sid st sc => h c sid (started_add.2 (.inl st)) sc ∘ d.ours.2).trans
        (runs_other d.edit e).symm)
  · refine (H.rruns j k fun c st => (h c (started_add.2 (.inl st))).imp fun _ a => ⟨a.1, (free_iff d).1 a.2⟩).trans ?_
    by_cases e : j = i ∧ k = n
    swap; · exact (runs_other d.edit e).symm
    obtain ⟨rfl, rfl⟩ := e; rw [next_self]
    by_cases b : ∃ c, (next w j k x ρ).log.Started j k c
    · obtain ⟨c, b⟩ := b; obtain ⟨sid, sc, f⟩ := h c b
      rw [(quiet sid ((R.now b).symm.trans sc) ((free_iff d).1 f)).2.1]
    · cases x with
      | inl c => exact (b ⟨c, started_add.2 (.inr ⟨rfl, rfl, rfl⟩)⟩).elim
      | inr => rw [(d.idle rfl (H.tidy.idle fun c a => b ⟨c, started_add.2 (.inl a)⟩)).2]
  · replace f := (free_iff d).1 f
    by_cases e : j = i ∧ k = n
    swap
    · have := H.back j k c sid (started_old e st) sc f
      exact ⟨fun a => this.1 ((runs_other d.edit e).symm.trans_ne a), fun y a => this.2 y (noted_old e a)⟩
    obtain ⟨rfl, rfl⟩ := e
    have q := quiet sid ((R.now st).symm.trans sc) f
    have old {y} (a : (next w j k x ρ).log.Noted j k y) : w.log.Noted j k y := (noted_add.1 a).resolve_right fun a => by simp [q.1] at a
    rw [next_self, q.2.1]
    rcases started_add.1 st with b | ⟨-, -, b⟩
    · exact ⟨(H.back j k c sid b sc f).1, fun y a => (H.back j k c sid b sc f).2 y (old a)⟩
    · have no := R.fresh (b ▸ rfl)
      exact ⟨fun a => (a (H.tidy.idle no)).elim, fun y a => let ⟨c', b', _⟩ := H.tidy.noted _ _ _ (old a); (no c' b').elim⟩
/-- The step runs in the game with one key. -/
theorem Tied.real {sid} (e₀ : s = some sid) (hs : Ours g w.shared.1 sid) (hc : ∃ c, x = .inl c ∨ w.log.Started i n c) {ρ' : Res × World Pair} {V}
    (E : Ends w.shared.1.1.named i s n (w.state i) (r.state i) V ρ.1 ρ'.1)
    (I : InStep (all G Q bad) (one Q bad) s (Reads s w.shared.1.1) w.shared r.shared ρ.2 ρ'.2) :
    Tied bad g (next w i n x ρ) ⟨u.log.add (.step i n x ρ'.1.1.1 ρ'.1.1.2), u.state, u.shared.1,
        { u.shared.2 with heads := u.shared.2.heads ++ ρ'.2.2.heads }⟩
      ⟨r.log.add (.step i n x ρ'.1.1.1 ρ'.1.1.2), update r.state i ρ'.1.2, ρ'.2.1, { ρ'.2.2 with heads := [] }⟩ := by
  refine ⟨H.tidy.next R d, ?_, ((H.unear.aside d fun o e p => by cases e₀.symm.trans e; exact (p hs).elim).heads _).mono fun o h => h ∘ d.ours.2,
    H.unamed.trans d.moved.named.symm, H.ucount.trans d.moved.count.symm, ?_, fun j h => (H.ukey j h).trans (by rw [← d.key]; rfl),
    fun o h => ?_, fun j k h => ?_, ((H.rnear.step E.2.1 I).heads _).mono fun o => (free_iff d).1,
    I.right.count ▸ d.moved.count ▸ H.rcount, rfl, ?_, fun j k h => ?_, corrupt_add.trans H.rcorrupt,
    fun j k c a => started_add.2 ((started_add.1 a).imp_left (H.rstarted j k c)),
    fun j k y a => noted_add.2 ((noted_add.1 a).imp (H.rnoted j k y) (E.1 ▸ id)), fun j k c o st sc f => ?_, fun j k y a => ?_,
    H.ucoins.trans d.moved.coins.symm,
    (congrArg List.length I.right.coins).trans_le (H.rcoins.trans_eq (congrArg List.length d.moved.coins.symm))⟩
  · simp only [next, H.ulog, E.1]
  · obtain ⟨l, a, b⟩ := I.heads
    rw [H.rheads] at b; exact (congrArg₂ (· ++ ·) H.uheads b).trans a.symm
  · have h' : ¬ Ours g w.shared.1 o ∨ ∃ c N, w.shared.1.1.named o = some (.keygen c, N) := h.imp (· ∘ d.ours.2) (d.moved.named ▸ id)
    exact (H.unumber o h').trans (d.number (h'.imp (fun a e => by cases e₀.symm.trans e; exact a hs) .inr)).symm
  · by_cases e : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := e; obtain ⟨c, b⟩ := hc
      exact (h c sid (started_add.2 (b.symm.imp id fun b => ⟨rfl, rfl, b⟩)) ((R.within c b).trans e₀) (d.ours.2 hs)).elim
    · exact (H.uruns j k fun c sid st sc => h c sid (started_add.2 (.inl st)) sc ∘ d.ours.2).trans (runs_other d.edit e).symm
  · have : ρ'.2.1.2 = r.shared.1.2 := I.drew.elim (·.2.1) fun ⟨_, _, _, _, _, _, _, _, _, y⟩ => y
    exact this.trans (H.rkey.trans (by rw [← d.key]; rfl))
  · by_cases e : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := e; rw [next_self]; simp only [update_self]; exact E.2.1.run
    · exact (runs_other E.2.1.right e).trans ((H.rruns j k fun c st => (h c (started_add.2 (.inl st))).imp fun _ a =>
        ⟨a.1, (free_iff d).1 a.2⟩).trans (runs_other d.edit e).symm)
  · replace f := (free_iff d).1 f
    by_cases e : j = i ∧ k = n
    swap
    · have := H.back j k c o (started_old e st) sc f
      exact ⟨fun a => started_add.2 (.inl (this.1 ((runs_other d.edit e).symm.trans_ne a))),
        fun y a => (this.2 y (noted_old e a)).imp (fun a => started_add.2 (.inl a)) fun a => noted_add.2 (.inl a)⟩
    obtain ⟨rfl, rfl⟩ := e
    have go (a : ρ.1.1.2 ≠ [] ∨ ρ.1.2.runs k ≠ none) : (r.log.add (.step j k x ρ'.1.1.1 ρ'.1.1.2)).Started j k c := by
      refine started_add.2 ((started_add.1 st).imp_left fun b => ?_)
      obtain ⟨c', b' | ⟨-, -, b'⟩, -⟩ := began H.tidy R d a
      exacts [(R.fresh (b' ▸ rfl) c b).elim, (H.back j k c o b sc f).1 b']
    refine ⟨fun a => go (.inr (by rwa [next_self] at a)), fun y a => ?_⟩
    rcases noted_add.1 a with b | ⟨-, -, b⟩
    · obtain ⟨c', st', -⟩ := H.tidy.noted _ _ _ b
      cases (H.tidy.next R d).once _ _ _ _ st (started_add.2 (.inl st'))
      exact ((H.back j k c o st' sc f).2 y b).imp (fun a => started_add.2 (.inl a)) fun a => noted_add.2 (.inl a)
    · exact ⟨go (.inl (List.ne_nil_of_mem b)), noted_add.2 (.inr ⟨rfl, rfl, E.1 ▸ b⟩)⟩
  · rcases noted_add.1 a with b | ⟨rfl, rfl, -⟩
    · obtain ⟨c, o, b⟩ := H.rours j k y b; exact ⟨c, o, started_add.2 (.inl b.1), b.2.1, d.ours.2 b.2.2⟩
    · obtain ⟨c, b⟩ := hc
      exact ⟨c, sid, started_add.2 (b.symm.imp id fun b => ⟨rfl, rfl, b⟩), (R.within c b).trans e₀, d.ours.2 hs⟩
end Block.Many
