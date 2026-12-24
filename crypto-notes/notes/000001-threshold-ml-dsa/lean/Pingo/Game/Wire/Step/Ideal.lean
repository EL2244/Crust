import Pingo.Game.Wire.Frame

/-! # Pingo: the adversary's calls of the resources, and commands -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {s : Mir Γ} {L : Rec Γ} {c : Config (scheme Γ)}

namespace Ctx.Fine
variable (F : X.Fine c s L)
include F
theorem shared_eq {t : Mir Γ} (e : c.shared = ⟨t.truth.tapes, t.truth.fair, t.book.started, t.book.passed⟩) :
    { c with shared := ⟨t.truth.tapes, t.truth.fair, t.book.started, t.book.passed⟩ } = c := by rw [← e]
/-- A read of a tape. -/
theorem on_read {G x a} (ok : ¬ Disjoint G X.C) : X.Fine c { s with ledger := ⟨.read G x, a⟩ :: s.ledger } L := by
  obtain ⟨h, N, D⟩ := F.rest
  have ch : Change X.C (fun _ => False) s L h { s with ledger := ⟨.read G x, a⟩ :: s.ledger } L h :=
    .push (pick := s.truth.pick) a N.lawful ok .same (.inl trivial) List.suffix_rfl
  exact F.shared_eq (t := s) F.same.shared ▸ F.still D ch F.fine (F.tabs.on_unread (by exact trivial) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
    (F.shut.frame N ch) (N.frame ch)
theorem coins_eq (pid Y) : c.shared.coins pid Y =
    Ideal.coins ⟨s.truth.tapes, s.truth.fair, fun _ _ _ => False, fun _ _ _ => none⟩ pid Y := by rw [F.same.shared]; rfl
theorem with_coins {pid Y d} (e : s.ledger.layout pid = some Y)
    (hd : d = Ideal.coins ⟨s.truth.tapes, s.truth.fair, fun _ _ _ => False, fun _ _ _ => none⟩ pid Y) :
    X.Fine c { s with ledger := ⟨.coins pid, d⟩ :: s.ledger } L := by
  obtain ⟨h, N, D⟩ := F.rest
  have ok : s.ledger.Allows X.C s.truth.tapes s.truth.pick (.coins pid) := by simp [Allows, e]
  have ch : Change X.C (· = .call (.coins pid)) s L h { s with ledger := ⟨.coins pid, d⟩ :: s.ledger } L h :=
    .push _ N.lawful ok .same (.inr rfl) List.suffix_rfl
  have N' := N.frame ch (coins := by
    rintro p ⟨⟩ d' m n
    cases (List.mem_cons.1 m).resolve_right n
    exact ⟨Y, e, hd⟩)
  have := F.still D ch F.fine (F.tabs.on_unread (by exact trivial) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl) (F.shut.frame N ch) N'
  exact F.shared_eq (t := s) F.same.shared ▸ this
/-- A call for the masked coins. -/
theorem on_coins {pid Y} (e : s.ledger.layout pid = some Y) :
    X.Tri (M.inner X.C X.p.key X.part (.coins pid)) s L fun d s' L' => d = c.shared.coins pid Y ∧ X.Fine c s' L' :=
  .inner_sure (by simp [Allows, e]) trivial (t := s.truth) (by simp only [truth, e]; rfl) ⟨(F.coins_eq pid Y).symm, F.with_coins e rfl⟩
theorem on_resource {who} (hw : ∀ i ∈ who, i ∈ X.C) (x : Ask Γ) : X.Tri (M.resource X.C X.p X.part who x) s L fun a s' L' =>
    (c.shared.answer c.log.Corrupt who x).1 = a ∧ X.Fine { c with shared := (c.shared.answer c.log.Corrupt who x).2 } s' L' := by
  obtain ⟨h, N, D⟩ := F.rest
  have sh := F.same.shared
  cases x with
  | read G x =>
    simp only [M.resource, Ideal.answer]
    split_ifs with q
    · obtain ⟨i, a, b⟩ := q
      have ok : ¬ Disjoint G X.C := not_disjoint_iff.2 ⟨i, b, hw i a⟩
      exact .inner_sure ok trivial rfl ⟨by rw [sh], F.on_read ok⟩
    · exact .pure ⟨rfl, F⟩
  | start pid Y =>
    refine .pure ⟨rfl, ?_⟩
    have : (fun p M i => c.shared.started p M i ∨ p = pid ∧ M = Y ∧ i ∈ who ∧ ¬ c.log.Corrupt i) = c.shared.started := by
      funext p M i; exact propext (or_iff_left fun q => q.2.2.2 ((F.same.corrupt i).2 (hw i q.2.2.1)))
    simp only [Ideal.answer, this]; exact F
  | result pid Y =>
    refine .book_seq ?_
    have e : c.shared.passed = s.book.passed := by rw [sh]
    simp only [Ideal.answer, e]
    rcases who with _ | i
    · exact .pure ⟨rfl, F⟩
    rcases q : s.book.passed pid Y i with _ | d
    · simp only [Option.bind_some, q]; exact .pure ⟨rfl, F⟩
    · simp only [Option.bind_some, q]
      exact .map ((F.on_coins (N.passed pid Y i (by simp [q]))).mono fun _ _ _ k => ⟨by rw [k.1]; rfl, k.2⟩)
  | peek pid Y =>
    refine .book_seq ?_
    have e : c.shared.started = s.book.started := by rw [sh]
    simp only [Ideal.answer, e]
    split_ifs with q
    · exact .map ((F.on_coins (N.started pid Y _ q.choose_spec).1).mono fun _ _ _ k => ⟨by rw [k.1], k.2⟩)
    · exact .pure ⟨rfl, F⟩
  | pass pid Y i d =>
    simp only [M.resource]
    refine Tri.sure (M.run_change ..) ⟨trivial, ?_⟩
    simp only [Ideal.answer, F.same.corrupt, sh]
    split_ifs with q
    · have ch : Change X.C (· = .pass pid Y i) s L h { s with book := { s.book with
          passed := fun q M l => if q = pid ∧ M = Y ∧ l = i then some d else s.book.passed q M l } } L h :=
        .book N.lawful (passed := fun p M l => by
          by_cases u : p = pid ∧ M = Y ∧ l = i
          · obtain ⟨rfl, rfl, rfl⟩ := u; exact .inr rfl
          · exact .inl (if_neg u))
      refine F.still D ch F.fine (F.tabs.alike rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl) F.shut
        (N.frame ch (passed := ?_))
      rintro _ _ _ ⟨⟩ -
      obtain ⟨p, -, hp⟩ := exists_honest_active X.row X.few Y 0
      exact (N.started _ _ _ (q.2.1 p hp)).1
    · exact F.shared_eq (t := s) sh ▸ F
/-- A command that starts no pool. -/
theorem on_desk {i n} {t : Command (types Γ)} {d : Desk Γ} (hi : i ∉ X.C) (nb : ¬ s.book.begun i n) (pool : d.pool = (s.book.desk i).pool)
    (approved : d.approved = (s.book.desk i).approved ∨ ∃ r : Approval Γ, d.approved = update (s.book.desk i).approved n (some r) ∧
      r.2.1.length < 256 ∧ t = .sign ⟨holding X.p, r.1, r.2, none⟩) :
    X.Fine (stepped c i n (.inl t) none d ((c.state i).vault n) c.shared) (s.stepped i n (.inl t) d) L := by
  obtain ⟨h, N, D⟩ := F.rest
  have np : d.pool n = none := by
    rw [pool]; exact Option.eq_none_iff_forall_ne_some.2 fun r e => nb (D.pool i n r e).2.2.1
  have pl i' n' : (update s.book.desk i d i').pool n' = (s.book.desk i').pool n' := by
    by_cases e : i' = i
    · subst e; simp [pool]
    · simp [e]
  have ch : Change X.C (· = .desk i n) s L h (s.stepped i n (.inl t) d) L h :=
    .book N.lawful (pool := fun i' n' => .inl (pl i' n')) (named := fun i' n' _ _ e _ _ => (pl i' n').symm.trans e)
      (begun := fun _ _ => ⟨.inl, Or.imp_right fun e => by cases e.2; rfl⟩) (approved := fun i' n' => by
        by_cases e : i' = i
        · subst e
          rcases approved with a | ⟨r, a, -⟩
          · simp [a]
          by_cases e : n' = n
          · subst e; exact .inr ⟨Option.eq_none_iff_forall_ne_some.2 fun r e => nb (D.approved _ _ r e).1, rfl⟩
          · simp [a, e]
        · simp [e])
  refine F.finish D hi ch ⟨fun _ _ e => by cases e; exact ⟨rfl, rfl⟩, nofun, nofun, nofun⟩ F.fine F.tabs F.shut (N.frame ch) .rfl
    (by simp [np]) ?_ (fun r e => ?_) F.same.shared
  · have := (F.same.state i hi).2.2.2 n
    rw [← pool, np] at this; rw [np]; exact this
  · rcases approved with a | ⟨r', a, b, rfl⟩
    · exact .inl (a ▸ e)
    · rw [a, update_self] at e; cases e; exact .inr ⟨b, rfl⟩
/-- Step 1, with bytes that are new. -/
theorem on_name {i n} {t : Command (types Γ)} {Y : Layout Γ} {j x out} (hi : i ∉ X.C) (nb : ¬ s.book.begun i n) (hj : Y.S j = i)
    (pos : 0 < Y.blocks.val * Y.size) (new : ⟨.bytes, x⟩ ∉ L) :
    X.Fine (stepped c i n (.inl t) out ((s.book.desk i).after n Y j (.named x)) ((c.state i).vault n) c.shared)
      (s.stepped i n (.inl t) ((s.book.desk i).after n Y j (.named x))) (⟨.bytes, x⟩ :: L) := by
  obtain ⟨h, N, D⟩ := F.rest
  have np : (s.book.desk i).pool n = none := Option.eq_none_iff_forall_ne_some.2 fun r e => nb (D.pool i n r e).2.2.1
  have c₁ : Change X.C (· = .desk i n) s L h (s.stepped i n (.inl t) ((s.book.desk i).after n Y j (.named x))) L h :=
    .restage N.lawful i n Y j _ _ rfl fun _ e m => by cases e; exact (new m).elim
  have ch := c₁.trans (.grow c₁.lawful (List.suffix_cons ⟨.bytes, x⟩ L))
  have e : ((s.book.desk i).after n Y j (.named x)).pool n = some ⟨Y, j, .named x⟩ := update_self ..
  refine F.finish D hi ch ⟨fun _ _ e => by cases e; exact ⟨rfl, rfl⟩, nofun, nofun, nofun⟩ F.fine (F.tabs.plain (.bytes x)) F.shut
    (N.frame ch) .rfl (fun r q => ?_) ?_ (fun _ => .inl) F.same.shared
  · cases e.symm.trans q
    refine ⟨hj, .inr rfl, pos, List.mem_cons_self, fun i' n' r q u => ?_⟩
    rcases ch.pool i' n' with a | a
    · have := (D.pool i' n' r (a.symm.trans q)).2.2.2.2
      rw [u] at this; exact (new this.1).elim
    · cases a; exact ⟨hj.symm, rfl⟩
  · have := (F.same.state i hi).2.2.2 n
    rw [np] at this; rw [e]; exact this
end Ctx.Fine

theorem keepsIdeal : KeepsIdeal := fun Γ X => ⟨fun who x c s L F => by
    simp only [Model.answer, M.move, F.same.corrupt]
    split_ifs with q
    · exact .of_eq rfl (.map ((F.on_resource q x).mono fun _ _ _ k => ⟨congrArg some k.1, k.2⟩))
    · exact .of_eq rfl (.pure ⟨rfl, F⟩),
  fun i c s L F => by
    simp only [Model.answer, M.move, Model.static, false_and, if_false]
    exact .of_eq rfl (.pure ⟨rfl, F⟩)⟩
theorem keepsCommand : KeepsCommand := fun Γ X i n t => Ctx.keeps_step fun c s L F hi nb => by
  replace nb := nb rfl
  rcases t with _ | _ | r | _ | _ | Y <;> try exact F.on_desk hi nb rfl (.inl rfl)
  · simp only [Desk.step]
    split_ifs with q
    · refine F.on_desk hi nb rfl (.inr ⟨_, rfl, q.2.2, ?_⟩)
      obtain ⟨a, b, m, d⟩ := r; obtain ⟨rfl, rfl, -⟩ := q; rfl
    · exact F.on_desk hi nb rfl (.inl rfl)
  · simp only [Desk.step]
    split_ifs with q
    · refine .whole (.map (.act (.drawn (p := unif Salt) rfl (M.run_bytes ..) fun x _ => ⟨rfl, fun nB _ => ?_⟩)))
      exact F.on_name hi nb q.1.choose_spec q.2.1 fun m => nB (.inl (.inr (.inl ⟨L, x, List.suffix_rfl, m⟩)))
    · exact F.on_desk hi nb rfl (.inl rfl)
end Pingo.Game
