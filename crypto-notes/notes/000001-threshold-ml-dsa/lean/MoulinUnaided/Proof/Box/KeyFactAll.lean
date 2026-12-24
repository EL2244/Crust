import MoulinUnaided.Proof.Box.EndFound
import MoulinUnaided.Proof.Box.KeyFactCalls
import MoulinUnaided.Proof.Box.KeyFactStep
import MoulinUnaided.Proof.Box.NetTruth
open Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {l : Log} {r : ℕ} {j : Party G} {u : Run G} {D : Duo G} {key : ℕ → Pair}

theorem onBox_key_lasts {α} (p : Boxed α) (b : List KeyState) : ∀ y ∈ (onBox G O p b).support, ∀ of < b.length,
    (y.2[of]?.map (·.s)) = b[of]?.map (·.s) := by
  refine onBox_lasts (I := fun b' => ∀ of < b.length, b'[of]?.map (·.s) = b[of]?.map (·.s)) (fun x b' i => ?_) p b fun _ _ => rfl
  refine Yields.fixed (P := fun y : x.Reply × List KeyState => ∀ of < b.length, y.2[of]?.map (·.s) = b[of]?.map (·.s)) ?_ O
  cases x <;> simp only [Moulin.Proof.Box.answer]
  · exact .map (.all fun _ => i)
  · split_ifs
    · refine .map (.all fun _ of h => Eq.trans ?_ (i of h))
      have := i of h
      rw [List.getElem?_eq_getElem h] at this
      obtain ⟨_, e, -⟩ := Option.map_eq_some_iff.1 this
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]
    · exact .pure i
  · next κ x =>
    split
    swap
    · exact .pure i
    next k e =>
    refine .map (Yields.mono (P := fun o => ∀ z ∈ o, z.2.s = k.s) ?_ fun o y of h => Eq.trans ?_ (i of h))
    · cases x <;> simp only [step] <;> split
      any_goals exact .pure nofun
      · exact .any fun _ => .pure (on_some rfl)
      · exact .map (.all fun _ => on_some rfl)
      · exact .any fun _ => .any fun _ => .pure (on_some rfl)
      · exact .any fun _ => .any fun _ => .pure (on_some rfl)
      · exact .map (.all fun o _ e => by cases o <;> cases e; rfl)
    · cases o with
      | none => rfl
      | some z =>
        by_cases hk : κ = of
        · subst hk
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, e]
          exact congrArg some (y z rfl)
        · rw [List.getElem?_set_ne hk]
theorem both_key_lasts (x : Call G) : ∀ y ∈ (fixed O (both x D)).support, ∀ of < D.2.length,
    (y.2.holder of).s = (D.holder of).s := by
  intro y hy of h
  rw [fixed_both, PMF.mem_support_map_iff] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  have := onBox_key_lasts _ _ y hy of h
  rw [Duo.holder_at h] at this
  obtain ⟨k, e, e'⟩ := Option.map_eq_some_iff.1 this
  simp only [Duo.holder, List.getD, e, Option.getD_some] at e' ⊢
  exact e'

variable (F : D.Facts O) (hk : ∀ of < D.2.length, key of = (D.holder of).s)
include F
theorem Duo.Facts.inRange (reads : Reads) {of} (h : of < D.2.length) : Moulin.Proof.InRange (D.holder of).s :=
  let ⟨⟨c, hc⟩, _⟩ := F.keys _ (List.mem_of_getElem? (Duo.holder_at h)); hc ▸ reads.2.1 c
include hk
theorem Duo.Facts.view (e : D.1.s.runs[r]? = some u) : Book.view ⟨D.1.s, D.1.told, key⟩ r u = D.book.view r u :=
  congrArg (View.mk r u _ · _) (hk _ (F.runs r u e).lt)
theorem Duo.Facts.given (e : D.1.s.runs[r]? = some u) : Book.Given ⟨D.1.s, D.1.told, key⟩ r u :=
  ⟨e, (F.runs r u e).lead, fun of ρ x h => ((F.runs r u e).gen of ρ x h).1, fun P k ρ x h => ((F.runs r u e).hand P k ρ x h).2,
    fun _ _ _ a b c => F.view hk e ▸ F.passed e a b c 0⟩
theorem Duo.Facts.fool (reads : Reads) (e : D.1.s.runs[r]? = some u) (x : Item G) (hl : lead u.parties = some j)
    (hb : (D.1.s.place r j).stage.Begins) :
    (Book.view ⟨D.1.s, D.1.told, key⟩ r u).First O (l.fooled ∨ D.book.Fooling O (.net r j x)) [x] := by
  rw [F.view hk e]
  intro d dw a h hd
  cases h
  refine (Classical.em _).imp (fun c => .inr ⟨u, e, hl, ?_⟩) (View.safe (F.inRange reads (F.runs r u e).lt))
  have shape := F.shaped r u e j
  unfold PartyRun.Shaped at shape
  show match (D.1.s.place r j).stage with | .made .. => _ | .resharing .. => _ | _ => False
  cases hs : (D.1.s.place r j).stage <;> rw [hs] at hb shape <;> try exact hb.elim
  · obtain ⟨of, ρ, x, rfl⟩ : ∃ of ρ x, u = .keygen of ρ x := by have := shape.1; cases u <;> simp_all
    rwa [show (D.book.view r (.keygen of ρ x)).t.d = 0 from ((F.runs r _ e).gen _ _ _ rfl).1,
      show (0 : Auth Moulin.Fp).v.s.1 = 0 from congrArg Prod.fst KeyVec.zero_s] at c
  · obtain ⟨P, k, ρ, x, rfl⟩ : ∃ P key ρ x, u = .reshare P key ρ x := by have := shape.1; cases u <;> simp_all
    rwa [← hd _ _ _ _ rfl] at c

theorem Duo.Facts.judged (ok : G.Ok) (untied : Untied) (reads : Reads) (M : D.book.Mine O l) (x : Call G) :
    Yields (fun y => Book.Mine O ⟨y.2.s, y.2.told, key⟩ (l.next O D.book x ⟨y.2.s, y.2.told, key⟩))
      (Sim.judged D.Valid x D.1) := by
  have M0 (x B') : Book.Mine O ⟨D.1.s, D.1.told, key⟩ (l.next O D.book x B') :=
    M.retell (fun r u e => ⟨rfl, hk _ (F.runs r u e).lt, Log.next_old e⟩) .inl
  have M1 (x B' t) : Book.Mine O ⟨D.1.s, update D.1.told D.1.s.runs.length t, key⟩ (l.next O D.book x B') :=
    M.retell (fun r u e => ⟨update_of_ne (List.getElem?_eq_some_iff.1 e).1.ne .., hk _ (F.runs r u e).lt, Log.next_old e⟩) .inl
  cases x <;> simp only [Sim.judged]
  · exact .play (.map (.all fun _ => M0 ..))
  · refine .play ?_
    simp only [answer, State.toss]
    split_ifs
    · exact .map (.all fun _ => (M0 ..).quiet rfl rfl rfl rfl (List.subset_cons_self ..) rfl rfl rfl fun _ => .inl)
    · exact .pure (M0 ..)
  · unfold Sim.make
    split
    swap
    · exact .pure (M0 ..)
    next N _ h o hc =>
    have can := hc
    simp only [State.canKeygen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at can
    obtain ⟨_, -, _, out, ⟨-, fits, one⟩, -, rfl⟩ := can
    refine .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure ((M1 ..).start (first := fun _ => ⟨0, fun _ => none, 0⟩)
      rfl rfl rfl rfl rfl rfl
      (fun _ h => update_of_ne h ..) (fun of h => (Nat.lt_succ_iff_lt_or_eq.1 h).imp_right fun e => ⟨N.ρ, N.rid, by rw [e]⟩)
      (fun r h => (mem_kept h).imp_right fun a => ⟨a.1, ?_⟩)
      (fun _ => Log.next_new (by simp only [State.named, Duo.book, hc]; rfl) List.getElem?_concat_length) fun j => ?_)
    · obtain ⟨rfl, f⟩ := a
      simp only [View.Curved, Book.view, State.keep, update_self]
      exact (fair_curved out fits one ((untied G N.x).2.1 _ _ _ out |>.2.2 _ _) f).imp_right fun y =>
        (onCurve_shift ok _ _).2 ((y.add (onCurve_const ok _)).congr (by rw [neg_zero, zero_sub, neg_neg]; rfl) fun _ _ => rfl)
    · split_ifs with t
      · exact ⟨fun _ => t, fun _ _ _ => trivial⟩
      · exact ⟨False.elim, fun _ _ _ => trivial⟩
  · unfold Sim.batch
    split
    swap
    · exact .pure (M0 ..)
    refine .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure ((M1 ..).start (first := fun _ => ⟨0, fun _ => none, 0⟩)
      rfl rfl rfl rfl rfl rfl
      (fun _ _ => rfl) (fun _ => .inl) (fun _ => .inl) False.elim fun j => ?_)
    split_ifs with t
    · exact ⟨fun _ => t, fun _ _ _ => trivial⟩
    · exact ⟨False.elim, fun _ _ _ => trivial⟩
  · unfold Sim.reshare
    split
    swap
    · exact .pure (M0 ..)
    next P k N _ h o hc =>
    have can := hc
    simp only [State.canReshare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at can
    obtain ⟨_, -, _, out, ⟨-, -, -, -, fits, one⟩, -, rfl⟩ := can
    refine .any fun _ => .any fun _ => .any fun _ => .pure ((M1 ..).start (first := fun _ => ⟨0, fun _ => none, 0⟩)
      rfl rfl rfl rfl rfl rfl
      (fun _ h => update_of_ne h ..) (fun _ => .inl) (fun r h => (mem_kept h).imp_right fun a => ⟨a.1, ?_⟩)
      (fun _ => Log.next_new (by simp only [State.named, Duo.book, hc]; rfl) List.getElem?_concat_length) fun j => ?_)
    · obtain ⟨rfl, f⟩ := a
      simp only [View.Curved, Book.view, State.keep, update_self]
      exact (fair_curved out fits one ((untied G N.x).2.2 _ _ _ out |>.2.2.2 _ _) f).imp_right fun y =>
        (onCurve_shift ok _ _).2 (y.congr (sub_sub_cancel _ _) fun _ _ => rfl)
    · split_ifs with t
      · exact ⟨fun _ => t, fun _ _ _ => trivial⟩
      all_goals exact ⟨False.elim, fun _ _ _ => trivial⟩
  · next r j x =>
    have plain (m : Sim G) (hs : m.s = D.1.s) (ht : m.told = D.1.told) : Yields (fun y => Book.Mine O ⟨y.2.s, y.2.told, key⟩
        (l.next O D.book (.net r j x) ⟨y.2.s, y.2.told, key⟩)) (m.play (.net r j x)) := by
      obtain ⟨_, _, _, _⟩ := m
      cases hs; cases ht
      exact .play (.onRun (P := fun s => Book.Mine O ⟨s, _, key⟩ _) (M0 _ D.book) fun u e =>
        (M0 _ D.book).step (F.given hk e) x (F.shaped r u e j) (F.fool hk reads e x))
    unfold Sim.before
    cases e : D.1.s.runs[r]? with
    | none => exact plain _ rfl rfl
    | some u =>
      simp only [Option.elim]
      split
      swap
      · exact plain _ rfl rfl
      split
      any_goals exact plain _ rfl rfl
      next c y σ k hs =>
      split_ifs
      · exact plain _ rfl rfl
      rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
      refine .any fun ν => ?_
      rw [pure_bind]
      have fine := (M0 (.net r j (.coms c)) D.book).member r u e j
      have M2 := (M0 (.net r j (.coms c)) D.book).put (a := ⟨_, .coms y (σ + ν) k⟩) e
        ⟨fine.first, fun _ => fine.old (by rw [hs]; trivial), by have := fine.staged; rw [hs] at this; exact this⟩
      refine .play (.onRun (P := fun s => Book.Mine O ⟨s, _, key⟩ _) M2 fun u' e' => ?_)
      cases e.symm.trans e'
      have g := F.given hk e
      have shape := F.shaped r u e j
      refine M2.step ⟨g.run, g.lead, g.gen, g.hand, g.vouch⟩ _ ?_ fun _ h => ?_
      · simp only [State.put_member, PartyRun.Shaped, hs] at shape ⊢; exact shape
      · simp only [State.put_member] at h; exact h.elim
  · next r j L =>
    exact .play (.onRun (P := fun s => Book.Mine O ⟨s, _, key⟩ _) (M0 (.relay r j L) D.book) fun u e =>
      (M0 _ D.book).follow (F.given hk e) L (F.shaped r u e j))
  · next c x =>
    split
    · exact .map (.all fun _ => (M0 ..).wave ..)
    · exact .play ((M0 (.turn c _) D.book).turn F.started ..)
  · next c =>
    split
    swap
    · exact .play ((M0 (.unpad c) D.book).unpad c)
    split_ifs
    swap
    · exact .pure (M0 ..)
    refine Yields.bind (P := fun m => Book.Mine O ⟨m.s, m.told, key⟩ (l.next O D.book (.unpad c) D.book)) ?_
      fun m h => .play (h.unpad c)
    unfold Sim.aim
    dsimp only
    split
    any_goals exact .map (.all fun _ => (M0 ..).wave ..)
    exact .pure (M0 ..)
  · exact .play (.pure (M0 ..))
end MoulinUnaided.Box
