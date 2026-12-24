import Refine.Yedoma.Statement.Holds
import Refine.Yedoma.Proof.Party.Model
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]
open Sign (Script)

/-- The claims that the steps below a holder return. -/
structure Safe : Prop where
  (keeps : PoolKeeps) (batch : BatchReturns) (script : Sign.ScriptReturns) (give : Sign.GiveReturns)

variable {E : Sight}
/-- The invariant apart from the run in work. -/
structure Loose (E : Sight) (h : Holder) : Prop where
  fixed : h.Fixed
  pool : h.pool.Sound h.p ∧ h.pool.size + (if h.work.isSome then 256 else 0) ≤ min (256 * h.joined.1) 4351
  joined : h.joined.1 ≤ 2 ^ 32 ∧ h.joined.2 ≤ 64 * h.joined.1
  work : ∀ w ∈ h.work, w.order.Formed ∧ h.pool.Locks w.order.carried ∧ ∃ b ∈ w.batch, b.Good E h.p w.order

theorem loose {h : Holder} (G : h.Good E) : Loose E h := ⟨G.fixed, ⟨G.pool.1, G.pool.2.2⟩, G.joined, G.work⟩
theorem Loose.good {h : Holder} (L : Loose E h) (b : h.pool.broken = false) (f : ∀ f ∈ h.flight, f.Good E h) : h.Good E :=
  ⟨L.fixed, ⟨L.pool.1, b, L.pool.2⟩, L.joined, L.work, f⟩
/-- A change of the pool that keeps the shapes, the size and the locks. -/
theorem Loose.swap {h : Holder} (L : Loose E h) {P : Pool} (s : P.Sound h.p) (n : P.size ≤ h.pool.size)
    (l : ∀ c, h.pool.Locks c → P.Locks c) : Loose E { h with pool := P } :=
  ⟨L.fixed, ⟨s, by have := L.pool.2; dsimp only; omega⟩, L.joined, fun w hw => ⟨(L.work w hw).1, l _ (L.work w hw).2.1, (L.work w hw).2.2⟩⟩
theorem Loose.close (S : Safe) {h : Holder} (L : Loose E h) : h.close.Good E := by
  obtain ⟨s, n, l, -⟩ := ((S.keeps h.p).2 h.pool L.pool.1).1
  have := L.swap s n l
  exact Loose.good ⟨this.fixed, this.pool, this.joined, this.work⟩ rfl fun _ e => nomatch e
theorem spared {h h' : Holder} {f : Flight} (G : f.Good E h) (e : h'.share = h.share) (k : h'.keys = h.keys)
    (s : h.pool.Spares h'.pool) (b : h'.pool.broken = false) : f.Good E h' := by
  obtain ⟨-, sa, sg, -⟩ := s b
  refine ⟨by rw [k]; exact G.run, by unfold Holder.p; rw [e]; exact G.script, by unfold Holder.p; rw [e]; exact G.sets, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha, e, st⟩ := G.items.1 y hy
    exact ⟨a, sa a ha st, e, st⟩
  · intro y hy
    obtain ⟨a, ha, e, st⟩ := G.items.2 y hy
    exact ⟨a, sg a ha st, e, st⟩
theorem Loose.mend (S : Safe) {h h' : Holder} (G : h.Good E) (L : Loose E h') (e : h'.share = h.share) (k : h'.keys = h.keys)
    (f : h'.flight = h.flight) (s : h.pool.Spares h'.pool) : h'.mend.Good E := by
  unfold Holder.mend
  split
  · exact L.close S
  · next b =>
    have b : h'.pool.broken = false := by simpa using b
    exact L.good b fun x hx => spared (G.flight x (f ▸ hx)) e k s b

omit X in
theorem spares_trans {P Q R : Pool} (a : P.Spares Q) (b : Q.Spares R) : P.Spares R := fun h => by
  obtain ⟨b0, b1, b2, b3⟩ := b h
  obtain ⟨a0, a1, a2, a3⟩ := a b0
  exact ⟨a0, fun x hx s => b1 x (a1 x hx s) s, fun x hx s => b2 x (a2 x hx s) s, fun x hx s => b3 x (a3 x hx s) s⟩
omit X in
theorem dropAll_keeps (K : PoolKeeps) {p} {P : Pool} (s : P.Sound p) (b) :
    (P.dropAll b).Sound p ∧ (P.dropAll b).size ≤ P.size ∧ P.Spares (P.dropAll b) := by
  unfold Pool.dropAll
  induction List.range (b.length / 10) using List.reverseRecOn with
  | nil => exact ⟨s, le_rfl, fun h => ⟨h, fun _ h _ => h, fun _ h _ => h, fun _ h _ => h⟩⟩
  | append_singleton l i ih =>
    rw [List.foldl_append]
    obtain ⟨a, b', c⟩ := ((K p).2 _ ih.1).2.2.1 ((b.drop (10 * i)).take 10)
    exact ⟨a, b'.trans ih.2.1, spares_trans ih.2.2 c⟩
omit X in
theorem pass_broken (P : Pool) (o made) : (P.pass o made).broken = P.broken := by
  unfold Pool.pass
  dsimp only
  generalize (made.attempts.zip o.attempts).zipIdx.reverse = l
  suffices ∀ Q : Pool, (l.foldl (fun (Q : Pool) x => Q.bind ⟨made.digest, o.index .Low x.2⟩ (o.nameOf made.digest (x.1.2.1, .Kept))
    (o.nameOf made.digest (x.1.2.2, .Fresh)) x.1.1) Q).broken = Q.broken from this _
  induction l with
  | nil => intro Q; rfl
  | cons x l ih =>
    intro Q
    rw [List.foldl_cons, ih]
    unfold Pool.bind
    dsimp only
    split <;> rfl

theorem draw_good (S : Safe) {h : Holder} (G : h.Good E) (fresh b) : (h.draw fresh b).2.Good E := by
  unfold Holder.draw
  split
  · exact G
  · next w =>
    split
    · exact G
    · obtain ⟨s, n, sp⟩ := dropAll_keeps S.keeps G.pool.1 b
      have none : h.work = none := by simpa using w
      have L : Loose E { h with pool := h.pool.dropAll b } :=
        ⟨G.fixed, ⟨s, by have := G.pool.2.2; dsimp only; omega⟩, G.joined, by simp [none]⟩
      have := L.mend S G rfl rfl rfl sp
      have m : Stays h _ := mend_stays { h with pool := h.pool.dropAll b }
      dsimp only
      split
      · exact this
      next s k e =>
      have F := fixed_salt G.fixed e
      refine ⟨by unfold Holder.Fixed at F ⊢; dsimp only; rw [m.1]; exact F, this.pool, this.joined, this.work, fun f hf => ?_⟩
      have g := this.flight f hf
      exact ⟨by have := g.run; rwa [(Prod.mk.inj m.2.1).1, ← (nextSalt_keeps e).2.2.2.1] at this, g.script, g.sets, g.items⟩
theorem abandon_good (S : Safe) {h : Holder} (G : h.Good E) : h.abandon.Good E := by
  obtain ⟨s, n, sp⟩ := ((S.keeps h.p).2 h.pool G.pool.1).2.1
  have b : h.abandon.pool.broken = false := G.pool.2.1
  refine ⟨G.fixed, ⟨s, b, ?_⟩, G.joined, nofun, fun f hf => spared (G.flight f hf) rfl rfl sp b⟩
  have := G.pool.2.2
  simp only [Holder.abandon, Option.isSome_none, Bool.false_eq_true, if_false]
  omega
theorem withdraw_good (S : Safe) {h : Holder} (L : Loose E h) : h.withdraw.Good E :=
  Loose.close S (h := { h with approved := none }) ⟨L.fixed, L.pool, L.joined, L.work⟩
theorem discard_good (S : Safe) {h : Holder} (G : h.Good E) : h.discard.Good E :=
  ⟨G.fixed, ⟨(S.keeps _).1, rfl, by simp [Holder.discard, Pool.empty, Pool.size]⟩, G.joined, nofun, fun _ e => nomatch e⟩

theorem step_good (S : Safe) (W : Laws E) {h : Holder} (G : h.Good E) (reply) : ∃ a ∈ h.step reply, a.2.Good E := by
  unfold Holder.step
  split
  · next b o e =>
    obtain ⟨f, l, b', hb, g⟩ := G.work _ e
    cases hb
    obtain ⟨⟨out, b'⟩, ha, keep⟩ := (((S.batch E W h.G h.keys G.fixed.2.1).2 o b g).2 reply).1
    refine ⟨_, by rw [Option.mem_def.1 ha]; rfl, ?_⟩
    cases out with
    | error w => exact abandon_good S G
    | ok m =>
      change Holder.Good E { h with work := some ⟨some b', o⟩ }
      refine ⟨G.fixed, by simpa [e] using G.pool, G.joined, ?_, fun f hf => have g := G.flight f hf; ⟨g.run, g.script, g.sets, g.items⟩⟩
      rintro w ⟨⟩
      exact ⟨f, l, b', rfl, keep (by simp [Except.toOption])⟩
  · exact ⟨_, rfl, G⟩
theorem waits_some (S : Safe) (W : Laws E) {h : Holder} (G : h.Good E) : h.waits ≠ none := by
  unfold Holder.waits
  split
  · next b o e =>
    obtain ⟨-, -, b', hb, g⟩ := G.work _ e
    cases hb
    exact ((S.batch E W h.G h.keys G.fixed.2.1).2 o b g).1
  · nofun

theorem verdict_good (S : Safe) (W : Laws E) {h : Holder} (G : h.Good E) (reply) :
    ∃ a ∈ h.verdict reply, a.2.Good E := by
  unfold Holder.verdict
  split
  · next b o e =>
    obtain ⟨f, l, b', hb, g⟩ := G.work _ e
    cases hb
    obtain ⟨out, ha, fit⟩ := (((S.batch E W h.G h.keys G.fixed.2.1).2 o b g).2 reply).2
    have ha := Option.mem_def.1 ha
    cases out with
    | error w => exact ⟨_, by rw [ha]; rfl, abandon_good S G⟩
    | ok made =>
      have fit := fit made rfl
      by_cases known : h.pool.Knows made.digest
      · exact ⟨_, by rw [ha]; exact if_pos known, abandon_good S G⟩
      have may : h.pool.MayPass h.p o made := ⟨f, fit.1, fit.2, fun y hy t => known (by
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl | rfl⟩) | ⟨c, hc, rfl⟩
        · exact .inl ⟨x, hx, t⟩
        · exact .inr (.inl ⟨x, hx, t⟩)
        · exact .inr (.inr ⟨x, hx, .inl t⟩)
        · exact .inr (.inr ⟨x, hx, .inr t⟩)
        · obtain ⟨x, hx, n⟩ := (l c hc).1
          exact .inl ⟨x, hx, n ▸ t⟩), l⟩
      obtain ⟨s, n, sp⟩ := ((S.keeps h.p).2 h.pool G.pool.1).2.2.2.2.1 o made may
      have size := G.pool.2.2
      have j := G.joined
      simp only [e, Option.isSome_some, if_true] at size
      obtain ⟨⟨c1, c2, c3, c4⟩, -⟩ := fit
      have f : o.Formed := f
      obtain ⟨d1, d2, d3, d4, -⟩ := f.counts
      have b : (h.pool.pass o made).broken = false := (pass_broken _ _ _).trans G.pool.2.1
      refine ⟨_, by
        rw [ha]
        refine (if_neg known).trans ?_
        exact given_some.2 ⟨⟨f, c3.le, by unfold lanes; omega, by unfold lanes; omega, by unfold lanes; omega, by omega⟩, rfl⟩, ?_⟩
      exact ⟨G.fixed, ⟨s, b, by simp only [Option.isSome_none, Bool.false_eq_true, if_false]; omega⟩, G.joined, nofun,
        fun f hf => spared (G.flight f hf) rfl rfl sp b⟩
  · refine ⟨_, rfl, G.fixed, ⟨G.pool.1, G.pool.2.1, ?_⟩, G.joined, nofun,
      fun f hf => have g := G.flight f hf; ⟨g.run, g.script, g.sets, g.items⟩⟩
    have := G.pool.2.2
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    omega

theorem join_good (S : Safe) (W : Laws E) {h : Holder} (G : h.Good E) (b) (fair : h.joined.1 < 2 ^ 32) :
    ∃ a ∈ h.join b, a.2.Good E := by
  unfold Holder.join
  split
  · next s hs hn =>
    split
    · exact ⟨_, rfl, G⟩
    · next q o places e =>
      obtain ⟨formed, adm, -, of, sets, ok, -⟩ := admit_ok e
      have G0 : Holder.Good E { h with salt := none } :=
        ⟨G.fixed, G.pool, G.joined, G.work, fun f hf => have g := G.flight f hf; ⟨g.run, g.script, g.sets, g.items⟩⟩
      obtain ⟨-, -, -, kn, -⟩ := fixed_facts G.fixed
      have small : q.preparers.val < 2 ^ h.p.n := by
        rw [← kn]
        refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
        by_contra bit
        have i32 : i < 32 := by
          by_contra big
          exact bit (Nat.testBit_lt_two_pow (q.preparers.hBounds.trans_le (Nat.pow_le_pow_right (by omega) (by simpa using big))))
        have := adm.1.2.2.2.2.1 i (Finset.mem_union_left _ (by simpa [SeedEngine.members, i32] using bit))
        omega
      obtain ⟨out, ha, good⟩ := (S.batch E W h.G h.keys G.fixed.2.1).1 s q o (h.pool.at places) of formed.1 small sets.2.1 (by
        intro x hx
        obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hx
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hi
        exact (G.pool.1.parts z (List.mem_of_getElem? hz)).1)
      have ha := Option.mem_def.1 ha
      cases out with
      | error w => exact ⟨_, by rw [ha]; rfl, G0⟩
      | ok x =>
        have j := G.joined
        refine ⟨_, by rw [ha]; exact given_some.2 ⟨⟨fair, by omega⟩, rfl⟩, ?_⟩
        obtain ⟨-, s', n, sp, locks⟩ := ((S.keeps h.p).2 h.pool G.pool.1).2.2.2.1 o q.preparers places ok
        have size := G.pool.2.2
        have few := admit_few e
        simp only [hn, Option.isSome_none, Bool.false_eq_true, if_false] at size
        have L : Loose E { h with salt := none, pool := h.pool.lock places, joined := (h.joined.1 + 1, h.joined.2 + o.attempts.length)
                                  work := some ⟨some x.1, o⟩ } := by
          refine ⟨G.fixed, ⟨s', by simp only [Option.isSome_some, if_true]; omega⟩, ?_, ?_⟩
          · have := of.counts.2.2.1
            dsimp only; omega
          · rintro w ⟨⟩
            exact ⟨of, locks, x.1, rfl, good x rfl⟩
        have := L.mend S G rfl rfl rfl sp
        revert this
        unfold Holder.mend
        dsimp only
        split <;> exact id
  · exact ⟨_, rfl, G⟩

end Refine.Yedoma.PartyProof
