import Refine.Yedoma.Statement.Party
import Refine.Yedoma.Proof.Party.Places
import Refine.Yedoma.Proof.Party.Macs
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine (keys.Keys name.Salt name.Request Abort)
open Refine.SeedEngine (Matches Words64 Either orElse orOrder)
variable [X : Engine]

/-- The claims on batches, scripts and gifts that the calls of a holder follow. -/
structure Further : Prop extends Below where
  (batch : BatchFollows) (script : Sign.ScriptFollows) (give : Sign.GiveFollows)

omit X in
theorem matches_ok {α β : Type} {rel : α → β → Prop} {r b} (h : Matches rel r (.ok b)) : ∃ a, r = .Ok a ∧ rel a b := by
  cases r <;> simp_all [Matches]
omit X in
theorem matches_err {α β : Type} {rel : α → β → Prop} {r e} (h : Matches rel r (.error e : Except Abort β)) : r = .Err e := by
  cases r <;> simp_all [Matches]
omit X in
theorem given_some {α : Type} {p : Prop} {a b : α} : Points.given p a = some b ↔ p ∧ a = b := by
  unfold Points.given; split <;> simp [*]
omit X in
theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp

theorem _root_.Refine.Yedoma.IsHolder.pool {c h} (H : IsHolder c h) {y : pool.Pool} {P} (e : Pool.of y = P) :
    IsHolder { c with pool := y } { h with pool := P } := ⟨H.fixed, H.batch, e, H.run.2⟩
theorem _root_.Refine.Yedoma.IsHolder.group {c h} (H : IsHolder c h) : IsGroup c.share.group h.G := ⟨H.fixed.1, by rw [Holder.G, ← H.fixed.2.1]; rfl⟩
theorem _root_.Refine.Yedoma.IsHolder.profile {c h} (H : IsHolder c h) : Profile.of c.share.group.profile = h.p := by rw [Holder.p, ← H.fixed.2.1]; rfl
theorem _root_.Refine.Yedoma.IsHolder.me {c h} (H : IsHolder c h) : c.share.me.val = h.me := by rw [Holder.me, ← H.fixed.2.1]; rfl
theorem _root_.Refine.Yedoma.IsHolder.kid {c h} (H : IsHolder c h) : c.share.group.kid = h.G.kid := by rw [Holder.G, ← H.fixed.2.1]; rfl
theorem _root_.Refine.Yedoma.IsHolder.tr {c h} (H : IsHolder c h) : c.share.group.tr = tagOf h.G.tr := by
  rw [Holder.G, ← H.fixed.2.1, show (Share.of c.share).group.tr = _ from H.fixed.1.key.2.symm, tagOf_bytes]

theorem close_spec (B : Below) {c h} (H : IsHolder c h) : party.Party.close c ⦃ c' => IsHolder c' h.close ⦄ := by
  unfold party.Party.close
  step with (B.changes B.words c.pool c.limits).1 as ⟨y, hy⟩
  exact ⟨H.fixed, H.batch, by rw [hy, H.run.1]; rfl, rfl, H.run.2.2⟩
theorem mend_spec (B : Below) {c h} (H : IsHolder c h) : party.Party.mend c ⦃ c' => IsHolder c' h.mend ⦄ := by
  unfold party.Party.mend Holder.mend
  have e : h.pool.broken = c.pool.broken := by rw [← H.run.1]; rfl
  rw [e]
  split
  · exact close_spec B H
  · simpa using H
theorem abandon_spec (B : Below) {c h} (H : IsHolder c h) : party.Party.abandon c ⦃ c' => IsHolder c' h.abandon ⦄ := by
  unfold party.Party.abandon
  step with (B.changes B.words c.pool c.limits).2.1 as ⟨y, hy⟩
  exact ⟨H.fixed, ⟨H.batch.1, .none, H.batch.2.2⟩, by rw [hy, H.run.1]; rfl, H.run.2⟩
theorem withdraw_spec (B : Below) {c h} (H : IsHolder c h) : party.Party.withdraw c ⦃ c' => IsHolder c' h.withdraw ⦄ :=
  close_spec B (h := { h with approved := none }) ⟨H.fixed, H.batch, H.run.1, H.run.2.1, rfl⟩
theorem discard_spec (B : Below) {c h} (H : IsHolder c h) : party.Party.discard c ⦃ c' => IsHolder c' h.discard ⦄ := by
  unfold party.Party.discard
  step with (B.reads B.words).1 as ⟨y, hy⟩
  exact ⟨H.fixed, ⟨H.batch.1, .none, H.batch.2.2⟩, hy, rfl, rfl⟩

theorem new_spec (B : Below) (x s k) (hx : IsShare x s) (fit : Either k) :
    party.Party.new x k ⦃ r => Matches IsHolder r (Holder.new s k) ⦄ := by
  unfold party.Party.new Holder.new
  have valid : (Profile.of x.group.profile).Valid := by have := hx.2.2.1.1; rwa [← hx.2.1] at this
  step with ((B.profiles B.words).2.2 x.group.profile).1 as ⟨b, hb⟩
  rw [if_pos (hb.2 valid)]
  step with (((B.shares B.words).2.2 x s hx).2.2.2.2 k fit).1 as ⟨b1, hb1⟩
  by_cases f : s.Fits k
  · rw [if_pos (hb1.2 f), if_pos f]
    step with (B.reads B.words).1 as ⟨y, hy⟩
    exact ⟨⟨hx.1, hx.2.1, rfl, rfl, rfl⟩, ⟨⟨rfl, rfl⟩, .none, by simp [nats]⟩, hy, rfl, rfl⟩
  · rw [if_neg (fun e => f (hb1.1 e)), if_neg f]
    simp [Matches]

theorem work_none {c h} (H : IsHolder c h) : h.work.isSome = c.work.isSome := by
  have := H.batch.2.1
  generalize c.work = a, h.work = b at this
  cases this <;> rfl

theorem gave_eq (c : party.Party) (a : Tag) : party.Party.gave c a = ok (decide (c.last = some a)) := by
  unfold party.Party.gave
  cases c.last <;> simp [array_eq]

theorem draw_spec (B : Below) {c h} (H : IsHolder c h) (fresh : Tag) (dropped : Slice U8) :
    party.Party.impl.salt c fresh dropped ⦃ o c' =>
      Matches (bytes ·.val = ·) o (h.draw fresh (bytes dropped.val)).1 ∧ IsHolder c' (h.draw fresh (bytes dropped.val)).2 ⦄ := by
  unfold party.Party.impl.salt Holder.draw
  rw [work_none H]
  have len : (bytes dropped.val).length = dropped.val.length := by simp [bytes]
  by_cases w : c.work.isSome
  · simp [w, core.option.Option.is_some, Matches, H]
  · simp only [w, core.option.Option.is_some, Bool.false_eq_true, if_false, len]
    step as ⟨b, hb⟩
    split
    · next hb' =>
      have d : 10 ∣ dropped.val.length := Nat.dvd_of_mod_eq_zero (by simpa [hb'] using hb)
      have most : party.MOST_DROPPED.val = 4096 := by simp [party.MOST_DROPPED]
      step as ⟨i, hi⟩
      have hi : i.val = 40960 := by simpa [most] using hi
      split
      · next big =>
        have : ¬ (10 ∣ dropped.val.length ∧ dropped.val.length ≤ 40960) := by scalar_tac
        simp [this, Matches, H]
      · next small =>
        have : 10 ∣ dropped.val.length ∧ dropped.val.length ≤ 40960 := ⟨d, by scalar_tac⟩
        rw [if_neg (not_not.2 this)]
        step with drop_listed_spec B c dropped as ⟨y, hy, hp⟩
        have Hy : IsHolder y { h with pool := h.pool.dropAll (bytes dropped.val) } := by rw [hy]; exact H.pool (by rw [hp, H.run.1])
        step with mend_spec B Hy as ⟨z, Hz⟩
        have same : z.keys = h.keys ∧ z.share.group.kid = h.G.kid ∧ z.share.setup = h.share.setup := by
          refine ⟨Hz.fixed.2.2.1.trans ?_, Hz.kid.trans ?_, (congrArg (·.setup) Hz.fixed.2.1).trans ?_⟩ <;> unfold Holder.mend <;> split <;> rfl
        have last : z.last = h.last := Hz.batch.1.2.trans (by unfold Holder.mend; split <;> rfl)
        step with drawSalt_eq as ⟨s, hs⟩
        generalize Holder.mend _ = m at Hz ⊢
        rw [SeedEngine.Proof.sealed_eq, Holder.nextSalt, ← same.1, ← same.2.1, ← same.2.2, ← last, ← hs]
        simp only [seed_engine.name.Salt.impl.bytes, gave_eq, bind_tc_ok]
        by_cases again : ¬ z.keys.«seal».isSome ∧ z.last = some s.bytes
        · rw [if_pos (by simpa using again), if_neg again.1, if_pos again.2]
          exact (spec_ok _).2 ⟨rfl, Hz⟩
        rw [if_neg (by simpa using again)]
        split
        · step with sealedSalt_spec z.keys z.share.group.kid z.share.setup fresh as ⟨r, k, hr⟩
          generalize sealedSalt _ _ _ _ = o at hr ⊢
          cases o with
          | error w =>
            obtain ⟨rfl, rfl⟩ := hr
            simpa [core.result.Result.Insts.CoreOpsTry.branch, passed_on, Matches] using Hz
          | ok x =>
            obtain ⟨rfl, rfl⟩ := hr
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
            step as ⟨u, hu⟩
            step as ⟨v, hv⟩
            exact ⟨by simp [Matches, hv, hu], ⟨Hz.fixed.1, Hz.fixed.2.1, rfl, Hz.fixed.2.2.2⟩, ⟨⟨rfl, rfl⟩, Hz.batch.2⟩, Hz.run⟩
        · rw [if_neg fun e => again ⟨‹_›, e⟩]
          step as ⟨u, hu⟩
          step as ⟨v, hv⟩
          exact ⟨by simp [Matches, hv, hu], ⟨Hz.fixed.1, Hz.fixed.2.1, rfl, Hz.fixed.2.2.2⟩, ⟨⟨rfl, rfl⟩, Hz.batch.2⟩, Hz.run⟩
    · next hb' =>
      have : ¬ (10 ∣ dropped.val.length ∧ dropped.val.length ≤ 40960) := fun d => hb' (by simpa [Nat.mod_eq_zero_of_dvd d.1] using hb)
      simp [this, Matches, H]

theorem step_follows (B : Further) {c h} (H : IsHolder c h) (reply : Slice U8) :
    Follows (party.Party.step c reply) (h.step reply) (Matches (bytes ·.val = ·)) IsHolder := by
  intro o h' run
  unfold party.Party.step
  unfold Holder.step at run
  have hw := H.batch.2.1
  rcases e : c.work with _ | ⟨_ | cb, co⟩ <;> rcases e' : h.work with _ | ⟨_ | b, o'⟩ <;> rw [e, e'] at hw <;> rw [e'] at run <;>
    (try (cases hw; done)) <;> (try (cases (Option.rel_some_some.1 hw).1; done))
  · cases run; simp [Matches, H]
  · cases run; simp [Matches, H]
  · have hw := Option.rel_some_some.1 hw
    have hb := Option.rel_some_some.1 hw.1
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨out, b'⟩, run, rfl, rfl⟩ := run
    dsimp only
    have := ((B.batch B.words _ _ H.group c.keys).2 cb b hb).2 reply |>.1 out b' (by rw [H.fixed.2.2.1]; exact run)
    step with this as ⟨r, cb', hr, hb'⟩
    have H' : IsHolder { c with work := some ⟨some cb', co⟩ } { h with work := some ⟨some b', o'⟩ } :=
      ⟨H.fixed, ⟨H.batch.1, .some ⟨.some hb', hw.2⟩, H.batch.2.2⟩, H.run⟩
    cases out with
    | ok m =>
      obtain ⟨a, rfl, ha⟩ := matches_ok hr
      simpa [core.result.Result.is_err, Matches, ha, Except.isOk, Except.toBool] using H'
    | error w =>
      obtain rfl := matches_err hr
      simp only [core.result.Result.is_err, bind_tc_ok, if_true]
      step with abandon_spec B.toBelow H' as ⟨z, Hz⟩
      exact ⟨rfl, Hz⟩

theorem waits_tells (B : Further) {c h} (H : IsHolder c h) : Tells (party.Party.waits_for_verdict c) h.waits Eq := by
  intro o run
  unfold party.Party.waits_for_verdict
  unfold Holder.waits at run
  have hw := H.batch.2.1
  rcases e : c.work with _ | ⟨_ | cb, co⟩ <;> rcases e' : h.work with _ | ⟨_ | b, o'⟩ <;> rw [e, e'] at hw <;> rw [e'] at run <;>
    (try (cases hw; done)) <;> (try (cases (Option.rel_some_some.1 hw).1; done))
  · cases run; simp
  · cases run; simp
  · exact ((B.batch B.words _ _ H.group c.keys).2 cb b (Option.rel_some_some.1 (Option.rel_some_some.1 hw).1)).1 o run

theorem verdict_follows (B : Further) {c h} (H : IsHolder c h) (reply : Slice U8) :
    Follows ((Ask.verdict reply).call c) (h.verdict reply) (Matches (bytes ·.val = ·)) IsHolder := by
  intro o h' run
  unfold Ask.call party.Party.verdict
  unfold Holder.verdict at run
  have hw := H.batch.2.1
  have H0 : IsHolder { c with work := none } { h with work := none } := ⟨H.fixed, ⟨H.batch.1, .none, H.batch.2.2⟩, H.run⟩
  simp only [core.option.Option.take]
  rcases e : c.work with _ | ⟨_ | cb, co⟩ <;> rcases e' : h.work with _ | ⟨_ | b, o'⟩ <;> rw [e, e'] at hw <;> rw [e'] at run <;>
    (try (cases hw; done)) <;> (try (cases (Option.rel_some_some.1 hw).1; done))
  · cases run; simpa [Matches] using H0
  · cases run; simpa [Matches] using H0
  · have hw := Option.rel_some_some.1 hw
    have hb := Option.rel_some_some.1 hw.1
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨out, fin, run⟩ := run
    have := (((B.batch B.words _ _ H.group c.keys).2 cb b hb).2 reply).2 out fin
    refine spec_bind (Pₘ := fun x => Matches (fun _ y => y = ([] : Common.Bytes)) x.1 o ∧ IsHolder x.2 h') ?_ ?_
    swap
    · rintro ⟨r, c'⟩ ⟨hr, hc⟩
      cases r <;> cases o <;> simp_all [Matches, bytes]
    step with this as ⟨r, hr⟩
    unfold party.Party.end
    cases out with
    | error w =>
      obtain rfl := matches_err hr
      cases run
      dsimp only
      step with (B.changes B.words c.pool c.limits).2.1 as ⟨y, hy⟩
      exact ⟨rfl, H0.pool (by rw [hy, H.run.1])⟩
    | ok m =>
      obtain ⟨a, rfl, rfl⟩ := matches_ok hr
      dsimp only at run ⊢
      step with ((B.reads B.words).2.2.2 c.pool).2.2.2.2 a.digest as ⟨k, hk⟩
      rw [H.run.1] at hk
      split at run
      · next known =>
        cases run
        rw [if_pos (hk.2 known)]
        step with (B.changes B.words c.pool c.limits).2.1 as ⟨y, hy⟩
        exact ⟨rfl, H0.pool (by rw [hy, H.run.1])⟩
      next fresh =>
      rw [if_neg (mt hk.1 fresh)]
      obtain ⟨⟨f, l1, l2, l3, l4, size⟩, e⟩ := given_some.1 run
      cases e
      rw [← H.run.1] at size
      have eo : Order.of co = o' := hw.2
      rw [← eo] at f l1
      unfold Pool.size at size
      step with (B.changes B.words c.pool c.limits).2.2.2.2 co a f (by simpa [Outputs.of, Order.of] using l1)
        (by simpa [Outputs.of] using l2) (by simpa [Outputs.of] using l3) (by simpa [Outputs.of] using l4) (by omega) (by omega) (by omega)
        as ⟨y, hy⟩
      exact ⟨by simp [Matches], H0.pool (by rw [hy, H.run.1, eo])⟩

omit X in
theorem at_eq (x : pool.Pool) (places : List Usize) (h : ∀ i ∈ places, i.val < x.parts.val.length) :
    places.mapM (fun i => x.parts.val[i.val]?.map (Part.of ·.item)) = some ((Pool.of x).at (nats places)) := by
  induction places with
  | nil => rfl
  | cons i l ih =>
    have hi := h i (by simp)
    have := ih fun j hj => h j (by simp [hj])
    simp only [Pool.at, nats] at this
    simp [List.mapM_cons, this, Pool.at, nats, Pool.of, hi, Pool.Held.of]

omit X in
theorem places_lt {P : Pool} {o U places} (h : P.admits o U = .ok places) : ∀ i ∈ places, i < P.parts.length := by
  unfold Pool.admits at h
  split at h <;> cases h
  intro i hi
  obtain ⟨x, -, e⟩ := List.mem_filterMap.1 hi
  obtain ⟨z, hz, -⟩ := lastWith_mem e
  exact (List.getElem?_eq_some_iff.1 hz).1
omit X in
theorem admits_few {P : Pool} {o : Order} {U places} (f : o.Formed) (h : P.admits o U = .ok places) : places.length ≤ 128 := by
  unfold Pool.admits at h
  split at h <;> cases h
  refine (List.length_filterMap_le _ _).trans ((List.length_filterMap_le _ _).trans ?_)
  have := f.counts.2.2.1
  simp [Order.named, List.length_flatMap]
  omega

theorem join_follows (B : Further) {c h} (H : IsHolder c h) (F : h.Fixed) (b : Slice U8) :
    Follows (party.Party.join c b) (h.join (bytes b.val)) (Matches (bytes ·.val = ·)) IsHolder := by
  intro o h' run
  unfold party.Party.join
  unfold Holder.join at run
  have hw := work_none H
  have early (x : h.salt = none ∨ h.work ≠ none) : party.Party.admit c b = ok (.Err .Order) := by
    unfold party.Party.admit
    rcases x with x | x
    · rw [H.batch.1.1, x]
    · have : c.work.isSome := by rw [← hw]; exact Option.isSome_iff_ne_none.2 x
      cases c.salt <;> simp [core.option.Option.is_some, this]
  split at run
  · next s hs hn =>
    have cw : c.work = none := by rw [hn] at hw; simpa using hw.symm
    have valid : (Profile.of c.share.group.profile).Valid := by rw [H.profile]; exact F.1.1.1
    have ad := admit_spec B.toBelow c b s (by rw [H.fixed.2.2.1]; exact F.2.1) valid (H.batch.1.1.trans hs) cw
    rw [H.profile, H.fixed.2.2.1, H.fixed.2.2.2.2, H.run.1] at ad
    step with ad as ⟨r, hr⟩
    split at run
    · next w e =>
      rw [e] at hr
      obtain rfl := matches_err hr
      cases run
      simpa [Matches, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using H
    · next q ord places e =>
      rw [e] at hr
      obtain ⟨⟨q', co, cp⟩, rfl, rfl, rfl, rfl⟩ := matches_ok hr
      obtain ⟨-, -, -, formed, -, adm, -⟩ := admit_ok e
      have lt : ∀ i ∈ cp.val, i.val < c.pool.parts.val.length := fun i hi => by
        have := places_lt adm i.val (List.mem_map_of_mem hi)
        rw [← H.run.1] at this
        simpa [Pool.of] using this
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
      obtain ⟨out, st, run⟩ := run
      have few : cp.val.length < 2 ^ 16 := by have := admits_few formed adm; simp [nats] at this; omega
      have := (B.batch B.words _ _ H.group c.keys).1 s q' co (alloc.vec.Vec.deref c.pool.parts) (alloc.vec.Vec.deref cp) _ formed
        (by rwa [deref_val]) (by rw [deref_val, deref_val]; exact at_eq c.pool cp.val lt) out (by rw [H.fixed.2.2.1, H.run.1]; exact st)
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, H.batch.1.1, hs]
      step with this as ⟨r, hr⟩
      have H0 : IsHolder { c with salt := none } { h with salt := none } := ⟨H.fixed, ⟨⟨rfl, H.batch.1.2⟩, H.batch.2⟩, H.run⟩
      cases out with
      | error w =>
        obtain rfl := matches_err hr
        cases run
        simpa [Matches, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using H0
      | ok m =>
        obtain ⟨⟨cb, out⟩, rfl, hb, ho⟩ := matches_ok hr
        obtain ⟨⟨j1, j2⟩, e⟩ := given_some.1 run
        cases e
        simp only [bind_tc_ok]
        unfold party.Party.enter
        simp only [bind_assoc]
        step with (B.changes B.words c.pool c.limits).2.2.2.1 (alloc.vec.Vec.deref cp) (by simpa [Pool.of] using lt) as ⟨y, hy⟩
        step with mend_spec B.toBelow (H0.pool (P := h.pool.lock (nats cp.val)) (hy.trans (by rw [H.run.1, deref_val]))) as ⟨z, Hz⟩
        have hj : nats z.joined.val = [h.joined.1, h.joined.2] := by
          rw [Hz.batch.2.2]; unfold Holder.mend; split <;> rfl
        obtain ⟨u, v, huv⟩ : ∃ u v, z.joined.val = [u, v] := by
          have := congrArg List.length hj
          exact List.length_eq_two.1 (by simpa [nats] using this)
        have hu : u.val = h.joined.1 ∧ v.val = h.joined.2 := by simpa [huv, nats] using hj
        have att : co.attempts.val.length ≤ 64 := by have := formed.counts.2.2.1; simpa [Order.of] using this
        step as ⟨i0, h0⟩
        have h0 : i0 = u := by simp [h0, huv]
        step as ⟨i1, h1⟩
        step as ⟨i2, h2⟩
        have h2 : i2 = v := by simp [h2, huv]
        step as ⟨i4, h4⟩
        have h4 : i4.val = co.attempts.val.length := by rw [h4]; scalar_tac
        step as ⟨i5, h5⟩
        refine ⟨ho, Hz.fixed, ⟨Hz.batch.1, .some ⟨.some hb, rfl⟩, ?_⟩, Hz.run⟩
        simp [nats, h1, h5, h0, h2, h4, hu, Order.of]
  · next no =>
    have : h.salt = none ∨ h.work ≠ none := by
      by_contra x
      push Not at x
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 x.1
      exact no s hs x.2
    rw [early this]
    cases run
    simpa [Matches, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using H

end Refine.Yedoma.PartyProof
