import Refine.SeedEngine.Proof.After.Close
import Refine.SeedEngine.Proof.After.Blinded
/-! # A run after the message: the Verdict of a check -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Proof

theorem unpair {α β γ : Type} (f : α → β → γ) (p : α × β) : Std.uncurry f p = f p.1 p.2 := by cases p; rfl

theorem listed_erase {U V j : ℕ} (h : members V = (members U).erase j) : listed V = (listed U).erase j := by
  rw [(listed_nodup _).erase_eq_filter, listed, listed, List.filter_filter]
  refine List.filter_congr fun i hi => Bool.eq_iff_iff.2 ?_
  have := Finset.ext_iff.1 h i
  simpa [mem_members, List.mem_range.1 hi] using this

/-- The bytes toward holder v. -/
def toward (k : keys.Keys) (P : Plan) (m : Mem) (j c : ℕ) (g : Bytes) (mine : List Pending) (v : ℕ) : Option Bytes :=
  (covered k ((checkOf P c).folds.val.map (·.ring)) v g ((listed (preparers P)).erase j)
    (mine.map fun a => blindSum P m j (a.folds P) (Check.tested P (a.folds P) m a.claim) v)).map fun l =>
      (List.zipWith (encode (deg P)) ((checkOf P c).folds.val.map (·.ring)) l).flatten

/-- What the steps toward the targets read. -/
structure Due (X : Ext) (aes : Cipher) (k : keys.Keys) (r : run.Run) (m : Mem) (c : Usize) (mine : List Pending) (t : Slice store.Data)
    (w : terms.Weight) : Prop where
  fit : Either k
  running : Running r.plan
  serves : Serves X aes k r.plan
  keys : k.me = r.me ∧ k.terms = r.plan.terms
  me : r.me.val ∈ listed (preparers r.plan)
  small : IsSmall r.small (deg r.plan)
  store : Stands r.plan r.store m
  done : r.done.val < cap ∧ verdictIn r.plan (r.done.val + 1) = some c.val
  order : mine.map (·.ring) = List.range (checkOf r.plan c.val).folds.val.length ∧ ∀ a ∈ mine, a.check = c.val ∧ BlindsThere (a.folds r.plan) m
  tested : List.Forall₂ (Tested r.plan m) t.val mine
  weight : IsWeight r.plan.terms (preparers r.plan) r.me.val 0 w

section
variable {X : Ext} {aes : Cipher} {k : keys.Keys} {r : run.Run} {m : Mem} {c : Usize} {mine : List Pending} {t : Slice store.Data}
  {w : terms.Weight}

theorem judge_terms_spec (W : Words64) (D : Due X aes k r m c mine t w) (n v : Usize) (hn : n.val = (checkOf r.plan c.val).folds.val.length)
    (hv : v.val < r.plan.terms.n.val) : run.after.Run.judge_terms r c n t v w ⦃ p => AreParts ((checkOf r.plan c.val).folds.val.map (·.ring)) p.val
      (mine.map fun a => blindSum r.plan m r.me.val (a.folds r.plan) (Check.tested r.plan (a.folds r.plan) m a.claim) v.val) ⦄ := by
  have hc := verdictIn_lt D.done.2
  have lm : mine.length = n.val := by simpa [hn] using congrArg List.length D.order.1
  have lt := D.tested.length_eq
  have l3 := (D.running.checks _ (check_mem hc)).1
  unfold run.after.Run.judge_terms run.after.Run.judge_terms_loop
  refine index_loop _ (fun j (p : alloc.vec.Vec terms.Part) => p.val.length = j ∧ ∀ i (h : i < p.val.length),
    IsPart ((checkOf r.plan c.val).folds.val.map (·.ring))[i]! 1 p.val[i] (mine.map fun a =>
      blindSum r.plan m r.me.val (a.folds r.plan) (Check.tested r.plan (a.folds r.plan) m a.claim) v.val)[i]!) _ _ _ _ (by simp)
    ⟨rfl, nofun⟩ ?_ ?_
  · intro i it it' p hi e I
    have hf : i.val < (checkOf r.plan c.val).folds.val.length := hn ▸ hi
    have hm : i.val < mine.length := lm ▸ hi
    have mem := D.order.2 _ (List.getElem_mem hm)
    have er : mine[i.val].ring = i.val := by simpa [hm, hf] using congrArg (·[i.val]?) D.order.1
    have ef : foldsAt r.plan c.val i.val = mine[i.val].folds r.plan := by rw [Pending.folds, mem.1, er]
    simp only [run.after.Run.judge_terms_loop.body, e, bind_tc_ok, run.after.Run.judge_term, bind_assoc_eq]
    refine spec_bind (check_at c hc) ?_
    rintro _ rfl
    refine spec_bind (folds_at i hf) ?_
    rintro _ rfl
    step as ⟨d, hd⟩
    have td := (List.forall₂_iff_get.1 D.tested).2 i.val (by omega) hm
    simp only [List.get_eq_getElem, ← hd] at td
    have law := blinded_at W D.running ((D.running.checks _ (check_mem hc)).2.2.2.2 _ (folds_mem hf)) D.small (holder_lt D.running D.me) hv D.store
      (by rw [ef]; exact mem.2) D.weight (D.running.plain.1.whole.2.2.2 _ (check_mem hc) _ (folds_mem hf)).1 (late D.running (check_mem hc) (folds_mem hf)) d v rfl (tested := Check.tested r.plan (foldsAt r.plan c.val i.val) m mine[i.val].claim) (by rw [ef]; exact td)
      (by cases mine[i.val].claim <;> exact nofun)
    refine spec_bind law fun q hq => ?_
    have : p.val.length < Usize.max := by have := I.1; scalar_tac
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, by simp [hp', I.1], fun j hj => ?_⟩
    by_cases z : j < p.val.length
    · simpa only [hp', List.getElem_append_left z] using I.2 j z
    · have z : j = i.val := by simp [hp'] at hj; have := I.1; omega
      subst z
      rw [getElem!_pos _ _ (by simpa using hf), getElem!_pos _ _ (by simpa using hm), List.getElem_map, List.getElem_map, ← ef]
      rw [foldsAt, getElem!_pos (checkOf r.plan c.val).folds.val _ hf] at hq ⊢
      simpa [hp', I.1] using hq
  · intro it it' p e I
    simp only [run.after.Run.judge_terms_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp [I.1, hn], by simp [lm, hn], I.2⟩

theorem judge_one_spec (W : Words64) (D : Due X aes k r m c mine t w) (v : Usize) (hv : v.val ∈ listed (preparers r.plan))
    (out kept : alloc.vec.Vec U8) (ho : out.val.length + 99 < 2 ^ 59) (hk : kept.val.length + 99 < 2 ^ 59) {b}
    (e : toward k r.plan m r.me.val c.val (bytes r.g.val) mine v.val = some b) :
    run.after.Run.judge_one r k c t v w out kept ⦃ o s => o.val.length ≤ out.val.length + 99 ∧ s.val.length ≤ kept.val.length + 99 ∧
      if v.val = r.me.val then o = out ∧ bytes s.val = bytes kept.val ++ b else bytes o.val = bytes out.val ++ b ∧ s = kept ⦄ := by
  have M := umax W
  have hd := D.done.1
  rw [cap_eq] at hd
  have hc := verdictIn_lt D.done.2
  have ok3 := D.running.checks _ (check_mem hc)
  have v32 := (mem_listed.1 hv).1
  have m32 := (mem_listed.1 D.me).1
  obtain ⟨l, el, rfl⟩ := Option.map_eq_some_iff.1 e
  unfold run.after.Run.judge_one
  step as ⟨n, hn⟩
  step with rings_in_spec as ⟨rings, hr⟩
  rw [hn, ringsIn, D.done.2, Option.elim_some] at hr
  refine spec_bind (judge_terms_spec W D rings.len v (by simp [hr]) (holder_lt D.running hv)) fun p hp => ?_
  step as ⟨i2, _⟩
  step as ⟨b, hb⟩
  simp only [hb, if_true, bind_tc_ok]
  step as ⟨i3, _⟩
  step as ⟨b1, hb1⟩
  simp only [hb1, if_true, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  step as ⟨i4, h4⟩
  step with members_spec as ⟨ends, he⟩
  rw [listed_erase (without_eq m32 h4 rfl rfl)] at he
  have cast : (UScalar.cast .U8 v).val = v.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  have n31 : k.terms.n.val ≤ 31 := D.fit.fit.valid.2.2.1
  have mn : k.me.val < k.terms.n.val := D.fit.fit.me
  refine spec_bind ((covers_holds W).1 k _ p.slice _ ends.deref (UScalar.cast .U8 v) r.g l (by omega) D.fit.marks.1 (fun j hj => ?_) hp
    (by rw [cast, deref_val, he]; exact el)) fun s hs => ?_
  · have hj : j.val ∈ nats ends.val := List.mem_map_of_mem (deref_val ends ▸ hj)
    rw [he, (listed_nodup _).mem_erase_iff] at hj
    have := holder_lt D.running hj.2
    rw [← D.keys.2] at this
    exact ⟨by omega, by rw [D.fit.paired.pairs]; exact this, fun z => hj.1 (by rw [z, D.keys.1])⟩
  have all (o : alloc.vec.Vec U8) (h : o.val.length + 99 < 2 ^ 59) := put_all_spec W (degree_of D.running.terms).1 o
    (alloc.vec.Vec.deref ⟨s⟩) rings.deref (v := l) (by rw [deref_val, deref_val, hr]; exact hs)
    (by rw [deref_val, hr]; intro g hg; obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg; exact late D.running (check_mem hc) hf)
    (by simpa [deref_val, hr] using ok3.1) h
  simp only [deref_val, hr] at all
  split
  · rename_i z
    exact spec_bind (all kept hk) fun s' hs' => (spec_ok _).2 ⟨by simp, hs'.2, (if_pos (by rw [z])).mpr ⟨rfl, hs'.1⟩⟩
  · rename_i z
    exact spec_bind (all out ho) fun s' hs' => (spec_ok _).2 ⟨hs'.2, by simp, (if_neg fun y => z (UScalar.eq_of_val_eq y)).mpr ⟨hs'.1, rfl⟩⟩

theorem judge_all_spec (W : Words64) (D : Due X aes k r m c mine t w) (targets : Slice Usize) (ht : nats targets.val = listed (preparers r.plan))
    (out kept : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 58) (hk : kept.val = []) {l b}
    (e : ((listed (preparers r.plan)).erase r.me.val).mapM (toward k r.plan m r.me.val c.val (bytes r.g.val) mine) = some l)
    (e' : toward k r.plan m r.me.val c.val (bytes r.g.val) mine r.me.val = some b) :
    run.after.Run.judge_all r k c t targets w out kept ⦃ o s => bytes o.val = bytes out.val ++ l.flatten ∧ bytes s.val = b ∧
      o.val.length < 2 ^ 59 ⦄ := by
  have len : targets.val.length ≤ 32 := by rw [← nats_length, ht]; exact listed_le _
  have nd := listed_nodup (preparers r.plan)
  rw [nd.erase_eq_filter] at e
  unfold run.after.Run.judge_all run.after.Run.judge_all_loop
  refine index_loop _ (fun j (y : alloc.vec.Vec U8 × alloc.vec.Vec U8) => y.1.val.length ≤ out.val.length + 99 * j ∧ y.2.val.length ≤ 99 * j ∧
    (∃ l', (((nats targets.val).drop j).filter (· != r.me.val)).mapM (toward k r.plan m r.me.val c.val (bytes r.g.val) mine) = some l' ∧
      bytes y.1.val ++ l'.flatten = bytes out.val ++ l.flatten) ∧
    bytes y.2.val = if r.me.val ∈ (nats targets.val).take j then b else []) _ _ _ _ (by simp)
    ⟨by simp, by simp [hk], ⟨l, by simpa [ht] using e, rfl⟩, by simp [hk]⟩ ?_ ?_
  · rintro i it it' ⟨o, s⟩ hi nx ⟨I1, I2, ⟨l', I3, I4⟩, I5⟩
    have hi : i.val < targets.val.length := by simpa using hi
    have hi' : i.val < (nats targets.val).length := by simpa using hi
    dsimp only at I1 I2 I4 I5
    simp only [run.after.Run.judge_all_loop.body, nx, bind_tc_ok]
    step as ⟨v, hv⟩
    have ev : (nats targets.val)[i.val] = v.val := by simp [nats, hv]
    have mem : v.val ∈ listed (preparers r.plan) := by rw [← ht, ← ev]; exact List.getElem_mem hi'
    rw [List.drop_eq_getElem_cons hi', ev] at I3
    rw [List.take_succ_eq_append_getElem hi', ev]
    by_cases z : v.val = r.me.val
    · have new : r.me.val ∉ (nats targets.val).take i.val := fun y => by
        have := (List.nodup_append.1 (show ((nats targets.val).take i.val ++ (nats targets.val).drop i.val).Nodup by
          rw [List.take_append_drop, ht]; exact nd)).2.2 _ y v.val (by rw [List.drop_eq_getElem_cons hi', ev]; simp)
        exact this z.symm
      rw [List.filter_cons_of_neg (by simp [z])] at I3
      refine spec_bind (judge_one_spec W D v mem o s (by omega) (by omega) (by rw [z]; exact e')) ?_
      rintro ⟨o', s'⟩ ⟨h1, h2, h3⟩
      rw [if_pos z] at h3
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, ⟨l', I3, h3.1 ▸ I4⟩, ?_⟩
      rw [h3.2, I5, if_neg new, if_pos (by simp [z]), List.nil_append]
    · rw [List.filter_cons_of_pos (by simp [z]), List.mapM_cons] at I3
      obtain ⟨y, e1, I3⟩ := Option.bind_eq_some_iff.1 I3
      obtain ⟨l'', e2, I3⟩ := Option.bind_eq_some_iff.1 I3
      cases I3
      refine spec_bind (judge_one_spec W D v mem o s (by omega) (by omega) e1) ?_
      rintro ⟨o', s'⟩ ⟨h1, h2, h3⟩
      rw [if_neg z] at h3
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, ⟨l'', e2, ?_⟩, ?_⟩
      · rw [h3.1, ← I4]; simp
      · rw [h3.2, I5]; simp [Ne.symm z]
  · rintro it it' ⟨o, s⟩ nx ⟨I1, -, ⟨l', I3, I4⟩, I5⟩
    simp only [run.after.Run.judge_all_loop.body, nx, bind_tc_ok]
    rw [List.drop_of_length_le (by simp)] at I3
    cases I3
    rw [List.take_of_length_le (by simp), ht, if_pos D.me] at I5
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I4, I5, by simp at I1 ⊢; omega⟩
end

theorem erase_spec {P : Plan} {s m} (S : Stands P s m) (a b : Usize) (hb : b.val ≤ P.nodes.val.length) :
    run.after.Run.judge_loop ⟨a, b⟩ s ⦃ s' =>
      Stands P s' { m with points := fun w => if a.val ≤ w ∧ w < b.val then .none else m.points w } ⦄ := by
  unfold run.after.Run.judge_loop
  refine span_loop stepsSize _ (fun j s' => Stands P s' { m with points := fun w => if a.val ≤ w ∧ w < j then .none else m.points w })
    _ _ _ _ (by convert S using 2; funext w; rw [if_neg (by omega)]) ?_ ?_
  · intro i it it' s' h1 h2 e I
    have := I.points.1
    simp only [run.after.Run.judge_loop.body, e, bind_tc_ok]
    step as ⟨_, back, _, hback⟩
    refine .inl ⟨_, rfl, ?_⟩
    convert I.set_point (w := i.val) (d := .None) (v := .none) trivial (a := back .None) (by rw [hback]; exact alloc.vec.Vec.set_val_eq ..) using 2
    funext w
    by_cases z : w = i.val
    · subst z; rw [update_self, if_pos (by omega)]
    · rw [update_of_ne z]; exact if_congr (by omega) rfl rfl
  · intro it it' s' e I
    simp only [run.after.Run.judge_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    convert I using 2
    funext w
    exact if_congr (by omega) rfl rfl

variable {X : Ext} {aes : Cipher} {k : keys.Keys} {r : run.Run} {x : Online}

theorem judge_spec (W : Words64) (F : Either k) (h : Running x.plan) (S : Serves X aes k x.plan) (R : Drives r x) (fit : x.On k) (c : Usize)
    (hc : verdictIn x.plan (x.done + 1) = some c.val) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 58) {a}
    (e : x.judge aes k c.val = .ok a) : run.after.Run.judge r k c out ⦃ r' o =>
      bytes o.val = bytes out.val ++ a.1 ∧ o.val.length < 2 ^ 59 ∧ Drives r' a.2 ⦄ := by
  simp only [Online.judge, need_bind, draws_bind, halts_pure] at e
  obtain ⟨⟨n1, n2, n3⟩, l, el, b, eb, rfl⟩ := e
  have lt := verdictIn_lt hc
  have ok3 := h.checks _ (check_mem lt)
  unfold run.after.Run.judge
  step with weight_spec W h R r.plan.parties.preparers 0#usize (R.fixed.1 ▸ h.parties.1) h.terms.2.2.2.2.1 as ⟨w, r1, hw, R1, e1⟩
  clear e1
  have ep := R1.fixed.1
  have em := R1.fixed.2.1
  rw [R.fixed.1] at hw
  rw [ep]
  refine spec_bind (check_at c lt) ?_
  rintro _ rfl
  have ln : (checkOf x.plan c.val).«name».val < r1.names.val.length := by simpa [← R1.names] using n1
  rw [unpair]
  step as ⟨id, hid⟩
  have eid : x.names[(checkOf x.plan c.val).«name».val]! = bytes id.val := by simp [← R1.names, ln, hid]
  rw [eid] at n3 el eb ⊢
  refine spec_bind (S.draws _ _ .RunBlind _ _ _ id fit.2.2.1 ok3.2.1 ok3.2.2.1 R1.store) fun s hs => ?_
  step with close_spec W hs S.checks r1.active R1.pending.1.2 R1.pending.2 c (fun y hy => ⟨(n3 y hy).1, (n3 y hy).2.1⟩) as ⟨t, act, ht, hact⟩
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  step with wipe_spec as ⟨kept, hkept⟩
  step with members_spec as ⟨targets, htar⟩
  have D : Due X aes k { r1 with plan := x.plan, store := s, kept := .new U8, active := act } _ c _ t.deref w :=
    ⟨F, h, S, ⟨UScalar.eq_of_val_eq (fit.1.trans em.symm), fit.2.2.1⟩, em ▸ R1.bounds.1, R1.fixed.2.2.2.2, hs,
      ⟨R1.view.2.2.1 ▸ R1.bounds.2.trans_lt h.lengths.2.2.1, R1.view.2.2.1 ▸ hc⟩,
      ⟨by simpa using n2, fun y hy => ⟨by simpa using (List.mem_filter.1 hy).2, (n3 y hy).2.2⟩⟩, deref_val t ▸ ht, em ▸ hw⟩
  step with judge_all_spec W D targets.deref (deref_val targets ▸ htar) out kept ho hkept (l := l) (b := b)
    (by dsimp only; rw [em, R1.view.1]; exact el) (by dsimp only; rw [em, R1.view.1]; exact eb) as ⟨o, kept2, h1, h2, h4⟩
  refine spec_bind (check_at c lt) ?_
  rintro _ rfl
  rw [unpair]
  refine spec_bind (erase_spec hs _ _ ok3.2.2.2.1) fun s3 h3 => (spec_ok _).2 ⟨h1, h4, ?_⟩
  exact ⟨⟨rfl, R1.fixed.2⟩, ⟨R1.view.1, R1.view.2.1, R1.view.2.2.1, h2, R1.view.2.2.2.2⟩, h3, R1.coins, R1.waiting, R1.tables, R1.panels,
    R1.bounds, R1.unused, R1.names, ⟨⟨R1.pending.1.1.filter _, hact⟩, (List.length_filter_le ..).trans_lt R1.pending.2⟩, R1.seals⟩

theorem judged_spec (W : Words64) (h : Running x.plan) (S : Serves X aes k x.plan) (R : Drives r x) (n : Usize) (reply : Slice U8)
    (hl : tailBytes x.plan n.val ≤ reply.val.length) : run.after.Run.judged r n reply ⦃ o r' =>
      Matches Done o (x.judged n.val (bytes reply.val)).1 ∧ Drives r' (x.judged n.val (bytes reply.val)).2 ⦄ := by
  unfold run.after.Run.judged Online.judged
  rw [R.fixed.1]
  step with verdict_in_spec as ⟨o, eo⟩
  rcases o with _ | c
  · rw [if_pos (show verdictIn x.plan n.val = none from eo.symm)]; exact (spec_ok _).2 ⟨trivial, R⟩
  have lt : c.val < x.plan.checks.val.length := verdictIn_lt eo.symm
  have ok3 := h.checks _ (check_mem lt)
  have er : ringsIn x.plan n.val = (checkOf x.plan c.val).folds.val.map (·.ring) := by rw [ringsIn, ← eo]; rfl
  rw [if_neg (by rw [← eo]; simp)]
  dsimp only
  step with rings_in_spec as ⟨rings, hr⟩
  refine spec_bind (Proof.tail_spec _ W n h.plain.1) fun tl htl => ?_
  step as ⟨i, hi⟩
  step as ⟨s, hs, hs'⟩
  have hi : i.val = reply.val.length - tailBytes x.plan n.val := by rw [hi, htl]; simp
  refine spec_bind (S.negates n.val rings.deref s (deref_val rings ▸ hr) (by rw [hs, List.length_drop]; omega)) fun q hq => ?_
  rw [deref_val, hr, hs, bytes_drop, hi] at hq
  rw [bytes_length]
  generalize negated _ _ = y at *
  rcases q with v | e <;> rcases y with _ | b <;> simp only [Matches, orElse] at hq
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨b1, hb1⟩
    refine spec_bind (check_at c lt) ?_
    rintro _ rfl
    step as ⟨b2, hb2⟩
    step with wipe_spec as ⟨z, hz⟩
    have R' : Drives { r with plan := x.plan, kept := z } { x with kept := [] } :=
      ⟨⟨rfl, R.fixed.2⟩, ⟨R.view.1, R.view.2.1, R.view.2.2.1, by simp [hz], R.view.2.2.2.2⟩, R.store, R.coins, R.waiting, R.tables, R.panels,
        R.bounds, R.unused, R.names, R.pending, R.seals⟩
    rw [deref_val, deref_val, ← bytes_inj, hq, R.view.2.2.2.1] at hb1
    by_cases g : b = x.kept
    · rw [if_pos (by simp [hb1.2 g]), if_pos g]; exact (spec_ok _).2 ⟨trivial, R'⟩
    · rw [if_neg (by simp [hb2, hb1, g]), if_neg g]; exact (spec_ok _).2 ⟨rfl, R'⟩
  · subst hq
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, R⟩

end Refine.SeedEngine.Batch.Proof.After
