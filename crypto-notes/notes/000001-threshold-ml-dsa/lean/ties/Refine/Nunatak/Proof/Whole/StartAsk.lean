import Refine.Nunatak.Proof.Whole.StartOpen
import Refine.Nunatak.Proof.Dealer.Bits
/-! # The request: ask and deal -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Plan Request Sid B32 PairKey RState)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest after Alive said Sim)
open nunatak (Abort)

variable {Y : Scene} {p : Party} {x : nunatak.party.Party} {B : Books} {n : ℕ} {s : Code.State} {u : U}
abbrev showing (Y : Scene) (p len B) (prog : Act Bytes) (u : U) :=
  (shown <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u
theorem showing_eq {len} (prog) : showing Y p len B prog u = (fun r => (shown r.1, r.2)) <$>
    (play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u := by
  unfold showing; rw [← bind_pure_comp, serve_seq, ← bind_pure_comp]; rfl
theorem sim_shown {len k} {prog} {a : Code.Said Bytes × Code.State} {e B' u'} (h : len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p)
    (run : semA Y prog B u = pure ((e, B'), u'))
    (J : ¬ Off u' → a.1 = some (e.mapError (·.getD .Order)) ∧ Joint Y k a.2 B' u') :
    Sim (Rel Y k) Gone (pure a) (showing Y p len B prog u) := by
  rw [showing_eq, serve_play, if_pos h, run]
  exact sim_pure (b := ((some (e.mapError (·.getD .Order)), B'), u')) J
theorem sim_unplayed {len k} {prog} (h : ¬ (len < 2 ^ 30 ∧ Alive Y.K ∧ Honest Y.c p)) (J : Joint Y k s B u) :
    Sim (Rel Y k) Gone (pure (none, s)) (showing Y p len B prog u) := by
  rw [showing_eq, serve_play, if_neg h]; exact .ret ⟨rfl, J⟩
theorem toB32_take {y : Bytes} (h : 32 ≤ y.length) : b32Bytes (toB32 y) = y.take 32 := by
  rw [← b32Bytes_toB32 (x := y.take 32) (by simp [h])]
  refine congrArg _ (funext fun i => ?_)
  have : (8 * 0 + i.val) / 8 < 32 := by omega
  simp only [toB32, bitsFrom, bitIn, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos this]
theorem AtStage.begun {z w σ} (h : AtStage Y p x z w σ) : (∃ plan n k m n₁, w = some (.Begun plan n) ∧ σ = some (.begun k plan m n₁) ∧
      IsPlan plan m ∧ bytes n.val = b32Bytes n₁ ∧
      ∃ r ∈ z.runs[k]?, r.party = p ∧ r.me = 0 ∧ r.plan = m ∧ r.own = n₁ ∧ r.other = none ∧ r.sid = none ∧ Waits r) ∨
    (∀ plan n, w ≠ some (.Begun plan n)) ∧ ∀ r q m n, σ ≠ some (.begun r q m n) := by
  unfold AtStage at h
  split at h
  · exact .inr ⟨nofun, nofun⟩
  · obtain ⟨rfl, h⟩ := h; exact .inl ⟨_, _, _, _, _, rfl, rfl, h⟩
  · exact .inr ⟨nofun, nofun⟩
  · exact .inr ⟨nofun, nofun⟩
  · exact .inr ⟨nofun, nofun⟩
  · exact h.elim
theorem part_bytes {α : Type} {read : Bytes → α} {k : ℕ} {y t : Bytes} {v} (app : ∀ a b, a.length = k → read (a ++ b) = read a)
    (inj : ∀ a b, a.length = k → b.length = k → read a = read b → a = b) (h : read y = v) (d : y.drop k = t) (l : t.length = 32) :
    y.length = k + 32 ∧ y = (the fun a => a.length = k ∧ read a = v).getD [] ++ t := by
  have len : y.length = k + 32 := by have := congrArg List.length d; rw [List.length_drop] at this; omega
  have a : (y.take k).length = k := by simp [len]
  have b : read (y.take k) = v := by rw [← h, ← app _ (y.drop k) a, List.take_append_drop]
  rw [the_eq (a := y.take k) ⟨a, b⟩ fun c hc => inj _ _ hc.1 a (hc.2.trans b.symm), ← d]
  exact ⟨len, (List.take_append_drop ..).symm⟩
theorem tags_iff {y : Bytes} (h : 64 ≤ y.length) {a b : B32} : y.drop (y.length - 64) = b32Bytes a ++ b32Bytes b ↔
    toB32 (y.drop (y.length - 64)) = a ∧ toB32 (y.drop (y.length - 32)) = b := by
  have e : y.drop (y.length - 64) = b32Bytes (toB32 (y.drop (y.length - 64))) ++ b32Bytes (toB32 (y.drop (y.length - 32))) := by
    rw [toB32_take (by simp; omega), b32Bytes_toB32 (by simp; omega), show y.length - 32 = y.length - 64 + 32 by omega,
      ← List.drop_drop, List.take_append_drop]
  refine ⟨fun z => ?_, fun ⟨c, d⟩ => by rw [← c, ← d]; exact e⟩
  obtain ⟨c, d⟩ := List.append_inj (e.symm.trans z) (by simp [b32Bytes_length])
  exact ⟨b32Bytes_inj c, b32Bytes_inj d⟩
theorem enter_enter (a b) : (B.enter p a).enter p b = Books.enter { B with runs := B.runs } p b := by
  simp only [Books.enter, Books.note, update_idem, update_self]

variable (P : Parts) (W : Words64) (F : Y.Fair)
include P W F
theorem matched_ask (p y) : Matched Y (.ask p y) := by
  intro n s B u small J
  have small : n < 2 ^ 20 := by rcases small with h | h; exacts [by omega, nomatch h]
  show Sim (Rel Y (n + 1)) Gone (pure _) (showing Y p _ B (ask Y.tr p (bytes y.val)) u)
  rcases J.played p y.val.length with ⟨c, x, hx⟩ | ⟨c, e⟩
  swap
  · rw [e]; exact sim_unplayed c J.mono
  have hp := c.2.2
  letI X := Y.C.batch Y.tr Y.T (inWork s p) []
  obtain ⟨⟨r, x'⟩, run, O⟩ := WP.spec_imp_exists ((J.total hp hx P W small (inWork s p) []).ask y)
  have reached : Reached Y.calling x' := .ask (Y.signs ..) (J.reached p x hx) run
  erw [J.calls_eq (g := fun x => nunatak.party.Party.ask x y) hp hx c.1 run]
  have st := (J.place hp hx).stage
  have out (a : ∀ plan n1, x.preparing ≠ some (.Begun plan n1)) (b : ∀ r q m n, B.stage p ≠ some (.begun r q m n)) :
      Sim (Rel Y (n + 1)) Gone (pure (some (said (bytes ·.val) r), after s p [] [] x x' (s.approvals p) s.signs))
        (showing Y p y.val.length B (ask Y.tr p (bytes y.val)) u) := by
    unfold Asking at O
    split at O
    · exact absurd ‹_› (a _ _)
    obtain ⟨rfl, Q⟩ := O
    refine sim_shown c (e := .error (some .Order)) ?_ fun _ => ⟨rfl, J.quits hp hx Q reached⟩
    unfold Batch.ask; rw [semA_bind_ok _ _ _ _ (semA_get ..)]
    split
    · exact absurd ‹_› (b _ _ _ _)
    · exact semA_outOfTurn ..
  rcases st.begun with ⟨plan, n1, k, m, n₁, a, b, i, one, q, hq, party, me, rfl, rfl, other, sid, waits⟩ | ⟨a, b⟩
  swap
  · exact out a b
  have bad (e : (bytes y.val).length ≠ 64) : semA Y (ask Y.tr p (bytes y.val)) B u = semA Y (quit p .Malformed) B u := by
    unfold Batch.ask; rw [semA_bind_ok _ _ _ _ (semA_get ..), b]; exact congrArg (semA Y · B u) (if_pos e)
  have go (e : ¬ (bytes y.val).length ≠ 64) : semA Y (ask Y.tr p (bytes y.val)) B u = semA Y (do
      let rq : Request := ⟨q.plan, q.own, toB32 (bytes y.val)⟩
      let tag ← given (← asks (.pass (.adopt k rq.n₂) rfl))
      enter p (some (.asked k plan rq))
      pure (requestBytes Y.tr rq ++ b32Bytes tag ++ (bytes y.val).drop 32) : Act Bytes) (B.enter p none) u := by
    unfold Batch.ask; rw [semA_bind_ok _ _ _ _ (semA_get ..), b]; exact (congrArg (semA Y · B u) (if_neg e)).trans rfl
  have O : Asking x y r x' := O
  simp only [Asking, a] at O
  by_cases len : y.val.length ≠ 64
  · rw [if_pos len] at O
    obtain ⟨rfl, D⟩ := O
    exact sim_shown c (e := .error (some .Malformed)) ((bad (by simpa using len)).trans rfl) fun _ =>
      ⟨rfl, J.quits hp hx (by simpa only [Quits, a] using D) reached⟩
  rw [if_neg len] at O
  replace go := go (by simpa using len)
  obtain ⟨rq, out, sd, tag, ⟨rq', i', ok', e₁, e₂, e₃⟩, h₂, h₃, rfl, h₄, rfl⟩ := O
  have l : 32 ≤ (bytes y.val).length := by simp only [bytes_length]; omega
  obtain rfl : rq' = ⟨q.plan, q.own, toB32 (bytes y.val)⟩ := by
    cases rq'
    refine congr (congr (congrArg _ (isPlan_inj i' i)) (b32Bytes_inj (e₁.symm.trans one))) (b32Bytes_inj (e₂.symm.trans ?_))
    rw [toB32_take l]; simp [bytes]
  rw [J.tr hp hx] at e₃
  have role := (J.runs.1.honest q (List.mem_of_getElem? hq)).1
  rw [party, me] at role
  have d : q.plan.roles 2 ≠ p := fun e => absurd (q.plan.roles.injective (e.trans role)) (by decide)
  have key := J.pair hp hx F d
  rw [← i.roles.2.2] at key
  have plan' : inWork s p = q.plan := by simp only [inWork, hx, Option.bind_some, a, the_plan i, Option.getD_some]
  have tg := tag_eq P (Y := Y) (κ := []) ok' plan' 0 (y := rq.deref) (by simpa using e₃) key h₂ h₃
  obtain ⟨u', run', -, see, new⟩ := host_adopt Y (toB32 (bytes y.val)) hq me other
  refine sim_shown c (u' := u') (e := .ok (requestBytes Y.tr ⟨q.plan, q.own, toB32 (bytes y.val)⟩ ++ b32Bytes ((Y.seed q.plan.roles 0
      (Y.name' ⟨q.plan, q.own, toB32 (bytes y.val)⟩)).requestTag 0) ++ (bytes y.val).drop 32)) (B' := Books.enter { B with runs := B.runs } p (some (.asked k plan ⟨q.plan, q.own, toB32 (bytes y.val)⟩)))
    (go.trans ?_) fun live => ⟨?_, J.enters hp hx (opens_adopt hq party sid waits ..)
      (adopt_runs J.ground J.runs.1 hq me sid waits _ (new live)) see rfl (by simp [RState.setRun, withName, J.runs.2])
      ⟨rfl, i, e₃, { q with other := some (toB32 (bytes y.val)), sid := some (Y.name' ⟨q.plan, q.own, toB32 (bytes y.val)⟩) },
        by simp [RState.setRun, withName, (List.getElem?_eq_some_iff.1 hq).1], party, me,
        by simp [Nunatak.Engine.Run.request, me], rfl, waits⟩ reached⟩
  · refine Eq.trans ?_ (congrArg (fun b => (pure ((_, b), u') : world.Prog _)) (enter_enter none _))
    erw [semA_bind, semA_asks, run']; rfl
  · simp only [said, h₄, bytes_append, tg, Except.mapError]
    rw [show bytes rq.val = _ from e₃]; simp [bytes, Scene.seed, lacking]
theorem matched_deal (p roles y) : Matched Y (.deal p roles y) := by
  intro n s B u small J
  have small : n < 2 ^ 20 := by rcases small with h | h; exacts [by omega, nomatch h]
  show Sim (Rel Y (n + 1)) Gone (pure _) (showing Y p _ B (deal Y.tr p roles (bytes y.val)) u)
  rcases J.played p y.val.length with ⟨c, x, hx⟩ | ⟨c, e⟩
  swap
  · rw [e]; exact sim_unplayed c J.mono
  have hp := c.2.2
  have T := J.tracks hp hx
  have tr := J.tr hp hx
  change Sim _ _ (pure (calls Y.c p y.val.length s (bytes ·.val) fun x => do
    let r ← @nunatak.party.Party.deal (Y.C.batch Y.tr Y.T
      ((readRequest Y.tr ((bytes y.val).take (y.val.length - 64))).elim noPlan (·.plan)) []) x roles y
    ok (r, x))) _
  generalize hm : (readRequest Y.tr ((bytes y.val).take (y.val.length - 64))).elim noPlan (·.plan) = m
  letI X := Y.C.batch Y.tr Y.T m []
  obtain ⟨r, run, O⟩ := WP.spec_imp_exists ((J.total hp hx P W small m []).deal roles y c.1)
  erw [J.calls_eq (g := fun x => do let r ← nunatak.party.Party.deal x roles y; ok (r, x)) (r := r) (x' := x) hp hx c.1
    (by beta_reduce; rw [run, bind_tc_ok])]
  have no {e} (a : r = .Err e) (b : semA Y (deal Y.tr p roles (bytes y.val)) B u = pure ((.error (some e), B), u)) :=
    sim_shown (a := (some (said (bytes ·.val) r), after s p [] [] x x (s.approvals p) s.signs)) c b
      fun _ => ⟨by rw [a]; rfl, J.still hp hx⟩
  have take : bytes (y.val.take (y.val.length - 64)) = (bytes y.val).take (y.val.length - 64) := by simp [bytes]
  unfold Dealing at O
  split at O
  swap
  · rename_i h
    refine no O ?_
    unfold deal
    by_cases short : (bytes y.val).length < 64
    · rw [if_pos short]; rfl
    have none' : readRequest Y.tr ((bytes y.val).take (y.val.length - 64)) = none := the_none fun rq ⟨a, b⟩ => h ⟨by simpa using short, by
      obtain ⟨o, -, R⟩ := WP.spec_imp_exists (P.dealt.2.1.readRequest x.public.tr
        (.from (y.val.take (y.val.length - 64)) (by have := usize_room; have := c.1; simp; omega)) (by have := c.1; simp; omega))
      rcases o with _ | ⟨plan, n1, n2⟩
      · exact absurd (by rw [tr, ← b, ← take]; simp) (R rq a.1 a.2)
      · exact ⟨plan, _, _, by simpa only [IsRequest, Slice.from_val] using R⟩⟩
    rw [if_neg short, bytes_length, none']; rfl
  rename_i h
  obtain ⟨n1, n2, rq, i, ok', -, -, req⟩ := h.2.choose_spec
  generalize h.2.choose = plan at O i
  rw [take, tr] at req
  have read : readRequest Y.tr ((bytes y.val).take (y.val.length - 64)) = some rq :=
    the_eq ⟨⟨ok', i.once⟩, req⟩ fun _ z => requestBytes_inj z.1.1 ok' (z.2.symm.trans req)
  obtain rfl : rq.plan = m := by rw [← hm, read]; rfl
  have go : semA Y (deal Y.tr p roles (bytes y.val)) B u = semA Y (deal Y.tr p roles (bytes y.val)) B u := rfl
  conv at go =>
    rhs; unfold deal
    rw [if_neg (by simpa using h.1), show readRequest Y.tr ((bytes y.val).take ((bytes y.val).length - 64)) = some rq by
      rw [bytes_length]; exact read]
  dsimp only at go
  split at O
  · rename_i d
    refine no O (go.trans ?_)
    rw [if_pos (show ¬ IsRoles roles rq.plan.roles ∨ rq.plan.roles 0 ≠ p from .inl fun z => d (by
      obtain ⟨a, b, c⟩ := roles
      have v {a b : Usize} (e : a.val = b.val) : a = b := UScalar.eq_of_val_eq e
      rw [show a = _ from v (z.1.trans i.roles.1.symm), show b = _ from v (z.2.1.trans i.roles.2.1.symm),
        show c = _ from v (z.2.2.trans i.roles.2.2.symm)]))]; rfl
  rename_i d
  obtain rfl := not_not.1 d
  obtain ⟨o, dealer, O⟩ := O
  have l : 64 ≤ (bytes y.val).length := by simpa using h.1
  have split : bytes y.val = requestBytes (bytes (keysIn x).tr.val) rq ++ (bytes y.val).drop ((bytes y.val).length - 64) := by
    rw [show bytes (keysIn x).tr.val = Y.tr from tr, ← req, bytes_length, List.take_append_drop]
  have len : ((bytes y.val).drop ((bytes y.val).length - 64)).length = 64 := by rw [List.length_drop]; omega
  by_cases me : rq.plan.roles 0 = p
  swap
  · obtain rfl := ok_eq dealer (P.dealt.2.2.other _ y rq _ ok' i.once len split fun e => me (Fin.ext (e.symm.trans T.1.number)))
    exact no O (go.trans (by rw [if_pos (show ¬ IsRoles plan.roles rq.plan.roles ∨ rq.plan.roles 0 ≠ p from .inr me)]; rfl))
  rw [if_neg (show ¬ (¬ IsRoles plan.roles rq.plan.roles ∨ rq.plan.roles 0 ≠ p) from
    not_or.2 ⟨not_not.2 i.roles, not_not.2 me⟩)] at go
  have party : (keysIn x).party.val = (rq.plan.roles 0).val := T.1.number.trans (congrArg _ me.symm)
  have ne (k : Role) (z : k ≠ 0) : rq.plan.roles k ≠ p := fun e => z (rq.plan.roles.injective (e.trans me.symm))
  have sd (k : Role) (z : k ≠ 0) : Seeded (bytes ((keysIn x).pair.val[(rq.plan.roles k).val]!).val)
      fun s => (Y.C.Fw (Y.key (rq.plan.roles k)) s).1 := (J.pair hp hx F (ne k z)).symm ▸ (Y.laws ok' [] _).1
  have ans : Engine.Answers (bytes (keysIn x).tr.val) rq.plan Y.T.1 := (show Y.tr = _ from tr.symm) ▸ (Y.laws ok' [] 0).2.2
  obtain ⟨u', run', -, see, new⟩ := host_deal Y (u := u) (toB32 ((bytes y.val).drop ((bytes y.val).length - 64)))
    (toB32 ((bytes y.val).drop ((bytes y.val).length - 32))) (honest_at.1 (me ▸ hp)) ok'
  have keep (live : ¬ Off u') := J.stays hp hx (opens_name ..) (name_runs J.ground J.runs.1 (new live)) see rfl
  by_cases tags : (bytes y.val).drop ((bytes y.val).length - 64) =
      tagsOn (Y.seed rq.plan.roles 0) (Y.seed rq.plan.roles 1) (Y.name' rq)
  swap
  · obtain rfl := ok_eq dealer (P.dealt.2.2.untagged _ y rq _ _ _ _ ok' i.once party (sd 2 (by decide)) (sd 1 (by decide)) ans len
      split tags)
    rw [if_neg fun z => tags ((tags_iff l).2 z)] at run'
    refine sim_shown c (e := .error (some .Mac)) (go.trans ?_) fun live => ⟨by rw [O]; rfl, keep live⟩
    erw [semA_bind, semA_asks, run']; rfl
  rw [if_pos ((tags_iff l).1 tags)] at run'
  obtain ⟨y₁, y₂, v, rfl, fx, a₁, a₂, b₁, b₂⟩ := ok_eq dealer (P.dealt.2.2.deals _ y rq Y.K.a.2
    (keyPieceAt Y.K.piece rq.plan.roles 0) (keyPieceAt Y.K.piece rq.plan.roles 1) (Y.seed rq.plan.roles 0) (Y.seed rq.plan.roles 1)
    Y.T.1 ⟨ok', party, T.1.key.1.2.2, ⟨(T.1.pieces _ (ne 2 (by decide))).1, sd 2 (by decide)⟩,
      ⟨(T.1.pieces _ (ne 1 (by decide))).1, sd 1 (by decide)⟩, (Y.laws ok' [] 0).2.1, ans, (Y.C.deals _ _ _ rq 0 ok').1,
      ⟨(Y.C.deals _ _ _ rq _ ok').2.1, (Y.C.deals _ _ _ rq _ ok').2.2⟩, i.once⟩ (tags ▸ split))
  obtain rfl : Y.dealing rq = v := by
    have := (fixed_val Y.T.1 (drawless_dealer Y.K.a.2 rq (Y.name' rq) _ _ _ _)).symm.trans fx
    unfold Scene.dealing
    simpa only [PMF.support_pure, Set.singleton_eq_singleton_iff] using congrArg PMF.support this
  obtain ⟨out, rfl, O⟩ := O
  obtain ⟨l₁, e₁⟩ := part_bytes (fun _ _ => oneOf_append) (fun _ _ a b => oneOf_inj a b ok') a₁ a₂ (b32Bytes_length _)
  obtain ⟨-, e₂⟩ := part_bytes (fun _ _ => twoOf_append) (fun _ _ a b => twoOf_inj a b ok') b₁ b₂ (b32Bytes_length _)
  refine sim_shown c (e := .ok (bytes out.val)) (go.trans ?_) fun live => ⟨rfl, keep live⟩
  erw [semA_bind, semA_asks, run', O, e₁, e₂, show y₁.val.length = _ from (bytes_length _).symm.trans l₁]
  simp only [List.append_assoc]; rfl

end Refine.Nunatak.Whole
