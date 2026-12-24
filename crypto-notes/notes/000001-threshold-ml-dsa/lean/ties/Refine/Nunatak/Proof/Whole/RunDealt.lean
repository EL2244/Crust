import Refine.Nunatak.Proof.Whole.RunEnds
import Refine.Nunatak.Proof.Whole.Oracle
import Refine.Nunatak.Proof.Whole.StartOpen
/-! # dealt -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Request Sid RState Plan)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Quiet Shrinks after Sim said)
open nunatak (Abort)

theorem framed_cases (x : Bytes) : Batch.framed x = if x.length < 4 + number (x.take 4) then none else
    some ((x.drop 4).take (number (x.take 4)), x.drop (4 + number (x.take 4))) := by
  unfold Batch.framed Wire.cut
  by_cases a : 4 ≤ x.length
  · rw [if_pos a, Option.bind_some]
    dsimp only
    rw [List.length_drop, List.drop_drop]
    split_ifs <;> first | rfl | omega
  · rw [if_neg a, if_pos (by omega)]; rfl
theorem ok_same {α : Type} {a b : α} (h : (.ok a : Result α) = .ok b) : a = b :=
  Option.some.inj ((Code.value_ok a).symm.trans ((congrArg Code.value h).trans (Code.value_ok b)))
abbrev Name64 := Std.Array U8 64#usize
variable {Y : Scene} {p : Party} {x x' : nunatak.party.Party} {B B' : Books} {n : ℕ} {s : Code.State} {u u' : U} {sd : Sid}
  {sent : Prop}
variable (J : Joint Y n s B u) (hp : Honest Y.c p) (hx : s.party p = some x)
include J hp hx
omit J hp in
theorem inWork_eq {y} (e : x.preparing = some y) : inWork s p = (the (IsPlan (planIn y))).getD noPlan := by
  unfold inWork; rw [hx, Option.bind_some, e]; cases y <;> rfl
omit J hp in
theorem work_allowed : Y.calling.Allows x (Y.C.batch Y.tr Y.T (inWork s p) []) := by
  refine ⟨Y.signs _ [], fun y hy => ?_⟩
  rw [inWork_eq hx hy]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Joint.room (small : n < 2 ^ 20) : Room x := by
  have := congrArg List.length (J.place hp hx).seen
  have := J.count.2 p
  unfold Room; simp only [List.length_map] at *; omega
theorem Joint.holds (plan) (u₁ : U) : semA Y (holdsOld p plan) (B.enter p none) u₁ =
    pure ((((olds x plan).map fun _ => ()).mapError some, B.enter p none), u₁) := by
  have : findNonce ((B.enter p none).notes.party p) = findNonce (B.notes.party p) := by
    simp only [Books.enter, Books.note, update_self]; rfl
  rw [semA_holdsOld, this, J.olds_eq hp hx]
theorem Joint.saw {sid : Name64} (e : bytes sid.val = b64Bytes sd) : sid ∈ x.seen.val ↔ sd ∈ B.seen p := by
  have L := (J.place hp hx).seen
  constructor <;> intro h
  · obtain ⟨a, ha, k⟩ := List.mem_map.1 (L ▸ List.mem_map_of_mem (f := fun a : Name64 => bytes a.val) h)
    exact Y.h.1 (k.trans e) ▸ ha
  · obtain ⟨a, ha, k⟩ := List.mem_map.1 (L.symm ▸ List.mem_map_of_mem (f := b64Bytes) h)
    exact Std.Array.ext _ _ (bytes_injective (k.trans e.symm)) ▸ ha
/-- The party gives up a batch before it has sent a body. -/
theorem Joint.gives (m : Moved p sd False (fun _ => False) u.1.1 u'.1.1) (proto : u'.1.2.proto = u.1.2.proto)
    (G : Ground Y u'.1.1 s.names s.link u.1.2.proto) (R : Runs Y u'.1.1) (full : ∀ r ∈ u'.1.1.runs, Full r)
    (reached : Reached Y.calling (idle x)) :
    Joint Y (n + 1) (after s p [] [] x (idle x) (s.approvals p) s.signs) (B.enter p none) u' :=
  J.ends hp hx (f := ({ · with working := none })) (σ := none) (l := B.seen p) m proto G R full rfl rfl (update_eq_self ..).symm rfl
    (Tracks.work (J.tracks hp hx) none) ⟨fun _ d => ⟨upd_party_ne _ _ _ d, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by rw [upd_party],
      fun _ _ _ => by rw [upd_party]; rfl⟩ (fun _ => id) (fun m h => ⟨m, h, rfl⟩) (fun _ h _ => ⟨h, fun _ _ => id⟩) trivial
    (J.place hp hx).seen (.inl rfl) False.elim reached
omit J hp hx
theorem semA_unseen (rq : Request) (B : Books) (u : U) : ∃ u₁, (Off u → Off u₁) ∧ Sees u₁ (withName u.1.1 rq (Y.name' rq)) u.1.2.proto ∧
    (¬ Off u₁ → Unclashed u.1.1 rq (Y.name' rq)) ∧ semA Y (unseen p rq) B u =
      pure ((if Y.name' rq ∈ B.seen p then .error (some .Used) else .ok (Y.name' rq), B), u₁) := by
  obtain ⟨u₁, e, o, a, b⟩ := host_sid Y u rq
  refine ⟨u₁, o, a, b, ?_⟩
  unfold unseen
  rw [semA_bind_ok _ _ _ _ ((semA_nameOf ..).trans (by rw [e]; rfl)), semA_bind_ok _ _ _ _ (semA_get ..)]
  split <;> rfl
theorem semA_gives {a r Q} (h : Y.Gives (.inr a) u r Q) (B : Books) :
    ∃ u', semA Y (asks a) B u = pure ((.ok r, B), u') ∧ (Off u → Off u') ∧ Q u' := by
  obtain ⟨u', e, o, q⟩ := h
  exact ⟨u', (semA_asks ..).trans (by rw [e]; rfl), o, q⟩
/-- The name of the request that the party holds. -/
theorem sid_eq {rq : Request} (ok : rq.plan.Ok) (r : ERun) {y : Slice U8} {sid} (hy : bytes y.val = requestBytes Y.tr rq)
    (h : @nunatak.hash.sid (Y.C.batch Y.tr Y.T rq.plan []) y = .ok sid) : bytes sid.val = b64Bytes (Y.name' rq) := by
  obtain ⟨v, e, w⟩ := WP.spec_imp_exists (@Answers.sid (Y.C.batch Y.tr Y.T rq.plan []) _ _ _
    (@Serves.oracles (Y.C.batch Y.tr Y.T rq.plan []) _ _ (Y.serves r ok (Y.name' rq) []).1) y rq.n₁ rq.n₂ hy)
  exact ok_same (h.symm.trans e) ▸ w
theorem AtStage.asked {z w σ} (h : AtStage Y p x z w σ) : (∃ plan y run rq, w = some (.Asked plan y) ∧ σ = some (.asked run plan rq) ∧
      IsPlan plan rq.plan ∧ bytes y.val = requestBytes Y.tr rq ∧ ∃ r ∈ z.runs[run]?, r.party = p ∧ r.me = 0 ∧ r.request = some rq ∧
        r.sid = some (Y.name' rq) ∧ Waits r) ∨ (∀ plan y, w ≠ some (.Asked plan y)) ∧ ∀ a b c, σ ≠ some (.asked a b c) := by
  unfold AtStage at h
  split at h
  · exact .inr ⟨nofun, nofun⟩
  · exact .inr ⟨nofun, nofun⟩
  · obtain ⟨rfl, h⟩ := h; exact .inl ⟨_, _, _, _, rfl, rfl, h⟩
  · exact .inr ⟨nofun, nofun⟩
  · exact .inr ⟨nofun, nofun⟩
  · exact h.elim

theorem dealt_asked (P : Parts) (W : Words64) (F : Y.Fair) (J : Joint Y n s B u) (hp : Honest Y.c p) (hx : s.party p = some x)
    {y : Slice U8} (short : y.val.length < 2 ^ 30) {r plan v k rq} {q : ERun} (a : x.preparing = some (.Asked plan v))
    (b : B.stage p = some (.asked k plan rq)) (i : IsPlan plan rq.plan) (hv : bytes v.val = requestBytes Y.tr rq)
    (hq : u.1.1.runs[k]? = some q) (own : q.party = p) (me : q.me = 0) (req : q.request = some rq) (sid : q.sid = some (Y.name' rq))
    (waits : Waits q) (O : @Taking (Y.C.batch Y.tr Y.T rq.plan []) x y r x') (reached : Reached Y.calling x') :
    ∃ e B' u', semA Y (dealt p (bytes y.val)) B u = pure ((e, B'), u') ∧ (¬ Off u' →
      (said (bytes ·.val) r).toOption = e.toOption ∧ Joint Y (n + 1) (after s p [] [] x x' (s.approvals p) s.signs) B' u') := by
  letI X := Y.C.batch Y.tr Y.T rq.plan []
  unfold Taking at O
  have pok : rq.plan.Ok := request_plan req ▸ (J.runs.1.honest q (List.mem_of_getElem? hq)).2.2
  simp only [a] at O
  obtain ⟨nm, hname, O⟩ := O
  have named : bytes nm.val = b64Bytes (Y.name' rq) := sid_eq pok q (y := v.deref) (by simpa using hv) hname
  obtain ⟨u₁, o₁, s₁, c₁, E₁⟩ := semA_unseen (Y := Y) (p := p) rq (B.enter p none) u
  have J₁ (o : ¬ Off u₁) : Joint Y n s B u₁ := J.named s₁ (c₁ o)
  have go : semA Y (dealt p (bytes y.val)) B u = semA Y (do
      let sid ← unseen p rq
      let some (one, two) := Batch.framed (bytes y.val) | refuse .Malformed
      holdsOld p plan
      if one.length ≠ oneLen rq.plan + 32 then throw none
      let out ← given (← asks (.part k (.inl (oneOf rq.plan one)) (toB32 (one.drop (oneLen rq.plan)))))
      let body ← given out.1
      see p sid
      enter p (some (.running k plan rq sid))
      pure (le 4 two.length ++ two ++ body) : Act Bytes) (B.enter p none) u := by
    unfold Batch.dealt; rw [semA_bind_ok _ _ _ _ (semA_get ..), b]; rfl
  have early {e e'} (h : r = .Err e ∧ x' = idle x) (E : semA Y (dealt p (bytes y.val)) B u = pure ((.error e', B.enter p none), u₁)) :
      ∃ e B' u', semA Y (dealt p (bytes y.val)) B u = pure ((e, B'), u') ∧ (¬ Off u' →
        (said (bytes ·.val) r).toOption = e.toOption ∧ Joint Y (n + 1) (after s p [] [] x x' (s.approvals p) s.signs) B' u') := by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, E, fun o => ⟨rfl, (J₁ o).idles hp hx reached⟩⟩
  have seen : (B.enter p none).seen = B.seen := rfl
  rw [seen] at E₁
  by_cases g : nm ∈ x.seen.val
  · rw [if_pos g] at O
    rw [if_pos ((J.saw hp hx named).1 g)] at E₁
    exact early O (go.trans (semA_bind_error _ _ _ _ E₁))
  rw [if_neg g] at O
  rw [if_neg fun h => g ((J.saw hp hx named).2 h)] at E₁
  rw [semA_bind_ok _ _ _ _ E₁, framed_cases, show (bytes y.val).length = y.val.length by simp] at go
  split at O
  · rename_i l; rw [if_pos l] at go; exact early O go
  rename_i l; rw [if_neg l] at go
  dsimp only at go
  have H := J.holds hp hx plan u₁
  rcases old : olds x plan with e | kept <;> rw [old] at O H
  · exact early O (go.trans (semA_bind_error _ _ _ _ H))
  rw [semA_bind_ok _ _ _ _ H] at go
  obtain ⟨w, one, two, o, hw, h₁, h₂, opened, O⟩ := O
  have b₁ : bytes one.val = ((bytes y.val).drop 4).take (number ((bytes y.val).take 4)) := by rw [h₁]; simp [bytes]
  have b₂ : bytes two.val = (bytes y.val).drop (4 + number ((bytes y.val).take 4)) := by rw [h₂]; simp [bytes]
  rw [← b₁, ← b₂] at go
  have mem := List.mem_of_getElem? hq
  have spec := (@P.begun W (Y.C.batch Y.tr Y.T rq.plan []) _ _ (keysIn x) w (Y.serves q pok (Y.name' rq) []).1
    (hw ▸ J.starts hp hx F mem own req i old)).first me v.deref one two (show bytes v.deref.val = requestBytes Y.tr rq by simpa using hv)
    (by rw [h₁]; simp; omega) (by rw [h₂]; simp; omega)
  obtain ⟨o', e', spec⟩ := WP.spec_imp_exists spec
  obtain rfl : o = o' := ok_same (opened.symm.trans e')
  have fails {e} (h : partIn (Y.setup rq q.me) (Y.inputs q rq (Y.name' rq)) (bytes one.val) = .error e) : r = .Err e ∧ x' = idle x := by
    rw [h] at spec; subst spec; exact O
  by_cases len : (bytes one.val).length = oneLen rq.plan + 32
  swap
  · obtain ⟨e, h⟩ := partIn_long (Y := Y) (r := q) (rq := rq) (sd := Y.name' rq) (bytes one.val) (by rwa [if_pos me])
    rw [if_pos len] at go
    exact early (fails h) go
  rw [if_neg (not_not.2 len)] at go
  have hq₁ : u₁.1.1.runs[k]? = some q := s₁.1.runs ▸ hq
  have Hp := host_part Y hq₁ req sid waits (.inl (oneOf rq.plan (bytes one.val))) (toB32 ((bytes one.val).drop (oneLen rq.plan))) me
  dsimp only at Hp
  rw [opened_first _ me len] at Hp
  rcases part : partIn (Y.setup rq q.me) (Y.inputs q rq (Y.name' rq)) (bytes one.val) with e | ⟨Q, _⟩ <;> rw [part] at Hp
  · obtain ⟨rfl, rfl⟩ := fails part
    obtain ⟨u₂, E₂, o₂, s₂⟩ := semA_gives Hp (B.enter p none)
    refine ⟨.error none, B.enter p none, u₂, go.trans ?_, fun o => ⟨rfl, ?_⟩⟩
    · erw [semA_bind_ok _ _ _ _ E₂]; rfl
    have K := J₁ fun z => o (o₂ z)
    have S := (steps_refused hq₁ waits).alike s₂.1
    exact K.gives hp hx (.steps S own sid (fun z => z rfl) (.inl s₂.1.dropped)) s₂.2
      (S.ground K.ground K.runs.1 (K.full q (List.mem_of_getElem? hq₁)) full_refused) (S.ran K.runs.1 heard_nil)
      (S.full K.full full_refused) reached
  have tags : (Nunatak.Engine.Part.tags gfField etaMac Q).isSome :=
    opened_tags ((opened_first _ me len).trans (by rw [part]; rfl))
  rw [part] at spec
  obtain ⟨e, m, rfl, hm, A, HT⟩ := spec
  obtain ⟨rfl, x₁, ⟨sees, same⟩, rfl⟩ := O
  simp only [Except.toOption, Option.map_some, if_pos me] at Hp
  obtain ⟨u₂, E₂, o₂, s₂⟩ := semA_gives Hp (B.enter p none)
  have wr := wrap_sent (Y := Y) (r := q) (sd := Y.name' rq) (P := Q) pok ⟨some Q, [], [], false⟩ (by simp [me]) (by simp)
  refine ⟨.ok (bytes m.val), Books.enter { B.enter p none with seen := update B.seen p (B.seen p ++ [Y.name' rq]) } p
    (some (.running k plan rq (Y.name' rq))), u₂, go.trans ?_, fun o => ⟨rfl, ?_⟩⟩
  · erw [semA_bind_ok _ _ _ _ E₂]
    rw [hm, show two.val.length = (bytes two.val).length by simp]
    erw [← wr]; rfl
  have K := J₁ fun z => o (o₂ z)
  have S := (steps_part hq₁ waits tags _ _).alike s₂.1
  have full := full_of (r := { q with st := _ }) A (request_plan req)
  obtain ⟨l', rfl⟩ : ∃ l', x₁ = { x with seen := l' } := ⟨x₁.seen, by rw [← same]⟩
  refine K.ends hp hx (f := ({ · with working := some (workOf (.Running plan e)) })) (σ := some (.running k plan rq (Y.name' rq)))
    (l := B.seen p ++ [Y.name' rq]) (sent := True) (D := fun _ => False) (.steps S own sid (fun _ => trivial) (.inl s₂.1.dropped)) s₂.2
    (S.ground K.ground K.runs.1 (K.full q (List.mem_of_getElem? hq₁)) full) (S.ran K.runs.1 heard_nil) (S.full K.full full)
    (by simp only [Books.enter, Books.note, Notes.upd, update_self, update_idem]; rfl)
    (by simp only [Books.enter, Books.note, update_idem]) rfl rfl
    (Tracks.work (tracks_seen (K.tracks hp hx) _) (some (.Running plan e)))
    ⟨fun _ d => ⟨upd_party_ne _ _ _ d, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, by rw [upd_party], fun _ _ _ => by rw [upd_party]; rfl⟩
    (fun _ => id) (fun m h => ⟨m, h, rfl⟩) (fun _ h _ => ⟨h, fun _ _ => id⟩) ?_ ?_ (.inr rfl) (fun _ => by simp) reached
  · exact ⟨rfl, i, isPlan_left A.fixed.plan.1 i, _, S.new, own, req, sid, waits.2.1, fun d => d.2 rfl, Q, A, HT, rfl, List.cons_ne_nil _ _⟩
  · show l'.val.map _ = _
    rw [show l'.val = _ from sees, List.map_append, List.map_append, (J.place hp hx).seen, List.map_singleton, named]; rfl

/-- A call whose abort is hidden, against its program. -/
theorem sim_hide {α β : Type} (J : Joint Y n s B u) (p : Party) (len : ℕ) (f : α → β) (g) (prog : Act β)
    (post : Option (Except Abort β) × Code.State → Code.State) (idle : post (none, s) = s)
    (h : len < 2 ^ 30 → Honest Y.c p → ∀ x, s.party p = some x → ∃ r x' e B' u', g x = .ok (r, x') ∧
      semA Y prog B u = pure ((e, B'), u') ∧ (¬ Off u' → (said f r).toOption = e.toOption ∧
        Joint Y (n + 1) (post (some (said f r), after s p [] [] x x' (s.approvals p) s.signs)) B' u')) :
    Sim (fun r r' => r.1 = r'.1.1 ∧ Joint Y (n + 1) r.2 r'.1.2 r'.2) (fun r' => Lost r'.1.2 r'.2)
      (pure (hide ((calls Y.c p len s f g).1, post (calls Y.c p len s f g))))
      ((hide <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) p len B prog).serve Y.host u) := by
  rw [serve_map, serve_play]
  rcases J.played p len with ⟨ok, x, hx⟩ | ⟨no, e⟩
  · obtain ⟨r, x', e, B', u', run, E, k⟩ := h ok.1 ok.2.2 x hx
    rw [if_pos ok, J.calls_eq ok.2.2 hx ok.1 run, E]
    exact sim_pure fun o => ⟨congrArg some (k o).1, (k o).2⟩
  · rw [if_neg no, e, idle]; exact sim_pure fun _ => ⟨rfl, J.mono⟩
theorem matched_dealt (P : Parts) (W : Words64) (F : Y.Fair) (p y) : Matched Y (.dealt p y) := by
  intro n s B u hn J
  replace hn : n < 2 ^ 20 := by rcases hn with h | h; exacts [by omega, nomatch h]
  refine sim_hide J p y.val.length (fun v : alloc.vec.Vec U8 => bytes v.val)
    (fun x => @nunatak.party.Party.dealt (Y.C.batch Y.tr Y.T (inWork s p) []) x y) (dealt p (bytes y.val)) (·.2) rfl
    fun short hp x hx => ?_
  letI X := Y.C.batch Y.tr Y.T (inWork s p) []
  obtain ⟨⟨r, x'⟩, run, O⟩ := WP.spec_imp_exists ((J.total hp hx P W hn (inWork s p) []).dealt (work_allowed hx) y short)
  have reached : Reached Y.calling x' := .dealt (work_allowed hx) (J.reached p x hx) (J.room hp hx hn) short run
  replace O : Taking x y r x' := O
  suffices h : ∃ e B' u', semA Y (dealt p (bytes y.val)) B u = pure ((e, B'), u') ∧ (¬ Off u' →
      (said (bytes ·.val) r).toOption = e.toOption ∧ Joint Y (n + 1) (after s p [] [] x x' (s.approvals p) s.signs) B' u') by
    obtain ⟨e, B', u', E, h⟩ := h
    exact ⟨r, x', e, B', u', run, E, h⟩
  rcases (J.place hp hx).stage.asked with ⟨plan, v, k, rq, a, b, i, hv, q, hq, own, me, req, sid, waits⟩ | ⟨a, b⟩
  · have plan_eq : inWork s p = rq.plan := by rw [inWork_eq hx a]; exact congrArg (·.getD noPlan) (the_plan i)
    exact dealt_asked P W F J hp hx short a b i hv hq own me req sid waits (by rw [← plan_eq]; exact O) reached
  unfold Taking at O
  split at O
  · exact absurd ‹_› (a _ _)
  obtain ⟨rfl, Q⟩ := O
  refine ⟨.error (some .Order), _, u, ?_, fun _ => ⟨rfl, J.quits hp hx Q reached⟩⟩
  unfold Batch.dealt; rw [semA_bind_ok _ _ _ _ (semA_get ..)]
  split
  · exact absurd ‹_› (b _ _ _)
  · exact semA_outOfTurn ..

end Refine.Nunatak.Whole
