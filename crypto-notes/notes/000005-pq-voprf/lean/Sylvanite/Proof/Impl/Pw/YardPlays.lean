import Sylvanite.Spec.Code.Pw.YardPlays
import Sylvanite.Proof.Impl.Pw.RaidPlays
import Sylvanite.Proof.Impl.Pw.Porter
/-! The code game of YardPlay follows the game of Spec/Passwords/Yard. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Harden
open Web (Desk Why)
open HardenPlay (long okCfg okNet web_agrees)
open WebPlay (flaky ledger Lim Shelf answerC errC okDesk ev desk ShelfWf)
open AccountPlay (shelf nextV errandV renewalV visitV ErrandWf RenewalWf NextWf)
variable [Pw.Raid.Channel]
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type} {I : host.Host η K St SK} (H : HostSpec I)

structure YardOf (s : State K St SK) (s' : Yard.State K St SK) : Prop where
  eq : s' = s.view
  site : RaidPlay.SiteOf s.site s.site.view
  jobs : ∀ j, some j ∈ s.jobs → ErrandWf j.1 ∧ long j.2.msg
  renewals : ∀ n, some n ∈ s.renewals → RenewalWf n.1
  records : ∀ a, ∀ x ∈ s.records a, Small x.val
  past : ∀ y ∈ s.past, ∀ x ∈ y.2.1, Small x.val

omit [Raid.Channel] [Hashing 𝒪] in
theorem waiting_eq (j : porter.Errand St) : Yard.waiting (errandV j) = waitingV (waiting j) := by cases j <;> rfl
omit [Raid.Channel] [Hashing 𝒪] in
theorem record_eq (j : porter.Errand St) : Yard.record (errandV j) = (record j).map bV := by cases j <;> rfl

omit [Raid.Channel] [Hashing 𝒪] in
theorem answer_back {r : Except Why Final.Bytes} (h : ∀ b, r = .ok b → b.length < 2 ^ 32)
    (h' : ∀ s, r = .error (some (.limited s)) → s < 2 ^ 64) : failV bV (answerC r) = r := by
  rcases r with (_ | e) | b
  · rfl
  · cases e
    case limited s => exact congrArg (Except.error ∘ some ∘ Err.limited) (u64_val (h' s rfl))
    all_goals rfl
  · exact congrArg Except.ok (bV_buf (h b rfl))

omit [Raid.Channel] [Hashing 𝒪] in
theorem desk_start {d : Desk} (h : okDesk d) (g : Final.Bytes → Option Buf) :
    desk d.faults ⟨(d.ledger.map (·.map u64), []), ⟨u64 d.rate.burst, u64 d.rate.every⟩, u64 d.now⟩ ⟨d.get, d.swap, g, false⟩ =
      { d with records := fun a => (g a).map bV, written := [], stored := false } := by
  have : (d.ledger.map (·.map u64)).map (·.map (·.val)) = d.ledger := by
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id _)
    rintro (_ | x) e
    exacts [rfl, congrArg some (u64_val (h.2.2.2 x e))]
  simp only [desk, rateV, u64_val h.1, u64_val h.2.1, u64_val h.2.2.1, this, List.map_nil]

omit [Raid.Channel] [Hashing 𝒪] in
/-- Fields of the book that the sizes do not read. -/
theorem site_with {s : RaidPlay.Site K St SK} (h : RaidPlay.SiteOf s s.view) {mine exposed stolen tried lost} :
    let t := { s with book := { s.book with mine, exposed, stolen, tried, lost } }
    RaidPlay.SiteOf t t.view := ⟨rfl, h.secrets, h.keys, h.pw, h.cache, h.jobs, h.opened, h.made⟩

omit [Raid.Channel] [Hashing 𝒪] in
theorem record_small {j : porter.Errand St} (h : ErrandWf j) : ∀ x ∈ record j, Small x.val := by cases j <;> exact h.2.2
omit [Raid.Channel] [Hashing 𝒪] in
theorem small_update {f : Bytes → Option Buf} (h : ∀ a, ∀ x ∈ f a, Small x.val) (a) {y : Option Buf} (hy : ∀ x ∈ y, Small x.val) (b) :
    ∀ x ∈ Function.update f a y b, Small x.val := by
  by_cases e : b = a
  · rwa [e, Function.update_self]
  · rw [Function.update_of_ne e]; exact h b

omit [Raid.Channel] [Hashing 𝒪] in
theorem mem_some {α} {P : α → Prop} {l : List (Option α)} (h : ∀ x, some x ∈ l → P x) {a} (ha : P a) :
    ∀ x, some x ∈ l ++ [some a] → P x := fun x e =>
  (List.mem_append.1 e).elim (h x) fun e => Option.some.inj (List.mem_singleton.1 e) ▸ ha
omit [Raid.Channel] [Hashing 𝒪] in
theorem mem_unset {α} {P : α → Prop} {l : List (Option α)} (h : ∀ x, some x ∈ l → P x) (i) :
    ∀ x, some x ∈ l.set i none → P x := fun x e => h x ((List.mem_or_eq_of_mem_set e).resolve_right nofun)

/-- The call `x` does what `p` does. -/
def Runs (x : Entry η St) (p : Web.Act K St SK (Account.Next St)) : Prop := ∀ h l r, ShelfWf r → x h l r ⦃ y h' l' r' =>
  ev H.ans p (desk h.2 l r) h.1 = some ((nextV y, desk h'.2 l' r'), h'.1) ∧ NextWf y ∧ ShelfWf r' ⦄

omit [Raid.Channel] in
theorem run_agrees {s : State K St SK} {s'} (hs : YardOf s s') {d x p} (hd : okDesk d) (hx : Runs H x p)
    {mark mark'} (hm : ∀ j, mark j = mark' (errandV j)) (next) :
    Agrees H.ans (fun a b => a.1 = b.1 ∧ YardOf a.2 b.2) (s.run d x mark next) (s'.run d p mark' next) := fun h => by
  obtain ⟨rfl, h0, h1, h2, h3, h4⟩ := hs
  obtain ⟨⟨y, h', l', r'⟩, e, g, k, k'⟩ := WP.spec_imp_exists (hx (h, d.faults) _ ⟨d.get, d.swap, s.records, false⟩ h3)
  rw [desk_start hd] at g
  refine ⟨_, _, h'.1, by simp only [State.run, e, Code.value_ok, Option.map_some]; rfl,
    (exec_map ..).trans (congrArg (Option.map _) g), rfl, ?_⟩
  rcases y with ⟨m, j⟩ | n | (_ | _) | _
  · refine ⟨?_, site_with h0, mem_some h1 ⟨k.1, by simpa [long, bV, bytesV] using k.2⟩, h2, k', h4⟩
    simp only [nextV, State.view, waiting_eq, hm, List.map_append, List.map_cons, List.map_nil, Option.map_some]
    rfl
  · exact ⟨by simp [nextV, State.view, desk], h0, h1, mem_some h2 k, k', h4⟩
  all_goals exact ⟨rfl, h0, h1, h2, k', h4⟩

variable {tenant : Bytes} (ht : tenant.length < 2 ^ 20)
include ht

omit [Raid.Channel] in
theorem start_agrees {s : State K St SK} {s'} (hs : YardOf s s') {c d x p} (hc : okCfg c) (hd : okDesk d)
    (hx : ∀ w v, WebIs w v → Runs H (x w) (p v)) {mark mark'} (hm : ∀ j, mark j = mark' (errandV j)) (next) :
    Agrees H.ans (fun a b => a.1 = b.1 ∧ YardOf a.2 b.2) (s.start tenant c d x mark next) (s'.start tenant c d p mark' next) := by
  unfold State.start Yard.State.start
  rw [show s'.book.keys = s.site.book.keys by rw [hs.eq]; rfl]
  refine Agrees.bind (web_agrees H (c := { c with tenant })
    ⟨by simpa [HardenPlay.short] using ⟨ht, hc.1 c.decoy (by simp)⟩, hc.2⟩ hs.site.keys) ?_
  rintro (_ | w) (_ | v) z
  · exact .pure ⟨rfl, hs⟩
  · exact z.elim
  · exact z.elim
  · exact run_agrees H hs hd (hx w v z) hm next

omit [Raid.Channel] ht in
theorem visit_runs (q) (w v) (z : WebIs w v) : Runs H (State.visit I q w) (Account.begin H.shape v (visitV q)) :=
  fun h l r hr => WP.spec_mono (AccountPlay.begin_spec H z h l r q hr) fun ⟨_, _, _, _⟩ g => ⟨g.1, g.2.1, g.2.2 ▸ hr⟩
omit [Raid.Channel] ht in
theorem renew_runs {n} (hn : RenewalWf n) (w v) (z : WebIs w v) :
    Runs H (State.renew I n w) (Account.renew H.shape v (renewalV n)) := fun h l r hr =>
  WP.spec_bind (AccountPlay.renew_spec H z h l r n hn) fun ⟨_, _, _⟩ g => (WP.spec_ok _).2 ⟨g.1, g.2, hr⟩

omit ht in
theorem reply_agrees {s : State K St SK} {s'} (hs : YardOf s s') {d} (j) (hd : okDesk d) {job} (hj : ErrandWf job) (x)
    {r} (hr : failV bV (answerC r) = r) (rogue clash) :
    Agrees H.ans (fun a b => a.1 = b.1 ∧ YardOf a.2 b.2) (s.reply I tenant d j job x r rogue clash)
      (s'.reply tenant d j (errandV job) x r rogue clash) := by
  obtain ⟨rfl, h0, h1, h2, h3, h4⟩ := hs
  unfold State.reply Yard.State.reply
  dsimp only
  refine Agrees.bind (run_agrees H ?_ hd (fun h l y hy => by
    have := AccountPlay.resume_spec H h l y job hj (answerC r) hy
    rwa [hr] at this) (mark := fun _ => .other) (mark' := fun _ => .other) (fun _ => rfl) x.next) ?_
  · refine ⟨?_, h0, mem_unset h1 j, h2, small_update h3 _ ?_, h4⟩
    swap
    · have := record_small hj
      cases clash <;> rcases g : record job with _ | y <;> simp_all [Small]
    simp only [State.view, waiting_eq, record_eq, Yard.State.mk.injEq, true_and, and_true, List.map_set, Option.map_none]
    refine ((Function.comp_update (Option.map bV) ..).trans (congrArg _ ?_)).symm
    cases clash <;> cases record job <;> rfl
  rintro ⟨o, t⟩ ⟨_, _⟩ ⟨rfl, rfl, g0, g1, g2, g3, -⟩
  refine .pure ⟨rfl, ?_, site_with g0, g1, g2, by dsimp only; split <;> assumption,
    RaidPlay.mem_snoc h4 (by split; exacts [List.forall_mem_singleton.2 (g3 _), nofun])⟩
  simp only [State.view, waiting_eq, record_eq, Option.all_map, List.map_append, Yard.State.mk.injEq, true_and]
  refine ⟨rfl, ?_, rfl, ?_, rfl⟩
  · split <;> rfl
  · congr 1; split <;> rfl

omit [Raid.Channel] ht in
theorem send_limited (s : RaidPlay.Site K St SK) (rates t m n h x s' h')
    (e : s.send I rates t m n h = some ((.error (.limited x), s'), h')) :
    x < 2 ^ 64 := by
  unfold RaidPlay.Site.send at e
  obtain ⟨⟨⟨r, l⟩, h'⟩, e₁, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨_, _⟩, e₃, e₂⟩ := Option.map_eq_some_iff.1 e₁
  cases e₂
  obtain ⟨⟨r₀, _⟩, -, e₄⟩ := Option.bind_eq_some_iff.1 e₃
  obtain ⟨_, e₅, e₆⟩ := Option.map_eq_some_iff.1 e₄
  cases e₆
  rcases r₀ with ⟨_ | _, _⟩ | z
  · cases e₅; cases e
  · cases e₅; cases e
  · cases z <;> cases e₅ <;> cases e
    exact UScalar.hBounds _

variable (T : Tame H.ans) (rates : Array quota.Rate 2#usize)
include T

omit ht in
theorem raid_agrees {s : State K St SK} {s'} (hs : YardOf s s') (q)
    (hq : (RaidPlay.raid I H.ans rates false fun (_ : Unit) _ => false).small q) :
    Step H.ans (fun a b => a.1 = b.1 ∧ YardOf a.2 b.2) (s.raid I H.ans rates q) (s'.raid H.shape (ratesV rates) q) := by
  obtain ⟨rfl, h0, h1, h2, h3, h4⟩ := hs
  refine ((RaidPlay.raid_follows H T rates false fun (_ : Unit) _ => False).step q _ _ hq h0).map ?_
  rintro ⟨_, t⟩ ⟨_, _⟩ ⟨rfl, x⟩
  cases x.eq
  exact ⟨rfl, rfl, x, h1, h2, h3, h4⟩

theorem yard_follows {α} (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop) :
    Follows H.ans (yard I H.ans rates tenant fun a b f => by classical exact decide (win a b f))
      (Yard.yard H.shape (ratesV rates) tenant fun a s => win a s.book s.first) YardOf where
  init := .pure ⟨by simp only [State.view, RaidPlay.Site.view]; congr,
    ⟨rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩, by simp, by simp, by simp, by simp⟩
  tick _ _ _ h := h
  judge _ _ _ h := by rw [h.eq]; rfl
  step q s s' hq hs := by
    have ⟨e, h0, h1, h2, h3, h4⟩ := hs
    have word pw : s'.word pw = s.word pw := by rw [e]; rfl
    have small {pw : Option Bytes} (h : ∀ x ∈ pw, x.length < 2 ^ 32) : ∀ x ∈ s.word pw, bV (buf x) = x := by
      cases pw with
      | some y => exact fun x e => bV_buf (h x e)
      | none =>
        intro x hx
        obtain ⟨d, g, rfl⟩ := Option.map_eq_some_iff.1 hx
        exact bV_buf (lt_trans (h0.pw d g) (by norm_num))
    have tries a pw j : s.tries a pw j = s'.tries a pw (errandV j) := by
      rw [e]; simp only [State.tries, Yard.State.tries, record_eq, Option.isSome_map, State.view, Option.map_eq_none_iff]
    cases q with
    | key => exact raid_agrees H T rates hs .key trivial
    | load pk kref => exact raid_agrees H T rates hs (.load pk kref) hq
    | corrupt i => exact raid_agrees H T rates hs (.corrupt i) trivial
    | draw D =>
      dsimp only [yard, Yard.yard, State.step, Yard.State.step]
      by_cases c : ∀ x ∈ D.support, x.length < 2 ^ 20
      · rw [if_pos c, if_pos c]
        exact raid_agrees H T rates hs (.draw D) fun x hx => List.forall_mem_singleton.2 (c x hx)
      · rw [if_neg c, if_neg c]
        exact .det (.pure ⟨rfl, hs⟩)
    | send t m n => exact raid_agrees H T rates hs (.send t m n) hq
    | enrol c d a pw =>
      simp only [yard, Yard.yard, State.step, Yard.State.step, word]
      rcases g : s.word pw with _ | x
      · exact .det (.pure ⟨rfl, hs⟩)
      have := visit_runs H (.Enrol (buf a) (buf x))
      simp only [visitV, bV_buf (hq.2.2 a (by simp)),
        small (fun y hy => hq.2.2 _ (by simp [show pw = some y from hy])) _ g] at this
      exact .det (start_agrees H ht hs hq.1 hq.2.1 this (mark := fun _ => _) (mark' := fun _ => _) (fun _ => rfl) _)
    | check c d a pw =>
      simp only [yard, Yard.yard, State.step, Yard.State.step, word]
      rcases g : s.word pw with _ | x
      · exact .det (.pure ⟨rfl, hs⟩)
      have := visit_runs H (.Check (buf a) (buf x))
      simp only [visitV, bV_buf (hq.2.2 a (by simp)),
        small (fun y hy => hq.2.2 _ (by simp [show pw = some y from hy])) _ g] at this
      rw [show s'.held = s.held by rw [e]; rfl]
      exact .det (start_agrees H ht hs hq.1 hq.2.1 this (tries a pw) _)
    | change c d a pw new =>
      simp only [yard, Yard.yard, State.step, Yard.State.step, word]
      rcases g : s.word pw with _ | x
      · exact .det (.pure ⟨rfl, hs⟩)
      rcases g' : s.word new with _ | y
      · exact .det (.pure ⟨rfl, hs⟩)
      have := visit_runs H (.Change (buf a) (buf x) (buf y))
      simp only [visitV, bV_buf (hq.2.2 a (by simp)),
        small (fun y hy => hq.2.2 _ (by simp [show pw = some y from hy])) _ g,
        small (fun y hy => hq.2.2 _ (by simp [show new = some y from hy])) _ g'] at this
      exact .det (start_agrees H ht hs hq.1 hq.2.1 this (tries a pw) _)
    | renew c d i =>
      subst e
      simp only [yard, Yard.yard, State.step, Yard.State.step, State.view, List.getElem?_map]
      rcases g : s.renewals[i]? with _ | _ | n
      · exact .det (.pure ⟨rfl, hs⟩)
      · exact .det (.pure ⟨rfl, hs⟩)
      exact .det (start_agrees H ht (s := { s with renewals := s.renewals.set i none })
        ⟨by simp [State.view, List.map_set], h0, h1, mem_unset h2 i, h3, h4⟩ hq.1 hq.2
        (renew_runs H (h2 n (List.mem_of_getElem? g))) (mark := fun _ => _) (mark' := fun _ => _) (fun _ => rfl) _)
    | answer d j src clash =>
      have ej : s'.jobs[j]?.join = s.jobs[j]?.join.map (Prod.map errandV id) := by
        rw [e]; simp only [State.view, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ <;> rfl
      simp only [yard, Yard.yard, State.step, Yard.State.step, ej]
      rcases gj : s.jobs[j]?.join with _ | ⟨job, x⟩
      · exact .det (.pure ⟨rfl, hs⟩)
      obtain ⟨wf, lm⟩ := h1 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 gj))
      refine .det ?_
      simp only [Option.map_some, Option.elim_some, Prod.map, id]
      cases src with
      | fails w =>
        exact (reply_agrees H hs j hq.1 wf x (r := .error w) (answer_back nofun (by rintro _ ⟨⟩; exact hq.2 _ rfl)) _ _).map
          fun _ _ z => ⟨congrArg _ z.1, z.2⟩
      | service n =>
        subst e
        simp only [Yard.State.raid, Raid.Site.step, bind_map_left]
        intro h
        obtain ⟨⟨r, t⟩, ⟨_, _⟩, h', e₁, e₂, rfl, y, z⟩ := RaidPlay.send_agrees H T rates h0 ht lm hq.2 h
        cases y.eq
        have := (reply_agrees H (tenant := tenant) (s := { s with site := t }) (r := r.mapError some) ⟨rfl, y, h1, h2, h3, h4⟩ j hq.1 wf x
          (answer_back (fun b hb => lt_trans (z b (by cases r <;> cases hb; rfl)) (by norm_num))
            fun w hw => send_limited s.site rates _ _ _ h w t h'
            (by cases r <;> cases hw; exact e₁)) false clash).map (f := Prod.map (some (r.mapError some), ·) id)
          (k := Prod.map (some (r.mapError some), ·) id) (T := fun a b => a.1 = b.1 ∧ YardOf a.2 b.2)
          (fun _ _ z => ⟨congrArg _ z.1, z.2⟩) h'
        obtain ⟨a, b, h'', e₃, e₄, w⟩ := this
        exact ⟨a, b, h'', (congrArg (Option.bind · _) e₁).trans e₃, (exec_bind ..).trans ((congrArg (Option.bind · _) e₂).trans e₄), w⟩
      | given resp =>
        intro h
        obtain ⟨y, ex, hx, -⟩ := WP.spec_imp_exists (H.shapes h (waiting job).record.kref.deref)
        have ek : (Yard.waiting (errandV job)).record.kref = bV (waiting job).record.kref := by rw [waiting_eq]; rfl
        have ev : (H.shape (bV (waiting job).record.kref)).any Raid.Channel.lets = y.any (Raid.Channel.isOpen && ·.verifiable) := by
          rw [show H.shape (bV (waiting job).record.kref) = y.map shapeV by rw [hx]; simp [sV, bV, alloc.vec.Vec.deref]]
          cases y <;> rfl
        have eb : s'.book = s.site.view := by rw [e]; rfl
        simp only [Bind.bind, StateT.bind, Run.val, ex, Code.value_ok, Option.map_some, Option.bind_some, ek, Raid.Site.bends, ev, eb,
          show ∀ k, s.site.view.holds k = s.site.book.holds k from fun _ => rfl]
        split
        · exact (reply_agrees H hs j hq.1 wf x (r := .ok resp)
            (answer_back (by rintro _ ⟨⟩; exact hq.2 _ (by simp)) nofun) _ _).map (fun _ _ z => ⟨congrArg _ z.1, z.2⟩) h
        · exact Agrees.pure ⟨rfl, hs⟩ h
    | steal a =>
      subst e
      refine .det (.pure ⟨rfl, ?_⟩)
      simp only [State.view]
      rcases s.held a with _ | r <;> rcases (s.records a).map bV with _ | y <;> try exact hs
      exact ⟨rfl, site_with h0, h1, h2, h3, h4⟩
    | plant a y =>
      subst e
      refine .det (.pure ⟨rfl, ?_, h0, h1, h2, small_update h3 _ fun x hx => ?_, h4⟩)
      swap
      · obtain ⟨z, g, rfl⟩ := Option.map_eq_some_iff.1 hx
        exact (length_buf (lt_trans (hq z (by simp [g])) (by norm_num))).trans_lt (hq z (by simp [g]))
      simp only [State.view, Yard.State.mk.injEq, true_and, and_true]
      refine ((Function.comp_update (Option.map bV) ..).trans (congrArg _ ?_)).symm
      cases y with
      | none => rfl
      | some y => exact congrArg some (bV_buf (lt_trans (hq y (by simp)) (by norm_num)))
    | restore i =>
      subst e
      refine .det (.pure ⟨rfl, ?_⟩)
      simp only [State.view, List.getElem?_map]
      rcases g : s.past[i]? with _ | x
      · exact hs
      exact ⟨congrArg (fun r => ({ s.view with records := r, held := _ } : Yard.State K St SK))
        (Function.comp_update (Option.map bV) s.records x.1 x.2.1).symm, h0, h1, h2,
        small_update h3 _ (h4 _ (List.mem_of_getElem? g)), h4⟩

end Sylvanite.Impl.Pw.YardPlay
