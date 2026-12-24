import Sylvanite.Proof.Math.Passwords.Yard.PlaysVerdict
/-! The whole web server is the layer over the hall. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ ι : Type} {tenant : Bytes} {shape : Bytes → Option Shape}

theorem run_then (A : α → Act K St SK β) (d) : ∃ k, ∀ G : Act K St SK α, (G >>= A).run d = G.run d >>= k :=
  ⟨_, fun G => by rw [J.as_cases]; simp only [ExceptT.run_bind_lift]; rfl⟩

theorem gate_ok {resp : Bytes} (h : resp.length < 2 ^ 23) : (gate (.ok resp) : Act K St SK _) = Way.reserve := by
  simp only [gate, Account.heard, if_pos h]; rfl

theorem verified_stale (p : Waiting St) (st mv r) : (verified (K := K) (SK := SK) p st r).run =
    Except.map (fun o => { o with stale := if st then some p.x else none }) <$> (verified p mv r).run := by
  rw [← ExceptT.run_map]; simp only [verified, map_bind, map_pure]

theorem answers_short (seen tag) (l : List (SK × Bytes × Bytes × ℕ)) (h : ∀ x ∈ l, x.2.2.2 < 2 ^ 20) :
    SpP {} (fun o => ∀ r ∈ o.1, r.length ≤ 2 ^ 20 * l.length) (answers seen tag l : Party K St SK _) 0 := by
  induction l with
  | nil => exact .pure' (by rintro _ ⟨⟩; rfl)
  | cons x l ih =>
    obtain ⟨sk, req, id, len⟩ := x
    have ih := ih fun x c => h x (.tail _ c)
    have hl : len < 2 ^ 20 := h _ (.head _)
    have app {r : Bytes} (e : r.length = len) (o : Option Bytes) (y : ∀ r ∈ o, r.length ≤ 2 ^ 20 * l.length) :
        ∀ x ∈ o.map (r ++ ·), x.length ≤ 2 ^ 20 * (l.length + 1) := by
      intro x c
      obtain ⟨v, a, rfl⟩ := Option.map_eq_some_iff.1 c
      have := y v a
      rw [List.length_append]; omega
    unfold answers
    split
    · rename_i c
      exact ih.map (fun o y => app (of_decide_eq_true (Option.filter_eq_some_iff.1 c).2) o.1 y) le_rfl
    refine (Says.any _).zb ?_
    rintro (_ | r) -
    · exact .pure' nofun
    exact .ite (fun _ => .pure' nofun) fun c => ih.map (fun o y => app (not_not.1 c) o.1 y) le_rfl

theorem send_short (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) (u : Raid.Site K St SK) (rates x m n) :
    Sp {} (fun o => ∀ r, o.1 = .ok r → r.length < 2 ^ 23) (u.send shape rates x m n) 0 := by
  refine SP.bind (logged_cost (SpP.run (P := fun o => ∀ r ∈ o.1, r.length < 2 ^ 23) (n := 0) ?_) _) ?_ le_rfl
  swap
  · rintro ⟨_ | ⟨_ | _, _, _⟩, _⟩ y
    exacts [nofun, nofun, by rintro _ ⟨⟩; exact y _ rfl]
  refine (SpP.lift _).zb fun o e => (Says.any _).zb fun _ _ => ?_
  have two : o.2.2.length ≤ 2 := Parser.Post.all (P := fun o => o.2.2.length ≤ 2)
    (.skip fun _ => .skip fun _ => Parser.Post.requests.bind fun _ h => .pure' h) e
  unfold evaluate
  refine (SpP.mapM (m := 0) (P := fun x => x.2.2.2 < 2 ^ 20) _ fun a _ => (Says.any _).zb fun _ _ => (SpP.need ..).zb fun s c =>
    (Says.any _).zb fun _ _ => (Says.any _).zb fun _ _ => .pure' (hs _ s c)).bind (fun l y => ?_) (by simp)
  have k {o' : Option Bytes × List (Bytes × Bytes)} (v : ∀ r ∈ o'.1, r.length ≤ 2 ^ 20 * l.length) : ∀ r ∈ o'.1, r.length < 2 ^ 23 :=
    fun r c => by
      have := v r c
      have : l.length ≤ 2 := (y.1.trans (List.length_map _)).trans_le two
      omega
  refine .ite (fun _ => (Says.any _).zb fun _ _ => ?_) fun _ => ?_ <;>
    exact (answers_short _ _ l y.2).zb fun o v => .ite (fun _ => .pure' (k v)) fun _ => (Says.any _).zb fun _ _ => .pure' (k v)

variable [Raid.Channel] {rates : Rate × Rate} {win : ∀ {K St SK}, ι → Hall K St SK → Prop}

/-- The layer's step once the reply `r` and the raid's verdict `a` are there. -/
def rest (w : Ways K St) (d : Desk) (e : Errand St) (clash : Bool) (r : Except Why Bytes) (a : Except Err Unit) :
    Acts Loud Loud.Ans K St SK (Out × Ways K St) :=
  w.run d (if e.number = none then Way.resumeOwn e r clash else Way.resumeRaid e r a clash)

variable {s : State K St SK} {w : Ways K St} {t : Hall K St SK} (h : Rel tenant s w t)
  {j : ℕ} {job : Account.Job St} {x : Slip} {e : Errand St} (he : w.jobs[j]?.join = some e) (hp : Pends tenant t.site job x e)
include h he hp

theorem plain_over {d r a rogue clash} (n : e.number = none ∨ ¬ (r.toOption.any (·.length < 2 ^ 23) && gives d)) :
    Over (hall shape rates true @win) (Step tenant) (s.reply tenant d j job x r rogue clash)
      (rest { w with jobs := w.jobs.set j none } d e clash r a) t := by
  refine reply_over h he ?_
  have b : Base tenant s { w with jobs := w.jobs.set j none } t job e clash
      ⟨{ d with records := found s job clash, written := [], stored := false },
        ({ d with written := [], stored := false }, { w with jobs := w.jobs.set j none }), t⟩ :=
    ⟨rfl, { h.core with }, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, ⟨List.prefix_rfl, fun _ _ _ x => x, fun _ => rfl, List.prefix_rfl⟩, ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl⟩, rfl, rfl⟩
  split
  · exact own_V hp ‹_› b rfl r
  · have := n.resolve_left ‹_›
    rw [Bool.eq_false_iff.2 this]
    exact skip_V b rfl this _

theorem fin_over {d n resp rogue clash} (en : e.number = some n) (hl : resp.length < 2 ^ 23)
    (gv : gives d) (fl : Raid.Site K St SK → Bool) {q} (hq : (∃ v, q = .deliver n v) ∨ ∃ v, q = .reply n v) :
    ∃ rj, t.site.jobs[n]?.join = some rj ∧ rj.tenant = tenant ∧ rj.msg = x.msg ∧ rj.p = waiting job ∧
      ∃ (γ : Type) (p : Hon K St SK γ) (k : _), s.reply tenant d j job x (.ok resp) rogue clash = p >>= k ∧
        Pad (fun o a => Over (hall shape rates true @win) (Step tenant) (k o)
          (rest { w with jobs := w.jobs.set j none } d e clash (.ok resp) a.1)
          { t with
            site := { a.2 with failed := fl a.2 }
            slipped := t.slipped || (a.2.opened.drop t.site.opened.length).any fun y =>
              t.site.made.any fun m => t.checked q = some m.record ∧ m.secret ≠ y.secret })
          p ((t.site.close n).finish rj resp rogue) := by
  obtain ⟨k₀, e₀⟩ := replyP_hoist (tenant := tenant) s d j job x true rogue clash
  have er : s.reply tenant d j job x (.ok resp) rogue clash = replyP tenant s d j job x true rogue clash
      (Account.resume (.ok resp) job) := by
    rw [show true = ((Except.ok resp : Except Why _).toOption.any (·.length < 2 ^ 23) && gives d) by simpa [Except.toOption, gv] using hl]
    rfl
  have ck {rj} (z : t.site.jobs[n]? = some (some rj)) : t.checked q = match rj.kind with
      | .named r _ => r | .own i .. => t.site.made[i]?.map (·.record) | .set _ => none := by
    obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := hq <;> simp only [Hall.checked, z, Option.join_some, Option.bind_some] <;> rfl
  have hc : Core tenant { w with jobs := w.jobs.set j none } t.site := { h.core with }
  have lift {α} {p : Party K St SK α} {m P} (A : α → Act K St SK (Account.Next St)) (hm : m = 1 ∨ m = 2) (sp : SpP {} P p 0)
      (c : Pad (fun o r => o = if blames r then (some r, d.faults) else cut m d.faults r) (faulty p.run d.faults) p.run) :
      ∃ k, replyP tenant s d j job x true rogue clash (guarded p >>= A) = faulty p.run d.faults >>= k ∧
        Pad (fun o r => okP P r ∧ k o = replyP tenant s d j job x true rogue clash
          (gate (.ok resp) >>= fun _ => tail (cutA m r) >>= A)) (faulty p.run d.faults) p.run := by
    obtain ⟨k, a, b⟩ := hoist (d := { d with records := found s job clash, written := [], stored := false }) hm gv c
    obtain ⟨k', a'⟩ := run_then A { d with records := found s job clash, written := [], stored := false }
    exact ⟨_, by rw [e₀, a', a, bind_assoc, bind_assoc], (b.and sp.run).mono fun o r z =>
      ⟨z.1, by rw [e₀, gate_ok hl, ← bind_assoc Way.reserve, a', ← z.2, bind_assoc]⟩⟩
  have check {p rc new mv} (ej : job = .check p rc new mv) (f : Fit tenant p) : ∃ k,
      s.reply tenant d j job x (.ok resp) rogue clash = faulty (verified (K := K) (SK := SK) p mv resp).run d.faults >>= k ∧
      Pad (fun o r => okP (fun o => o.secret.length = 32 ∧ o.account = p.account ∧ o.handle = p.record.handle ∧
          o.stale = if mv then some p.x else none) r ∧
        k o = replyP tenant s d j job x true rogue clash (gate (.ok resp) >>= fun _ => after (cutA 1 r) (pure []) job))
        (faulty (verified (K := K) (SK := SK) p mv resp).run d.faults) (verified p mv resp).run := by
    obtain ⟨k, a, b⟩ := lift (fun o => rc.elim (fail .denied) fun old =>
      let k := pure (new.elim (.done o.secret) fun pw =>
        .passed ⟨o.account, pw, if mv then some o.handle else none, o.stale, o.secret, old⟩)
      lookup p.account >>= fun y => if y ≠ some old then fail .conflict >>= fun (_ : PUnit) => k else k) (.inl rfl)
      (Says.verified f mv resp) (verified_cuts f.1.1 mv resp _)
    refine ⟨k, ?_, ej ▸ b⟩
    rw [er, ← a, ej]
    simp only [Account.resume, Account.heard, if_pos hl, pure_bind]
    cases rc <;> rfl
  cases hp with
  | mine | other => cases en
  | @named p st rc r₀ new new' m nx n' mv f nw hpw z hr =>
    cases en
    obtain ⟨k, a, b⟩ := check rfl f
    refine ⟨_, by rw [z]; rfl, rfl, rfl, rfl, _, _, k, a, ?_⟩
    simp only [Raid.Site.finish, verified_stale p st mv, Functor.map_map]
    rw [← id_map (faulty _ _)]
    refine b.map fun o r ⟨ok, ek⟩ => ?_
    rw [id, ek, show Except.map (fun _ => ()) (r.map _) = r.map fun _ => () by cases r <;> rfl]
    refine reply_over h he ?_
    refine (checks_V f nw hpw hc (by rfl) rfl rfl ⟨rfl, rfl⟩ hl gv
      ⟨by simp [Raid.Site.close], rfl, fun x => by simp [x]⟩
      (by cases r₀ <;> simp [Raid.Site.close]) ?_ (by simp) (by rintro _ rfl _ ⟨⟩; simp) ?_ ok _)
    · cases r₀ <;> simp [Raid.Site.close]
    rintro o y₀ _ rfl rfl e'
    obtain rfl := Option.some.inj e'
    obtain rfl : r₀ = some y₀ := (hr.resolve_right nofun).symm
    simp only [ck z, Raid.Site.close, Except.toOption, Except.map, Option.toList_some, List.drop_left, List.any_cons, List.any_nil,
      Bool.or_false, true_and, Sum.elim_inl, Option.isSome_some, if_true]
    rcases fd : w.stolen.find? fun z => z.1 = p.account ∧ z.2.1 = y₀ with _ | v
    · have : (tenant, p.account, y₀) ∉ t.site.stolen := by
        rw [h.core.stolen]; simp at fd ⊢; exact fun x c => fd _ _ _ c rfl rfl
      erw [fd]
      exact .inr (by simp [this, Except.isOk, Except.toBool])
    · have v₁ := List.find?_some fd
      have v₂ := List.mem_of_find?_eq_some fd
      simp only [decide_eq_true_eq] at v₁
      have : (tenant, p.account, y₀) ∈ t.site.stolen := by
        rw [h.core.stolen]; exact List.mem_map.2 ⟨v, v₂, by rw [v₁.1, v₁.2]⟩
      obtain ⟨mm, m₁, m₂, m₃⟩ := h.core.known v v₂
      erw [fd]
      by_cases c : mm.secret = o.secret
      · exact .inr (by simp [this, ← m₃, c])
      · exact .inl (by simp only [Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨mm, m₁, by simp [m₂, v₁.2, c]⟩)
  | @again p st new new' m nx n' i hid mm mv f nw hpw z hm =>
    cases en
    obtain ⟨k, a, b⟩ := check rfl f
    refine ⟨_, by rw [z]; rfl, rfl, rfl, rfl, _, _, k, a, ?_⟩
    simp only [Raid.Site.finish, verified_stale p st mv, Functor.map_map]
    rw [← id_map (faulty _ _)]
    refine b.map fun o r ⟨ok, ek⟩ => ?_
    rw [id, ek, show Except.map (fun _ => ()) (r.map _) = r.map fun _ => () by cases r <;> rfl]
    refine reply_over h he ?_
    refine (checks_V f nw hpw hc (by rfl) rfl rfl ⟨rfl, rfl⟩ hl gv
      ⟨by simp [Raid.Site.close], rfl, fun x => by simp [x]⟩
      ?_ (by cases hid <;> simp [Raid.Site.close]) (by simp) (by
        rintro _ ⟨⟩ _ ⟨⟩
        have := Obl.forall₂_get h.core.made i
        rw [hm] at this
        generalize w.made[i]? = v at this
        obtain ⟨-, -, -, R, e, -⟩ := this
        refine iff_of_false (fun c => ?_) nofun
        rw [c] at e; cases e) ?_ ok _)
    · refine congrArg (t.site.tried + ·) ?_
      cases hid <;> rcases r with (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> simp [Raid.Site.tries, blames, Except.map]
    rintro o _ _ rfl ⟨⟩ ⟨⟩
    have := Obl.forall₂_get h.core.made i
    rw [hm] at this
    simp only [ck z, hm, Raid.Site.close, Except.toOption, Except.map, Option.toList_some, List.drop_left, List.any_cons,
      List.any_nil, Bool.or_false, Sum.elim_inr, Option.map_some]
    generalize w.made[i]? = v at this
    obtain ⟨e₁, -⟩ := this
    by_cases c : mm.secret = o.secret
    · exact .inr (by cases hid <;> simp [e₁, c])
    · exact .inl (by simp only [Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨mm, List.mem_of_getElem? hm, by simp [c]⟩)
  | @sets p k' old m n' f hk hpw z =>
    cases en
    obtain ⟨k, a, b⟩ := lift (fun y => swap p.account old y >>= fun _ => pure (.done k')) (.inr rfl) (Says.enrolled f hk resp)
      (enrolled_cuts f.1.1 k' resp _)
    refine ⟨_, by rw [z]; rfl, rfl, rfl, rfl, _, _, k, Eq.trans ?_ a, ?_⟩
    · rw [er]; simp only [Account.resume, Account.heard, if_pos hl, pure_bind]
    rw [← id_map (faulty _ _)]
    refine b.map fun o r ⟨ok, ek⟩ => ?_
    rw [id, ek]
    refine reply_over h he ?_
    exact (sets_V f hk hpw hc (by rfl) rfl rfl ⟨rfl, rfl⟩ hl gv ⟨by simp [Raid.Site.close], rfl, fun x => by simp [x]⟩
      ⟨rfl, rfl⟩ ok (throw none))

omit he hp in
theorem answer_over (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) (d j src clash) : Over (hall shape rates true @win) (Step tenant)
    (State.step shape rates tenant (.answer d j src clash) s) (Ways.step shape tenant (.answer d j src clash) w) t := by
  simp only [State.step, Ways.step]
  rcases h.jobs.each j with ⟨a, b⟩ | ⟨job, x, e, hj, he, hp⟩
  · rw [a, b]; exact .pure ⟨rfl, h⟩
  rw [hj, he]
  have ⟨e₁, e₂⟩ : e.kref = (waiting job).record.kref ∧ e.msg = x.msg := by cases hp <;> exact ⟨rfl, rfl⟩
  have ⟨b₁, b₂⟩ : s.book.secrets = t.site.secrets ∧ s.book.corrupt = t.site.corrupt := by rw [← h.agree.share]; exact ⟨rfl, rfl⟩
  have hh : s.book.holds = t.site.holds := by funext x; simp only [Raid.Site.holds, b₁, b₂]
  have hw : w.holds = t.site.holds := by funext x; simp only [Raid.Site.holds, Ways.holds, h.core.refs, h.core.bad]
  have up {A} {f : Out → A} {c : Hon K St SK (Out × State K St SK)} {p u} (x : Over (hall shape rates true @win) (Step tenant) c p u) :
      Over (hall shape rates true @win) (Step tenant) (Prod.map f id <$> c) (Prod.map f id <$> p) u :=
    x.map fun _ _ _ y => ⟨congrArg f y.1, y.2⟩
  have off (q : e.number.filter (fun _ => gives d) = none) (r : Bool) : e.number = none ∨ ¬ (r && gives d) := by
    rcases hn : e.number with _ | n
    · exact .inl rfl
    · rw [hn] at q; exact .inr (by simp at q; simp [q])
  have on {n} (q : e.number.filter (fun _ => gives d) = some n) : e.number = some n ∧ gives d := by
    simpa [Option.filter_eq_some_iff] using q
  have pd {u : Raid.Site K St SK} (c : u.share t.site = u) : Pends tenant u job x e :=
    hp.later (j := none) ⟨by rw [← c]; exact List.prefix_rfl, by rw [← c]; exact fun _ _ _ x => x, by rw [← c]; exact fun _ => rfl,
      by rw [← c]; exact List.prefix_rfl⟩
      fun _ _ => Option.some_ne_none _
  simp only [Option.elim_some, Ways.answer, e₁, hh, hw]
  rcases src with n | resp | y <;> dsimp only
  · rw [if_neg (by simp)]
    rcases q : e.number.filter (fun _ => gives d) with _ | i <;> dsimp only
    · erw [e₂]
      refine Over.bind (send_over (shape := shape) (rates := rates) (win := @win) h tenant x.msg n) ?_
      rintro ⟨r, s'⟩ _ u ⟨rfl, h', -, c⟩
      exact up (plain_over h' he (pd c) (off q _))
    obtain ⟨en, gv⟩ := on q
    obtain ⟨rj, r₁, r₂, r₃, -⟩ := fin_over (win := @win) (rates := rates) (shape := shape) h he hp (resp := []) (clash := clash)
      (rogue := false) en (by decide) gv (·.failed) (q := .deliver i n) (.inl ⟨_, rfl⟩)
    refine Over.via (g := hall shape rates true @win) (q := Loud.call (.deliver i n)) ?_
    simp only [hall, Hall.step, Raid.Site.step, r₁, Option.elim_some, r₂, r₃, map_bind]
    refine Via.bind ((send_pad h tenant x.msg n).and (send_short hs t.site rates tenant x.msg n)) ?_
    rintro ⟨r, s'⟩ ⟨_, u⟩ ⟨sh, ⟨⟩, h', -, c⟩
    dsimp only at sh h' c ⊢
    rcases r with y | resp
    · exact fun _ => up (plain_over (h'.slip _) he (pd c) (.inr nofun))
    obtain ⟨rj', r₁', -, -, -, γ, p, k, ek, z⟩ := fin_over (win := @win) (rates := rates) (shape := shape) h' he (pd c)
      (clash := clash) (rogue := false) en (sh _ rfl) gv (·.failed) (q := .deliver i n) (.inl ⟨_, rfl⟩)
    rw [← c] at r₁'
    cases r₁.symm.trans r₁'
    erw [ek]
    rw [map_bind, Functor.map_map, map_eq_pure_bind]
    refine Via.bind z fun a b z _ => up ?_
    rw [← c] at z
    exact z
  · by_cases ok : t.site.holds (waiting job).record.kref ∨ (shape (waiting job).record.kref).any Raid.Channel.lets
    swap
    · rw [if_neg ok, if_pos ⟨rfl, ok⟩]; exact .pure ⟨rfl, h⟩
    rw [if_pos ok, if_neg fun z => z.2 ok]
    rcases q : e.number.filter (fun _ => gives d) with _ | i <;> dsimp only
    · exact up (plain_over h he hp (off q _))
    obtain ⟨en, gv⟩ := on q
    split
    swap
    · exact up (plain_over h he hp (.inr (by simp [Except.toOption]; omega)))
    obtain ⟨rj, r₁, -, -, r₂, γ, p, k, ek, z⟩ := fin_over (win := @win) (rates := rates) (shape := shape) h he hp (clash := clash)
      (rogue := s.book.bends shape (waiting job).record.kref) en ‹_› gv (fun _ => t.site.failed) (q := .reply i resp)
      (.inr ⟨_, rfl⟩)
    refine Over.via (g := hall shape rates true @win) (q := Loud.call (.reply i resp)) ?_
    have hb : s.book.bends shape = t.site.bends shape := by funext x; simp only [Raid.Site.bends, hh, b₁]
    simp only [hall, Hall.step, Raid.Site.step, r₁, Option.elim_some, r₂, if_pos ok, ek, map_bind, Functor.map_map, ← hb]
    rw [map_eq_pure_bind]
    exact Via.bind z fun a b z _ => up z
  · rw [if_neg (by simp)]
    exact up (plain_over h he hp (.inr nofun))

omit h he hp

/-- The layer over the hall plays the whole web server. -/
def echoes (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) {win' : ∀ {K St SK}, ι → State K St SK → Prop}
    (hw : ∀ a s w t, Rel tenant s w t → win' (K := K) (St := St) (SK := SK) a s → win a t) :
    (cast shape tenant).Echoes (yard shape rates tenant @win') (hall shape rates true @win) K St SK where
  R := Rel tenant
  init := ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, nofun, .nil, fun x => absurd rfl x, rfl, nofun⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, .nil, ⟨rfl, fun _ => .inl ⟨rfl, rfl⟩, nofun⟩, .nil, .inr rfl⟩
  step q s w t h := by
    cases q
    case enrol => exact enrol_over h ..
    case check => exact check_over h ..
    case change => exact change_over h ..
    case renew => exact renew_over h ..
    case answer => exact answer_over h hs ..
    all_goals exact rest_over h _ rfl
  tick _ _ := rfl
  judge a s w t h x := by classical exact decide_eq_true (hw a s w t h (of_decide_eq_true x))

variable {Leak : Type} {M : Model Bytes H} (T : Scheme Bytes H Leak) (hard) (shape) (rates) (tenant) (g : ℕ) (p : ℝ≥0∞) {ok}
  (hM : M.Pointwise ok) (hd : Steady T) (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20)
include hM hd hs

theorem guessing_le (A : Adv M Leak _ _ _) : (guessing shape rates tenant g p).play T hard A true ≤
    (hall shape rates true fun x s => s.slipped ∨ guessed g p x s).play T hard ((cast shape tenant).adv T hard A) true :=
  (echoes hs fun _ s _ _ h x => h.stops.imp_right fun y =>
    ⟨h.agree.pw ▸ x.1, h.agree.fair x.2.1, by rwa [x.2.2] at y⟩).play T hard hd hM A

theorem forging_le (A : Adv M Leak _ _ _) : (forging shape rates tenant g p).play T hard A true ≤
    (hall shape rates true fun x s => s.slipped ∨ caught g p x s).play T hard ((cast shape tenant).adv T hard A) true :=
  (echoes hs fun _ s _ _ h ⟨b, e, f⟩ => h.stops.imp_right fun y => by
    rw [show s.first = some b from e] at y
    exact y.imp fun _ y => ⟨y.1, y.2.1, y.2.2.fair f⟩).play T hard hd hM A

end Sylvanite.Pw.Yard
