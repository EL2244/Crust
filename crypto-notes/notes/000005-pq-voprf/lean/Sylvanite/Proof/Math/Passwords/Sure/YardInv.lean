import Sylvanite.Proof.Math.Passwords.Sure.Acts
import Sylvanite.Proof.Math.Passwords.Sure.YardHeed
import Sylvanite.Proof.Math.Passwords.AccountSteps
/-! The invariant of the watched yard in the ideal world. -/
namespace Sylvanite.Pw.Sure
open Final Final.Uc Sylvanite.Comp
open Harden (Web Waiting Record Cfg Net serve)
open Harden.Stray (idx_append mem_of_lookup)
open Web (Act Desk Why)
open Account (Next Job Renewal)
open Yard (State Notes Want Slip Out Src waiting calm gives denied refused)
open Raid.Clash (V Frame Keep Apart Entered Ext join_append join_set)
variable [Raid.Channel]
set_option linter.unusedSectionVars false
variable {L : Bytes → Prop} {f : Bytes → Block} {F : Index → Bytes → Bytes → Bytes} {hard : Stretch → Bytes → Bytes → Bytes}
  {ver firm : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate} {tenant : Bytes}

variable (L f) in
structure Core (b : Raid.Site ℕ ℕ ℕ) (v : V) : Prop where
  secrets : ∀ k ∈ b.secrets, v.keys.idxOf? (some k.1) = some k.2
  keys : ∀ k ∈ b.keys, v.held[k.2]?.join = some k.1
  cache : ∀ e ∈ b.cache, Entered L f (b.asked, v) e

variable (L f F hard shape tenant) in
/-- The part that does not read the book. -/
structure Rest (js : List (Option (Job ℕ × Slip))) (rs : List (Option (Renewal × Bool))) (n : Notes) (v : V) : Prop where
  wants : n.wants.length = js.length
  jobs : ∀ (j : ℕ) job x, js[j]?.join = some (job, x) → ∃ w, n.wants[j]? = some w ∧
    Started shape tenant x.msg (waiting job) v ∧ some (waiting job).record.kref ∈ v.held ∧ JobOf L f job w
  apart : ∀ (j k : ℕ) x y, j ≠ k → js[j]?.join = some x → js[k]?.join = some y →
    ∀ i, Ids (waiting x.1).states i → ¬ Ids (waiting y.1).states i
  left : n.left.length = rs.length
  renewals : ∀ (i : ℕ) x, rs[i]?.join = some x → ∃ y, n.left[i]? = some y ∧ Left L f x.1 y
  made : ∀ m ∈ n.made, MadeOk L f F hard tenant v m
  fine : n.failed = false

variable (L f F hard shape tenant) in
def Inv (s : State ℕ ℕ ℕ) (n : Notes) (v : V) : Prop :=
  Core L f s.book v ∧ Rest L f F hard shape tenant s.jobs s.renewals n v

theorem MadeOk.grow {v t : V} {m} (h : MadeOk L f F hard tenant v m) (hh : v.held ⊆ t.held)
    (hi : ∀ k, some k ∈ v.held → index t k = index v k) : MadeOk L f F hard tenant t m :=
  let ⟨r, g, a, b, c, d, e⟩ := h; ⟨r, g, a, b, hh c, d, by unfold Seals at e ⊢; rw [hi _ c]; exact e⟩

theorem Rest.move {jobs ren n} {v t : V} (h : Rest L f F hard shape tenant jobs ren n v) (hh : v.held ⊆ t.held)
    (hi : ∀ k, some k ∈ v.held → index t k = index v k)
    (hs : ∀ (j : ℕ) x, jobs[j]?.join = some x → ∀ i, Ids (waiting x.1).states i → i < v.sessions.length → t.sessions[i]? = v.sessions[i]?) :
    Rest L f F hard shape tenant jobs ren n t :=
  { h with
    jobs := fun j job x e => let ⟨w, a, b, c, d⟩ := h.jobs j job x e; ⟨w, a, b.congr (hs j _ e), hh c, d⟩
    made := fun m e => (h.made m e).grow hh hi }

theorem Core.same {b} {v t : V} (h : Core L f b v) (k : t.keys = v.keys) (hh : t.held = v.held) (a : t.answers = v.answers) :
    Core L f b t :=
  ⟨k ▸ h.1, hh ▸ h.2, fun e m => let ⟨x, m, i, p, q, r⟩ := h.3 e m; ⟨x, m, i, k ▸ p, a ▸ q, r⟩⟩

theorem Inv.keep {s n} {v t : V} (h : Inv L f F hard shape tenant s n v) (k : Keep v t) : Inv L f F hard shape tenant s n t :=
  ⟨h.1.same k.1 k.2 k.3, h.2.move (k.2 ▸ .refl _) (fun _ _ => by rw [index, k.1]; rfl) fun _ _ _ _ _ l => by
    obtain ⟨_, e⟩ := k.sessions; rw [← e, List.getElem?_append_left l]⟩

theorem send_along (A : Apart L f) {b : Raid.Site ℕ ℕ ℕ} {v} (h : Core L f b v) (t msg n) :
    Along (Tr L f F hard ver) (fun o u => Core L f o.2 u ∧ (u.keys = v.keys ∧ u.held = v.held ∧ u.sessions = v.sessions) ∧
      ∀ y, o.1 = .ok y → Honest shape u t msg y) (b.send shape rates t msg n) v := by
  refine (Along.sim (logged_tr (F := F) (hard := hard) (ver := ver)) (serve_tri shape A (s := (b.asked, v)) ?_ ?_).run).bind ?_
  · intro k hk
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hk
    obtain ⟨_, -, e⟩ := List.mem_filterMap.1 hk'
    exact ⟨rfl, h.secrets k (List.mem_of_getElem? e)⟩
  · intro id r e
    split_ifs at e
    exact h.cache _ (mem_of_lookup e)
  have g : ∀ {l t c q z}, Ext (b.asked, v) (l, t) → (∀ e ∈ c, e ∈ b.cache ∨ Entered L f (l, t) e) →
      Core L f { b with asked := l, cache := c, quota := q, calls := z } t := fun x c =>
    ⟨fun k m => x.keys ▸ h.secrets k m, fun k m => x.held ▸ h.keys k m, fun e m => (c e m).elim (fun m => (h.cache e m).ext x) id⟩
  rintro ⟨_ | ⟨out, fresh, q⟩, l⟩ t e
  · exact ⟨g e fun _ => .inl, ⟨e.1, e.2, e.3⟩, by simp⟩
  · refine ⟨g e.1 fun x m => (List.mem_append.1 m).symm.imp id (e.2.1 x), ⟨e.1.1, e.1.2, e.1.3⟩, fun r hr => ?_⟩
    cases out <;> cases hr
    exact fun h k r g z a b c => let ⟨i, x, y⟩ := e.2.2 _ rfl h k r g z a b c; ⟨i, e.1.keys ▸ x, y⟩

theorem Rest.sent {jobs ren n} {v u : V} (h : Rest L f F hard shape tenant jobs ren n v)
    (e : u.keys = v.keys ∧ u.held = v.held ∧ u.sessions = v.sessions) : Rest L f F hard shape tenant jobs ren n u :=
  h.move (e.2.1 ▸ .refl _) (fun _ _ => by rw [index, e.1]; rfl) fun _ _ _ _ _ _ => by rw [e.2.2]

theorem Core.load {b v} (h : Core L f b v) (kref) (k : Option ℕ) (hk : ∀ x ∈ k, x = v.held.length) :
    Core L f { b with keys := b.keys ++ k.toList.map (kref, ·) } { v with held := v.held ++ [k.map fun _ => kref] } := by
  refine ⟨h.1, fun x m => (List.mem_append.1 m).elim (fun m => ?_) fun m => ?_, h.3⟩
  · have := h.keys x m
    obtain ⟨l, -⟩ := List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 this)
    rwa [List.getElem?_append_left l]
  · cases k with
    | none => cases m
    | some k => cases List.mem_singleton.1 m; cases hk _ rfl; simp

theorem Rest.grow {jobs ren n} {v : V} (h : Rest L f F hard shape tenant jobs ren n v) (a b) (ha : ∀ k, some k ∈ a → some k ∉ v.held) :
    Rest L f F hard shape tenant jobs ren n { v with keys := v.keys ++ a, held := v.held ++ b } :=
  h.move (List.subset_append_left ..) (fun k m => by
    unfold index
    rcases e : v.keys.idxOf? (some k) with _ | i
    · rw [List.idxOf?_eq_none_iff.2 fun x => (List.mem_append.1 x).elim (List.idxOf?_eq_none_iff.1 e) fun x => ha k x m]
    · rw [idx_append e]) fun _ _ _ _ _ _ => rfl

theorem raid_along (A : Apart L f) {s n v} (h : Inv L f F hard shape tenant s n v) (q : Raid.Op)
    (hq : q matches .key | .load .. | .corrupt _ | .draw _ | .send ..) :
    Along (Tr L f F hard ver) (fun o t => Inv L f F hard shape tenant o.2 n t) (s.raid shape rates q) v := by
  refine Along.map (Φ := fun (o : q.Ans × Raid.Site ℕ ℕ ℕ) t => Core L f o.2 t ∧ Rest L f F hard shape tenant s.jobs s.renewals n t) ?_ fun _ _ e => e
  obtain ⟨c, r⟩ := h
  have up (a) : Core L f s.book { v with keys := v.keys ++ a } :=
    ⟨fun k m => idx_append (c.1 k m) _, c.2, fun e m => let ⟨a, m, i, p, q⟩ := c.3 e m; ⟨a, m, i, idx_append p _, q⟩⟩
  cases q <;> (try cases hq) <;> simp only [Raid.Site.step]
  · rintro (_ | ⟨sk, pk, kref⟩) _ ⟨rfl, hk⟩
    · exact ⟨up _, by simpa using r.grow [none] [] (by simp)⟩
    obtain ⟨rfl, nk, nh⟩ := hk _ rfl
    rintro k _ ⟨rfl, hk⟩
    have g := (up [some kref]).load kref k hk
    refine ⟨⟨fun k m => (List.mem_append.1 m).elim (g.1 k) fun m => ?_, g.2, g.3⟩, r.grow _ _ (by simpa using nh)⟩
    cases List.mem_singleton.1 m
    have : v.keys.idxOf? (some kref) = none := List.idxOf?_eq_none_iff.2 nk
    rw [List.idxOf?] at this ⊢
    simp [List.findIdx?_append, this]
  · rintro k _ ⟨rfl, hk⟩; exact ⟨c.load _ k hk, by simpa using r.grow [] [k.map fun _ => _] (by simp)⟩
  · rename_i i
    cases s.book.secrets[i]?
    · exact ⟨c, r⟩
    · rintro _ _ rfl; exact ⟨⟨c.1, c.2, c.3⟩, r⟩
  · split_ifs
    exacts [⟨c, r⟩, fun _ _ => ⟨⟨c.1, c.2, c.3⟩, r⟩]
  · exact (send_along A c ..).mono fun _ _ e => ⟨e.1, r.sent e.2.1⟩

/-- A first step, with what the notes expect of it. -/
theorem start_along {s n v} (h : Inv L f F hard shape tenant s n v) (c : Cfg) (d : Desk) {p mark next fits w}
    (hp : ∀ u : Web ℕ, WebOk v tenant u → u.stretch = c.stretch → s.book.keys[c.key]? = some u.key →
      u.older = c.older.filterMap (s.book.keys[·]?) →
      Along (Tr L f F hard ver) (Opens L f shape tenant { d with records := s.records, written := [], stored := false } fits w v)
        ((p u).run { d with records := s.records, written := [], stored := false }) v) :
    Along (Tr L f F hard ver) (fun o t => Inv L f F hard shape tenant o.2 (n.opens d fits o.1 w) t)
      (s.start tenant c d p mark next) v := by
  unfold State.start Cfg.web
  by_cases ok : c.stretch.ok ∧ c.decoy.length = 32
  swap; · simp only [ok, decide_false]; exact h
  rcases ek : s.book.keys[c.key]? with _ | key <;> simp only [ok, and_self, decide_true]
  · exact h
  refine Along.map (hp ⟨tenant, key, _, _, c.decoy⟩ ⟨rfl, fun k m => h.1.keys k ?_, ok.1⟩ rfl ek rfl) ?_
  · rcases List.mem_cons.1 m with rfl | m
    · exact List.mem_of_getElem? ek
    · obtain ⟨_, -, e⟩ := List.mem_filterMap.1 m; exact List.mem_of_getElem? e
  rintro ⟨e | ⟨m, job⟩ | _ | _, d'⟩ t x
  · have g := h.keep x.1
    refine ⟨g.1, { g.2 with fine := ?_ }⟩
    have : ¬ denied (.error e) := by
      rcases e with _ | e
      · nofun
      cases e <;> first | exact (x.2.1 rfl).elim | nofun
    have z : ¬ (calm d ∧ gives d ∧ fits ∧ (e = none ∨ e = some .conflict)) := x.2.2
    simpa [Notes.opens, Except.map, h.2.fine, this, Except.isOk, Except.toBool] using z
  · obtain ⟨⟨⟨kp, st, ge⟩, hh⟩, jo⟩ := x
    obtain ⟨c', g⟩ := h.keep kp
    have old : ∀ {j : ℕ} {y i}, s.jobs[j]?.join = some y → Ids (waiting y.1).states i → ¬ Ids (waiting job).states i := fun e a b => by
      obtain ⟨_, -, ⟨-, -, -, _, _, -, -, -, r⟩, -⟩ := h.2.jobs _ _ _ e
      exact absurd (r.lt a) (not_lt.2 (ge _ b))
    refine ⟨⟨c'.1, c'.2, c'.3⟩, by simp [Notes.opens, Except.map, Yard.seen, g.wants], fun j y z e => ?_, fun j k x y ne e e' => ?_,
      g.left, g.renewals, g.made, g.fine⟩
    · rcases join_append e with e | ⟨i, e⟩
      · obtain ⟨w', a, b⟩ := g.jobs j y z e
        exact ⟨w', by
          change (n.wants ++ [w])[j]? = _
          rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1], b⟩
      · cases e
        exact ⟨w, by change (n.wants ++ [w])[j]? = _; simp [i, ← g.wants], st, kp.held ▸ hh, jo⟩
    · rcases join_append e with a | ⟨i, a⟩ <;> rcases join_append e' with a' | ⟨i', a'⟩
      · exact g.apart j k x y ne a a'
      · cases a'; exact fun _ => old a
      · cases a; exact fun _ a b => old a' b a
      · exact (ne (i.trans i'.symm)).elim
  all_goals exact x.elim

theorem closes_fine {n : Notes} {v w hon due o} {sound : Bool} (h : n.failed = false) (hm : ∀ m ∈ n.made, MadeOk L f F hard tenant v m)
    (hs : sound → hon ∨ ver) (c : Closes L f F hard ver tenant v w hon due o) (s' : State ℕ ℕ ℕ) :
    (n.closes s' w sound due (o.1.map Yard.seen) o.2.stored).failed = false := by
  obtain ⟨-, -, c⟩ := c
  unfold Notes.closes
  generalize o.1.map Yard.seen = r at *
  by_cases ws : w.sets <;> simp only [ws, if_true, Bool.false_eq_true, if_false, h, Bool.false_or] at c ⊢
  · obtain ⟨a₁, -, a₃, a₄, a₅, -⟩ := c
    simp only [a₁, Bool.false_or, decide_eq_false_iff_not]
    rintro (⟨k, a, k', b, c⟩ | c | c)
    exacts [c (a₃ k a k' b), c.2 (a₄ c.1), c.2 (a₅ c.1)]
  · obtain ⟨-, a₂, a₃⟩ := c
    simp only [decide_eq_false_iff_not]
    rintro (⟨a, b | b⟩ | ⟨m, a, b, c⟩)
    · exact (a₂ a).1 b
    · refine b (.trans ?_ (a₂ a).2); rcases r with _ | _ | _ | _ <;> rfl
    obtain ⟨u₁, u₂⟩ := a₃ m (hm m a) b
    split_ifs at c with z
    · rcases c with ⟨k, c, c'⟩ | c | c
      · have ok : r.isOk := by rcases r with _ | _ <;> first | rfl | cases c
        exact c' (Option.some.inj (c.symm.trans (u₁ ok).2))
      exacts [(u₂ z).1 (hs c.1) c.2, c.2 ((u₂ z).2 c.1)]
    · exact z (u₁ c).1

theorem reply_along (A : Apart L f) {s n v} (h : Inv L f F hard shape tenant s n v) {j job x w}
    (hj : s.jobs[j]?.join = some (job, x)) (hw : n.wants[j]? = some w) (d : Desk) {ans : Except Why Bytes} (rogue clash)
    {hon due : Prop} {sound : Bool} (hs : sound → hon ∨ ver) (ha : hon → ∀ y, ans = .ok y → Honest shape v tenant x.msg y)
    (hd : due → hon ∧ (∃ y, ans = .ok y ∧ y.length < 2 ^ 23) ∧ gives d ∧ calm d ∧ !clash) :
    Along (Tr L f F hard ver) (fun o t => ∃ r l st, o.1 = some (r, l, st) ∧ (refused o.1 → ¬ hon) ∧
      Inv L f F hard shape tenant o.2 (n.closes o.2 w sound due r st) t) (s.reply tenant d j job x ans rogue clash) v := by
  obtain ⟨_, e, st, hh, jo⟩ := h.2.jobs j job x hj
  cases hw.symm.trans e
  unfold State.reply State.run
  rw [bind_map_left]
  refine (resume_along (F := F) (hard := hard) (ver := ver) (hon := hon) (due := due) A st hh jo ha rfl fun c => ?_).bind ?_
  · obtain ⟨a, b, c, e, z⟩ := hd c
    refine ⟨a, b, c, e, ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at z
    simp [z, jo.1]
  rintro ⟨r, d'⟩ t ⟨fr, c₁, c₂, c₃⟩
  have co : Core L f s.book t := h.1.same fr.keys fr.held fr.answers
  have ix : ∀ k, some k ∈ v.held → index t k = index v k := fun _ _ => by rw [index, fr.keys]; rfl
  have g : Rest L f F hard shape tenant (s.jobs.set j none) s.renewals n t :=
    Rest.move (v := v) { h.2 with
      wants := by simp [h.2.wants], jobs := fun k y z e => h.2.jobs k y z (join_set e).2
      apart := fun k k' y y' ne e e' => h.2.apart k k' y y' ne (join_set e).2 (join_set e').2 } (fr.held ▸ .refl _) ix
      fun k y e i m _ => fr.same i fun m' => h.2.apart k j y _ (join_set e).1 (join_set e).2 hj i m m'
  refine ⟨r.map Yard.seen, d'.written, d'.stored, rfl, fun z => c₁ ?_, ?_⟩
  · rcases r with (_ | e) | _ <;> first | cases z | skip
    cases e <;> first | rfl | cases z
  have fine := fun s' => closes_fine h.2.fine h.2.made hs ⟨c₁, c₂, c₃⟩ s'
  unfold Notes.closes at fine ⊢
  dsimp only at c₂ c₃
  by_cases ws : w.sets <;> simp only [ws, if_true, Bool.false_eq_true, if_false] at c₃ fine ⊢
  · obtain ⟨-, a₂, -, -, -, a₆⟩ := c₃
    replace fine := fine s
    rcases r with e | _ | _ | k
    any_goals exact (c₂ _ _ rfl).elim
    any_goals exact (a₂ _ rfl).elim
    all_goals
      refine ⟨⟨co.1, co.2, co.3⟩, { g with made := fun m e => (List.mem_append.1 e).elim (g.made m) fun e => ?_, fine }⟩
      by_cases z : d'.stored ∧ sound
      swap; · rw [if_neg z] at e; cases e
      rw [if_pos z] at e
      simp only [Option.any_some, z.1, if_true] at e
      obtain ⟨y, ey, e⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 e)
      obtain ⟨k, ek, rfl⟩ := Option.map_eq_some_iff.1 e
      exact (a₆ z.1 (hs z.2) y ey k ek).grow (fr.held ▸ .refl _) ix
  · obtain ⟨a₁, -⟩ := c₃
    replace fine := fine s
    rcases r with e | _ | rn | k
    · exact ⟨⟨co.1, co.2, co.3⟩, { g with left := by simpa [Except.map] using g.left, renewals := by simpa [Except.map] using g.renewals, fine }⟩
    · exact (c₂ _ _ rfl).elim
    · refine ⟨⟨co.1, co.2, co.3⟩, { g with left := by simpa [Except.map, Yard.seen] using g.left, renewals := fun i y e => ?_, fine }⟩
      rcases join_append e with e | ⟨q, e⟩
      · obtain ⟨z, a, b⟩ := g.renewals i y e
        exact ⟨z, by
          change (n.left ++ [_])[i]? = _
          rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1], b⟩
      · cases e
        exact ⟨_, by change (n.left ++ [(w.account, w.next, rn.secret)])[i]? = _; simp [q, ← g.left], a₁ rn rfl⟩
    · exact ⟨⟨co.1, co.2, co.3⟩, { g with left := by simpa [Except.map, Yard.seen] using g.left, renewals := by simpa [Except.map, Yard.seen] using g.renewals, fine }⟩

theorem begin_along {d : Desk} {u : Web ℕ} {v fits w} (a : Web.Ask) {k : Act ℕ ℕ ℕ (Next ℕ)}
    (e : k = match a with
      | .enrol account pw => Web.lookup account >>= fun x => if x.isSome then Web.fail .conflict else Account.set shape u account pw none none
      | .check account pw => Account.test shape u account pw none
      | .change account pw new => Account.test shape u account pw (some new))
    (h : ∀ d', Still d d' → d'.faults = d.faults → Along (Tr L f F hard ver) (Opens L f shape tenant d fits w v) (k.run d') v) :
    Along (Tr L f F hard ver) (Opens L f shape tenant d fits w v) ((Account.begin shape u a).run d) v := by
  obtain ⟨c, _, x⟩ := Account.begin_eq shape a
  rw [x]
  split_ifs
  · exact ⟨.rfl' _, nofun, fun c => c.2.2.2.elim nofun nofun⟩
  · subst e; cases a <;> exact ready_then h

theorem test_start {s n v} (h : Inv L f F hard shape tenant s n v) (c d a pw) (new : Option (Option Bytes)) {x} {y : Option Bytes} (ask mark next)
    (hx : s.word pw = some x) (hy : y.isSome = new.isSome ∧ s.word (new.getD pw) = some (y.getD x))
    (ha : ask = y.elim (.check a x) (.change a x)) :
    Along (Tr L f F hard ver) (fun o t => Inv L f F hard shape tenant o.2 (n.opens d (Notes.reads s a) o.1 (Notes.test s c d a pw new)) t)
      (s.start tenant c d (Account.begin shape · ask) mark next) v := by
  refine start_along h c d fun u hu e₁ e₂ e₃ => begin_along ask (k := Account.test shape u a x y) (by subst ha; cases y <;> rfl) fun d' st fl => ?_
  have rf : (c.key :: c.older).filterMap (fun i => s.book.keys[i]?.map Prod.fst) = (u.key :: u.older).map Prod.fst := by
    simp [e₂, e₃, List.map_filterMap]
  have := test_along (L := L) (f := f) (F := F) (hard := hard) (ver := ver) (shape := shape) (fits := Notes.reads s a)
    (w := Notes.test s c d a pw new) hu st fl (new := y) rfl id (by simp only [Notes.test, rf]) (by
      simp only [Notes.test, rf, hy.1, e₁, List.map_cons, List.head?_cons, ne_eq, Option.some.injEq]) (by simp [Notes.test, hx, hy.2])
  simpa only [Notes.test, hx, Option.getD_some] using this

theorem yard_along (A : Apart L f) (hf : firm → ver) {s n v} (h : Inv L f F hard shape tenant s n v) (q) :
    Along (Tr L f F hard ver) (fun o t => Inv L f F hard shape tenant o.2 (n.after firm s o.2 q o.1) t ∧
      ¬ (Yard.eye shape rates tenant firm).snub q o.1 (s, n) (s, n)) (State.step shape rates tenant q s) v := by
  cases q <;> simp only [State.step]
  case key => exact (raid_along A h .key rfl).mono fun _ _ e => ⟨e, id⟩
  case load a b => exact (raid_along A h (.load a b) rfl).mono fun _ _ e => ⟨e, id⟩
  case corrupt i => exact (raid_along A h (.corrupt i) rfl).mono fun _ _ e => ⟨e, id⟩
  case send a b c => exact (raid_along A h (.send a b c) rfl).mono fun _ _ e => ⟨e, id⟩
  case draw D => split_ifs; exacts [(raid_along A h (.draw D) rfl).mono fun _ _ e => ⟨e, id⟩, ⟨h, id⟩]
  case enrol c d a pw =>
    rcases e : s.word pw with _ | x
    · exact ⟨h, id⟩
    refine Along.mono (start_along h c d (fits := s.records a = none) (w := { account := a, pw := x, next := [], sets := true })
      fun u hu _ _ _ => begin_along _ rfl fun d' st fl => ?_) fun _ _ z => ⟨by simpa only [Notes.after, e, Option.getD_some] using z, id⟩
    dsimp only
    rw [Web.act_bind, show (Web.lookup a : Act ℕ ℕ ℕ _).run d' = Pure.pure (_, d') from rfl, st.get, st.records]
    erw [pure_bind]
    have ok := set_along (L := L) (f := f) (F := F) (hard := hard) (ver := ver) (shape := shape) (fits := s.records a = none)
      (w := { account := a, pw := x, next := [], sets := true }) hu fl none rfl nofun
    rcases g : d.get <;> rcases r : s.records a with _ | b <;> simp only [g, r] at ok ⊢
    · exact ok
    · exact ⟨.rfl' _, nofun, fun c => nomatch c.2.2.1⟩
    · exact ⟨.rfl' _, nofun, fun c => by simp [calm] at c⟩
    · exact ⟨.rfl' _, nofun, fun c => nomatch c.2.2.1⟩
    · exact ok
    · exact ⟨.rfl' _, nofun, fun c => nomatch c.2.2.1⟩
  case check c d a pw =>
    rcases e : s.word pw with _ | x
    · exact ⟨h, id⟩
    exact (test_start h c d a pw none (y := none) _ _ _ e ⟨rfl, e⟩ rfl).mono fun _ _ z => ⟨z, id⟩
  case change c d a pw new =>
    rcases e : s.word pw with _ | x
    · exact ⟨h, id⟩
    rcases e' : s.word new with _ | y
    · exact ⟨h, id⟩
    exact (test_start h c d a pw (some new) (y := some y) _ _ _ e ⟨rfl, e'⟩ rfl).mono fun _ _ z => ⟨z, id⟩
  case renew c d i =>
    rcases e : s.renewals[i]?.join with _ | x
    · refine ⟨?_, id⟩
      simp only [Notes.after]; cases n.left[i]? <;> exact h
    obtain ⟨y, ey, l⟩ := h.2.renewals i x e
    have g : Inv L f F hard shape tenant { s with renewals := s.renewals.set i none } n v :=
      ⟨h.1, { h.2 with left := by simp [h.2.left], renewals := fun k z e => h.2.renewals k z (join_set e).2 }⟩
    exact (start_along g c d fun u hu _ _ _ => renew_along hu l).mono fun _ _ z => ⟨by simpa only [Notes.after, ey, Option.elim] using z, id⟩
  case steal a =>
    refine ⟨?_, id⟩
    dsimp only; split
    exacts [⟨⟨h.1.1, h.1.2, h.1.3⟩, h.2⟩, h]
  case plant => exact ⟨h, id⟩
  case restore i => refine ⟨?_, id⟩; dsimp only; cases s.past[i]? <;> exact h
  case answer d j src clash =>
    rcases e : s.jobs[j]?.join with _ | ⟨job, x⟩
    · exact ⟨h, by cases src <;> nofun⟩
    obtain ⟨w, ew, -⟩ := h.2.jobs j job x e
    rcases src with nt | resp | z <;> dsimp only [Option.elim]
    · refine Along.bind (Along.map (send_along A h.1 ..) (Ψ := fun (o : Except Err Bytes × State ℕ ℕ ℕ) t => Inv L f F hard shape tenant o.2 n t ∧
        o.2.jobs = s.jobs ∧ ∀ y, o.1 = .ok y → Honest shape t tenant x.msg y) fun _ _ z => ⟨⟨z.1, h.2.sent z.2.1⟩, rfl, z.2.2⟩) ?_
      rintro ⟨r, s'⟩ t ⟨g, ej, hy⟩
      refine (reply_along A g (ej ▸ e) ew d false clash (hon := True) (sound := firm || !false) (fun _ => .inl trivial)
        (fun _ y z => hy y (by cases r <;> cases z; rfl)) (due := (∃ y, some (r.mapError some) = some (.ok y) ∧ y.length < 2 ^ 23) ∧
          gives d ∧ calm d ∧ !clash) fun c => ⟨trivial, by simpa using c.1, c.2⟩).map ?_
      rintro ⟨_, s₂⟩ t ⟨r', l, st, rfl, a, b⟩
      exact ⟨by simpa only [Notes.after, ew, Option.elim, Prod.map, id] using b, fun c => a c trivial⟩
    · split_ifs
      swap; · exact ⟨h, id⟩
      refine (reply_along A h e ew d _ clash (hon := False) (sound := firm || !true) (fun c => .inr (hf (by simpa using c)))
        nofun (due := (∃ y, (none : Option (Except Why Bytes)) = some (.ok y) ∧ y.length < 2 ^ 23) ∧
          gives d ∧ calm d ∧ !clash) fun c => by simp at c).map ?_
      rintro ⟨_, s₂⟩ t ⟨r', l, st, rfl, a, b⟩
      exact ⟨by simpa only [Notes.after, ew, Option.elim, Prod.map, id] using b, id⟩
    · refine (reply_along A h e ew d _ clash (hon := True) (sound := firm || !false) (fun _ => .inl trivial)
        (fun _ _ e => by cases e) (due := (∃ y, (none : Option (Except Why Bytes)) = some (.ok y) ∧ y.length < 2 ^ 23) ∧
          gives d ∧ calm d ∧ !clash) fun c => by simp at c).map ?_
      rintro ⟨_, s₂⟩ t ⟨r', l, st, rfl, a, b⟩
      exact ⟨by simpa only [Notes.after, ew, Option.elim, Prod.map, id] using b, id⟩

variable (hard shape rates tenant) in
noncomputable def guards (hf : firm → ver) : Yard.Guards hard ver (Yard.eye shape rates tenant firm).heeded where
  I L f F s v := Inv L f F hard shape tenant s.1.1 s.1.2 v ∧ s.2 = false
  init _ _ _ := ⟨⟨⟨by simp, by simp, by simp⟩, rfl, by simp, by simp, rfl, by simp, by simp, rfl⟩, rfl⟩
  step L f F A q s v h := ((yard_along (rates := rates) A hf h.1 q).map (Ψ := fun o t => Inv L f F hard shape tenant o.2.1 o.2.2 t ∧
    ¬ (Yard.eye shape rates tenant firm).snub q o.1 s.1 s.1) fun _ _ e => e).map fun o t e => ⟨e.1, by
      simp only [h.2, Bool.false_or, decide_eq_false_iff_not]
      exact fun c => e.2 (by cases q <;> first | exact c | (rename_i x _; cases x <;> exact c))⟩
  tick _ _ _ _ _ _ h := h
  judge _ _ _ _ s _ h := by simp [Eye.heeded, Game.watch, Yard.failing, Yard.yard, h.2, h.1.2.fine]

end Sylvanite.Pw.Sure
