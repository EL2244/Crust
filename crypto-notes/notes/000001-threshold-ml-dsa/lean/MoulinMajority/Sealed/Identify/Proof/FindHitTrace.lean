import MoulinMajority.Sealed.Identify.Proof.FindHitTraceKeep
/-! # Each shot finds its processes in order, and a batch that disclosed stepped after its shot -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Hit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Batch Memory pairOf)
open MoulinMajority.Sealed.Seen (wants stepAt needsAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Sure (noted proc took aged ShotOk)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Sure.World D} {z : Sure.St D} {m : Held G} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {key : KeyInfo}
/-- The batch has a shot. -/
def Link (t : Task G) (c : Party G → ℕ) (no : ℕ) (z : Sure.St D) : Prop := ∃ x ∈ z.2, x.1.t = t ∧ x.1.c = c ∧ x.1.h.no = no
theorem Link.same {no} {z' : Sure.St D} (l : Link t c no z) (e : z'.2 = z.2) : Link t c no z' := by unfold Link; rw [e]; exact l
theorem keeps_heard (l v) (s S : Finset (Party G)) (last u) :
    Split.Keeps top (unwrapped (D := D) l v s S last c u) fun y => y.isRight → ∀ j ∈ s, u j ≠ .nothing := by
  by_cases q : ∀ j ∈ s, u j ≠ .nothing
  · exact (Split.keeps_unwrapped _ _ _ _ _ _).mono fun _ _ _ => q
  unfold unwrapped; dsimp only
  exact .ite (fun _ => .pure nofun) fun ne => absurd (fun j hj => (Sure.sorted_none ne hj).1) q
theorem disclose_rule (j : J w m z) (l : Link t c h.no z) : Sure.Gives w.o (h.disclose (D := D) t c) m z fun _ m' z' => J w m' z' := by
  obtain ⟨x, mx, rfl, rfl, no⟩ := l
  obtain ⟨-, ok, ei⟩ := j.1.2 x mx
  unfold Record.disclose
  refine Sure.Gives.bind (((j.keep (Split.keeps_give _ _ _)).and (give_done ok j.1.1 ei _)).mono fun u m₁ z₁ ⟨⟨_, j₁, e₁⟩, dn⟩ => ?_)
  have mx₁ : x ∈ z₁.2 := e₁ ▸ mx
  have sd : Sure.Steady w.o fun z : Sure.St D => ∀ i ∈ x.1.t.parties \ G.corrupt, u i ≠ .nothing → Done x.1 x.2.2 i z.1 :=
    ⟨fun y z q i a b => (done_steady ..).1 y z (q i a b), fun _ _ q => q⟩
  refine Sure.Gives.bind ((j₁.keep (keeps_heard _ _ _ _ _ _)).both sd dn fun y m₂ z₂ dn ⟨all, j₂, e₂⟩ => ?_)
  rcases y with f | y
  · exact j₂
  have st : Stepped x.1 x.2.2 z₂.1 := stepped_of (j₂.1.2 x (e₂ ▸ mx₁)).2.2 fun i hi => dn i hi (all rfl i (mem_sdiff.1 hi).1)
  dsimp only
  split_ifs
  · exact j₂
  have pt (x : Point G) : Split.Keeps top (point (D := D) x) fun _ => True := (Split.Keeps.point x).any
  refine Sure.Gives.bind (Sure.Gives.both (stepped_steady x.1 x.2.2) st (j₂.keep (P := fun _ => True) ?_) fun y m₃ z₃ st q => ?_)
  · refine Split.Keeps.any (Split.Keeps.each (P := fun _ _ => True) fun i => .ite (fun _ => ?_) fun _ => .pure trivial)
    refine Split.Keeps.bind (Split.Keeps.mapM (R := fun _ _ => True) (fun _ => by exact pt _) _) fun _ _ => ?_
    exact Split.Keeps.bind (Split.Keeps.mapM (R := fun _ _ => True) (fun _ => by exact pt _) _) fun _ _ => Split.Keeps.pure (P := fun _ => True) trivial
  obtain ⟨-, j₃, e₃⟩ := q
  split_ifs
  · exact j₃
  refine Sure.Gives.bind (Sure.Gives.modify ?_)
  refine J.then (P := fun _ => True) ⟨j₃.1, fun d u => ?_⟩ ?_ fun _ _ _ _ j₄ _ => j₄
  swap
  · refine Split.Keeps.any (Split.Keeps.each (P := fun _ _ => True) fun i => .ite (fun _ => ?_) fun _ => .pure trivial)
    refine Split.Keeps.bind (Split.Keeps.each (P := fun _ _ => True) fun _ => .ite (fun _ => ?_) fun _ => .pure trivial) fun _ _ => ?_
    · exact Split.Keeps.bind (by exact pt _) fun _ _ => Split.Keeps.bind (by exact pt _) fun _ _ => Split.Keeps.pure (P := fun _ => True) trivial
    exact Split.Keeps.bind (Split.Keeps.each (P := fun _ _ => True) fun _ => .ite (fun _ => by exact pt _) fun _ => .pure trivial) fun _ _ =>
      Split.Keeps.pure (P := fun _ => True) trivial
  rcases List.mem_cons.1 u with rfl | u
  · exact ⟨x, by rw [e₃, e₂]; exact mx₁, no, st⟩
  · exact j₃.2 d u
theorem keeps_further (b n old) : Split.Keeps top (Sure.further (D := D) t key h b n old) fun _ => True := by
  unfold Sure.further
  refine .ite (fun _ => .map (Split.Keeps.oracles _)) fun _ => .ite (fun _ => .pure trivial) fun _ => ?_
  split
  exacts [.pure trivial, (Split.Keeps.drawn _).any, .map (Split.Keeps.oracles _), .pure trivial]
theorem closing_rule {k n old y} (ih : ∀ r l (h : Record G) x m (z : Sure.St D), 2 ≤ h.log.rounds.length → J w m z → Link t c h.no z →
      Sure.Gives w.o (early (D := D) dec t key c (k r l) h x) m z fun _ m' z' => J w m' z') (one : 1 ≤ h.log.rounds.length) (j : J w m z) (l : Link t c h.no z) :
    Sure.Gives w.o (Sure.closing (D := D) dec t key c k n old h y) m z fun _ m' z' => J w m' z' := by
  unfold Sure.closing
  refine j.then (keeps_further _ _ _) fun r m₁ z₁ _ j₁ e₁ => ?_
  extract_lets v jp
  have tail (names m₂) (z₂ : Sure.St D) (j₂ : J w m₂ z₂) (e₂ : z₂.2 = z₁.2) : Sure.Gives w.o (jp names) m₂ z₂ fun _ m' z' => J w m' z' := by
    dsimp only [jp]
    split_ifs
    · exact j₂
    all_goals refine j₂.then (Split.keeps_wrap _ _ _) fun ⟨h', x'⟩ m₃ z₃ ⟨th, e⟩ j₃ e₃ => ?_
    all_goals dsimp only at e; subst e
    · exact Sure.Gives.map (disclose_rule j₃ (l.same (e₃.trans (e₂.trans e₁))))
    · exact ih _ _ _ _ _ _ (by simp only [List.length_append, List.length_singleton]; omega) j₃ (l.same (e₃.trans (e₂.trans e₁)))
  split_ifs
  · exact j₁.then (Split.keeps_unbound _ _) fun names m₂ z₂ _ j₂ e₂ => tail names m₂ z₂ j₂ e₂
  · exact tail [] m₁ z₁ j₁ rfl
theorem later_rule (p : PreCommit G (PrepResult G)) : ∀ (h : Record G) x m (z : Sure.St D), 2 ≤ h.log.rounds.length → J w m z → Link t c h.no z →
    Sure.Gives w.o (early (D := D) dec t key c p h x) m z fun _ m' z' => J w m' z' := by
  induction p with
  | done κ => exact fun _ _ _ _ _ j _ => j
  | fail => exact fun _ _ _ _ _ j l => Sure.Gives.map (disclose_rule j l)
  | ask y => exact y.elim
  | send s k ih =>
    intro h x m z two j l
    rw [Sure.early_send]
    refine j.then (Split.keeps_give _ _ _) fun u m₁ z₁ _ j₁ e₁ => ?_
    rw [Sure.opening, if_neg (by omega)]
    refine Sure.Gives.bind (Sure.Gives.map ((j₁.keep (Split.keeps_opened _ _ _)).mono fun y m₂ z₂ ⟨_, j₂, e₂⟩ => ?_))
    rcases y with f | y
    · exact j₂
    · exact closing_rule ih (by dsimp only; omega) j₂ (l.same (e₂.trans e₁))
theorem salted_rule {x : Shot G} {Q : Record G → Held G → Sure.St D → Prop} (u : ∀ (a : Answer G) z', Sure.Free w.o m z z' →
      Q { x.h with no := m.salts, salt := a.salt } { m with salts := m.salts + 1 } (z'.1, ({ x with h.no := m.salts }, m, z'.1) :: z'.2)) :
    Sure.Gives w.o (salted x) m z Q := fun a z' f => u a z' f
/-- From the reply to round 1 on. -/
theorem first_rule {s k} {src : Party G → Source} {nonces : Party G → Dig} (own : only t.parties nonces = nonces) (j : J w m z)
    (fresh : ∀ i ∈ t.parties \ G.corrupt, (i, c i) ∈ m.procs ∧ Admits i (w.st i).1 t ∧ proc z i (c i) = some { t := t, source := src i, nonce := nonces i }) :
    let list := only t.parties fun _ => (w.o (.inr (.hash (.part 0 0 none))) : Dig); let rid : Dig := w.o (.inr (.hash (.rid t nonces)))
    let th : Dig := w.o (.inr (.hash (.view rid {} list)))
    Sure.Gives w.o (early (D := D) dec t key c (.send s k) { log := { rounds := [(fun _ => {}, {})] }, nonces := nonces, rid := rid, th := th }
      fun _ => .first nonces list) m z fun _ m' z' => J w m' z' := by
  intro list rid th
  rw [Sure.early_send]
  have tg : taggers t 1 = t.parties := if_neg (by omega)
  simp only [List.length_singleton, tg]
  refine Sure.Gives.bind (((Sure.give_rule (a := fun i => { t := t, source := src i, nonce := nonces i }) j.1.1
    fun i hi => ⟨(fresh i hi).1, (fresh i hi).2.2⟩).and (j.keep (Split.keeps_give _ _ _))).mono
    fun y m₁ z₁ ⟨⟨armed, _, le, _, _, heard, procs⟩, _, j₁, e₁⟩ => ?_)
  rw [Sure.opening, if_pos (by rfl), Record.dealt]
  dsimp only
  split_ifs with ne
  · exact j₁
  refine Sure.Gives.bind (Sure.Gives.map (salted_rule fun a z₂ f => ?_))
  have j₂ := (steady_and (shots_steady z₁.2) (told_steady z₁.2 m₁.shown)).free f j₁
  refine closing_rule (fun r l => later_rule (k r l)) le_rfl ⟨⟨⟨j₂.1.1.pub, j₂.1.1.bad, j₂.1.1.st, j₂.1.1.kept⟩, fun x u => ?_⟩, fun d u => ?_⟩ ⟨_, .head _, rfl, rfl, rfl⟩
  · rcases List.mem_cons.1 u with rfl | u
    swap; · exact j₂.1.2 x (f.trace ▸ u)
    refine ⟨⟨j₂.1.1.pub, j₂.1.1.bad, j₂.1.1.st, j₂.1.1.kept⟩, fun i hi => ⟨le.1 (fresh i hi).1, ?_⟩, [], ⟨rfl, rfl⟩, fun _ _ => .inl rfl⟩
    obtain ⟨K₀, e, e'⟩ := Find.member_first t i
    obtain ⟨k', e'⟩ := e' {} 0
    have ol : only t.parties list = list := funext fun i => by simp only [list, only]; split_ifs <;> rfl
    have tk := Sure.took_first (w := w) (armed := armed i) (src := src i) (nonces := nonces) (list := list) (rid := rid) (th := th) (fresh i hi).2.1 rfl
      (if_pos (mem_sdiff.1 hi).1) (by rw [own]) (by rw [ol]) (s := Find.dealSent t i) (k := k') (by rw [e]; exact (PartySteps.after_nil _).trans e')
    have nz := (Sure.sorted_none ne (mem_sdiff.1 hi).1).1
    have yi := ((heard i hi).resolve_left fun v => nz v.1).1
    have pi := (procs i hi).resolve_left fun v => nz v.1
    dsimp only at yi pi
    rw [tk] at yi pi
    refine ⟨_, _, Find.dealSent t i, Sure.free_proc j₁.1.1 f (le.1 (fresh i hi).1) (mem_sdiff.1 hi).2 pi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    all_goals simp only [yi, Option.elim, if_pos (mem_sdiff.1 hi).1]
    all_goals rfl
  · obtain ⟨x, a, b⟩ := j₂.2 d u
    exact ⟨x, .tail _ (f.trace ▸ a), b⟩
theorem batch_rule {pub S i K n} (j : J w m z) : Sure.Gives w.o (batch (D := D) dec pub S i key K n) m z fun _ m' z' => J w m' z' := by
  unfold batch
  refine j.then (Split.Keeps.hear rfl) fun a m₁ z₁ _ j₁ _ => Sure.Gives.bind (Sure.Gives.modify ?_)
  have j₁' : J w { m₁ with procs := m₁.procs ++ S.map fun j => (j, a.proc j) } z₁ := j₁
  refine Sure.Gives.bind (((Sure.start_rule (t := .batch S.toFinset key K) (src := a.source) rfl j₁'.1.1 fun i hi =>
    List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_toFinset.1 hi, rfl⟩)).and (j₁'.keep (Split.keeps_gather _ rfl _ _).any)).mono
    fun y m₂ z₂ ⟨⟨_, le, _, _, _, new⟩, _, j₂, _⟩ => ?_)
  dsimp only
  split_ifs with ne
  · exact j₂
  all_goals
    refine Sure.Gives.bind (Sure.Gives.point (Sure.Gives.bind (Sure.Gives.point (Sure.Gives.bind (Sure.Gives.point ?_)))))
    obtain ⟨K₀, e, e'⟩ := Find.member_first (.batch S.toFinset key K) i
    obtain ⟨k', e'⟩ := e' {} 0
    rw [e]; dsimp only; rw [e']
    refine Sure.Gives.bind ((first_rule (src := a.source) (funext fun i => by simp only [only]; split_ifs <;> rfl) j₂ fun i hi => ?_).mono fun y m₃ z₃ j₃ => ?_)
    · obtain ⟨u, e₁, -, adm, e₂⟩ := (new i hi).resolve_left fun v => (Sure.sorted_none ne (mem_sdiff.1 hi).1).1 v.1
      refine ⟨le.1 (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_toFinset.1 (mem_sdiff.1 hi).1, rfl⟩)), adm, ?_⟩
      rw [e₂, only, if_pos (mem_sdiff.1 hi).1, e₁]
    rcases y with f | ⟨κ, h, x⟩
    · exact j₃
    refine j₃.then (Split.keeps_late _ _ _ _ _ _ _) fun y m₄ z₄ _ j₄ _ => ?_
    split
    · exact (j₄.keep (Split.keeps_phases _ _ _ _ _)).mono fun _ _ _ q => q.2.1
    · exact j₄
theorem lifetime_rule {pub K} (n : ℕ) : ∀ p m (z : Sure.St D), J w m z → Sure.Gives w.o (lifetime (D := D) dec pub key K n p) m z fun _ m' z' => J w m' z' := by
  induction n with
  | zero => exact fun _ _ _ j => j
  | succ n ih =>
    intro p m z j
    rw [lifetime]
    refine j.then (Split.Keeps.hear rfl) fun a m₁ z₁ _ j₁ _ => ?_
    split
    swap; · exact j₁
    exact Sure.Gives.bind ((batch_rule j₁).mono fun y m₂ z₂ j₂ => Sure.Gives.bind ((ih _ _ _ j₂).mono fun _ _ _ j₃ => j₃))
/-- The side of the cheaters, where salts are calls. -/
def cheats (B : Cheaters D) : (x : Threshold.Move (layered D) ⊕ Held G × Seen G V) → B.σ → Split.Opened D (Two Threshold.Move.Reply (fun _ => Answer G) x × B.σ)
  | .inl x, s => .ask (.inl x) fun y => .ret (y, s)
  | .inr x, s => do
    let y ← (B.act x s).via fun m => .ask (.inl m) .ret
    x.2.salt.elim (pure y) fun u => .ask (.inr u) fun v => .ret ({ y.1 with salt := v }, y.2)
theorem moves_traced (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) (g : Config (layered D)) (L) :
    ((p.via fun m => .ask (.inl m) .ret : Split.Opened D α).serve tracing (g, L)) = (fun r => (r.1, r.2, L)) <$> p.serve (model D).answer g := by
  induction p generalizing g with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b g)
  | ask x k ih =>
    show ((fun r => (r.1, r.2, L)) <$> (model D).answer x g) >>= _ = _ <$> ((model D).answer x g >>= _)
    rw [bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem sound {o : Identify.Table G} (B : Cheaters D) {p : Sure.Code D α} {Q : α → Sure.St D → Prop} (h : Sure.Wp o p z Q) (σ : B.σ) :
    ∀ r ∈ (fixed o ((p.serve (cheats B) σ).serve tracing (z.1, z.2.map fun x => (x.1, x.2.2)))).support,
      ∃ tr, r.2.2 = tr.map (fun x => (x.1, x.2.2)) ∧ Q r.1.1 (r.2.1, tr) := by
  induction p generalizing z σ with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨z.2, rfl, h⟩
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) σ r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Sure.serve_then, Hop.fixed_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · rw [cheats, Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, tracing, bind_map_left, Hop.fixed_bind,
        Sure.fixed_answer, PMF.pure_bind] at hy
      cases (PMF.mem_support_pure_iff ..).1 hy
      exact ih _ (z := (Sure.does o x z).2) h σ r hr
    · rw [cheats, Sure.serve_then, moves_traced, bind_map_left, Hop.fixed_bind] at hy
      obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have f := Sure.free_of_calls (B.apart x σ) u hu
      have e : y.2 = ((noted x (u.2, z.2)).1, (noted x (u.2, z.2)).2.map fun x => (x.1, x.2.2)) := by
        cases hs : x.2.salt <;> rw [hs] at hy <;> simp only [noted, hs, Option.elim]
        · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
        · obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
          cases (PMF.mem_support_pure_iff ..).1 hy; rfl
      exact ih y.1.1 (z := noted x (u.2, z.2)) (h y.1.1 _ f) y.1.2 r (by rw [e] at hr; exact hr)
theorem traces : Traces := fun G V D dec B n w y g _ b r hr => by
  have e : B.opened dec n y = ((do let a ← askCorrupt {}; pure (a.key, ← lifetime dec y.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) :
      Coordinator D _).run {}).serve (cheats B) (B.first y) >>= fun y => pure ((y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed), y.1.2) := by
    unfold Cheaters.opened
    refine congrArg (Prog.bind · _) (congrArg (Prog.serve · _ _) (funext fun x => funext fun s => ?_))
    rcases x with x | x <;> rfl
  rw [e, Sure.serve_then, Hop.fixed_bind] at hr
  obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  have j : J w {} (g, []) := ⟨⟨b, nofun⟩, nofun⟩
  have run : Sure.Gives w.o (do let a ← askCorrupt {}; pure (a.key, ← lifetime dec y.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) :
      Coordinator D _) {} (g, []) fun _ m' z' => J w m' z' :=
    j.then (Split.Keeps.hear rfl) fun a m z _ j _ => Sure.Gives.bind ((lifetime_rule _ _ _ _ j).mono fun _ _ _ q => q)
  obtain ⟨tr, et, q⟩ := sound B run (B.first y) u hu
  refine ⟨⟨q.1.1.pub, q.1.1.bad, q.1.1.st, q.1.1.kept⟩, fun x mx => ?_, fun d md => ?_⟩
  · rw [et] at mx
    obtain ⟨x', mx', rfl⟩ := List.mem_map.1 mx
    exact ⟨(q.1.2 x' mx').1, x'.2.1, (q.1.2 x' mx').2.1⟩
  · obtain ⟨x, mx, a⟩ := q.2 d md
    exact ⟨_, et ▸ List.mem_map.2 ⟨x, mx, rfl⟩, a⟩
end MoulinMajority.Sealed.Identify.Hit
