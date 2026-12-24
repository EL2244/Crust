import MoulinUnaided.Requests.Many.Proof.Game
/-! # The game with draws ahead runs in lockstep with the joined game -/
noncomputable section
namespace MoulinUnaided.Requests.Many
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' rounds' State lists model' wide)
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} {C : Finset ℕ} {α β : Type}

/-- The shared state as one of the scheme with one key, where each draw ahead is read at a key of our choice. -/
def view (σ : ℕ → Pair) (z : Sh) : Requests.Sh :=
  (({ z.1.1 with drawn := fun j => (z.1.1.drawn j).or ((z.1.2.2 j).map (· (σ j))) }, 0), z.2)
def Views (X : Frame) (z : Sh) (z' : Requests.Sh) : Prop := ∀ σ, SRel X (view σ z) z'
def beside : Link Sh := fun bad i y z => (wide y).serve (link bad i) z
/-- Both hosts on a pair of states, of which each reads its own. -/
abbrev ours (Q : Caps) : Left := ⟨Sh × Requests.Sh, fun bad i y z => (fun r => (r.1, r.2, z.2)) <$> beside bad i y z.1,
  fun bad i y z => (fun r => (r.1, z.1, r.2)) <$> outside Q bad i y z.2, fun X z z' => Views X z.1 z'.2⟩
theorem serve_left (bad i) (p : Party α) (z) : p.serve ((ours Q).link bad i) z = (fun r => (r.1, r.2, z.2)) <$> p.serve (beside bad i) z.1 := by
  induction p generalizing z with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b z)
  | ask x k ih => simp only [Prog.ask_eq, serve_seq, serve_call, bind_map_left, _root_.map_bind, ih]
theorem serve_right (bad i) (p : Party α) (z) : p.serve ((ours Q).link' bad i) z = (fun r => (r.1, z.1, r.2)) <$> run Q bad i p z.2 := by
  unfold run
  induction p generalizing z with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b z)
  | ask x k ih => simp only [Prog.ask_eq, serve_seq, serve_call, bind_map_left, _root_.map_bind, ih]
theorem lift {X : Frame} {i} {P : α → β → Prop} {p : Party α} {p' : Party β} (h : Both (own Q) X i P p p')
    (e : ∀ z : Sh, (∀ σ, ∃ z', SRel X (view σ z) z') → ∃ a z₁, p.serve (beside (· ∈ X.C) i) z = .ret (a, z₁) ∧
      ∀ σ, ∃ σ', run Q (· ∈ X.C) i p (view σ' z) = .ret (a, view σ z₁)) : Both (ours Q) X i P p p' := fun z z' s => by
  obtain ⟨a, z₁, e1, e2⟩ := e z.1 fun σ => ⟨z'.2, s σ⟩
  have at' (σ) : ∃ b, run Q (· ∈ X.C) i p' z'.2 = .ret b ∧ P a b.1 ∧ SRel X (view σ z₁) b.2 := by
    obtain ⟨σ', e⟩ := e2 σ
    have : Lock _ (run Q (· ∈ X.C) i p (view σ' z.1)) _ := h _ z'.2 (s σ')
    rw [e] at this
    exact ret_left this
  obtain ⟨b, hb, h1, -⟩ := at' 0
  rw [serve_left, serve_right, e1, hb]
  exact .ret ⟨h1, fun σ => let ⟨_, hb', h⟩ := at' σ; Prog.ret.inj (hb.symm.trans hb') ▸ h.2⟩
theorem acts {X : Frame} {i} (hi : i ∉ X.C) (x) (z : Sh) : ∃ a z₁, (act x).serve (beside (· ∈ X.C) i) z = .ret (a, z₁) ∧
    ∀ σ, ∃ σ', run Q (· ∈ X.C) i (act x) (view σ' z) = .ret (a, view σ z₁) := by
  cases x <;> refine ⟨_, _, rfl, fun σ => ⟨σ, ?_⟩⟩ <;>
    · show Prog.bind (Prog.bind (Requests.link Q _ i (.inr _) _) _) _ = _
      rw [link_act, if_neg hi]; rfl
theorem full : Full (ours Q) := fun hi _ _ _ e q => lift (Own.send hi e q) fun z _ => acts hi _ z
instance : Laws (ours Q) where
  oracle _ _ _ _ := rfl
  oracle' _ _ _ _ := rfl
  send hi _ _ h := full hi (clear_eq h).symm fun _ => h
  other hi _ h := lift (Own.other hi h) fun z _ => acts hi _ z
  fetch {X i} hi m m' h sid t new := lift (Own.fetch hi h sid t new) fun z s => by
    obtain ⟨⟨b, k, T⟩, d⟩ := z
    have e (z : Requests.Sh) : run Q (· ∈ X.C) i (m.fetch sid t new) z =
        (fun r => (r.1.map fun f => { m with got := update m.got sid (update (m.got sid) new f) }, r.2, z.2)) <$>
          (protocol Q).ideal (· ∈ X.C) (some i) (.fetch sid t new) z.1 := by
      show Prog.bind (Prog.bind (Prog.bind (_ <$> _) _) _) _ = _
      simp only [Prog.map_eq, Prog.bind_assoc]; rfl
    have e' : (m.fetch sid t new).serve (beside (· ∈ X.C) i) ((b, k, T), d) =
        (fun r => (r.1.map fun f => { m with got := update m.got sid (update (m.got sid) new f) }, r.2, d)) <$>
          fetchE (· ∈ X.C) i sid t new (b, k, T) := by
      show Prog.bind (Prog.bind (_ <$> _) _) _ = _
      simp only [Prog.map_eq, Prog.bind_assoc]; rfl
    have may (σ) : (view σ ((b, k, T), d)).1.1.may (· ∈ X.C) i sid t new = b.may (· ∈ X.C) i sid t new := rfl
    simp only [e, e', fetchE, Prep.answer, may]
    cases hm : b.may (· ∈ X.C) i sid t new with
    | none => exact ⟨_, _, rfl, fun σ => ⟨σ, rfl⟩⟩
    | some N =>
      cases hd : b.drawn sid with
      | some f =>
        refine ⟨_, _, rfl, fun σ => ⟨σ, ?_⟩⟩
        simp only [view, hd, Option.elim_some, Option.some_or]
        refine congrArg (fun x => Prog.ret (_, (Prep.mk _ _ x _, _), _)) (funext fun j => ?_)
        by_cases c : j = sid <;> simp [Prep.give, c]
      | none =>
        cases hT : T sid with
        | none =>
          obtain ⟨z', s⟩ := s 0
          obtain ⟨f, c, -⟩ := s.drawn sid t ((s.named sid).symm.trans (congrArg _ (may_named hm)))
          simp [view, hd, hT] at c
        | some F =>
          refine ⟨_, _, rfl, fun σ => ⟨update σ sid (keyAt k sid t), ?_⟩⟩
          simp only [view, hd, hT, Option.elim_some, Option.none_or, Option.map_some, update_self]
          refine congrArg (fun x => Prog.ret (_, (Prep.mk _ _ x _, _), _)) (funext fun j => ?_)
          by_cases c : j = sid <;> simp [Prep.give, c]
section
variable {X : Frame} {i n : ℕ} (hi : i ∉ X.C)
theorem serve_oracles {bad} (q : Prog Oracle Oracle.Answer α) (z : Sh) :
    (q.via fun y => (.ask (.inl (.inl y)) .ret : Lists.Party' _)).serve (link bad i) z = (·, z) <$> q := by
  induction q with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
include hi
theorem lock_step {s s' : State} (h : MRel X i s.1 s'.1) (e : s'.2 = s.2) (x)
    (ho : ∀ hd S msg sid l, x = .inl (.sign ⟨hd, S, msg, .inr (sid, l)⟩) → ∀ a ∈ l, X.live sid a) {z z'} (r : Views X z z') :
    Lock (fun a b => (b.1.1 = a.1.1 ∧ MRel X i a.1.2.1 b.1.2.1 ∧ b.1.2.2 = a.1.2.2) ∧ Views X a.2 b.2)
      ((Lists.step i n s x).serve (link (· ∈ X.C) i) z) ((Lists.step i n s' x).serve (Requests.link Q (· ∈ X.C) i) z') := by
  obtain ⟨m, w⟩ := s; obtain ⟨m', w'⟩ := s'; obtain rfl : w = w' := e.symm
  have as (y) (ns : ∀ r, y ≠ .inl (.sign r)) : Lock (fun a b => (b.1.1 = a.1.1 ∧ MRel X i a.1.2.1 b.1.2.1 ∧ b.1.2.2 = a.1.2.2) ∧ Views X a.2 b.2)
      ((Lists.aside i n (m, w) y).serve (link (· ∈ X.C) i) z) ((Lists.aside i n (m', w) y).serve (Requests.link Q (· ∈ X.C) i) z') := by
    have := (step_step (Y := ours Q) (n := Lists.run n none) hi h y (fun _ _ _ _ _ e => (ns _ e).elim) (fun _ _ _ _ _ => full) (z, z') (z, z') r).map
      (f := fun a => (((a.1.1.1, a.1.1.2.filterMap Lists.note), a.1.2, w), a.2.1)) (f' := fun a => (((a.1.1.1, a.1.1.2.filterMap Lists.note), a.1.2, w), a.2.2))
      (r' := fun a b => (b.1.1 = a.1.1 ∧ MRel X i a.1.2.1 b.1.2.1 ∧ b.1.2.2 = a.1.2.2) ∧ Views X a.2 b.2) fun a b f => ⟨⟨by dsimp only; rw [f.1.1], f.1.2, rfl⟩, f.2⟩
    rw [serve_left, serve_right, Functor.map_map, Functor.map_map] at this
    rw [Lists.aside, Lists.aside, serve_map, serve_map, serve_via, serve_via]
    exact this
  have acted (y : Act rounds' rounds'.V F) {z z'} (k : ∀ σ, Lock (fun a b => SRel X a.2 b.2) (Requests.link Q (· ∈ X.C) i (.inr y) (view σ z)) (Requests.link Q (· ∈ X.C) i (.inr y) z')) :
      Lock (fun a b => Views X a.2 b.2) (link (· ∈ X.C) i (.inr y) z) (Requests.link Q (· ∈ X.C) i (.inr y) z') := by
    rw [link_act, if_neg hi]
    refine .ret fun σ => ?_
    have := k σ
    rw [link_act, link_act, if_neg hi, if_neg hi] at this
    obtain ⟨_, e, s⟩ := ret_left this
    exact Prog.ret.inj e ▸ s
  have ro (o : Lists.Order) (y : _ → Command τ ⊕ In) (l) (ho : ∀ a ∈ o.list, ∀ hd S msg sid b, y a = .inl (.sign ⟨hd, S, msg, .attempt sid b⟩) → X.live sid b)
      (nb : ∀ a sid old S k, y a ≠ .inl (.other (.batch sid old S k))) : Lock (fun a b => (b.1.1 = a.1.1 ∧ MRel X i a.1.2.1 b.1.2.1 ∧ b.1.2.2 = a.1.2.2) ∧ Views X a.2 b.2)
      ((Lists.round i n (m, w) o y l).serve (link (· ∈ X.C) i) z) ((Lists.round i n (m', w) o y l).serve (Requests.link Q (· ∈ X.C) i) z') := by
    rw [Lists.round, Lists.round, serve_seq, serve_seq, serve_oracles, Requests.serve_oracles, bind_map_left, bind_map_left]
    refine (lock_turns (n := n) hi o.list ho nb h).bind fun ⟨a, u⟩ ⟨a', u'⟩ ⟨e, f⟩ => ?_
    obtain rfl : a = a' := e.symm
    dsimp only
    cases c : Lists.placeOf o (Lists.sends a) with
    | none => exact .ret ⟨⟨rfl, f, rfl⟩, r⟩
    | some q =>
      have put {z z'} (r : Views X z z') (v) : Lock (fun a b => Views X a.2 b.2) (link (· ∈ X.C) i (.inr (.send q (0, v))) z)
          (Requests.link Q (· ∈ X.C) i (.inr (.send q (0, v))) z') := acted _ fun σ => by
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 c
        rw [link_act, link_act, if_neg hi, if_neg hi]; exact .ret ((r σ).send _ i rfl nofun)
      cases Lists.follows a with
      | none => exact (put r _).bind fun _ _ r => .ret ⟨⟨rfl, f, rfl⟩, r⟩
      | some k =>
        refine (acted (.follow k) fun σ => ?_).bind fun _ _ r => (put r _).bind fun _ _ r => .ret ⟨⟨rfl, f, rfl⟩, r⟩
        obtain ⟨_, e, s⟩ := ret_left (by have := link_other (Q := Q) hi (y := .follow k) nofun (r σ); rwa [link_act] at this)
        rw [e, link_act]; exact .ret s.2
  have sp : m'.spent = m.spent := by rw [show m' = _ from h.eq]
  rcases x with c | x | y
  · by_cases s : ∃ hd S msg sid l, c = .sign ⟨hd, S, msg, .inr (sid, l)⟩
    · obtain ⟨hd, S, msg, sid, l, rfl⟩ := s
      simp only [Lists.step, sp]
      split_ifs
      · exact ro _ _ _ (by rintro a ha _ _ _ _ _ ⟨⟩; exact ho _ _ _ _ _ rfl a ha) nofun
      · exact .ret ⟨⟨rfl, h, rfl⟩, r⟩
    · rw [Lists.step, Lists.step]
      any_goals exact fun _ _ _ _ _ e => s ⟨_, _, _, _, _, e⟩
      cases e : Lists.plain c
      · exact .ret ⟨⟨rfl, h, rfl⟩, r⟩
      · refine as _ ?_
        rintro _ ⟨⟩; unfold Lists.plain at e; split at e <;> cases e
  · exact as _ nofun
  · simp only [Lists.step]
    cases w n
    exacts [.ret ⟨⟨rfl, h, rfl⟩, r⟩, ro _ _ _ nofun nofun]
end
/-- The state as one of the scheme with one key. -/
def St.cfg (σ : ℕ → Pair) (u : St Q) : Cfg Q := ⟨u.1, u.2.1, view σ u.2.2⟩
def Tied (C : Finset ℕ) (live : Lives) (u : St Q) (g' : Cfg Q) : Prop := ∀ σ, Rel C live (u.cfg σ) g'
variable {live : Lives} {u : St Q} {g' : Cfg Q}
theorem Tied.step (r : Tied C live u g') (x : Move (lists Q)) (ho : Open Q live x) : Lock (fun a b => b.1 = patch Q live x a.1 ∧
    Tied C live a.2 b.2 ∧ (Cfg.prep b.2).named = g'.prep.named ∧ (Cfg.prep b.2).count = g'.prep.count)
    (host Q C x u) ((model' Q).answer x g') := by
  have bad : u.1.Corrupt = (· ∈ C) := (r 0).bad
  have plain (a) (u₁ : St Q) (e : host Q C x u = .ret (a, u₁)) (e' : ∀ σ, (model' Q).answer x (u.cfg σ) = .ret (a, u₁.cfg σ)) :
      Lock (fun a b => b.1 = patch Q live x a.1 ∧ Tied C live a.2 b.2 ∧ (Cfg.prep b.2).named = g'.prep.named ∧
        (Cfg.prep b.2).count = g'.prep.count) (host Q C x u) ((model' Q).answer x g') := by
    have at' (σ) := ret_left (e' σ ▸ (r σ).step x ho)
    obtain ⟨b, hb, h1, -, h2⟩ := at' 0
    rw [e, hb]
    exact .ret ⟨h1, fun σ => let ⟨_, hb', h⟩ := at' σ; Prog.ret.inj (hb.symm.trans hb') ▸ h.2.1, h2⟩
  rcases x with z | ⟨j, n, x⟩ | j | ⟨c, (_ | ⟨sid, t, new⟩) | y | y⟩
  · exact .ask z fun _ => .ret ⟨rfl, r, rfl, rfl⟩
  · by_cases c : ¬ u.1.Corrupt j ∧ (model' Q).allows u.1 j n x ∧ (x.isLeft → ∀ t, ¬ u.1.Started j n t)
    swap
    · exact plain none u (if_neg c) fun σ => if_neg c
    have hj : j ∉ C := fun e => c.1 (bad ▸ e)
    have hl : g'.log = u.1 := (r 0).log
    rw [host, if_pos c, step_eq, hl, if_pos c, bad]
    refine .draw _ fun _ => Lock.map (lock_step (X := ⟨C, live, g'.prep.named, g'.prep.count⟩) hj ((r 0).machines j hj).1 ((r 0).machines j hj).2 x
      (by rintro _ _ _ _ _ rfl; exact ho) fun σ => (r σ).shared) ?_
    rintro ⟨⟨y, s₁⟩, z⟩ ⟨⟨y', s₁'⟩, z'⟩ ⟨⟨rfl, hm⟩, hs⟩
    have e1 : z'.1.1.named = g'.prep.named := (hs 0).named'
    have e2 : z'.1.1.count = g'.prep.count := (hs 0).count'
    refine ⟨rfl, fun σ => ⟨rfl, fun k => ?_, by simp only [Cfg.prep, e1, e2]; exact hs σ, fun k hk => ?_,
      by simpa only [Cfg.prep, e1] using (r σ).dead⟩, e1, e2⟩
    · rw [← (r σ).corrupt]; simp [St.cfg, Log.Corrupt, Log.add]
    · simp only [Cfg.prep, e1, e2, St.cfg]
      by_cases ek : k = j
      · subst ek; rw [@update_self _ _ (_), @update_self _ _ (_)]; exact hm
      · rw [@update_of_ne _ _ (_) _ _ ek, @update_of_ne _ _ (_) _ _ ek]; exact (r σ).machines k hk
  · exact plain none u rfl fun σ => by rw [Model.answer, if_neg fun c => c.1]; rfl
  · exact ho.elim
  · by_cases h : ∀ i ∈ c, u.1.Corrupt i
    · refine plain (some none) u (congrArg (fun a => Prog.ret (a, u)) (if_pos h)) fun σ => (if_pos h).trans ?_
      rcases c with _ | c
      · rfl
      · simp only [St.cfg, Prep.answer, Prep.may, h c rfl, not_true, false_and, and_false, if_false, Option.bind_fun_none]; rfl
    · exact plain none u (congrArg (fun a => Prog.ret (a, u)) (if_neg h)) fun σ => if_neg h
  · by_cases h : ∀ i ∈ c, u.1.Corrupt i
    · refine plain (some (Act.idle (τ := τ') y)) u (congrArg (fun a => Prog.ret (a, u)) (if_pos h)) fun σ => (if_pos h).trans ?_
      rcases c with _ | c
      · rfl
      · simp only [St.cfg]; erw [if_pos (h c rfl)]; rfl
    · exact plain none u (congrArg (fun a => Prog.ret (a, u)) (if_neg h)) fun σ => if_neg h
  · by_cases h : ∀ i ∈ c, u.1.Corrupt i
    · refine plain _ (u.1, u.2.1, u.2.2.1, (u.2.2.2.look (· ∈ C) y).2) (congrArg Prog.ret (if_pos h)) fun σ => (if_pos h).trans ?_
      simp only [St.cfg, bad]; rfl
    · exact plain none u (congrArg Prog.ret (if_neg h)) fun σ => if_neg h
theorem recount {g g' h h' : Cfg Q} (r : Rel C live g g') (n) (e : h = { g with shared := (({ g.prep with count := n }, 0), g.shared.2) })
    (e' : h' = { g' with shared := (({ g'.prep with count := n }, 0), g'.shared.2) }) : Rel C live h h' := by
  subst e e'
  have s := r.shared
  exact ⟨r.log, r.corrupt, ⟨rfl, rfl, s.named, rfl, s.fetched, s.drawn, s.board, s.quiet⟩,
    fun i hi => let m := (r.machines i hi).1; ⟨⟨m.eq, m.fresh, m.stored, fun k y e => by have := m.runs k y e; cases y <;> exact this⟩, (r.machines i hi).2⟩, r.dead⟩
theorem Tied.enter (r : Tied C live u g') {sid t} (N L F) (h : Takes G Q C g'.prep sid t) (hd : u.2.2.1.1.drawn sid = none)
    {f'} (hF : ∀ s, kept C t L (F s) = f') : Tied C (update live sid L) (u.on (setAhead (named G Q C sid t N u.2.2.1) sid F))
      { g' with shared := (({ name G Q C g'.prep sid t with drawn := update g'.prep.drawn sid (some f') }, 0), g'.shared.2) } := fun σ => by
  have s := (r σ).shared
  have cnt : u.2.2.1.1.count = g'.prep.count := s.count
  have ok := h.2
  unfold name Prep.nameUpTo at ok
  dsimp only at ok
  split_ifs at ok with c
  swap
  · rw [h.1] at ok; cases ok
  have hb : u.2.2.1.1.named sid = none := Option.map_eq_none_iff.1 ((s.named sid).trans (congrArg (Option.map _) h.1))
  have r₀ := recount (r σ) (0, g'.prep.count.2) rfl rfl
  have le : ((0, g'.prep.count.2) : ℕ × ℕ × ℕ) + (match t with | .keygen _ => (1, 0, 0) | .reshare .. => (0, 1, 0) | .batch .. => (0, 0, 1)) ≤
      (1, Q.resharings, Q.batches) := ⟨by cases t <;> simp, by have := c.2.2.2; cases t <;> exact this⟩
  have tk : Joined.Takes Q C { g'.prep with count := (0, g'.prep.count.2) } sid t :=
    ⟨h.1, by unfold Prep.name; dsimp only; rw [if_pos ⟨h.1, c.2.1, by cases t <;> exact le⟩]; simp⟩
  obtain ⟨n, e2⟩ : ∃ n, ∀ (b : Prep) N, b.named sid = none → b.count = g'.prep.count →
      b.nameUpTo G Q (· ∈ C) sid t N = { b with named := update b.named sid (t, N), count := n } :=
    ⟨_, fun b N h1 h2 => by unfold Prep.nameUpTo; dsimp only; rw [h2, if_pos ⟨h1, c.2⟩]⟩
  obtain ⟨n₀, e3⟩ : ∃ n, ∀ (b : Prep) N, b.named sid = none → Prep.name { b with count := (0, g'.prep.count.2) } Q (· ∈ C) sid t N =
      { b with named := update b.named sid (t, N), count := n } :=
    ⟨_, fun b N h1 => by unfold Prep.name; dsimp only; rw [if_pos ⟨h1, c.2.1, by cases t <;> exact le⟩]⟩
  refine recount (r₀.enter sid t N L (F (σ sid)) tk) n ?_ ?_
  · have := e3 (view σ u.2.2).1.1 N hb
    simp only [St.cfg, St.on, setAhead, named, Cfg.enter, Cfg.prep, Cfg.key, e2 _ N hb cnt] at this ⊢
    rw [this]
    refine congrArg (fun x => (⟨u.1, u.2.1, ((Prep.mk _ n x _, 0), u.2.2.2)⟩ : Cfg Q)) (funext fun j => ?_)
    by_cases e : j = sid <;> simp [view, e, hd]
  · have := e3 g'.prep ⟨0, 0, 0, 0, 0, 0, 0⟩ h.1
    simp only [Cfg.enter, Cfg.prep, Cfg.key, name, hF] at this ⊢
    rw [this, e2 g'.shared.1.1 _ h.1 rfl]
end MoulinUnaided.Requests.Many
