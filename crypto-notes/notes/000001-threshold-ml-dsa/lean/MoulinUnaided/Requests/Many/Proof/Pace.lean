import MoulinUnaided.Requests.Many.Statement
import MoulinUnaided.Refused.Late.Proof
/-! # All attempts of a round under many keys, and the steps outside the requests -/
noncomputable section
namespace MoulinUnaided.Lists.Keys
open Common Common.Threshold Common.Channels Moulin Classical Function Many
open IdealSigner (Oracle)
variable {G : ℕ} {Q : Caps} {bad : ℕ → Prop} {i n k : ℕ} {o : Order} {a : Slot} {Go : Prop} {r r₀ : Config (many G Q)}
variable (G Q) in
def model : Model (many G Q) := capped _ Q
theorem one_step {x} (c : r.log.Corrupt = bad)
    (h : ¬ r.log.Corrupt i ∧ (model G Q).allows r.log i n x ∧ (x.isLeft → ∀ c, ¬ r.log.Started i n c)) :
    (model G Q).answer (.step i n x) r = .draw (.pure ()) fun _ =>
    (fun ρ => (some ρ.1.1, ⟨r.log.add (.step i n x ρ.1.1.1 ρ.1.1.2), update r.state i ρ.1.2, ρ.2⟩)) <$>
      ((r.state i).step i n x).serve (host (all G Q bad) Q bad i) r.shared := many_step c h
theorem one_heads : (model G Q).answer (.ideal none (.inr (.inr .heads))) r =
    pure (some r.shared.2.heads, ⟨r.log, r.state, r.shared.1, { r.shared.2 with heads := [] }⟩) := by
  rw [Model.answer, if_pos nofun]; rfl
theorem serve_pass (y : Move (many G Q)) : (pass y).serve (model G Q).answer r = (model G Q).answer y r := serve_call ..
theorem push_one {x P} (c : r.log.Corrupt = bad) (g : ¬ r.log.Corrupt i ∧ (model G Q).allows r.log i k x ∧ (x.isLeft → ∀ c, ¬ r.log.Started i k c))
    (h : r.shared.2.heads = []) (t : Leaves P (caught ((r.state i).step i k x)) ∧ Twin Mild (fun _ _ => True) NoKey ((r.state i).step i k x) ((r.state i).step i k x)) :
    Sim (fun ρ ρ' => P ρ ∧ ρ'.1.2 = ρ.1.map (Act.head rounds) ∧ ∃ out notes, (∀ y, .key y ∉ notes) ∧ ρ'.2 = ⟨r.log.add (.step i k x out notes),
        update r.state i ρ.2, r.shared.1, { applied bad i ρ.1 r.shared.2 with heads := [] }⟩)
      (caught ((r.state i).step i k x)) ((pushed i k x).serve (model G Q).answer r) := by
  refine (Sim.leaves ?_ t.1).mono fun _ _ t => ⟨t.2, t.1⟩
  rw [caught_eq, pushed, serve_seq, serve_pass, one_step c g]
  refine .sure () ?_
  show Sim _ _ ((_ <$> _) >>= _)
  rw [bind_map_left]
  refine (t.2.serve (Rel := fun l z => z = (r.shared.1, applied bad i l r.shared.2) ∧ z.2.heads = l.map (Act.head rounds)) (fun y l z m e => ?_)
    (s := []) (s' := r.shared) ⟨rfl, h⟩).bind fun ⟨ρ, l⟩ ⟨ρ', z⟩ ⟨⟨e, nk⟩, e', hd⟩ => ?_
  · obtain ⟨rfl, hd⟩ := e
    rcases y with (y | _) | y
    · exact .ask y fun _ => .ret ⟨rfl, trivial, rfl, hd⟩
    · cases m
    · cases y <;> cases m
      all_goals exact .ret ⟨rfl, trivial, by simp only [applied, List.foldl_append]; rfl, by rw [List.map_append, ← hd]; rfl⟩
  · cases (e : ρ = ρ'); cases (e' : z = _)
    rw [serve_seq, serve_pass, one_heads]
    exact .ret ⟨hd, _, _, nk, rfl⟩
structure Pace (bad : ℕ → Prop) (i n : ℕ) (o : Order) (x : Slot → Command τ ⊕ In) (Go : Prop) (r₀ : Config (many G Q)) (A : List Slot)
    (l : List (Slot × Act rounds Val F)) (r : Config (many G Q)) : Prop where
  corrupt : r.log.Corrupt = bad
  started : ∀ j k c, r.log.Started j k c ↔ r₀.log.Started j k c ∨ ∃ a ∈ A, j = i ∧ k = run n a ∧ x a = .inl c
  keys : ∀ j k y, r.log.Noted j k (.key y) ↔ r₀.log.Noted j k (.key y)
  others : ∀ j, j ≠ i → r.state j = r₀.state j
  got : (r.state i).got = (r₀.state i).got
  stored : (r.state i).stored = (r₀.state i).stored
  loaded : (r.state i).loaded = (r₀.state i).loaded
  runs : ∀ k, (∀ a ∈ A, k ≠ run n a) → (r.state i).runs k = (r₀.state i).runs k
  ahead : Go → ∀ a ∈ A, Ahead o a ((r.state i).runs (run n a)) ∧ ((r.state i).runs (run n a) ≠ none → ∃ e ∈ sends l, e.1 = a)
  stop : ¬ Go → l = [] ∧ r.state i = r₀.state i
  spent : ∀ y, y ∈ (r.state i).spent ↔ y ∈ (r₀.state i).spent ∨ ∃ e ∈ sends l, y = (o.sid, e.1)
  prep : r.shared.1 = r₀.shared.1
  heads : r.shared.2.heads = []
  rest : r.shared.2.vowed = r₀.shared.2.vowed ∧ r.shared.2.counted = r₀.shared.2.counted ∧ r.shared.2.used = r₀.shared.2.used ∧
    r.shared.2.offer = r₀.shared.2.offer ∧ r.shared.2.leave = r₀.shared.2.leave
  sent : ∀ p j, r.shared.2.sent p j = r₀.shared.2.sent p j ∨ r₀.shared.2.sent p j = none ∧ j = i ∧ ∃ e ∈ sends l, p = e.2.1.at
  each : ∀ e ∈ sends l, e.1 ∈ A ∧ ∃ b, (r₀.state i).loaded o.sid = some b ∧ e.2.1 = (place o b e.1).1 ∧
    (rounds.Member i (place o b e.1) → r.shared.2.sent (place o b e.1) i = some e.2.2) ∧ (o.view ≠ [] → (r₀.state i).runs (run n e.1) ≠ none)
variable {x : Slot → Command τ ⊕ In} {A : List Slot} {l : List (Slot × Act rounds Val F)}
theorem Pace.start (c : r.log.Corrupt = bad) (h : r.shared.2.heads = []) : Pace bad i n o x Go r [] [] r :=
  ⟨c, by simp, fun _ _ _ => .rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => nofun, fun _ => ⟨rfl, rfl⟩, by simp [sends], rfl, h,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => .inl rfl, nofun⟩
theorem Pace.step (P : Pace bad i n o x Go r₀ A l r) (new : a ∉ A) {ρ : Acts × Machine} (T : Turn Go (run n a) o a (r.state i) ρ) {out notes}
    (nk : ∀ y, .key y ∉ notes) (fresh : ∀ b, (r₀.state i).loaded o.sid = some b → (o.view ≠ [] → (r₀.state i).runs (run n a) ≠ none) →
      r₀.shared.2.sent (place o b a) i = none) :
    Pace bad i n o x Go r₀ (A ++ [a]) (l ++ ρ.1.map (a, ·)) ⟨r.log.add (.step i (run n a) (x a) out notes), update r.state i ρ.2, r.shared.1,
      { applied bad i ρ.1 r.shared.2 with heads := [] }⟩ := by
  have ne (a') (h : a' ∈ A) : run n a' ≠ run n a := fun e => new (Option.some.inj (run_inj e).2 ▸ h)
  have was : (r.state i).runs (run n a) = (r₀.state i).runs (run n a) := P.runs _ fun a' h => (ne a' h).symm
  have base : (∀ e ∈ sends l, e ∈ sends (l ++ ρ.1.map (a, ·))) := fun e h => sends_append .. ▸ List.mem_append_left _ h
  suffices h : let B := applied bad i ρ.1 r.shared.2; let l' := sends (l ++ ρ.1.map (a, ·))
      (Go → ρ.2.runs (run n a) ≠ none → ∃ e ∈ l', e.1 = a) ∧ (∀ y, y ∈ ρ.2.spent ↔ y ∈ (r₀.state i).spent ∨ ∃ e ∈ l', y = (o.sid, e.1)) ∧
      (B.vowed = r₀.shared.2.vowed ∧ B.counted = r₀.shared.2.counted ∧ B.used = r₀.shared.2.used ∧ B.offer = r₀.shared.2.offer ∧
        B.leave = r₀.shared.2.leave) ∧
      (∀ p j, B.sent p j = r₀.shared.2.sent p j ∨ r₀.shared.2.sent p j = none ∧ j = i ∧ ∃ e ∈ l', p = e.2.1.at) ∧
      ∀ e ∈ l', e.1 ∈ A ++ [a] ∧ ∃ b, (r₀.state i).loaded o.sid = some b ∧ e.2.1 = (place o b e.1).1 ∧ (rounds.Member i (place o b e.1) →
        B.sent (place o b e.1) i = some e.2.2) ∧ (o.view ≠ [] → (r₀.state i).runs (run n e.1) ≠ none) from ⟨corrupt_add.trans P.corrupt, fun j k c => by
      simp only [started_add, P.started, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, or_assoc],
    fun j k y => noted_add.trans ((or_iff_left fun e => nk y e.2.2).trans (P.keys j k y)), fun j e => (update_of_ne e ..).trans (P.others j e),
    by simp only [update_self, T.got, P.got], by simp only [update_self, T.stored, P.stored], by simp only [update_self, T.loaded, P.loaded],
    fun k e => by
      simp only [update_self]
      exact (T.runs k (e a (by simp))).trans (P.runs k fun a' h => e a' (List.mem_append_left _ h)),
    fun g a' m => by
      simp only [update_self]
      rcases List.mem_append.1 m with m | m
      · rw [T.runs _ (ne a' m)]; exact (P.ahead g a' m).imp_right fun f e => (f e).imp fun _ f => ⟨base _ f.1, f.2⟩
      · cases List.mem_singleton.1 m; exact ⟨T.go g, h.1 g⟩,
    fun g => by simp only [update_self, T.stop g, P.stop g, List.map_nil, List.append_nil, and_self],
    by simp only [update_self]; exact h.2.1, P.prep, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  dsimp only
  rcases T.acts with ⟨e, sp, dead⟩ | ⟨b, v, pre, ld, e, hp, sp, lv⟩
  · simp only [e, sp, List.map_nil, List.append_nil]
    exact ⟨fun g c => (c (dead g)).elim, P.spent, P.rest, P.sent, fun e h => (P.each e h).imp_left (List.mem_append_left _)⟩
  have ss : sends (l ++ ρ.1.map (a, ·)) = sends l ++ [(a, (place o b a).1, v)] := by
    rw [sends_append, e]; rcases hp with rfl | ⟨q, rfl⟩ <;> rfl
  have ld₀ : (r₀.state i).loaded o.sid = some b := P.loaded ▸ ld
  have free : r.shared.2.sent (place o b a) i = none := (P.sent _ _).elim (·.trans (fresh b ld₀ (was ▸ lv))) fun ⟨_, _, e', m, c⟩ => by
    obtain ⟨m', b', -, c', -⟩ := P.each e' m
    exact (new (place_inj (b' := b') (c.trans (congrArg Place.at c')) ▸ m')).elim
  have bd : (applied bad i ρ.1 r.shared.2).sent = (if rounds.Member i (place o b a) then put r.shared.2.sent (place o b a) i v else r.shared.2.sent) ∧
      let B := applied bad i ρ.1 r.shared.2; B.vowed = r.shared.2.vowed ∧ B.counted = r.shared.2.counted ∧ B.used = r.shared.2.used ∧
        B.offer = r.shared.2.offer ∧ B.leave = r.shared.2.leave := by
    rw [e]; rcases hp with rfl | ⟨q, rfl⟩ <;> exact ⟨by simp [applied, Board.act, free], rfl, rfl, rfl, rfl, rfl⟩
  have keep (p j) (h : ¬ (p = place o b a ∧ j = i)) : (applied bad i ρ.1 r.shared.2).sent p j = r.shared.2.sent p j := by
    rw [bd.1]; split_ifs; exacts [put_eq.trans (if_neg h), rfl]
  rw [ss, sp]
  refine ⟨fun _ _ => ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩, fun y => by simp [P.spent, or_and_right, exists_or, or_comm, or_left_comm],
    ⟨bd.2.1.trans P.rest.1, bd.2.2.1.trans P.rest.2.1, bd.2.2.2.1.trans P.rest.2.2.1, bd.2.2.2.2.1.trans P.rest.2.2.2.1,
      bd.2.2.2.2.2.trans P.rest.2.2.2.2⟩, fun p j => ?_, fun e' m => ?_⟩
  · by_cases c : p = place o b a ∧ j = i
    · obtain ⟨rfl, rfl⟩ := c
      exact .inr ⟨fresh b ld₀ (was ▸ lv), rfl, _, List.mem_append_right _ List.mem_cons_self, rfl⟩
    · exact (keep p j c).symm ▸ (P.sent p j).imp_right fun ⟨s, t, e', m, c⟩ => ⟨s, t, e', List.mem_append_left _ m, c⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨m', b', s, t, u, w⟩ := P.each e' m
      exact ⟨List.mem_append_left _ m', b', s, t, fun c => (keep _ _ fun c => new (place_inj c.1 ▸ m')).trans (u c), w⟩
    · cases List.mem_singleton.1 m
      exact ⟨by simp, b, ld₀, rfl, fun c => by show (applied ..).sent _ _ = _; rw [bd.1, if_pos c, put_eq, if_pos ⟨rfl, rfl⟩], was ▸ lv⟩
/-- The attempts run with their acts caught, or in the game with single attempts. -/
theorem pace (todo : List Slot) (P : Pace bad i n o x Go r₀ A l r) (nd : (A ++ todo).Nodup) (hon : ¬ bad i)
    (cap : (attempts fun c => (∃ a ∈ A ++ todo, x a = .inl c) ∨ ∃ i n, r₀.log.Started i n c).encard ≤ Q.attempts)
    (once : ∀ a ∈ todo, (x a).isLeft → ∀ c, ¬ r₀.log.Started i (run n a) c)
    (fresh : ∀ a ∈ todo, ∀ b, (r₀.state i).loaded o.sid = some b → (o.view ≠ [] → (r₀.state i).runs (run n a) ≠ none) →
      r₀.shared.2.sent (place o b a) i = none)
    (turn : ∀ a ∈ todo, ∀ m : Machine, m.loaded = (r₀.state i).loaded → m.runs (run n a) = (r₀.state i).runs (run n a) →
      ((o.sid, a) ∈ m.spent ↔ (o.sid, a) ∈ (r₀.state i).spent) →
      Leaves (Turn Go (run n a) o a m) (caught (m.step i (run n a) (x a))) ∧ Twin Mild (fun _ _ => True) NoKey (m.step i (run n a) (x a)) (m.step i (run n a) (x a))) :
    Sim (fun ρ ρ' => ρ'.1.1 = ρ.1.map (Prod.map id (Act.head rounds)) ∧ ρ.2 = ρ'.2.state i ∧ Pace bad i n o x Go r₀ (A ++ todo) (l ++ ρ.1) ρ'.2)
      (turns (fun a m => caught (m.step i (run n a) (x a))) todo (r.state i))
      ((turns (fun a _ => (fun r => (r.2, ())) <$> pushed i (run n a) (x a)) todo ()).serve (model G Q).answer r) := by
  induction todo generalizing A l r with
  | nil => exact .ret ⟨rfl, rfl, by simpa using P⟩
  | cons a todo ih =>
    have new : a ∉ A := fun h => (List.disjoint_of_nodup_append nd) h List.mem_cons_self
    have ne (a') (h : a' ∈ A) : run n a ≠ run n a' := fun e => new (Option.some.inj (run_inj e).2 ▸ h)
    rw [turns, turns, serve_seq, Common.serve_map, bind_map_left]
    refine (push_one P.corrupt ⟨P.corrupt ▸ hon, le_trans (Set.encard_le_encard ?_) cap, fun e c s => ?_⟩ P.heads
      (turn a List.mem_cons_self _ P.loaded (P.runs _ ne) ((P.spent _).trans (or_iff_left ?_)))).bind fun ρ ρ' ⟨T, hd, out, notes, nk, e⟩ => ?_
    · rintro _ ⟨h, S, msg, e | ⟨j, k, e⟩⟩
      · exact ⟨h, S, msg, .inl ⟨a, by simp, e⟩⟩
      · exact ⟨h, S, msg, ((P.started ..).1 e).symm.imp (fun ⟨a', m, _, _, e⟩ => ⟨a', List.mem_append_left _ m, e⟩) fun e => ⟨j, k, e⟩⟩
    · exact ((P.started ..).1 s).elim (once a List.mem_cons_self e c) fun ⟨a', m, _, e, _⟩ => ne a' m e
    · rintro ⟨e, m, c⟩; cases (Prod.mk.inj c).2; exact new (P.each e m).1
    have P' := P.step new T (out := out) nk (fresh a List.mem_cons_self)
    rw [← e] at P'
    have := ih P' (by simpa using nd) (by simpa using cap) (fun a h => once a (List.mem_cons_of_mem _ h)) (fun a h => fresh a (List.mem_cons_of_mem _ h))
      fun a h => turn a (List.mem_cons_of_mem _ h)
    rw [show ρ'.2.state i = ρ.2 by rw [e]; exact update_self ..] at this
    rw [serve_seq]
    exact this.bind fun z z' ⟨a₁, a₂, a₃⟩ => .ret ⟨by simp [hd, a₁], a₂, by simpa using a₃⟩
abbrev World' := (Prep × Keys) × Board rounds'
def host' (G : ℕ) (Q : Caps) (bad : ℕ → Prop) (i : ℕ) : (c : PCall') → World' → Ora (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds') c × World')
  | .inl (.inl z), w => (·, w) <$> call z
  | .inl (.inr y), w => (fun r => (r.1, r.2, w.2)) <$> (manyProtocol G Q).ideal bad (some i) y w.1
  | .inr y, w => pure ((w.2.act bad i y).1, w.1, (w.2.act bad i y).2)
theorem lists_link (hon : ¬ bad i) (x s z) :
    ((lists G Q).step i n x () s).serve ((lists G Q).link bad i) z = (step i n s x).serve (host' G Q bad i) z := by
  refine (serve_via ..).trans (congrArg (fun h => Prog.serve h _ _) (funext₂ fun c s => ?_))
  rcases c with (y | y) | y
  · exact (serve_call ..).trans rfl
  · exact (serve_call ..).trans rfl
  · show Prog.ret (if bad i then _ else _) = _
    rw [if_neg hon]; rfl
def Beside (nm : Names) (w₀ : World') (z₀ : World Keys) (w : World') (z : World Keys) : Prop := w.1 = z.1 ∧ z.1.1.named = nm ∧ Wide w.2 z.2 ∧
  Spared w₀.2 w.2 z₀.2 z.2 ∧ w.2.heads = w₀.2.heads ++ z.2.heads.map (widen id)
theorem wide_call {nm w₀ z₀} (c w z) (l : Calm c) (h : Beside nm w₀ z₀ w z) : Sim (fun r r' => r.1 = r'.1 ∧ Told nm i c r.1 ∧ Beside nm w₀ z₀ r.2 r'.2)
    ((wide c).serve (host' G Q bad i) w) (host (all G Q bad) Q bad i c z) := by
  obtain ⟨b, B'⟩ := w; obtain ⟨_, B⟩ := z; obtain ⟨rfl, nm, W, ⟨s', s⟩, hd⟩ := h
  dsimp only at nm W s s' hd
  have more {y} {U' : Board rounds'} {U : Board rounds} (a : U'.heads = B'.heads ++ [widen id y]) (b : U.heads = B.heads ++ [y]) :
      U'.heads = w₀.2.heads ++ U.heads.map (widen id) := by rw [a, b, hd, List.map_append, List.append_assoc]; rfl
  rcases c with (y | y) | y
  · exact .ask y fun _ => .ret ⟨rfl, trivial, rfl, nm, W, ⟨s', s⟩, hd⟩
  · cases y with
    | name => cases l
    | fetch sid t new =>
      obtain ⟨b, k⟩ := b
      show Sim _ (Prog.bind (_ <$> (b.may bad i sid t new).elim _ _) _) (_ <$> (b.may bad i sid t new).elim _ _)
      cases e : b.may bad i sid t new with
      | none => exact .ret ⟨rfl, nofun, rfl, nm, W, ⟨s', s⟩, hd⟩
      | some N =>
        have told {f} : Told b.named i (.inl (.inr (.fetch sid t new))) (some f) := fun _ => ⟨⟨N, (may_some e).1⟩, (may_some e).2⟩
        simp only [Option.elim]
        cases b.drawn sid
        exacts [.draw _ fun _ => .draw _ fun _ => .ret ⟨rfl, nm ▸ told, rfl, nm, W, ⟨s', s⟩, hd⟩, .ret ⟨rfl, nm ▸ told, rfl, nm, W, ⟨s', s⟩, hd⟩]
  cases y with
  | send a x =>
    have l : a.1.attempt = none := l
    have e : B'.sent (Sum.inl a.1, a.2) i = none ↔ B.sent a i = none := by rw [W.sent, if_pos l, Option.map_eq_none_iff]
    refine .ret ⟨rfl, trivial, rfl, nm, ⟨fun p S j => ?_, W.2, W.3, W.4, W.5, W.6⟩, ⟨fun ρ S => ⟨.trans (funext fun j => send_other (bad := bad) fun x => nomatch x.1) (s' ρ S).1,
      (s' ρ S).2⟩, fun p c => .trans (funext fun j => send_other (bad := bad) fun x => c (x.1 ▸ l)) (s p c)⟩, more rfl rfl⟩
    show (B'.act bad i (.send (Sum.inl a.1, a.2) (x, 0))).2.sent _ _ = if _ then ((B.act bad i (.send a x)).2.sent _ _).map _ else _
    by_cases d : (p, S) = a ∧ j = i
    swap; · rw [send_other (b := B) d, send_other (b := B') fun x => d ⟨Prod.ext (Sum.inl.inj (Prod.mk.inj x.1).1) (Prod.mk.inj x.1).2, x.2⟩, W.sent]
    obtain ⟨rfl, rfl⟩ := d
    by_cases c : rounds.Member j (p, S) ∧ B.sent (p, S) j = none
    · rw [send_yes c, send_yes (b := B') (a := (Sum.inl p, S)) (i := j) ⟨c.1, e.2 c.2⟩, put_yes, put_yes, if_pos l]; rfl
    · rw [send_no c, send_no (b := B') (a := (Sum.inl p, S)) (i := j) fun x => c ⟨x.1, e.1 x.2⟩, W.sent]
  | commit a x =>
    refine .ret ⟨rfl, trivial, rfl, nm, ⟨W.1, fun p S => ?_, W.3, ?_, W.5, W.6⟩, ⟨s', s⟩, more rfl rfl⟩
    · show (B'.act bad i (.commit (Sum.inl a.1, a.2) x)).2.vowed _ = (B.act bad i (.commit a x)).2.vowed _
      by_cases c : rounds.Member i a ∧ ¬ B.used i (rounds.ctx a.1)
      · rw [commit_yes c, commit_yes (W.used ▸ c), put_wide W.vowed]
      · rw [commit_no c, commit_no (W.used ▸ c), W.vowed]
    · show (fun j c => B'.used j c ∨ (rounds.Member i a ∧ ¬ B'.used i (rounds.ctx a.1)) ∧ _) = _
      rw [W.used]; rfl
  | release a =>
    refine .ret ?_
    have o {σ} : B.offer i = some (a, σ) ↔ B'.offer i = some ((Sum.inl a.1, a.2), σ) := by
      simp only [W.offer, Option.bind_eq_some_iff, Option.map_eq_some_iff, narrow_eq]
      exact ⟨by rintro ⟨⟨_, _⟩, h, _, rfl, ⟨⟩⟩; exact h, fun h => ⟨_, h, a, rfl, rfl⟩⟩
    show (B'.act bad i (.release (Sum.inl a.1, a.2))).1 = (B.act bad i (.release a)).1 ∧ _ ∧
      Beside _ _ _ (b, (B'.act bad i (.release (Sum.inl a.1, a.2))).2) (b, (B.act bad i (.release a)).2)
    by_cases c : ∃ σ, B.offer i = some (a, σ) ∧ (B.vowed a i).isSome ∧ B.counted a i = none
    · obtain ⟨σ, c, d⟩ := c
      rw [release_yes c d, release_yes (o.1 c) (by rwa [W.vowed, W.counted])]
      exact ⟨rfl, trivial, rfl, nm, ⟨W.1, W.2, put_wide W.counted _ _, W.4, W.5, W.6⟩,
        ⟨fun ρ S => ⟨(s' ρ S).1, .trans (funext fun j => put_no fun x => nomatch x.1) (s' ρ S).2⟩, s⟩, more rfl rfl⟩
    · rw [release_no c, release_no fun ⟨σ, x, y⟩ => c ⟨σ, o.2 x, by rwa [W.vowed, W.counted] at y⟩]
      exact ⟨rfl, trivial, rfl, nm, W, ⟨s', s⟩, hd⟩
  | passes a =>
    refine .ret ?_
    have e : B'.leave i = some (Sum.inl a.1, a.2) ∧ B'.Passes bad (Sum.inl a.1, a.2) ↔ B.leave i = some a ∧ B.Passes bad a :=
      and_congr (by simp [W.leave, Option.bind_eq_some_iff, narrow_eq]) (by simp only [Board.Passes, W.check, W.counted])
    show (B'.act bad i (.passes (Sum.inl a.1, a.2))).1 = (B.act bad i (.passes a)).1 ∧ _ ∧
      Beside _ _ _ (b, (B'.act bad i (.passes (Sum.inl a.1, a.2))).2) (b, (B.act bad i (.passes a)).2)
    by_cases c : B.leave i = some a ∧ B.Passes bad a
    · rw [passes_yes c, passes_yes (e.2 c)]; exact ⟨rfl, trivial, rfl, nm, ⟨W.1, W.2, W.3, W.4, W.5, W.6⟩, ⟨s', s⟩, more rfl rfl⟩
    · rw [passes_no c, passes_no (e.not.2 c)]; exact ⟨rfl, trivial, rfl, nm, W, ⟨s', s⟩, hd⟩
  | follow => exact .ret ⟨rfl, trivial, rfl, nm, ⟨W.1, W.2, W.3, W.4, W.5, W.6⟩, ⟨s', s⟩, more rfl rfl⟩
end MoulinUnaided.Lists.Keys
