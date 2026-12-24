import Block.Requests.Proof.Tie
/-! # A round of a request keeps the relation -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Block.Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {w : Config (lists Q)} {u : Seen Q} {r r' : Config (scheme Q)} {X : Command τ' ⊕ In ⊕ Reply}
  {o : Order} {x : Slot → Command τ ⊕ In} {Go : Prop} {notes : List (Note τ')} {l : List (Slot × Act rounds Val F)}

/-- The first round of a request, or a later one. -/
def Opens (u : Seen Q) (m : Machine) (i n : ℕ) (X : Command τ' ⊕ In ⊕ Reply) (o : Order) (x : Slot → Command τ ⊕ In) (Go : Prop)
    (notes : List (Note τ')) : Prop :=
  (∃ h S, X = .inl (.sign ⟨h, S, o.msg, .inr (o.sid, o.list)⟩) ∧ x = (fun a => .inl (.sign ⟨hold h, S, o.msg, .attempt o.sid a⟩)) ∧
    notes = [.release []] ∧ o.view = [] ∧ (Go ↔ ∃ b ∈ m.loaded o.sid, b.hold = hold h ∧ b.task.S = S) ∧ ∀ a ∈ o.list, (o.sid, a) ∉ m.spent) ∨
  ∃ y V, X = .inr (.inr y) ∧ x = (fun a => .inr (y.at a)) ∧ notes = [] ∧ o.view = y :: V ∧ u.orders i n = some { o with view := V } ∧
    (Go ↔ Fits o.view ∧ m.loaded o.sid ≠ none)
variable (H : Tie bad w u r) (g : Guard w.log i n X) (O : Opens u (r.state i) i n X o x Go notes)
include H g O
/-- An attempt of this run that was alive belongs to the request, one round earlier. -/
theorem prior {a : Slot} (h : (r.state i).runs (run n a) ≠ none) : a ∈ o.list ∧ (o.sid, a) ∈ (r.state i).spent ∧
    ∃ y V, o.view = y :: V ∧ u.orders i n = some { o with view := V } := by
  obtain ⟨o₀, e, m, -, s⟩ := H.live i n a h
  rcases O with ⟨_, _, rfl, -⟩ | ⟨y, V, -, -, -, v, e', -⟩
  · obtain ⟨_, _, _, _, _, _, st, _⟩ := H.ordered i n o₀ e; exact (g.2.2 rfl _ st).elim
  · cases e.symm.trans e'; exact ⟨m, s, y, V, v, e⟩
omit g in
theorem fresh_place {a} (m : a ∈ o.list) (b) (lv : o.view ≠ [] → (r.state i).runs (run n a) ≠ none) : r.shared.2.sent (place o b a) i = none := by
  by_contra c
  have W := H.wrote i _ a o.msg c rfl
  rcases O with ⟨_, _, -, -, -, -, -, f⟩ | ⟨y, V, -, -, -, v, e, -⟩
  · exact f a m W.1
  · have := W.2 n _ e rfl (lv (v ▸ nofun))
    simp [place, Round.single, Place.at, v] at this
variable (P : Pace bad i n o x Go r o.list l r') {B' : Board rounds'} {U : Board rounds'} {os : ℕ → Option Order} {out : List (Note τ')}
include P
theorem Tie.round (e : (sends l = [] ∧ B' = w.shared.2 ∧ U = u.board ∧ os = u.orders i ∧ out = []) ∨ ∃ p, placeOf o (sends l) = some p ∧
      B' = (((follows l).elim w.shared.2 fun k => (w.shared.2.act bad i (.follow k)).2).act bad i
        (.send p (0, fun a => (((sends l).lookup a).map (·.2)).getD 0))).2 ∧
      U = (((follows l).elim u.board fun k => (u.board.act bad i (.follow k)).2).act bad i (.send p 0)).2 ∧ os = update (u.orders i) n o ∧ out = notes) :
    Tie bad ⟨w.log.add (.step i n X none out), update w.state i (r'.state i, os), w.shared.1, B'⟩
      ⟨u.log.add (.step i n X none out), update u.orders i os, u.spent ∪ {y | ∃ a ∈ sends l, y = (i, o.sid, a.1)}, U⟩ r' := by
  have go (h : sends l ≠ []) : Go := by_contra fun c => h (by rw [(P.stop c).1]; rfl)
  have here (h : sends l ≠ []) : os = update (u.orders i) n o ∧ out = notes := e.elim (fun e => (h e.1).elim) fun ⟨_, e⟩ => e.2.2.2
  have there {k} (h : k ≠ n) : os k = u.orders i k := by rcases e with ⟨-, -, -, rfl, -⟩ | ⟨_, -, -, -, rfl, -⟩; exacts [rfl, update_of_ne h ..]
  have away {j k} (h : ¬ (j = i ∧ k = n)) : update u.orders i os j k = u.orders j k ∧ ∀ a : Slot, (r'.state j).runs (run k a) = (r.state j).runs (run k a) := by
    by_cases c : j = i
    · subst c; rw [update_self]; exact ⟨there fun e => h ⟨rfl, e⟩, fun a => P.runs _ fun _ _ e => h ⟨rfl, (run_inj e).1⟩⟩
    · rw [update_of_ne c, P.others j c]; exact ⟨rfl, fun _ => rfl⟩
  have grow {j y} (h : y ∈ (r.state j).spent) : y ∈ (r'.state j).spent := by
    by_cases c : j = i
    exacts [c ▸ (P.spent y).2 (.inl (c ▸ h)), P.others j c ▸ h]
  have keep {p j} (h : r.shared.2.sent p j ≠ none) : r'.shared.2.sent p j = r.shared.2.sent p j := (P.sent p j).resolve_right fun e => h e.1
  -- an attempt of this run that is alive now
  have now {a : Slot} (h : (r'.state i).runs (run n a) ≠ none) : (sends l = [] ∧ r'.state i = r.state i) ∨ (os n = some o ∧ a ∈ o.list ∧
      Ahead o a ((r'.state i).runs (run n a)) ∧ (o.sid, a) ∈ (r'.state i).spent ∧ (o.view ≠ [] → (r.state i).runs (run n a) ≠ none)) := by
    by_cases c : Go
    swap; · exact .inl ⟨by rw [(P.stop c).1]; rfl, (P.stop c).2⟩
    have m : a ∈ o.list := by_contra fun m => m (prior H g O ((P.runs _ fun a' b e => m (by cases (run_inj e).2; exact b)).symm.trans_ne h)).1
    obtain ⟨z, mz, rfl⟩ := (P.ahead c a m).2 h
    obtain ⟨-, _, -, -, -, lv⟩ := P.each z mz
    exact .inr ⟨by rw [(here (List.ne_nil_of_mem mz)).1]; exact update_self .., m, (P.ahead c _ m).1, (P.spent _).2 (.inr ⟨z, mz, rfl⟩), lv⟩
  have same (h : sends l = []) : os = u.orders i := e.elim (·.2.2.2.1) fun ⟨_, e, _⟩ => by rw [h] at e; cases e
  have alone (j k k' a q q') (b : update u.orders i os j k = some q) (b' : update u.orders i os j k' = some q') (s : q.sid = q'.sid)
      (c : (r'.state j).runs (run k (some a)) ≠ none) (c' : (r'.state j).runs (run k' (some a)) ≠ none) : k = k' := by
    have half {k' q q'} (b : os n = some q) (b' : update u.orders i os i k' = some q') (s : q.sid = q'.sid) (c : (r'.state i).runs (run n (some a)) ≠ none)
        (c' : (r'.state i).runs (run k' (some a)) ≠ none) : n = k' := by
      by_contra ne
      have aw := away (j := i) fun e => ne e.2.symm
      rw [aw.1] at b'; rw [aw.2] at c'
      rcases now c with ⟨z, y⟩ | ⟨z, m, -, -, lv⟩
      · exact ne (H.alone i n k' a q q' (same z ▸ b) b' s (y ▸ c) c')
      cases b.symm.trans z
      rcases id O with ⟨_, _, -, -, -, -, -, f⟩ | ⟨y, V, -, -, -, v, e', -⟩
      · obtain ⟨_, d, -, -, sp⟩ := H.live i k' a c'; cases b'.symm.trans d; exact f a m (s ▸ sp)
      · exact ne (H.alone i n k' a _ q' e' b' s (lv (v ▸ nofun)) c')
    by_cases d : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := d; exact half (by rwa [update_self] at b) b' s c c'
    by_cases d' : j = i ∧ k' = n
    · obtain ⟨rfl, rfl⟩ := d'; exact (half (by rwa [update_self] at b') b s.symm c' c).symm
    exact H.alone j k k' a q q' ((away d).1 ▸ b) ((away d').1 ▸ b') s ((away d).2 a ▸ c) ((away d').2 a ▸ c')
  have took (h : sends l ≠ []) {b} (ld : (r.state i).loaded o.sid = some b) : Took (w.log.add (.step i n X none out)) r.shared.1.1.named i n o b.task := by
    obtain ⟨⟨⟨N, nm⟩, -⟩, S, z, t⟩ := (H.known i).loaded _ _ ld
    rcases id O with ⟨hd, S', rfl, -, rfl, -, G, -⟩ | ⟨y, V, -, -, -, -, e', -⟩
    · obtain ⟨_, ld', a₁, a₂⟩ := G.1 (go h); cases ld.symm.trans ld'
      exact ⟨hd, S', b.old, z, N, started_add.2 (.inr ⟨rfl, rfl, rfl⟩), noted_add.2 (.inr ⟨rfl, rfl, (here h).2 ▸ List.mem_cons_self⟩),
        by rw [← a₁, ← a₂, t]; rfl, nm⟩
    · obtain ⟨t', a⟩ := H.ordered i n _ e'
      obtain ⟨hd, S, old, z, N', a₁, a₂, a₃, a₄⟩ := a.add (i := i) (n := n) (x := X) (y := none) (z := out)
      cases nm.symm.trans a₄; exact ⟨hd, S, old, z, N, a₁, a₂, a₃, nm⟩
  have board : (∀ p S, B'.sent (.inl p, S) = w.shared.2.sent (.inl p, S) ∧ U.sent (.inl p, S) = u.board.sent (.inl p, S)) ∧
      B'.vowed = w.shared.2.vowed ∧ B'.counted = w.shared.2.counted ∧ B'.used = w.shared.2.used ∧ B'.offer = w.shared.2.offer ∧
      B'.leave = w.shared.2.leave ∧ U.counted = u.board.counted ∧ U.heads = B'.heads := by
    rcases e with ⟨-, rfl, rfl, -⟩ | ⟨p, e, rfl, rfl, -⟩
    · exact ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, H.heads⟩
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 e
    cases follows l <;> exact ⟨fun _ _ => ⟨funext fun _ => send_other (bad := bad) fun x => (nomatch x.1),
      funext fun _ => send_other (bad := bad) fun x => (nomatch x.1)⟩, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Board.act, H.heads]⟩
  have cells (ρ S j) : (B'.sent (.inr ρ, S) j = w.shared.2.sent (.inr ρ, S) j ∧ U.sent (.inr ρ, S) j = u.board.sent (.inr ρ, S) j) ∨
      (j = i ∧ placeOf o (sends l) = some (.inr ρ, S) ∧ rounds'.Member i (.inr ρ, S) ∧ U.sent (.inr ρ, S) j = some 0 ∧
        B'.sent (.inr ρ, S) j = some (0, fun a => (((sends l).lookup a).map (·.2)).getD 0)) := by
    rcases e with ⟨-, rfl, rfl, -⟩ | ⟨p, e, rfl, rfl, -⟩
    · exact .inl ⟨rfl, rfl⟩
    by_cases d : (Sum.inr ρ, S) = p ∧ j = i
    swap; · cases follows l <;> exact .inl ⟨send_other (bad := bad) d, send_other (bad := bad) d⟩
    obtain ⟨rfl, rfl⟩ := d
    have c' : u.board.sent (.inr ρ, S) j = none ↔ w.shared.2.sent (.inr ρ, S) j = none := by rw [H.copy, Option.map_eq_none_iff]
    by_cases c : rounds'.Member j (.inr ρ, S) ∧ w.shared.2.sent (.inr ρ, S) j = none
    · cases follows l <;> exact .inr ⟨rfl, e, c.1, (congrFun₂ (send_yes (bad := bad) (by exact ⟨c.1, c'.2 c.2⟩)) _ _).trans put_yes,
        (congrFun₂ (send_yes (bad := bad) (by exact c)) _ _).trans put_yes⟩
    · cases follows l <;> exact .inl ⟨congrFun₂ (send_no (bad := bad) (by exact c)) _ _,
        congrFun₂ (send_no (bad := bad) (by exact fun x => c ⟨x.1, c'.1 x.2⟩)) _ _⟩
  have nokey (y) : Note.key y ∉ out := by
    rcases e with ⟨-, -, -, -, rfl⟩ | ⟨_, -, -, -, -, rfl⟩
    · nofun
    · rcases O with ⟨_, _, -, -, rfl, -⟩ | ⟨_, _, -, -, rfl, -⟩ <;> simp
  have nm : r'.shared.1.1.named = r.shared.1.1.named := by rw [P.prep]
  have offrun (j k) : (r'.state j).runs (run k none) = (r.state j).runs (run k none) := by
    by_cases c : j = i
    exacts [c ▸ P.runs _ fun _ _ e => (nomatch (run_inj e).2), by rw [P.others j c]]
  exact {
    log := by rw [H.log]
    corrupt := corrupt_add.trans H.corrupt
    rcorrupt := P.corrupt
    state := fun j => by by_cases c : j = i <;> simp [c, H.state, P.others]
    orders := fun j => by by_cases c : j = i <;> simp [c, H.orders]
    prep := H.prep.trans P.prep.symm
    wide := ⟨fun p S j => by
        rw [(board.1 p S).1, H.wide.sent]
        split_ifs with c
        · rw [(P.sent (p, S) j).resolve_right fun ⟨_, _, z, m, d⟩ => by
            obtain ⟨-, b, -, d', -⟩ := P.each z m
            rw [d'] at d; cases (Prod.mk.inj d).1; cases c]
        · rfl,
      fun p S => by rw [board.2.1, P.rest.1]; exact H.wide.vowed p S, fun p S => by rw [board.2.2.1, P.rest.2.1]; exact H.wide.counted p S,
      by rw [board.2.2.2.1, P.rest.2.2.1]; exact H.wide.used, fun j => by rw [board.2.2.2.2.1, P.rest.2.2.2.1]; exact H.wide.offer j,
      fun j => by rw [board.2.2.2.2.2.1, P.rest.2.2.2.2]; exact H.wide.leave j⟩
    heads := board.2.2.2.2.2.2.2
    rheads := P.heads
    copy := fun ρ S j => (cells ρ S j).elim (fun a => a.2.trans ((H.copy ρ S j).trans (by rw [← a.1]))) fun a => a.2.2.2.1.trans (by rw [a.2.2.2.2]; rfl)
    blank := fun p S j => (congrFun (board.1 p S).2 j).trans (H.blank p S j)
    uncounted := fun ρ S j => by rw [board.2.2.1, board.2.2.2.2.2.2.1]; exact H.uncounted ρ S j
    spent := fun j sid a => by
      by_cases c : j = i
      · subst c; simp only [P.spent, H.spent, Set.mem_union, Set.mem_setOf_eq, Prod.mk.injEq, true_and]
      · simp [P.others j c, H.spent, c]
    known := fun j => by
      rw [nm]
      by_cases c : j = i
      swap; · rw [P.others j c]; exact H.known j
      subst c
      refine ⟨P.loaded ▸ (H.known j).1, fun k _ _ _ _ _ a => (H.known j).2 k _ _ _ _ _ ((P.runs k ?_).symm.trans a)⟩
      rintro a' m rfl
      rcases now (a.trans_ne nofun) with ⟨-, y⟩ | ⟨-, -, y | ⟨_, y, -⟩, -⟩
      · obtain ⟨_, -, -, y' | ⟨_, y', -⟩, -⟩ := H.live j n a' (y ▸ a.trans_ne nofun) <;> cases (y ▸ a).symm.trans y'
      all_goals cases a.symm.trans y
    off := fun j k => (offrun j k).symm ▸ H.off j k
    live := fun j k a c => by
      by_cases d : j = i ∧ k = n
      · obtain ⟨rfl, rfl⟩ := d
        rcases now c with ⟨z, y⟩ | ⟨z, y⟩
        · simp only [update_self, same z, y] at c ⊢; exact H.live j k a c
        · exact ⟨o, by simp only [update_self]; exact z, y.1, y.2.1, y.2.2.1⟩
      · simp only [(away d).1, (away d).2] at c ⊢; exact (H.live j k a c).imp fun _ y => ⟨y.1, y.2.1, y.2.2.1, grow y.2.2.2⟩
    alone := alone
    wrote := fun j p a msg c d => by
      rcases P.sent p j with z | ⟨-, rfl, z, m, rfl⟩
      · have W := H.wrote j p a msg (z ▸ c) d
        refine ⟨grow W.1, fun k q b s lv => ?_⟩
        by_cases f : j = i ∧ k = n
        swap; · exact W.2 k q ((away f).1 ▸ b) s ((away f).2 a ▸ lv)
        obtain ⟨rfl, rfl⟩ := f
        simp only [update_self] at b
        rcases now lv with ⟨z, y⟩ | ⟨z, m, -, -, y⟩
        · exact W.2 k q (same z ▸ b) s (y ▸ lv)
        cases b.symm.trans z
        rcases id O with ⟨_, _, -, -, -, -, -, f⟩ | ⟨y', V, -, -, -, v, e', -⟩
        · exact (f a m (s ▸ W.1)).elim
        · exact (W.2 k _ e' s (y (v ▸ nofun))).trans (by simp [v])
      · obtain ⟨-, b, -, d', -⟩ := P.each z m
        rw [d'] at d ⊢; cases d
        refine ⟨(P.spent _).2 (.inr ⟨z, m, rfl⟩), fun k q b' s lv => ?_⟩
        by_cases f : k = n
        · subst f; simp only [update_self, (here (List.ne_nil_of_mem m)).1] at b'; cases b'; simp [place, Round.single, Place.at]
        · have aw := away (j := j) fun e => f e.2
          replace b' := aw.1.symm.trans b'; rw [aw.2] at lv
          obtain ⟨_, y, -, -, sp⟩ := H.live j k _ lv; cases b'.symm.trans y
          obtain ⟨m', -, -, -, -, lv'⟩ := P.each z m
          rcases id O with ⟨_, _, -, -, -, -, -, f'⟩ | ⟨y', V, -, -, -, v, e', -⟩
          exacts [(f' _ m' ((show q.sid = o.sid from s) ▸ sp)).elim, (f (H.alone j k n _ _ _ b' e' s lv (lv' (v ▸ nofun)))).elim]
    ordered := fun j k q b => by
      rw [nm]
      by_cases d : (j = i ∧ k = n) ∧ sends l ≠ []
      · obtain ⟨⟨rfl, rfl⟩, d⟩ := d
        simp only [update_self, (here d).1] at b; cases b
        obtain ⟨z, m⟩ := List.exists_mem_of_ne_nil _ d; obtain ⟨-, b, ld, -⟩ := P.each z m
        exact ⟨_, took d ld⟩
      · refine (H.ordered j k q (Eq.trans (Eq.symm ?_) b)).imp fun _ => .add
        by_cases f : j = i ∧ k = n
        · obtain ⟨rfl, rfl⟩ := f; simp only [update_self, same (by_contra fun c => d ⟨⟨rfl, rfl⟩, c⟩)]
        · exact (away f).1
    joint := fun ρ S j y a => by
      rw [nm]
      rcases cells ρ S j with c | ⟨rfl, c, mem, -, v⟩
      · have b := H.joint ρ S j y (c.1 ▸ a)
        exact ⟨b.1, b.2.1.imp fun _ => .add, b.2.2.1, b.2.2.2.1, fun a c => let d := b.2.2.2.2 a c; ⟨d.1, (keep (d.2 ▸ nofun)).trans d.2⟩⟩
      cases v.symm.trans a
      obtain ⟨z, hz, c⟩ := Option.map_eq_some_iff.1 c
      have mz := List.mem_of_mem_head? hz
      obtain ⟨-, b, ld, d, -⟩ := P.each z mz
      rw [d] at c; cases c
      have v : (place o b z.1).1.view.drop o.view.length = [.loaded b.D b.dw] := List.drop_left' (List.length_map _)
      refine ⟨rfl, ⟨n, took (List.ne_nil_of_mem mz) ld⟩, rfl, fun a c => ?_, fun a c => ?_⟩
      · dsimp only; rw [List.lookup_eq_none_iff.2 fun y m => bne_iff_ne.2 fun e => c (List.mem_map.2 ⟨y, m, e.symm⟩)]; rfl
      · obtain ⟨y, my, rfl⟩ := List.mem_map.1 c
        obtain ⟨⟨p, t⟩, f⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨y, my, beq_self_eq_true _⟩)
        obtain ⟨l₁, l₂, f', -⟩ := List.lookup_eq_some_iff.1 f
        obtain ⟨m', b', ld', -, s, -⟩ := P.each (y.1, p, t) (f' ▸ by simp)
        cases ld.symm.trans ld'
        refine ⟨m', ?_⟩
        dsimp only; rw [f]; simp only [Round.single, v]; exact s mem
    started := fun j k c a => by
      rcases (P.started j k c).1 a with a | ⟨a, m, rfl, rfl, f⟩
      · exact (H.started j k c a).imp fun _ => .imp (.imp_right (.imp fun _ => .imp_left fun a => started_add.2 (.inl a)))
          fun ⟨a, h, S, m, s, l, b⟩ => ⟨a, h, S, m, s, l, b.1, b.2.1, b.2.2.1, started_add.2 (.inl b.2.2.2)⟩
      · rcases id O with ⟨hd, S, rfl, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ <;> cases f
        exact ⟨n, .inr ⟨_, hd, S, _, _, _, rfl, m, rfl, started_add.2 (.inr ⟨rfl, rfl, rfl⟩)⟩⟩
    back := fun j k c' c a b => (P.started ..).2 (.inl (H.back j k c' c ((started_add.1 a).resolve_right fun f => by
      rcases id O with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases f.2.2
      cases b) b))
    keys := fun j k y => noted_add.trans ((or_iff_left fun e => nokey y e.2.2).trans ((H.keys j k y).trans (P.keys ..).symm))
    begun := fun j k a => (H.begun j k (a.imp (offrun j k ▸ id) (.imp fun y a => (noted_add.1 a).resolve_right fun e => nokey y e.2.2))).imp
      fun _ => .imp fun _ => .imp_left fun a => started_add.2 (.inl a)
    cap := (H.logged g _ _).1
    once := (H.logged g _ _).2
    signer := fun j k y a => by
      rcases noted_add.1 a with a | ⟨rfl, rfl, f⟩
      · exact (H.signer j k y a).imp fun _ => .imp_left fun a => started_add.2 (.inl a)
      have ne : sends l ≠ [] := fun c => e.elim (fun e => nomatch e.2.2.2.2 ▸ f) fun ⟨_, e, _⟩ => by rw [c] at e; cases e
      obtain ⟨z, m⟩ := List.exists_mem_of_ne_nil _ ne; obtain ⟨-, b, ld, -⟩ := P.each z m
      obtain ⟨_, _, _, _, _, st, -, t, -⟩ := took ne ld
      exact ⟨_, st, by have := ((H.known j).loaded _ _ ld).1.2; rwa [t] at this⟩ }
end Block.Requests
