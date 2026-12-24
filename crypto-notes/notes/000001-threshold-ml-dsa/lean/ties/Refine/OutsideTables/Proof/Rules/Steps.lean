import Refine.OutsideTables.Proof.Rules.Inv
/-! # The steps on an open list keep what the events say -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
variable {p : Profile} {m m' : Memory} {seen : List Bytes} {log : List Event}

/-- The position y follows the position x. -/
def Follows (x y : Place) : Prop := y.attempt = x.attempt ∧ y.kit = x.kit ∧ (x.step ≠ .Listed → y.step ≠ .Listed) ∧
  (x.step = .Answered → y.step = .Answered ∧ y.pick = x.pick)
theorem Follows.refl (x) : Follows x x := ⟨rfl, rfl, id, fun h => ⟨h, rfl⟩⟩
theorem nodup_add {α : Type} {l : List α} {a : α} (h : l.Nodup) (n : a ∉ l) : (l ++ [a]).Nodup := List.nodup_append_comm.1 (List.nodup_cons.2 ⟨n, h⟩)
theorem mem_kits {k} (h : k ∈ kitsIn log) : ∃ n i, .masked n i k ∈ log := by
  obtain ⟨e, he, c⟩ := List.mem_filterMap.1 h
  cases e <;> cases c; exact ⟨_, _, he⟩
theorem mem_attempts {a} (h : a ∈ attemptsIn log) : ∃ n i, .answered n i a ∈ log := by
  obtain ⟨e, he, c⟩ := List.mem_filterMap.1 h
  cases e <;> cases c; exact ⟨_, _, he⟩

theorem Inv.put (I : Inv p m seen log) {l o o'} (el : m.lists[l]? = some o) {ev : Event}
    (keeps : o'.coin = o.coin ∧ o'.items = o.items ∧ o'.S = o.S ∧ o'.mu = o.mu ∧ (Good p o → Good p o'))
    (nl : ∀ n S μ t, ev ≠ .listed n S μ t) (cn : ∀ n ∈ coinOf ev, n = o.coin) (next : ∀ y ∈ o'.places, ∃ x ∈ o.places, Follows x y)
    (told : Told (log ++ [ev]) o') (due : Due log ev)
    (km : ∀ n i k, ev = .masked n i k → ∃ x ∈ o.places, x.kit = k ∧ x.step = .Listed ∧ ∀ y ∈ o'.places, y.kit = k → y.step ≠ .Listed)
    (am : ∀ n i a, ev = .answered n i a → ∃ x ∈ o.places, x.attempt = a ∧ x.step ≠ .Answered ∧ ∀ y ∈ o'.places, y.attempt = a → y.step = .Answered)
    (rm : ∀ a c, ev = .responded a c → c ≠ none ∧ ∃ x ∈ o.places, x.attempt = a ∧ x.pick = c ∧ ∀ y ∈ o'.places, y.attempt = a → y.pick = c) :
    Inv p { m with lists := m.lists.set l o' } seen (log ++ [ev]) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := keeps
  have ho := List.mem_of_getElem? el
  have g := I.fit.lists o ho
  have up {e} (q : e ∈ log) : e ∈ log ++ [ev] := List.mem_append_left _ q
  have each {P : Opened → Prop} (a : ∀ y ∈ m.lists.eraseIdx l, P y) (b : P o') : ∀ y ∈ m.lists.set l o', P y :=
    fun y hy => (mem_set hy).elim (· ▸ b) (a y)
  have sub {y} (h : y ∈ m.lists.eraseIdx l) : y ∈ m.lists := List.mem_of_mem_eraseIdx h
  have far {y x} (h : y ∈ m.lists.eraseIdx l) (a : x ∈ y.items) (b : x ∈ o.items) : False := Sign.apart I.fit.items.1 el h a b
  have cases {e} (q : e ∈ log ++ [ev]) : e ∈ log ∨ ev = e := (List.mem_append.1 q).imp_right fun c => (List.mem_singleton.1 c).symm
  refine ⟨fit_set I.fit el k2 (k5 g), I.known, ?_, fun n S μ t q => I.listed n S μ t ((cases q).resolve_right (nl _ _ _ _)),
    each (fun y hy => up (I.opens y (sub hy))) (by rw [k1, k2, k3, k4]; exact up (I.opens o ho)), fun e q n hn => ?_, fun n i k q => ?_,
    fun n i a q => ?_, fun a c q => ?_, each (fun y hy => (I.state y (sub hy)).other fun q => I.apart el hy (cn _ q)) told,
    fun e n S μ t r q x hx => ?_, ?_, I.ordered due⟩
  · obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 el
    show ((m.lists.set l o').map _).Nodup
    rw [List.map_set, k1, show m.lists[l].coin = (m.lists.map (·.coin))[l]'(by simpa using hl) by simp, List.set_getElem_self]; exact I.coins
  · rcases cases q with q | rfl
    · exact (I.named e q n hn).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => up
    · exact ⟨_, _, _, cn n hn ▸ up (I.opens o ho)⟩
  · rcases cases q with q | q
    · obtain ⟨a, b, c, d⟩ := I.masked n i k q
      exact ⟨a, b, c, each (fun y hy => d y (sub hy)) fun y hy r => let ⟨x, hx, f⟩ := next y hy; f.2.2.1 (d o ho x hx (f.2.1 ▸ r))⟩
    · obtain ⟨x, hx, rfl, -, d⟩ := km n i k q
      have := I.lent ho (mem_items hx).2
      exact ⟨(g.2.2 x hx).2, this.1, this.2, each (fun y hy z hz r => (far hy (r ▸ (mem_items hz).2) (mem_items hx).2).elim) d⟩
  · rcases cases q with q | q
    · obtain ⟨u, b, c, d⟩ := I.answered n i a q
      exact ⟨u, b, c, each (fun y hy => d y (sub hy)) fun y hy r => let ⟨x, hx, f⟩ := next y hy; (f.2.2.2 (d o ho x hx (f.1 ▸ r))).1⟩
    · obtain ⟨x, hx, rfl, -, d⟩ := am n i a q
      have := I.lent ho (mem_items hx).1
      exact ⟨(g.2.2 x hx).1, this.1, this.2, each (fun y hy z hz r => (far hy (r ▸ (mem_items hz).1) (mem_items hx).1).elim) d⟩
  · rcases cases q with q | q
    · obtain ⟨u, ⟨n, i, v⟩, w, d⟩ := I.responded a c q
      refine ⟨u, ⟨n, i, up v⟩, fun c' r => (cases r).elim (w c') fun r => ?_, each (fun y hy => d y (sub hy)) fun y hy r => ?_⟩
      · obtain ⟨-, x, hx, e1, e2, -⟩ := rm a c' r
        exact (d o ho x hx e1).symm.trans e2
      · obtain ⟨x, hx, f⟩ := next y hy
        exact (f.2.2.2 ((I.answered n i a v).2.2.2 o ho x hx (f.1 ▸ r))).2.trans (d o ho x hx (f.1 ▸ r))
    · obtain ⟨u, x, hx, e1, e2, d⟩ := rm a c q
      subst q
      obtain ⟨n, i, v⟩ := due
      refine ⟨u, ⟨n, i, up v⟩, fun c' r => (cases r).elim (fun r => e2.symm.trans ((I.responded a c' r).2.2.2 o ho x hx e1)) fun r => by cases r; rfl,
        each (fun y hy z hz r => (far hy (r ▸ (mem_items hz).1) (e1 ▸ (mem_items hx).1)).elim) d⟩
  · rcases split_last q with ⟨-, c, -⟩ | ⟨t', c, rfl⟩
    · exact (nl _ _ _ _ c).elim
    · exact (I.again e n S μ t t' c x hx).imp (Exists.imp fun _ => List.mem_append_left _) fun ⟨a, b⟩ =>
        ⟨a, each (fun y hy => b y (sub hy)) fun r => k1.trans (b o ho (k2 ▸ r))⟩
  · obtain ⟨a, b, c⟩ := I.once
    simp only [coinsIn, kitsIn, attemptsIn, List.filterMap_append] at a b c ⊢
    cases ev with
    | listed => exact (nl _ _ _ _ rfl).elim
    | masked n i k =>
      obtain ⟨x, hx, e1, e2, -⟩ := km n i k rfl
      exact ⟨by simpa using a, nodup_add b fun q => let ⟨n, i, r⟩ := mem_kits q; (I.masked n i k r).2.2.2 o ho x hx e1 e2, by simpa using c⟩
    | answered n i k =>
      obtain ⟨x, hx, e1, e2, -⟩ := am n i k rfl
      exact ⟨by simpa using a, by simpa using b, nodup_add c fun q => let ⟨n, i, r⟩ := mem_attempts q; e2 ((I.answered n i k r).2.2.2 o ho x hx e1)⟩
    | _ => exact ⟨by simpa using a, by simpa using b, by simpa using c⟩

/-- The event of a step on position x with number i. -/
def eventAt (o : Opened) (i : ℕ) (x : Place) (b : ℕ) : ℕ → List Event
  | 1 => [.seeded o.coin] | 2 => [.masked o.coin i x.kit] | 3 => [.opened o.coin i] | 4 => [.answered o.coin i x.attempt]
  | 5 => [.responded x.attempt x.pick] | 6 => [.shown o.coin i b] | _ => []
theorem told_put {o : Opened} {i x' ev} (h : Told log o) (s : ev ≠ .seeded o.coin) (one : ∀ j, ev ≠ .shown o.coin j 1)
    (op : ∀ j, ev = .opened o.coin j → j = i) (st : Stands (log ++ [ev]) o.coin i x') : Told (log ++ [ev]) (o.put i x') := by
  refine ⟨h.seeds.trans (by simp [Opened.put, s.symm]), fun j q => (List.mem_append.1 q).elim (h.one j) fun q => one j (List.mem_singleton.1 q).symm,
    fun j y hy => ?_⟩
  by_cases c : i = j
  · subst c
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 hy
    exact (List.getElem_set_self _).symm.trans e ▸ st
  · obtain ⟨a, b, u, d⟩ := h.places j y (by rwa [Option.mem_def, Opened.put, List.getElem?_set_ne c] at hy)
    refine ⟨fun q => (a q).imp fun _ => List.mem_append_left _, ?_, fun q => List.mem_append_left _ (u q), fun z q => List.mem_append_left _ (d z q)⟩
    rw [← b, List.mem_append, List.mem_singleton]
    exact or_iff_left fun q => c (op j q.symm).symm
theorem follows_put {o : Opened} {i x x'} (e : o.places[i]? = some x) (f : Follows x x') : ∀ y ∈ (o.put i x').places, ∃ x ∈ o.places, Follows x y :=
  fun y hy => (List.mem_or_eq_of_mem_set hy).elim (fun q => ⟨y, q, .refl y⟩) fun q => ⟨x, List.mem_of_getElem? e, q ▸ f⟩
theorem alone {o : Opened} (n : o.items.Nodup) {i x x' y} (e : o.places[i]? = some x) (hy : y ∈ (o.put i x').places)
    (c : y.kit = x.kit ∨ y.attempt = x.attempt) : y = x' := (mem_set hy).resolve_right fun q =>
  c.elim (fun c => apart n e q (x := x.kit) (by simp [c]) (by simp)) fun c => apart n e q (x := x.attempt) (by simp [c]) (by simp)
theorem before_at {α : Type} {l : List α} {i x} (e : l[i]? = some x) : ∃ y, l[i - 1]? = some y :=
  ⟨_, List.getElem?_eq_getElem ((Nat.sub_le i 1).trans_lt (List.getElem?_eq_some_iff.1 e).1)⟩

theorem Inv.acts (I : Inv p m seen log) {l o i x b k o'} (el : m.lists[l]? = some o) (ex : o.places[i]? = some x) (a : Acts o i x b k o')
    (c : ¬ (k = 6 ∧ b = 1)) : Inv p { m with lists := m.lists.set l o' } seen (log ++ eventAt o i x b k) := by
  have ho := List.mem_of_getElem? el
  have hx := List.mem_of_getElem? ex
  have t := I.state o ho
  obtain ⟨s1, s2, s3, s4⟩ := t.places i x ex
  have n : o.items.Nodup := (List.nodup_flatMap.1 I.fit.items.1).1 o ho
  have keeps := a.keeps (p := p) ex
  have up {e ev} (q : e ∈ log) : e ∈ log ++ [ev] := List.mem_append_left _ q
  cases a with
  | seeds v _ w =>
    refine I.put el keeps nofun (by simp [coinOf]) (fun y hy => ⟨y, hy, .refl y⟩) ⟨by simp, by simpa using t.one, fun j y hy => ?_⟩
      ⟨⟨_, _, _, I.opens o ho⟩, fun q => t.seeds.2 q w⟩ nofun nofun nofun
    simpa [Stands] using t.places j y hy
  | mask c d u v w =>
    refine I.put el keeps nofun (by simp [coinOf]) (follows_put ex ⟨rfl, rfl, by simp, by simp [v]⟩)
      (told_put t nofun nofun nofun ⟨fun _ => ⟨x.kit, by simp⟩, by simpa [v] using s2, nofun, fun z q => up (s4 z q)⟩)
      ⟨t.seeds.1 u, w.imp_right fun w => let ⟨y, ey⟩ := before_at ex; (t.places _ y ey).1 (w y ey)⟩
      (fun _ _ _ q => by cases q; exact ⟨x, hx, rfl, v, fun y hy r => alone n ex hy (.inl r) ▸ nofun⟩) nofun nofun
  | opens d v =>
    exact I.put el keeps nofun (by simp [coinOf]) (follows_put ex ⟨rfl, rfl, by simp, by simp [v]⟩)
      (told_put t nofun nofun (fun _ q => by cases q; rfl) ⟨fun _ => (s1 (by simp [v])).imp fun _ => up, by simp, nofun, fun z q => up (s4 z q)⟩)
      ⟨s1 (by simp [v]), by simp [s2, v]⟩ nofun nofun nofun
  | answer v w =>
    exact I.put el keeps nofun (by simp [coinOf]) (follows_put ex ⟨rfl, rfl, by simp, by simp⟩)
      (told_put t nofun nofun nofun ⟨fun _ => (s1 (by simp [v])).imp fun _ => up, by simpa [v] using s2, by simp, fun z q => up (s4 z q)⟩)
      ⟨s2.2 (.inl v), w.imp_right fun w => let ⟨y, ey⟩ := before_at ex; (t.places _ y ey).2.2.2 0 (w y ey), t.one⟩ nofun
      (fun _ _ _ q => by cases q; exact ⟨x, hx, rfl, by simp [v], fun y hy r => alone n ex hy (.inr r) ▸ rfl⟩) nofun
  | respond v w =>
    refine I.put el keeps nofun nofun (fun y hy => ⟨y, hy, .refl y⟩) (t.other nofun) ⟨_, _, s3 v⟩ nofun nofun fun _ _ q => ?_
    cases q
    refine ⟨w, x, hx, rfl, rfl, fun y hy r => congrArg _ (alone n ex (x' := x) ?_ (.inr r))⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ex
    rwa [Opened.put, List.set_getElem_self]
  | shows v w u =>
    exact I.put el keeps nofun (by simp [coinOf]) (follows_put ex ⟨rfl, rfl, id, fun q => ⟨q, rfl⟩⟩)
      (told_put t nofun (fun _ q => by cases q; exact c ⟨rfl, rfl⟩) nofun
        ⟨fun q => (s1 q).imp fun _ => up, by simpa using s2, fun q => up (s3 q), by simp⟩) ⟨_, s3 v⟩ nofun nofun nofun
  | close k u =>
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 el
    rw [List.set_getElem_self, show eventAt _ i x b k = [] by unfold eventAt; split <;> first | omega | rfl, List.append_nil]
    exact I

/-- A Show of 1 ends the list and frees what follows. -/
theorem Inv.passed (I : Inv p m seen log) {l o i x} (el : m.lists[l]? = some o) (ex : o.places[i]? = some x) (v : x.step = .Answered) :
    Inv p (Memory.close { m with lists := m.lists.set l (o.put i { x with shown := some 1 }) } l (i + 1)) seen (log ++ [.shown o.coin i 1]) := by
  have ho := List.mem_of_getElem? el
  have g := I.fit.lists o ho
  have fx := g.1.places.2.2 x (List.mem_of_getElem? ex)
  have f := fit_set I.fit el (items_put (x' := { x with shown := some 1 }) ex rfl rfl) (good_put g ex (x' := { x with shown := some 1 }) ⟨fx.small, fx.took, fx.pick⟩ rfl rfl)
  have at' : (m.lists.set l (o.put i { x with shown := some 1 }))[l]? = some _ := List.getElem?_set_self (List.getElem?_eq_some_iff.1 el).1
  have mv := moved_close f at' (i + 1)
  have fc := fit_close f at' (i + 1)
  have ls : (Memory.close { m with lists := m.lists.set l (o.put i { x with shown := some 1 }) } l (i + 1)).lists = m.lists.eraseIdx l :=
    List.eraseIdx_set_eq ..
  generalize Memory.close _ l (i + 1) = m' at mv fc ls
  simp only [Opened.put, List.drop_set_of_lt (Nat.lt_succ_self i)] at mv
  have freed {y} (c : FreeIn m'.stock y) : FreeIn m.stock y ∨ ∃ z ∈ o.places, Frees z y :=
    (mv.free c).imp_right fun ⟨z, hz, q⟩ => ⟨z, List.mem_of_mem_drop hz, q⟩
  have sub {y} (h : y ∈ m'.lists) : y ∈ m.lists := List.mem_of_mem_eraseIdx (ls ▸ h)
  have up {e} (q : e ∈ log) : e ∈ log ++ [.shown o.coin i 1] := List.mem_append_left _ q
  have old {e} (q : ∀ n i b, e ≠ .shown n i b) (r : e ∈ log ++ [.shown o.coin i 1]) : e ∈ log := by simpa [q] using r
  refine ⟨fc, fun y hy => ?_, ls ▸ I.coins.sublist ((List.eraseIdx_sublist ..).map _), fun n S μ t q => ?_, fun y hy => up (I.opens y (sub hy)),
    fun e q n hn => ?_, fun n j k q => ?_, fun n j a q => ?_, fun a c q => ?_,
    fun y hy => (I.state y (sub hy)).other fun q => I.apart el (ls ▸ hy) (Option.some.inj q).symm, fun e n S μ t r q y hy => ?_,
    by simpa [coinsIn, kitsIn, attemptsIn] using I.once, I.ordered ⟨_, ((I.state o ho).places i x ex).2.2.1 v⟩⟩
  · obtain ⟨z, a, b⟩ := List.mem_map.1 (mv.rids ▸ List.mem_map_of_mem (f := ridOf) hy)
    exact b ▸ I.known z a
  · obtain ⟨a, b, c⟩ := I.listed n S μ t (old (by nofun) q)
    refine ⟨a, fun r => (freed r).elim b fun ⟨z, hz, u⟩ => ?_, c⟩
    have := item_kind g (frees_mem hz u); omega
  · rcases List.mem_append.1 q with q | q
    · exact (I.named e q n hn).imp fun _ => Exists.imp fun _ => Exists.imp fun _ => up
    · cases List.mem_singleton.1 q; cases hn; exact ⟨_, _, _, up (I.opens o ho)⟩
  · obtain ⟨a, b, c, d⟩ := I.masked n j k (old (by nofun) q)
    refine ⟨a, b, fun r => (freed r).elim c fun ⟨z, hz, u⟩ => u.elim (fun u => ?_) fun u => d o ho z hz u.1.symm u.2, fun y hy => d y (sub hy)⟩
    have := (g.2.2 z hz).1; rw [← u.1] at this; omega
  · obtain ⟨u, b, c, d⟩ := I.answered n j a (old (by nofun) q)
    refine ⟨u, b, fun r => (freed r).elim c fun ⟨z, hz, w⟩ => w.elim (fun w => w.2 (d o ho z hz w.1.symm)) fun w => ?_, fun y hy => d y (sub hy)⟩
    have := (g.2.2 z hz).2; rw [← w.1] at this; omega
  · obtain ⟨u, ⟨n, j, w⟩, d, e⟩ := I.responded a c (old (by nofun) q)
    exact ⟨u, ⟨n, j, up w⟩, fun c' r => d c' (old (by nofun) r), fun y hy => e y (sub hy)⟩
  · rcases split_last q with ⟨-, c, -⟩ | ⟨t', c, rfl⟩
    · cases c
    · rcases I.again e n S μ t t' c y hy with ⟨j, a⟩ | ⟨a, b⟩
      · exact .inl ⟨j, List.mem_append_left _ a⟩
      by_cases d : y ∈ o.items
      · exact .inl ⟨i, by simp [b o ho d]⟩
      · exact .inr ⟨fun r => (freed r).elim a fun ⟨z, hz, u⟩ => d (frees_mem hz u), fun z hz => b z (sub hz)⟩

end Refine.OutsideTables.Proof.Sign
