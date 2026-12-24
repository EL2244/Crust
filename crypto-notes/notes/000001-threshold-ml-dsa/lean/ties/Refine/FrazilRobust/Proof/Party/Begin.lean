import Refine.FrazilRobust.Proof.Party.Ends
/-! # The view and the marks of a List that begins -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.stock (Held Ready Mark)
variable {M N : Memory}

/-! ## The view -/
/-- A view with signers S on sources from the memory, after n positions. -/
structure Viewed (M : Memory) (S : ℕ) (c : ℕ) (n : ℕ) (y : Tale) : Prop where
  same : y.signers = S ∧ y.steps = [] ∧ y.hashes = [] ∧ y.numbers = [] ∧ y.coin.2 = c ∧ y.seats.length = n
  sources : y.sources.length ≤ 1 + 2 * n ∧ ∀ s ∈ y.sources, ∃ h ∈ M.shelf, h.source = s
  coin : y.Has 2 y.coin
  seats : ∀ s ∈ y.seats, y.Has 0 s.attempt ∧ y.Has 1 s.kit ∧ Bounded 256 (2 ^ 17) s.shown ∧ s.told.1 < 2 ^ 22
theorem enter_facts {g} (f : FitShelf g M.shelf) {y : Tale} (hy : ∀ s ∈ y.sources, ∃ h ∈ M.shelf, h.source = s) {h} (hm : h ∈ M.shelf) :
    (y.enter h.source).2.sources[(y.enter h.source).1]? = some h.source ∧ ∃ l, l.length ≤ 1 ∧ (∀ s ∈ l, s = h.source) ∧
      (y.enter h.source).2 = { y with sources := y.sources ++ l } := by
  unfold Tale.enter
  dsimp only
  split <;> rename_i c
  · refine ⟨?_, [], by simp, nofun, by simp⟩
    obtain ⟨z, hz, e⟩ := hy _ (List.getElem_mem c)
    have := List.findIdx_getElem (w := c)
    rw [List.getElem?_eq_getElem c, ← e, f.2.2.2 z hz h hm (by rw [e]; simpa using this)]
  · exact ⟨by simp [Nat.le_antisymm List.findIdx_le_length (not_lt.1 c)], [_], le_rfl, by simp, rfl⟩
theorem has_append {y : Tale} {k x} (h : y.Has k x) {y' : Tale} {l} (e : y'.sources = y.sources ++ l) : y'.Has k x :=
  have ⟨s, a, b⟩ := h
  ⟨s, by rw [Option.mem_def, e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a, b⟩
theorem join_lt {α : Type} {l : List (Option α)} {i : ℕ} {a} (e : l[i]?.join = some a) : i < l.length := (Frazil.Proof.Lists.join_some e).1
theorem viewed_next {g} (f : FitShelf g M.shelf) {S c n y d} (h : Viewed M S c n y) {x : Ident × Ident} (ha : (M.shelf.attemptMark x.1).isSome)
    (hk : (M.shelf.kitMark x.2).isSome) : Viewed M S c (n + 1) (M.entered (y, d) x).1 := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ ha)
  obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ hk)
  rw [Memory.entered, ea, ek]
  obtain ⟨u, eu, ea⟩ := Option.bind_eq_some_iff.1 ea
  obtain ⟨a, ja, rfl⟩ := Option.map_eq_some_iff.1 ea
  obtain ⟨v, ev, ek⟩ := Option.bind_eq_some_iff.1 ek
  obtain ⟨k, jk, rfl⟩ := Option.map_eq_some_iff.1 ek
  have hu := (held_some eu).1
  have hv := (held_some ev).1
  have fa := (f.2.1 u hu).attempts.2 a (Frazil.Proof.Lists.join_some ja).2
  have fk := (f.2.1 v hv).kits.2 k (Frazil.Proof.Lists.join_some jk).2
  obtain ⟨a1, l1, a2, a3, a4⟩ := enter_facts f h.sources.2 hu
  have s1 : ∀ s ∈ (y.enter u.source).2.sources, ∃ h ∈ M.shelf, h.source = s := fun s hs =>
    (List.mem_append.1 (a4 ▸ hs :)).elim (h.sources.2 s) fun q => ⟨u, hu, (a3 s q).symm⟩
  obtain ⟨b1, l2, b2, b3, b4⟩ := enter_facts f s1 hv
  dsimp only
  generalize y.enter u.source = p at *
  generalize p.2.enter v.source = r at *
  have e1 : p.2.sources = y.sources ++ l1 := by rw [a4]
  have e2 : r.2.sources = p.2.sources ++ l2 := by rw [b4]
  have e3 : r.2.sources = y.sources ++ (l1 ++ l2) := by rw [e2, e1, List.append_assoc]
  have := h.sources.1
  refine ⟨by rw [b4, a4]; simpa using h.same, ⟨by simp [e3]; omega, fun s hs => (List.mem_append.1 (e2 ▸ hs :)).elim (s1 s) fun q => ⟨v, hv, (b3 s q).symm⟩⟩,
    by rw [show r.2.coin = y.coin by rw [b4, a4]]; exact has_append h.coin e3, fun s hs => ?_⟩
  rcases List.mem_append.1 hs with q | q
  · have := h.seats s (by rwa [b4, a4] at q)
    exact ⟨has_append this.1 e3, has_append this.2.1 e3, this.2.2⟩
  · cases List.mem_singleton.1 q
    exact ⟨has_append (y := p.2) ⟨_, a1, (f.2.1 u hu).attempts.1 ▸ join_lt ja⟩ e2, ⟨_, b1, (join_lt jk).trans_le (f.2.1 v hv).kits.1⟩,
      ⟨(nats_length _).trans fa.data.2.2.1, fun z hz => have ⟨w, hw, e⟩ := List.mem_map.1 hz; e ▸ fa.data.2.2.2 w hw⟩, fk.2.2⟩
theorem viewed_all {g} (f : FitShelf g M.shelf) {S c} (L : List (Ident × Ident)) (hL : ∀ x ∈ L, (M.shelf.attemptMark x.1).isSome ∧ (M.shelf.kitMark x.2).isSome)
    {n y} (h : Viewed M S c n y.1) : Viewed M S c (n + L.length) (L.foldl M.entered y).1 := by
  induction L generalizing n y with
  | nil => exact h
  | cons x L ih =>
    have := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)) (viewed_next f (d := y.2) h (hL x (by simp)).1 (hL x (by simp)).2)
    rwa [Nat.add_right_comm, Nat.add_assoc] at this
theorem public_of {g} (f : FitShelf g M.shelf) {S i d} {coin : Ident} {positions : List (Ident × Ident)} (hS : S < 2 ^ 32 ∧ card S = g.profile.t.val)
    (hi : M.shelf.batch coin.1 = some i) (hc : M.shelf.FreeCoin coin) (hp : positions.length ≤ 16)
    (free : ∀ x ∈ positions, M.shelf.attemptMark x.1 = some .Free ∧ M.shelf.kitMark x.2 = some .Free) :
    let first := M.shelf[i]?.elim (0, Tale.empty S) fun x => (Tale.empty S).enter x.source
    let y := positions.foldl M.entered ({ first.2 with coin := (first.1, coin.2) }, [])
    (∀ s ∈ y.1.sources, S &&& crew s = S) → ({ y.1 with first := d } : Tale).Public g 0 ∧ y.1.steps = [] ∧ y.1.signers = S ∧
      y.1.coin.2 = coin.2 ∧ y.1.seats.length = positions.length := by
  intro first y among
  obtain ⟨h, e, q⟩ := batch_some hi
  obtain ⟨h', q', c⟩ := hc
  cases q.symm.trans q'
  have hm := (held_some q).1
  have v : Viewed M S coin.2 (0 + positions.length) y.1 := viewed_all f positions (fun x hx => by simp [free x hx]) <| by
    simp only [first, e, Option.elim_some, Tale.enter, Tale.empty]
    exact ⟨by simp, ⟨by simp, by simpa using ⟨h, hm, rfl⟩⟩, ⟨h.source, by simp, (f.2.1 h hm).coins ▸ (List.getElem?_eq_some_iff.1 c).1⟩, by simp⟩
  clear_value y
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2⟩, c1, c2⟩ := v
  obtain ⟨m0, r0⟩ := Lists.counts_nil (y := { y.1 with first := d }) a2
  refine ⟨⟨⟨⟨⟨a1 ▸ hS.2, a1 ▸ hS.1, fun s hs => ⟨?_, a1 ▸ among s hs⟩⟩, by dsimp only; omega, by simp [Tale.InTurn, a2], by omega, le_rfl.trans (Nat.zero_le _), c1⟩,
    ⟨by omega, fun s hs => ⟨(c2 s hs).1, (c2 s hs).2.1⟩⟩, ⟨by rw [m0]; simp [a3], by simp [a3]⟩, by rw [r0]; simp [Bounded, a4]⟩, by omega, fun s hs => (c2 s hs).2.2⟩,
    a2, a1, a5, by omega⟩
  obtain ⟨z, hz, rfl⟩ := b2 s hs
  exact (f.2.1 z hz).source
theorem starts_facts {aes h y μ coin positions born x} (e : starts aes h y μ coin positions born = some x) :
    (x.1.coin, x.1.positions, x.1.held, x.1.picks, x.1.tale, x.1.mu, x.1.bodies) = (coin, positions, false, [], y, μ, []) ∧
    (y.Public h.share.group 0 → y.steps = [] → y.signers.testBit h.keys.me.val → y.coin.2 = coin.2 → y.seats.length = positions.length →
      positions.length ≤ 16 → FitList h.share.group h.keys.me.val x.1) := by
  obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 e
  refine ⟨rfl, fun hy h0 hj hc hp h16 => ?_⟩
  obtain ⟨l1, l2⟩ := Lists.padded_length ez (by simp [OverP])
  obtain ⟨m0, r0⟩ := Lists.counts_nil h0
  have card : (rising y.signers).length = h.share.group.profile.t.val := hy.signers.1
  refine ⟨⟨hy, hj, hc, fun q => absurd h0 q⟩, ⟨hp, h16⟩, fun _ => ?_, by simp [Opened.show', r0], ?_, nofun⟩
  · simp [Opened.show', Bounded, m0, card, List.length_flatMap]; omega
  · simp [Opened.show', Lists.sheaves_eq, h0, List.range_succ, countsOf, OverP, l1, l2]

/-! ## The names and the marks -/
theorem itemsIn_facts {b names} (e : M.itemsIn b = .ok names) : names.length / 2 ≤ 16 ∧ names.length % 2 = 1 ∧ ∀ x ∈ names, x.1.length = 64 := by
  unfold Memory.itemsIn need at e
  dsimp only at e
  split at e
  swap; · cases e
  rename_i c
  suffices h : ∀ (L : List ℕ) (f : ℕ → Bytes) t names, L.mapM (fun i => M.itemIn t (f i)) = .ok names → names.length = L.length ∧ ∀ x ∈ names, x.1.length = 64 by
    obtain ⟨a, q⟩ := h _ _ _ _ e
    rw [List.length_range] at a
    exact ⟨by omega, by omega, q⟩
  intro L f t
  induction L with
  | nil => intro _ e; cases e; exact ⟨rfl, nofun⟩
  | cons a L ih =>
    intro names e
    rw [List.mapM_cons] at e
    cases e1 : M.itemIn t (f a) <;> rw [e1] at e
    · cases e
    cases e2 : L.mapM (fun i => M.itemIn t (f i)) <;> rw [e2] at e <;> cases e
    refine ⟨by simp [(ih _ e2).1], List.forall_mem_cons.2 ⟨?_, (ih _ e2).2⟩⟩
    unfold Memory.itemIn need at e1
    split at e1
    · cases e3 : M.shelf.held _ <;> rw [e3] at e1 <;> cases e1
      simp
    · cases e1
/-- The memory after a List has spent its coin and marked its items. -/
def listedOn (m : Shelf) (i : ℕ) (coin : Ident) (l : List (Ident × Ident)) : Shelf :=
  (l.foldl (fun m a => (m.markAttempt a.1 (some .Listed)).markKit a.2 (some .Listed)) (m.spend i 2 coin.2)).sweep
theorem listed_marks (L : List (Ident × Ident)) (f : Full L) (m : Shelf) {x} (hx : x ∈ L ∧ (m.attemptMark x.1).isSome ∧ (m.kitMark x.2).isSome ∨
    x.1.1.length = 64 ∧ x.2.1.length = 64 ∧ m.attemptMark x.1 = some .Listed ∧ m.kitMark x.2 = some .Listed) :
    let m' := L.foldl (fun m a => (m.markAttempt a.1 (some .Listed)).markKit a.2 (some .Listed)) m
    m'.attemptMark x.1 = some .Listed ∧ m'.kitMark x.2 = some .Listed := by
  induction L generalizing m with
  | nil => exact (hx.resolve_left fun q => nomatch q.1).2.2
  | cons y L ih =>
    refine ih (fun z hz => f z (List.mem_cons_of_mem _ hz)) _ ?_
    obtain ⟨g1, g2⟩ := f y (by simp)
    have fx : x.1.1.length = 64 ∧ x.2.1.length = 64 := hx.elim (f x ·.1) fun q => ⟨q.1, q.2.1⟩
    rw [(markKit_seen g2 fx.1 _).1, (markAttempt_seen g1 fx.1 _).1, (markKit_seen g2 fx.2 _).2.1, (markAttempt_seen g1 fx.2 _).2.1]
    rcases hx with ⟨q, a, k⟩ | ⟨-, -, a, k⟩
    · obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
      obtain ⟨_, k⟩ := Option.isSome_iff_exists.1 k
      rcases List.mem_cons.1 q with rfl | q
      · exact .inr ⟨g1, g2, by simp [a], by simp [k]⟩
      · exact .inl ⟨q, by rw [a]; split <;> rfl, by rw [k]; split <;> rfl⟩
    · exact .inr ⟨fx.1, fx.2, by simp [a], by simp [k]⟩
theorem listedOn_facts {m : Shelf} (u : (names m).Nodup) {i coin l} (hi : m.batch coin.1 = some i) (hc : coin.1.length = 64) (f : Full l)
    (free : ∀ x ∈ l, m.attemptMark x.1 = some .Free ∧ m.kitMark x.2 = some .Free) : let m' := listedOn m i coin l
    Thins m m' ∧ Stays (· ∉ l.map (·.1)) (· ∉ l.map (·.2)) m m' ∧ Fades m m' ∧ ¬ m'.FreeCoin coin ∧
      ∀ x ∈ l, m'.attemptMark x.1 = some .Listed ∧ m'.kitMark x.2 = some .Listed := by
  obtain ⟨a1, a2, a3⟩ := fades_spend u hi 2 coin.2
  have t := thins_spend m i 2 coin.2
  have k (y : Ident) (hy : y.1.length = 64) : ∀ z, m.kitMark y = some z → (m.spend i 2 coin.2).kitMark y = some z := (a2 y hy).2 (by simp [Hits])
  have a (y : Ident) (hy : y.1.length = 64) : (m.spend i 2 coin.2).attemptMark y = m.attemptMark y := by
    simp only [attemptMark_eq, Shelf.spend]
    rw [held_modify (by intro; rfl)]
    split <;> cases m.held y.1 <;> rfl
  obtain ⟨b1, b2, b3⟩ := marks_fold id (fun _ => some .Listed) (fun _ _ => some .Listed) (by simp) l (by simpa using f) (m.spend i 2 coin.2)
    fun x hx => by simp [a _ (f x hx).1, (free x hx).1]
  simp only [List.map_id, id] at b1 b2 b3
  have u' := (t.trans b1).nodup u
  have s := still_sweep u'
  refine ⟨(t.trans b1).trans s.1, ((a2.mono (by simp [Hits]) (by simp [Hits])).trans b2).trans (s.2.2.mono (fun _ _ => trivial) fun _ _ => trivial),
    fun y hy => ?_, fun c => a3 rfl coin rfl ((b3 coin hc).1.1 ((s.2.1 coin hc).1.1 c)), fun x hx => ?_⟩
  · obtain ⟨c1, c2, c3, -⟩ := b3 y hy
    refine ⟨⟨(a1 y hy).1.1 ∘ c1.1 ∘ (s.2.1 y hy).1.1, fun q => .inl ?_, (s.2.1 y hy).1.2.2 ∘ c2 ∘ (a1 y hy).1.2.2⟩, (s.2.1 y hy).2 ∘ c3 ∘ (a1 y hy).2⟩
    refine (s.2.2 y hy).2 trivial _ ((b2 y hy).2 (fun z => ?_) _ (k y hy _ q))
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 z
    cases q.symm.trans (free x hx).2
  · obtain ⟨c1, c2⟩ := listed_marks l f (m.spend i 2 coin.2) (.inl ⟨hx, by simp [a _ (f x hx).1, (free x hx).1], by simp [k _ (f x hx).2 _ (free x hx).2]⟩)
    exact ⟨(s.2.2 _ (f x hx).1).1 trivial c1, (s.2.2 _ (f x hx).2).2 trivial _ c2⟩

variable [X : Ext] {aes : Cipher}
/-- What a List that passes has found and done. -/
def Began (M N : Memory) : Prop := ∃ A i, ∃ o : Opened, M.word = some A ∧ A.key = (M.holder.share.group.kid, M.holder.share.group.tr) ∧ M.lists.length < 64 ∧
  (o.held, o.picks, o.mu, o.bodies, o.tale.steps) = (false, [], bytes A.mu.val, [], []) ∧ o.coin.1.length = 64 ∧ Full o.positions ∧
  M.shelf.batch o.coin.1 = some i ∧ M.shelf.FreeCoin o.coin ∧ (o.positions.map (·.1)).Nodup ∧ (o.positions.map (·.2)).Nodup ∧
  (∀ x ∈ o.positions, M.shelf.attemptMark x.1 = some .Free ∧ M.shelf.kitMark x.2 = some .Free) ∧
  (FitHolder M.holder → FitShelf M.holder.share.group M.shelf → FitList M.holder.share.group M.holder.keys.me.val o) ∧
  N = { M with word := none, begun := M.begun + 1, lists := M.lists ++ [o], shelf := listedOn M.shelf i o.coin o.positions }
theorem begins_ends (b : Bytes) (M : Memory) : Ends (begins aes b) M fun r N => match r with | .ok _ => Began M N | .error _ => N = M := by
  unfold begins
  refine .get (.test (fun _ => rfl) fun _ => .inside (fun _ => rfl) fun A eA => .inside (fun _ => rfl) fun names en => .inside (fun _ => rfl) fun i ei =>
    .test (fun _ => rfl) fun ⟨t1, _, t2, t3, t4, t5⟩ => .inside (fun _ => rfl) fun x ex => .becomes (.pure ?_))
  obtain ⟨w1, w2⟩ := Option.filter_eq_some_iff.1 (orElse_ok (ok_inj eA))
  obtain ⟨s1, s2, s3, s4, s5⟩ := of_decide_eq_true w2
  obtain ⟨n1, n2, n3⟩ := itemsIn_facts (ok_inj en)
  obtain ⟨_, ex, ⟨⟩⟩ := rich_ok ex
  obtain ⟨f1, f2⟩ := starts_facts ex
  simp only [Prod.mk.injEq] at f1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := f1
  have ei := orElse_ok (ok_inj ei)
  have at' {k} (hk : k < names.length) : names[k]!.1.length = 64 := by rw [getElem!_pos names k hk]; exact n3 _ (List.getElem_mem hk)
  have steps : x.1.tale.steps = [] := by
    rw [c5]
    refine List.foldlRecOn (motive := fun y : Tale × List (Bytes × Ident) => y.1.steps = []) _ _ (by cases M.shelf[i]? <;> simp [Tale.enter, Tale.empty]) fun y q a _ => ?_
    unfold Memory.entered
    split
    · simp only [Tale.enter]; split <;> split <;> exact q
    · exact q
  refine ⟨A, i, x.1, w1, s4, s5, by rw [c3, c4, c6, c7, steps], c1 ▸ at' (by omega), c2 ▸ fun y hy => ?_, c1 ▸ ei, c1 ▸ t1, c2 ▸ t2, c2 ▸ t3, c2 ▸ t4,
    fun hh hm => ?_, by rw [c1, c2]; rfl⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    have := List.mem_range.1 hk
    exact ⟨at' (by omega), at' (by omega)⟩
  · have := hh.sizes.n; have := hh.sizes.f
    obtain ⟨p1, p2, p3, p4, p5⟩ := public_of hm ⟨s1.trans_le (Nat.pow_le_pow_right two_pos (by omega)), s2⟩ ei t1 (by simpa using n1) t4 t5
    exact f2 p1 p2 ((congrArg (Nat.testBit · _) p3).trans s3) p4 p5 (by simpa using n1)
omit X in
theorem Began.loose (e : Began M N) (h : Loose M) : Loose N ∧ (AllFit M → AllFit N) := by
  obtain ⟨A, i, o, -, -, l, s, c, f, b, -, n1, n2, free, fit, rfl⟩ := e
  obtain ⟨a1, a2, -, -, a5⟩ := listedOn_facts h.nodup b c f free
  have fo := fit h.holder.1 h.holder.2
  simp only [Prod.mk.injEq] at s
  have new {z} (hz : z ∈ M.lists) (q : ¬ z.held) (x) (hx : x ∈ z.positions) (y) (hy : y ∈ o.positions) : x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
    obtain ⟨u, v⟩ := Owns.listed ((h.lists.2 z hz).2 q).2 hx
    exact ⟨fun e => by simp [e, (free y hy).1] at u, fun e => by simp [e, (free y hy).2] at v⟩
  have := h.shelf a1 fun z hz q => h.owns a2 hz q fun x hx =>
    ⟨fun e => have ⟨y, hy, e⟩ := List.mem_map.1 e; (new hz q x hx y hy).1 e.symm, fun e => have ⟨y, hy, e⟩ := List.mem_map.1 e; (new hz q x hx y hy).2 e.symm⟩
  refine ⟨⟨this.holder, this.work, ⟨by simp; omega, fun z hz => (List.mem_append.1 hz).elim (this.lists.2 z) fun q => ?_⟩,
    List.pairwise_append.2 ⟨h.apart, List.pairwise_singleton .., fun z hz y hy => ?_⟩⟩, fun a z hz => (List.mem_append.1 hz).elim (a z) fun q => List.mem_singleton.1 q ▸ fo⟩
  · cases List.mem_singleton.1 q
    exact ⟨⟨c, f⟩, fun _ => ⟨fo, n1, n2, fun x hx => by simpa [s.2.1] using a5 _ (List.fst_mem_of_mem_zipIdx hx)⟩⟩
  · cases List.mem_singleton.1 hy
    exact (Classical.em z.held).imp id fun q => .inr (new hz q)

end Refine.FrazilRobust.Proof.Fits
