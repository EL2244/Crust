import Refine.SeedEngineFirm.Proof.Safe.Reach
import Refine.SeedEngineFirm.Proof.Safe.Phases
/-! # What the steps of a party keep and add -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Bridge
open Aeneas Aeneas.Std Rust seed_engine Classical Function _root_.SeedEngine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe Refine.SeedEngineFirm.Proof.Safe
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
variable {P : Plan} {x : Member} {aes : Cipher} {k : keys.Keys}

/-- Q holds of the check ring of the test. -/
def InRing (P : Plan) (t : Test) (Q : ∀ {R T : Type} [CommRing R], Field R T → Prop) : Prop := match t.ring with
  | .K => Q fieldK
  | .F => Q fieldF
  | .L n => Q (fieldL (deg P) n.val)
  | _ => Q fieldP
/-- The coins give the weights of a test, and a coin of a level that is no node. -/
def Weighed (P : Plan) (t : Test) (τ : Tape) : Prop := InRing P t fun C => (Slots.weights C P t τ 0).isSome
def Folded (P : Plan) (t : Test) (τ : Tape) : Prop := InRing P t fun C => ∃ a ∈ C.draw τ 1 0, ¬ Meets C.nodes (a.1.getD 0 0)
/-- Claims lie in the ring of their test. -/
def Typed (t : Test) : Spread → Prop
  | .k _ => t.ring = .K
  | .f _ => t.ring = .F
  | .p _ => t.ring ≠ .K ∧ t.ring ≠ .F ∧ ∀ n, t.ring ≠ .L n
  | .l n _ => ∃ a, t.ring = .L a ∧ a.val = n
def AllTyped (P : Plan) (l : List Work) : Prop := ∀ u ∈ l, Typed (testAt P u.check u.ring) u.claims
theorem first_facts {t m τ σ} (e : Spread.first P t m τ = some σ) : Weighed P t τ ∧ Typed t σ := by
  have key {R T : Type} [CommRing R] {C : Field R T} {f : Slots.Claims R → Spread} (e : (Slots.first C P t m false τ 0).map (f ·.1) = some σ) :
      (Slots.weights C P t τ 0).isSome ∧ ∃ y, σ = f y := by
    obtain ⟨a, e1, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨w, e2, -⟩ := Option.map_eq_some_iff.1 e1
    exact ⟨by rw [e2]; rfl, _, q.symm⟩
  unfold Spread.first at e
  unfold Weighed InRing
  cases r : t.ring <;> rw [r] at e <;> obtain ⟨a, y, rfl⟩ := key e <;> refine ⟨a, ?_⟩ <;> simp [Typed, r]
theorem fold_facts {t m l τ σ σ'} (h : Typed t σ) (e : σ.fold P t m l τ = some (some σ')) : Folded P t τ ∧ Typed t σ' := by
  have key {R T : Type} [CommRing R] {C : Field R T} {σ} {f : Slots.Claims R → Spread} (e : (Slots.fold C P t σ m l τ 0).map (·.1.map f) = some (some σ')) :
      (∃ a ∈ C.draw τ 1 0, ¬ Meets C.nodes (a.1.getD 0 0)) ∧ ∃ y, σ' = f y := by
    obtain ⟨b, e1, q⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨a, e2, q2⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨y, q3, q4⟩ := Option.map_eq_some_iff.1 q
    exact ⟨⟨a, e2, fun n => by rw [← q2, if_pos n] at q3; cases q3⟩, y, q4.symm⟩
  unfold Folded InRing
  rcases σ with _ | _ | _ | ⟨n, _⟩
  · obtain ⟨a, y, rfl⟩ := key (C := fieldK) (f := .k) e; exact ⟨by rw [show t.ring = .K from h]; exact a, h⟩
  · obtain ⟨a, y, rfl⟩ := key (C := fieldF) (f := .f) e; exact ⟨by rw [show t.ring = .F from h]; exact a, h⟩
  · obtain ⟨a, y, rfl⟩ := key (C := fieldP) (f := .p) e
    refine ⟨?_, h⟩
    obtain ⟨h1, h2, h3⟩ := h
    split
    exacts [absurd ‹_› h1, absurd ‹_› h2, absurd ‹_› (h3 _), a]
  · obtain ⟨n, h, rfl⟩ := h
    obtain ⟨a, y, rfl⟩ := key (C := fieldL (deg P) n.val) (f := Spread.l n.val) e
    exact ⟨by rw [h]; exact a, n, h, rfl⟩
/-- A loop that returns keeps an invariant on what is done. -/
theorem ok_loop {α β : Type} (l : List β) (f : α → β → Halts α) (I : List β → α → Prop) (a : α) (h0 : I [] a)
    (hs : ∀ u b v, l = u ++ b :: v → ∀ a c, I u a → f a b = .ok c → I (u ++ [b]) c) {r} (e : l.foldlM f a = .ok r) : I l r :=
  (soft_loop (S := False) l f I a h0 fun u b v e a i => ⟨False.elim, fun c => hs u b v e a c i⟩).2 r e

/-- The tests whose weights come from the last digest have them. -/
def Weighs (x : Member) : Prop := ∀ z, IsRing x.plan z → (testAt x.plan z.1 z.2).weighed.val = x.done →
  Weighed x.plan (testAt x.plan z.1 z.2) (coinsOf x.views[x.done]! z.1 (testAt x.plan z.1 z.2).ring)
theorem weighs_ok {z} (T : AllTyped x.plan x.works) (e : ((List.range (tallies x.plan).length).foldlM (init := x) fun u c =>
    (List.range (ringsOf x.plan c).length).foldlM (init := u) fun v i => v.weigh c i) = .ok z) :
    (∃ l, z = { x with works := l } ∧ AllTyped x.plan l) ∧ Weighs x := by
  let W (c i : ℕ) := (testAt x.plan c i).weighed.val = x.done → Weighed x.plan (testAt x.plan c i) (coinsOf x.views[x.done]! c (testAt x.plan c i).ring)
  have := ok_loop _ _ (fun u (z : Member) => (∃ l, z = { x with works := l } ∧ AllTyped x.plan l) ∧ ∀ c ∈ u, ∀ i < (ringsOf x.plan c).length, W c i) x
    ⟨⟨_, rfl, T⟩, nofun⟩ (fun u c _ _ a b ⟨h, g⟩ e => ?_) e
  · exact ⟨this.1, fun z r => this.2 _ (List.mem_range.2 r.1) _ r.2⟩
  have := ok_loop _ _ (fun w (z : Member) => (∃ l, z = { x with works := l } ∧ AllTyped x.plan l) ∧ ∀ i ∈ w, W c i) a ⟨h, nofun⟩
    (fun w i _ _ a b ⟨⟨l, ea, T⟩, g⟩ e => ?_) e
  · exact ⟨this.1, fun d hd => (List.mem_append.1 hd).elim (g d) fun t i hi => List.mem_singleton.1 t ▸ this.2 i
      (List.mem_range.2 (List.mem_singleton.1 t ▸ hi))⟩
  subst ea
  unfold Member.weigh at e
  dsimp only at e
  split at e
  · obtain ⟨σ, q, e⟩ := draws_bind.1 (need_bind.1 e).2
    obtain rfl := halts_pure.1 e
    exact ⟨⟨_, rfl, fun u hu => (List.mem_append.1 hu).elim (T u) fun t => List.mem_singleton.1 t ▸ (first_facts q).2⟩,
      fun j hj => (List.mem_append.1 hj).elim (g j) fun t => List.mem_singleton.1 t ▸ fun _ => (first_facts q).1⟩
  · rename_i n
    obtain rfl := halts_pure.1 e
    exact ⟨⟨_, rfl, T⟩, fun j hj => (List.mem_append.1 hj).elim (g j) fun t => List.mem_singleton.1 t ▸ fun c => absurd c n⟩
/-- m' holds all points of m, and its public vectors. -/
def More (m m' : Mem) : Prop := (∀ w, (m.points w).There → (m'.points w).There) ∧ m'.publics = m.publics
theorem More.trans {a b c : Mem} (h : More a b) (g : More b c) : More a c := ⟨fun w t => g.1 w (h.1 w t), g.2.trans h.2⟩
theorem handIn_more {m m' u} (e : x.handIn m u = .ok m') : More m m' := by
  unfold Member.handIn at e
  have last {m m' : Mem} {l : List program.firm.Last} {f : Mem → program.firm.Last → Halts Mem} (hf : ∀ m a c, f m a = .ok c → More m c)
      (e : l.foldlM f m = .ok m') : More m m' := ok_loop l f (fun _ c => More m c) m ⟨fun _ => id, rfl⟩ (fun _ _ _ _ _ _ g e => g.trans (hf _ _ _ e)) e
  have one (m : Mem) (a : program.firm.Last) (c) {p : Prop} [Decidable p] {q v} (e : (if p then need q >>= fun _ => pure
      { m with handed := v } else pure m : Halts Mem) = .ok c) : More m c := by
    split at e
    · obtain rfl := halts_pure.1 (need_bind.1 e).2; exact ⟨fun _ => id, rfl⟩
    · obtain rfl := halts_pure.1 e; exact ⟨fun _ => id, rfl⟩
  replace e := (need_bind.1 e).2
  dsimp only at e
  split at e
  · obtain ⟨_, q, e⟩ := halts_bind.1 (need_bind.1 e).2
    cases halts_pure.1 q
    have := last (fun m a c e => one m a c e) e
    exact this
  · obtain ⟨_, q, e⟩ := halts_bind.1 e
    cases halts_pure.1 q
    exact last (fun m a c e => one m a c e) e
theorem prepare_ok (C : Core x.toParty) (A : At x x.done x.done) (T : AllTyped x.plan x.works) {z} (e : x.prepare = .ok (.ok (), z)) :
    ∃ m w o st l, z = { x with mem := m, waiting := w, link := o, stage := st, works := l } ∧ More x.mem m ∧ AllTyped x.plan l ∧ Weighs x := by
  unfold Member.prepare at e
  obtain ⟨⟨r, y⟩, e1, e⟩ := halts_bind.1 e
  obtain ⟨m, w, o, st, rfl, q⟩ := (engine_fine C fun _ => ⟨A.mems, A.waits, A.links⟩).2 _ e1
  dsimp only at e q
  split at e
  · rename_i n; cases halts_pure.1 e; exact absurd rfl n
  rename_i n
  obtain ⟨-, ⟨g, same⟩, -⟩ := q (not_not.1 n)
  obtain ⟨y, e2, e⟩ := halts_bind.1 e
  obtain ⟨⟨l, rfl, T'⟩, W⟩ := weighs_ok (x := { x with mem := m, waiting := w, link := o, stage := st }) T e2
  obtain ⟨m', e3, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  exact ⟨m', w, o, st, l, rfl, More.trans ⟨g.points, same⟩ (ok_loop _ _ (fun _ c => More m c) m ⟨fun _ => id, rfl⟩
    (fun _ _ _ _ _ _ g e => g.trans (handIn_more e)) e3), T', W⟩
theorem vectors_ok {w a} (e : x.vectors w = .ok a) : ∃ m l, a.2 = { x with mem := m, lists := l } ∧ More x.mem m := by
  unfold Member.vectors at e
  replace e := (need_bind.1 e).2
  dsimp only at e
  split at e <;> cases halts_pure.1 e <;> exact ⟨_, _, rfl, fun _ => id, rfl⟩
/-- The blinds are drawn. -/
def Blinded (P : Plan) (m : Mem) : Prop := ∀ w, DrawnFrom P w .Blind → (m.points w).There
theorem tail_ok {r w a} (e : x.tail aes k r w = .ok a) : ∃ m l t, a.2 = { x with mem := m, works := l, tally := t } ∧
    More x.mem m ∧ (∀ u ∈ l, u ∈ x.works) ∧ (x.plan.run = false → (commitIn x.plan r).isSome → Blinded x.plan m) := by
  unfold Member.tail at e
  obtain ⟨⟨s, y⟩, e1, e⟩ := halts_bind.1 e
  have : ∃ m l t, y = { x with mem := m, works := l, tally := t } ∧ More x.mem m ∧ (∀ u ∈ l, u ∈ x.works) ∧
      (x.plan.run = false → (commitIn x.plan r).isSome → Blinded x.plan m) := by
    cases q : commitIn x.plan r with
    | none => rw [q] at e1; cases halts_pure.1 e1; exact ⟨_, _, _, rfl, ⟨fun _ => id, rfl⟩, fun _ => id, fun _ => nofun⟩
    | some c =>
      rw [q] at e1
      obtain ⟨z, e2, e1⟩ := halts_bind.1 e1
      unfold Member.sums at e2
      cases halts_pure.1 (need_bind.1 e2).2
      cases halts_pure.1 e1
      refine ⟨_, _, _, rfl, ?_, fun _ => List.mem_of_mem_filter, fun b _ w => ?_⟩
      · split <;> exact ⟨(grows_drawn (σ := 0) ..).points, rfl⟩
      · rw [if_neg (by simp [b])]; exact drawn_from _ _ _
  obtain ⟨m, l, t, rfl, g⟩ := this
  cases halts_pure.1 e
  split
  · obtain ⟨t', e'⟩ := reveal_keeps { x with mem := m, works := l, tally := t }
    exact ⟨m, l, t', e', g⟩
  · exact ⟨m, l, t, rfl, g⟩
/-- A message of a round of a batch. -/
theorem round_ok (G : Good x) (n : x.now = .Working) (b : x.plan.run = false) (T : AllTyped x.plan x.works) {out y}
    (e : x.round aes k = .ok (.ok out, y)) : x.stage = .Ready ∧ x.done < rounds x.plan ∧ Weighs x ∧ ∃ m w o l ls t,
      y = { x with mem := m, waiting := w, link := o, stage := .Sent, works := l, lists := ls, tally := t, sent := x.sent ++ [out] } ∧
      More x.mem m ∧ AllTyped x.plan l ∧ ((commitIn x.plan (x.done + 1)).isSome → Blinded x.plan m) := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨np, R, -⟩ := (G.2 ns).2.2 ph
  unfold Member.round at e
  dsimp only at e
  split at e
  · cases halts_pure.1 e
  rename_i hd
  obtain ⟨⟨r, z⟩, e1, e⟩ := halts_bind.1 e
  cases r with
  | error _ => cases halts_pure.1 e
  | ok u =>
  have s : x.stage = .Ready := by
    by_contra c
    unfold Member.prepare Party.prepare at e1
    rw [if_pos c] at e1
    cases halts_pure.1 e1
  obtain ⟨m, w, o, st, l, rfl, g, T', W⟩ := prepare_ok G.1 (R s) T e1
  obtain ⟨⟨r, z⟩, e2, e⟩ := halts_bind.1 e
  obtain ⟨m2, ls, rfl, g2⟩ := vectors_ok e2
  cases r with
  | error _ => cases halts_pure.1 e
  | ok v =>
  obtain ⟨⟨r, z⟩, e3, e⟩ := halts_bind.1 e
  obtain ⟨m3, l3, t, rfl, g3, sub, bl⟩ := tail_ok e3
  cases r with
  | error _ => cases halts_pure.1 e
  | ok rest =>
  have e := halts_pure.1 e
  rw [if_neg fun c => (batch_of G.1.1 b).alone.1 c.2] at e
  cases e
  exact ⟨s, by omega, W, m3, w, o, l3, ls, t, rfl, (g.trans g2).trans g3, fun u hu => T' u (sub u hu), bl b⟩
/-- The level of this round has a coin that is no node. -/
def FoldedAt (P : Plan) (views : List Bytes) (r : ℕ) (u : Work) : Prop := r - (testAt P u.check u.ring).weighed.val ≤ (testAt P u.check u.ring).levels.val.length →
  Folded P (testAt P u.check u.ring) (coinsOf views[r]! u.check (testAt P u.check u.ring).ring)
theorem fold_ok (T : AllTyped x.plan x.works) {r l} (e : x.fold r = .ok (true, l)) : AllTyped x.plan l ∧ ∀ u ∈ x.works, FoldedAt x.plan x.views r u := by
  unfold Member.fold at e
  refine ok_loop x.works _ (fun w (a : Bool × List Work) => a.1 → AllTyped x.plan a.2 ∧ ∀ u ∈ w, FoldedAt x.plan x.views r u) (true, [])
    (fun _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩) ?_ e rfl
  intro w u v ew a c I e hc
  have tu := T u (by simp [ew])
  have snoc {u' : Work} (g : a.1) (t : Typed (testAt x.plan u'.check u'.ring) u'.claims) : AllTyped x.plan (a.2 ++ [u']) :=
    fun z hz => (List.mem_append.1 hz).elim ((I g).1 z) fun q => List.mem_singleton.1 q ▸ t
  dsimp only at e
  split at e
  swap
  · cases halts_pure.1 e; cases hc
  rename_i g
  replace e := (need_bind.1 e).2
  split at e
  · obtain ⟨o, q, e⟩ := draws_bind.1 (need_bind.1 e).2
    cases halts_pure.1 e
    obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.1 hc
    exact ⟨snoc g (fold_facts tu q).2, fun z hz => (List.mem_append.1 hz).elim ((I g).2 z) fun t => by
      rw [List.mem_singleton.1 t]; exact fun _ => (fold_facts tu q).1⟩
  · rename_i n
    cases halts_pure.1 e
    exact ⟨snoc g tu, fun z hz => (List.mem_append.1 hz).elim ((I g).2 z) fun t => by rw [List.mem_singleton.1 t]; exact fun c => absurd c n⟩
/-- A reply that a working party takes, or on which a tally ends its work. -/
theorem taken_ok (G : Good x) (n : x.now = .Working) (T : AllTyped x.plan x.works) {reply a} (e : x.taken reply = .ok a)
    (go : a.1 = .ok () ∨ a.2.phase ≠ x.phase) : x.stage = .Sent ∧ (¬ ∃ i < (places x.plan (x.done + 1)).length, x.openedAt reply i = none) ∧
      reply.length = repliedFirm x.plan (x.done + 1) x.me ∧ ∃ g o t p ph l more, g = digest "seed-engine/chain" (le 2 (x.done + 1) ++ x.g ++
        rebuilt x.plan (x.done + 1) x.me reply x.lists ++ piece reply (repliedTo x.plan (x.done + 1) x.me) (appended x.plan (x.done + 1))) ∧
      a.2 = { x with mem := x.afterPlaces reply, g := g, done := x.done + 1, stage := .Ready, views := x.views ++ [g], more := more, link := o,
                     tally := t, passed := p, phase := ph, works := l } ∧ Links x.plan o (x.done + 1) (x.done + 1) ∧
      (ph = .Working ∨ ph = .Closed ∨ ph = .Locked) ∧
      (ph = .Working → AllTyped x.plan l ∧ ∀ u ∈ x.works, FoldedAt x.plan (x.views ++ [g]) (x.done + 1) u) := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  have h := G.1.1
  unfold Member.taken at e
  dsimp only at e
  split at e
  · cases halts_pure.1 e; simp at go
  rename_i s
  obtain ⟨d, M, wa, L, -⟩ := ((G.2 ns).2.2 ph).2.2 (not_not.1 s)
  split at e
  · cases halts_pure.1 e; simp at go
  rename_i len
  split at e
  · cases halts_pure.1 e; simp at go
  rename_i ok
  refine ⟨not_not.1 s, ok, not_not.1 len, ?_⟩
  have M' := M.read h (after_read h d ok M.shaped fun w => masks_there M wa h)
  generalize digest _ _ = g at e ⊢
  generalize (if 0 < appended _ _ then _ else _ : Bytes) = more at e
  obtain ⟨o, e1, e⟩ := halts_bind.1 e
  have L' := (weigh_link (y := { x.toParty with mem := x.afterPlaces reply, g, done := x.done + 1, stage := .Ready }) h rfl M' L).2 o e1
  generalize hy : Member.takeTail _ _ _ = z at e
  obtain ⟨t, p, f, ez, q⟩ := hy ▸ takeTail_keeps _ (x.done + 1) _
  obtain ⟨res, y⟩ := z
  dsimp only at ez q e
  subst ez
  have f3 : f = .Working ∨ f = .Closed ∨ f = .Locked := by rcases q with q | q | q; exacts [.inl (q.trans ph), .inr (.inl q.1), .inr (.inr q.1)]
  split at e
  · rename_i c
    cases halts_pure.1 e
    exact ⟨g, o, t, p, f, _, more, rfl, rfl, L', f3, fun w => absurd (w.trans ph.symm) (go.resolve_left c)⟩
  obtain ⟨⟨b, l⟩, e2, e⟩ := halts_bind.1 e
  cases halts_pure.1 e
  refine ⟨g, o, t, p, f, l, more, rfl, rfl, L', f3, fun w => ?_⟩
  obtain rfl : b = true := by by_contra c; simp [c, w, ph] at go
  have := fold_ok (by exact T) e2
  exact this
theorem taken_phase (n : x.now = .Working) {reply a} (e : x.taken reply = .ok a) : a.2.plan = x.plan ∧ a.2.phase ≠ .Dead := by
  have ph := (now_eq n nofun).2
  unfold Member.taken at e
  dsimp only at e
  iterate 3
    split at e
    · cases halts_pure.1 e; exact ⟨rfl, by simp [ph]⟩
  obtain ⟨o, -, e⟩ := halts_bind.1 e
  generalize hy : Member.takeTail _ _ _ = z at e
  obtain ⟨t, p, f, ez, q⟩ := hy ▸ takeTail_keeps _ (x.done + 1) _
  have : f ≠ .Dead := by rcases q with q | q | q; exacts [by simp [q, ph], by simp [q.1], by simp [q.1]]
  split at e
  · cases halts_pure.1 e; rw [ez]; exact ⟨rfl, this⟩
  · obtain ⟨r, -, e⟩ := halts_bind.1 e
    cases halts_pure.1 e; rw [ez]; exact ⟨rfl, this⟩
theorem round_keeps (G : Good x) (n : x.now = .Working) {a} (e : x.round aes k = .ok a) :
    a.2.plan = x.plan ∧ (a.2.phase = .Working ∨ a.2.phase = .Closed) := by
  obtain ⟨ns, ph⟩ := now_eq n nofun
  obtain ⟨np, R, -⟩ := (G.2 ns).2.2 ph
  unfold Member.round at e
  dsimp only at e
  split at e
  · cases halts_pure.1 e; exact ⟨rfl, .inl ph⟩
  obtain ⟨⟨r, z⟩, e1, e⟩ := halts_bind.1 e
  obtain ⟨⟨-, p1, -, p2⟩, -⟩ := (prepare_fine G.1 R).2 _ e1
  dsimp only at p1 p2
  rw [ph] at p2
  cases r with
  | error _ => cases halts_pure.1 e; exact ⟨p1, .inl p2⟩
  | ok u =>
  obtain ⟨⟨r, z⟩, e2, e⟩ := halts_bind.1 e
  obtain ⟨m2, ls, rfl, -⟩ := vectors_ok e2
  cases r with
  | error _ => cases halts_pure.1 e; exact ⟨p1, .inl p2⟩
  | ok v =>
  obtain ⟨⟨r, z⟩, e3, e⟩ := halts_bind.1 e
  obtain ⟨m3, l3, t, rfl, -⟩ := tail_ok e3
  cases r with
  | error _ => cases halts_pure.1 e; exact ⟨p1, .inl p2⟩
  | ok rest =>
  cases halts_pure.1 e
  dsimp only
  split
  · unfold Member.close; split; exacts [⟨p1, .inr rfl⟩, ⟨p1, .inl p2⟩]
  · exact ⟨p1, .inl p2⟩

end Refine.SeedEngineFirm.Proof.Bridge
