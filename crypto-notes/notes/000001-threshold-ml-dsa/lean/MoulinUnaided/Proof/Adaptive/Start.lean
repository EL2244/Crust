import MoulinUnaided.Proof.Adaptive.Opens
/-! # The start of a session, and a corruption -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open _root_.Adaptive.Lead (Match left)
variable {Q : Caps} {g : Table} {l rem : List ℕ} {plan : Plans} {bad : ℕ → Prop} {b b' : Board} {s : Pair} {σ' : CS} {n : Memo}
  {p' : Core.Public} {u' : Core.Secrets}

theorem keyStart_set {sid : ℕ} (x : Keyed) {m : Name} (e : m ≠ (true, sid)) : (b.keyStart sid x).set m = b.set m := by
  obtain ⟨_ | _, t⟩ := m
  · rfl
  · have : t ≠ sid := fun c => e (by rw [c])
    simp only [Board.set, Board.keyStart, update_of_ne this]
theorem start_set {sid : ℕ} (x : Session) {m : Name} (e : m ≠ (false, sid)) : (b.start sid x).set m = b.set m := by
  obtain ⟨_ | _, t⟩ := m
  · have : t ≠ sid := fun c => e (by rw [c])
    simp only [Board.set, Board.start, update_of_ne this]
  · rfl
theorem keyStart_hold {sid o : ℕ} (x : Keyed) (e : o ≠ sid) : (b.keyStart sid x).hold o = b.hold o ∧
    (b.keyStart sid x).parties o = b.parties o ∧ (b.keyStart sid x).point o = b.point o :=
  ⟨by simp only [Board.hold, Board.keyStart, update_of_ne e], by simp only [Board.parties, Board.keyStart, update_of_ne e],
    funext fun j => by simp only [Board.point, Board.keyStart, update_of_ne e]⟩

theorem Both.keyStart (B : Both Q g l rem plan bad b s b' n (p', u')) {t : Told} (st : b.KeyStarts bad Q t) {x x' : Keyed} {y : Keying}
    (few : Few t.c l) (pl : Plan t.c l bad (plan t.sid)) (h1 : x.old = t.old.map (·.1)) (h2 : x.S = t.S) (h3 : x.c = t.c)
    (L : KLink x x' (t.S.filter (¬ bad ·)) rem (y.total s) y.wide) (D : Dealts t.c l (plan t.sid) false y.M (Wide.cast y.wide) x.dealt x'.dealt) :
    Both Q g l rem plan bad (b.keyStart t.sid x) s (b'.keyStart t.sid x')
      { n with first := update n.first (true, t.sid) ((y.total s).first x.old.isNone y.wide (oldM u' x.old) + (y.total s).seed) }
      (p'.start t.sid x.old, { u' with keying := update u'.keying t.sid y }) := by
  obtain ⟨T, W⟩ := B
  have new := st.1
  have other {m : Name} (e : (b.set m).isSome) : m ≠ (true, t.sid) := by rintro rfl; simp [Board.set, new] at e
  have held {o h} (e : b.hold o = some h) : o ≠ t.sid := by rintro rfl; simp [Board.hold, new] at e
  have there {o z} (e : b.keyed o = some z) : o ≠ t.sid := by rintro rfl; simp [new] at e
  have some' {m : Name} (e : (b.set m).isSome) : ((b.keyStart t.sid x).set m).isSome := by rwa [keyStart_set x (other e)]
  have hon {m : Name} (e : m ≠ (true, t.sid)) : (b.keyStart t.sid x).honest bad m = b.honest bad m := by
    simp only [Board.honest, keyStart_set x e]
  have nk : b.kept t.sid = none := by by_contra c; simpa [new] using (T.kept _ (Option.isSome_iff_ne_none.2 c)).1
  have nl : b.listed t.sid = none := by by_contra c; simpa [new] using T.listed _ (Option.isSome_iff_ne_none.2 c)
  have kd {o z} (e : b.keyed o = some z) : (b.keyStart t.sid x).keyed o = some z := by
    simpa only [Board.keyStart, update_of_ne (there e)] using e
  have cnt : b.count.1 ≠ 0 → (b.keyStart t.sid x).count.1 ≠ 0 := by
    simp only [Board.keyStart]; split <;> simp
  have root : (b.keyStart t.sid x).count.1 ≠ 0 := by
    rcases eo : t.old with _ | o
    · simp [Board.keyStart, h1, eo]
    · have := st.2.2.2.2; rw [eo] at this
      obtain ⟨_, _, -, k, -⟩ := hold_some this.1
      obtain ⟨-, s₀, z, a1, a2, -⟩ := T.kept o.1 (by simp [k])
      exact cnt ((T.keyed s₀ z a1).2.1 a2).2
  have old_ne {z : Keyed} {o} (e : b.keyed o = some z) : oldM { u' with keying := update u'.keying t.sid y } z.old = oldM u' z.old := by
    rcases eo : z.old with _ | o'
    · rfl
    · obtain ⟨h, hh, -⟩ := (T.keyed o z e).2.2 o' eo
      simp only [oldM, Option.elim, update_of_ne (held hh)]
  refine ⟨{ T with before := fun j p e => by have := T.before j p e; cases p <;> exact this
                   picked := fun j p e => ?_, there := fun j p e => some' (T.there j p e)
                   counted := fun i c z e => ⟨some' (T.counted i c z e).1, by rw [hon (other (T.counted i c z e).1)]; exact (T.counted i c z e).2⟩
                   passed := fun j p e => some' (T.passed j p e), keyed := fun o z e => ?_, batch := fun o z e => ?_
                   kept := fun o e => ?_, listed := fun o e => ?_, alone := fun o o' z z' e e' a a' => ?_ },
    { W with count := by simp only [Board.keyStart, W.count, L.old], s := W.s, made := fun c => absurd c root, caps := ?_
             key := fun o z e => ?_, keyed := fun o => ?_, batch := fun o => ?_, signed := fun m hm => ?_ }⟩
  · have := T.picked j p e
    cases p with
    | two r W' p =>
      intro z hz h' hh'
      obtain ⟨h₀, hh, -⟩ := T.batch _ z hz
      exact this z hz _ ((keyStart_hold x (held hh)).1.symm.trans hh')
    | _ => exact this
  · by_cases c : o = t.sid
    · subst c
      simp only [Board.keyStart, update_self, Option.some.injEq] at e
      subst e
      have := st.2.2.2.2
      refine ⟨h3 ▸ ⟨st.2.1, st.2.2.1.trans (min_le_right ..)⟩, fun eo => ⟨?_, root⟩, fun o eo => ?_⟩
      · rcases e' : t.old with _ | o
        · rw [e'] at this; rw [h2, h3]; exact this.1
        · simp [h1, e'] at eo
      · rcases e' : t.old with _ | o'
        · simp [h1, e'] at eo
        · rw [e'] at this
          obtain rfl : o'.1 = o := by simpa [h1, e'] using eo
          exact ⟨_, (keyStart_hold _ (held this.1)).1.trans this.1, h2 ▸ this.2.1⟩
    · obtain ⟨a1, a2, a3⟩ := T.keyed o z (by simpa only [Board.keyStart, update_of_ne c] using e)
      exact ⟨a1, fun eo => ⟨(a2 eo).1, root⟩, fun o eo => let ⟨h, hh, act⟩ := a3 o eo; ⟨h, (keyStart_hold x (held hh)).1.trans hh, act⟩⟩
  · obtain ⟨h, hh, r⟩ := T.batch o z e; exact ⟨h, (keyStart_hold x (held hh)).1.trans hh, r⟩
  · obtain ⟨a0, s₀, z, a1, a2, a3⟩ := T.kept o e
    obtain ⟨z₀, a0⟩ := Option.isSome_iff_exists.1 a0
    exact ⟨by simp [kd a0], s₀, z, kd a1, a2, a3⟩
  · obtain ⟨z₀, a0⟩ := Option.isSome_iff_exists.1 (T.listed o e); simp [kd a0]
  · have one {o z} (e : (b.keyStart t.sid x).keyed o = some z) (a : z.old = none) (c : o ≠ t.sid) (a' : x.old = none) : False := by
      have := st.2.2.2.2
      rcases e' : t.old with _ | o'
      · rw [e'] at this
        exact ((T.keyed o z (by simpa only [Board.keyStart, update_of_ne c] using e)).2.1 a).2 this.2
      · simp [h1, e'] at a'
    by_cases c : o = t.sid <;> by_cases c' : o' = t.sid
    · rw [c, c']
    · subst c; simp only [Board.keyStart, update_self, Option.some.injEq] at e; exact (one e' a' c' (e ▸ a)).elim
    · subst c'; simp only [Board.keyStart, update_self, Option.some.injEq] at e'; exact (one e a c (e' ▸ a')).elim
    · exact T.alone o o' z z' (by simpa only [Board.keyStart, update_of_ne c] using e)
        (by simpa only [Board.keyStart, update_of_ne c'] using e') a a'
  · simp only [Core.Public.start, Board.keyStart, show p'.count = _ from W.caps]
    cases x.old <;> simp <;> rfl
  · have c : o ≠ t.sid := by rintro rfl; simp [Board.keyStart, nk] at e
    simpa only [Core.Public.Kept, Core.Public.start, update_of_ne c] using W.key o z e
  · by_cases c : o = t.sid
    · subst c
      obtain ⟨-, -, none'⟩ := W.keyed_none new
      have H : (b.keyStart t.sid x).honest bad (true, t.sid) = t.S.filter (¬ bad ·) := by
        simp [Board.honest, Board.set, Board.keyStart, h2]
      have M : oldM { u' with keying := update u'.keying t.sid y } x.old = oldM u' x.old := by
        rcases e' : t.old with _ | o'
        · simp [h1, e', oldM]
        · have := st.2.2.2.2; rw [e'] at this
          simp only [h1, e', oldM, Option.map_some, Option.elim, update_of_ne (held this.1)]
      unfold KTwins
      rw [show (b.keyStart t.sid x).keyed t.sid = some x from update_self ..]
      simp only [H, M, update_self, show u'.s = s from W.s, show (b.keyStart t.sid x).listed t.sid = none from nl, h3]
      refine ⟨x', .started, update_self .., few, fun _ => pl, by simp, L, D, ?_, by simp [Core.Public.start],
        fun _ => ⟨rfl, none' _⟩, by simp [none'], fun i _ r er hp => ?_, by simp [none']⟩
      · rw [← M]; simp only [update_self, oldM]
      have := T.passed i _ (W.passed ▸ hp); simp [Place.name, Place.ctx, Board.set, er, new] at this
    · have K := (W.keyed o).frame (n₂ := { n with first := update n.first (true, t.sid) ((y.total s).first x.old.isNone y.wide
          (oldM u' x.old) + (y.total s).seed) }) (p₂ := p'.start t.sid x.old) (u₂ := { u' with keying := update u'.keying t.sid y })
        (update_of_ne (by simpa using c) ..) rfl (fun _ => rfl) (update_of_ne c ..) (fun _ _ _ => rfl) rfl
        fun z e => ⟨update_of_ne c .., old_ne e⟩
      unfold KTwins at K ⊢
      rw [hon (by simpa using c), show (b.keyStart t.sid x).keyed o = b.keyed o from update_of_ne c ..,
        show (b'.keyStart t.sid x').keyed o = b'.keyed o from update_of_ne c ..]
      cases e : b.keyed o with
      | none => rw [e] at K; exact K
      | some z =>
        rw [e] at K
        obtain ⟨z', st, a1, a2, a3, a4, a5, a6, N⟩ := K
        exact ⟨z', st, a1, a2, a3, a4, a5, a6, N.board rfl rfl rfl fun i p a1 a2 => tally_keyed a1 a2 rfl (.of_eq (update_of_ne c ..))⟩
  · have K := (W.batch o).frame (n₂ := { n with first := update n.first (true, t.sid) ((y.total s).first x.old.isNone y.wide
        (oldM u' x.old) + (y.total s).seed) }) (p₂ := p'.start t.sid x.old) (u₂ := { u' with keying := update u'.keying t.sid y })
      (by simp) rfl (fun _ _ => rfl) rfl rfl fun z e => ⟨rfl, rfl, by
        obtain ⟨h, hh, -⟩ := T.batch o z e
        simp only [shared, update_of_ne (held hh)]⟩
    unfold Twins at K ⊢
    rw [hon (by simp), show (b.keyStart t.sid x).batch o = b.batch o from rfl]
    cases e : b.batch o with
    | none => rw [e] at K; exact K
    | some z =>
      rw [e] at K
      obtain ⟨z', top, a1, a2, a3, a4, N⟩ := K
      obtain ⟨h, hh, -⟩ := T.batch o z e
      exact ⟨z', top, a1, by
        rw [(keyStart_hold x (held hh)).2.1, (keyStart_hold x (held hh)).2.2, (keyStart_hold x' (held hh)).2.2]; exact a2,
        a3, a4, N.board rfl rfl rfl fun i D dw => tally_batch rfl rfl⟩
  · obtain ⟨r, e, F⟩ := W.signed m hm
    exact ⟨r, e, some' F.1, by rw [hon (other F.1)]; exact F.2⟩

theorem Both.start (B : Both Q g l rem plan bad b s b' n (p', u')) {h : Holding τ} {old : ℕ} (hh : b.hold old = some h) {sid : ℕ}
    {S : Finset ℕ} (st : b.Starts Q sid h S) {k : Size} {pub : Slot → Digits} {f f' : ℕ → Part} {v v' : BatchShare} {y : Batch} {A : Mat}
    (hA : A = g (.expandA h.key.1)) {u : Pads}
    (L : Link h.com.parties (b.point old) (b'.point old) ⟨old, S, k, A, pub, f, v⟩ ⟨old, S, k, A, pub, f', v'⟩ (S.filter (¬ bad ·)) rem
      (y.total k.row) (topOf y u (shared u' old).2)) :
    let ys (j : Slot) := (IdealSigner.Attempt.make k (y.tries j).x 0 0 ((-u.1) j) (y.tries j).e).y
    Both Q g l rem plan bad (b.start sid ⟨old, S, k, A, pub, f, v⟩) s (b'.start sid ⟨old, S, k, A, pub, f', v'⟩)
      { n with first := update n.first (false, sid) ((y.total k.row).first (u'.keying old).M fun j => packed A (ys j))
               ks := update n.ks sid u.2 }
      ({ p'.setBatch sid (old, k, pub, .started) with count := p'.count + (0, 1) },
        { u' with batch := update u'.batch sid y, y := update u'.y sid ys }) := by
  intro ys
  obtain ⟨T, W⟩ := B
  set n₂ : Memo := { n with first := update n.first (false, sid) ((y.total k.row).first (u'.keying old).M fun j => packed A (ys j))
                            ks := update n.ks sid u.2 }
  set x : Session := ⟨old, S, k, A, pub, f, v⟩
  set x' : Session := ⟨old, S, k, A, pub, f', v'⟩
  have other {m : Name} (e : (b.set m).isSome) : m ≠ (false, sid) := by rintro rfl; simp [Board.set, st.1] at e
  have some' {m : Name} (e : (b.set m).isSome) : ((b.start sid x).set m).isSome := by rwa [start_set x (other e)]
  have hon {m : Name} (e : m ≠ (false, sid)) : (b.start sid x).honest bad m = b.honest bad m := by
    simp only [Board.honest, start_set x e]
  refine ⟨{ T with before := fun j p e => ?_, picked := fun j p e => ?_, there := fun j p e => some' (T.there j p e)
                   counted := fun i c z e => ⟨some' (T.counted i c z e).1, by rw [hon (other (T.counted i c z e).1)]; exact (T.counted i c z e).2⟩
                   passed := fun j p e => some' (T.passed j p e), batch := fun o z e => ?_
                   keyed := fun o z e => let ⟨a1, a2, a3⟩ := T.keyed o z e; ⟨a1, fun c => ⟨(a2 c).1, (a2 c).2⟩, a3⟩ },
    { W with count := congrArg (· + (0, 0, 1)) W.count, made := fun c => W.made (by simpa [Board.start] using c)
             caps := congrArg (· + (0, 1)) W.caps, keyed := fun o => ?_, batch := fun o => ?_, signed := fun m hm => ?_ }⟩
  · have := T.before j p e; have o := other (T.there j p e)
    cases p with
    | load t =>
      have o : t ≠ sid := fun c => o (by rw [c]; rfl)
      simpa only [Board.Before, Board.start, update_of_ne o] using this
    | _ => exact this
  · have := T.picked j p e; have o := other (T.there j p e)
    cases p with
    | two r W p =>
      have o : r.sid ≠ sid := fun c => o (by rw [← c]; rfl)
      intro z hz
      exact this z (by simpa only [Board.start, update_of_ne o] using hz)
    | _ => exact this
  · by_cases c : o = sid
    · subst c
      simp only [Board.start, update_self, Option.some.injEq] at e
      subst e; exact ⟨_, hh, st.2.2, hA⟩
    · exact T.batch o z (by simpa only [Board.start, update_of_ne c] using e)
  · have K := (W.keyed o).frame (n₂ := n₂) (p₂ := { p'.setBatch sid (old, k, pub, .started) with count := p'.count + (0, 1) })
      (u₂ := { u' with batch := update u'.batch sid y, y := update u'.y sid ys }) (by simp [n₂]) rfl (fun _ => rfl) rfl
      (fun _ _ _ => rfl) rfl fun _ _ => ⟨rfl, rfl⟩
    unfold KTwins at K ⊢
    rw [hon (by simp), show (b.start sid x).keyed o = b.keyed o from rfl]
    cases e : b.keyed o with
    | none => rw [e] at K; exact K
    | some z =>
      rw [e] at K
      obtain ⟨z', st, a1, a2, a3, a4, a5, a6, N⟩ := K
      exact ⟨z', st, a1, a2, a3, a4, a5, a6, N.board rfl rfl rfl fun i p a1 a2 => tally_keyed a1 a2 rfl (.of_eq rfl)⟩
  · by_cases c : o = sid
    · subst c
      have old' := W.batch_none st.1
      have H : (b.start o x).honest bad (false, o) = S.filter (¬ bad ·) := by simp [Board.honest, Board.set, Board.start, x]
      refine twins_of (x := x) (x' := x') (top := topOf y u (shared u' old).2) (update_self ..) (update_self ..) ?_
        (fun a => by simp only [update_self]; rfl) (by simp only [n₂, update_self]; rfl) ?_
      · rw [H, show (b.start o x).parties x.old = h.com.parties from (W.points hh).1]
        simp only [update_self]; exact L
      · refine ⟨?_, ⟨.started, by simp [Core.Public.setBatch, x], fun _ => rfl, by simp [n₂, old'.2.2.1], fun i _ D dw e => ?_⟩,
          fun a _ => old'.2.2.2 a, by simp [n₂, old'.2.2.1], fun a r _ => old'.2.2.1 _ _⟩
        · simp only [n₂, update_self, lin, Session.own, shared]
          rw [← BatchShare.first_packed, zero_add]; rfl
        · have := T.passed i _ (W.passed ▸ e); simp [Place.name, Place.ctx, Board.set, st.1] at this
    · have K := (W.batch o).frame (n₂ := n₂) (p₂ := { p'.setBatch sid (old, k, pub, .started) with count := p'.count + (0, 1) })
        (u₂ := { u' with batch := update u'.batch sid y, y := update u'.y sid ys }) (update_of_ne (by simpa using c) ..)
        (update_of_ne c ..) (fun _ _ => rfl) (update_of_ne c ..) rfl fun _ _ => ⟨update_of_ne c .., update_of_ne c .., rfl⟩
      unfold Twins at K ⊢
      rw [hon (by simpa using c), show (b.start sid x).batch o = b.batch o from update_of_ne c ..,
        show (b'.start sid x').batch o = b'.batch o from update_of_ne c ..]
      cases e : b.batch o with
      | none => rw [e] at K; exact K
      | some z =>
        rw [e] at K
        obtain ⟨z', top, a1, a2, a3, a4, N⟩ := K
        exact ⟨z', top, a1, a2, a3, a4, N.board rfl rfl rfl fun i D dw => tally_batch rfl (update_of_ne c ..)⟩
  · obtain ⟨r, e, F⟩ := W.signed m hm
    exact ⟨r, e, some' F.1, by rw [hon (other F.1)]; exact F.2⟩

theorem Both.corrupt {i : ℕ} {bad' : ℕ → Prop} (B : Both Q g l (i :: rem) plan bad b s b' n σ') (hb : ∀ j, bad' j ↔ bad j ∨ j = i)
    (pl : ∀ t x, b.keyed t = some x → b.listed t = none → Plan x.c l bad' (plan t)) :
    Both Q g l rem plan bad' b s (b'.hand bad i) n σ' := by
  obtain ⟨T, W⟩ := B
  have hon (m) : b.honest bad' m = (b.honest bad m).erase i := by
    ext j; simp only [Board.honest, mem_filter, mem_erase, hb]; tauto
  have hl : i ∈ l := (W.cell i).2 (.inr (by simp))
  have pt (o) : (b'.hand bad i).point o = b'.point o := by
    funext j; simp only [Board.point, Board.hand]
    cases b'.keyed o with
    | none => rfl
    | some z => cases b'.kept o <;> simp only [Option.map_some] <;> split <;> rfl
  refine ⟨{ T with counted := fun j c y e => ⟨(T.counted j c y e).1, by rw [hon]; exact (erase_subset ..).trans (T.counted j c y e).2⟩ },
    { W with cell := fun j => by rw [W.cell, hb]; simp only [List.mem_cons]; tauto
             keyed := fun t => ?_, batch := fun t => ?_
             signed := fun m hm => let ⟨r, e, F⟩ := W.signed m hm
               ⟨r, e, F.1, fun j hj => F.2 j (mem_of_mem_erase (hon _ ▸ hj))⟩ }⟩
  · unfold KTwins
    cases e : b.keyed t with
    | none => have := W.keyed_none e; exact ⟨by simp [Board.hand, this.1], this.2⟩
    | some x =>
      obtain ⟨x', st, e', few, -, a4, L, D, N⟩ := W.keyed_some e
      have ne := (W.left T (m := (true, t)) (by simp [Board.set, e])).1
      set x₂ := if i ∈ b.honest bad (true, t) then x'.give i (donor (b.honest bad (true, t)) i) else x' with hx
      have e₂ : (b'.hand bad i).keyed t = some x₂ := by simp [Board.hand, e', W.honest, hx]
      have same : x₂.old = x'.old ∧ x₂.share = x'.share ∧ x₂.dealt = x'.dealt ∧ x₂.rest = x'.rest := by
        rw [hx]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have N₂ := N.board (c' := b'.hand bad i) rfl rfl rfl fun j p a1 a2 => tally_keyed a1 a2 rfl (.inr ⟨_, _, e₂, e', same.1, same.2.1, same.2.2.2⟩)
      rw [hon, ← _root_.Adaptive.Lead.left_cons]
      refine ⟨x₂, st, e₂, few, pl t x e, a4, ?_, same.2.2.1 ▸ D, N₂.first, N₂.stage, N₂.start, fun y hy => ?_,
        fun j hj => N₂.passed j (mem_of_mem_erase hj), fun y hy => ?_⟩
      · rw [hx]; split
        · exact L.give ne ‹_›
        · rename_i c; rw [erase_eq_of_notMem c]; exact L.skip c
      · obtain ⟨r, a1, a2, a3, a4⟩ := N₂.seed y hy
        exact ⟨r, a1, a2, a3, fun j hj => a4 j (mem_of_mem_erase hj)⟩
      · obtain ⟨r, ws, A, X, bits, t', a1, a2, a3, a4⟩ := N₂.last y hy
        exact ⟨r, ws, A, X, bits, t', a1, a2, a3, fun j hj => a4 j (mem_of_mem_erase hj)⟩
  · unfold Twins
    cases e : b.batch t with
    | none => have := W.batch_none e; exact ⟨by simp [Board.hand, this.1], this.2⟩
    | some x =>
      obtain ⟨x', top, e', L, y, ks, N⟩ := W.batch_some e
      obtain ⟨h, hh, act, -⟩ := T.batch t x e
      obtain ⟨ps, few, P, -⟩ := W.points hh
      have H : b.honest bad (false, t) = x.S.filter (¬ bad ·) := by simp [Board.honest, Board.set, e]
      set x₂ := if i ∈ b.honest bad (false, t) then x'.give (b.parties x.old) (b'.point x.old) i (donor (b.honest bad (false, t)) i)
        else x' with hx
      have e₂ : (b'.hand bad i).batch t = some x₂ := by simp [Board.hand, e', W.honest, hx, L.old, (W.hold _).2]
      have N₂ := N.board (c' := b'.hand bad i) rfl rfl rfl fun j D dw => by
        have (j : ℕ) : (b'.hand bad i).message j (.check t D dw) = b'.message j (.check t D dw) := by
          simp only [Board.message, Place.name, Place.ctx, e₂, e', Option.elim, hx]
          split
          · exact (batch_check _ _ (b.parties x.old) _ 0 ..).trans ((give_check _ _ _ _ _ _ rfl 0 0).trans (batch_check ..))
          · exact batch_check ..
        have v : (b'.hand bad i).virtual (.check t D dw) = b'.virtual (.check t D dw) := by
          simp only [Board.virtual, Place.name, Place.ctx, e₂, e', Option.elim, hx]; split <;> rfl
        simp only [Board.tally, this, v]; rfl
      rw [hon, ← _root_.Adaptive.Lead.left_cons]
      simp only [pt]
      refine ⟨x₂, top, e₂, ?_, y, ks, N₂.first, ?_, N₂.fresh, N₂.got, N₂.down⟩
      · rw [hx]; split
        · rw [ps] at L ⊢; exact L.give few (H ▸ set_of W act.1 act.2) hl P ‹_›
        · rename_i c; rw [erase_eq_of_notMem c, ps]; rw [ps] at L; exact L.skip c
      · obtain ⟨s', hb', s1, s2, s3⟩ := N₂.stage
        refine ⟨s', hb', s1, fun z hz => ?_, fun j hj => s3 j (mem_of_mem_erase hj)⟩
        obtain ⟨D, dw, h1, h2, h3⟩ := s2 z hz
        exact ⟨D, dw, h1, h2, fun j hj => h3 j (mem_of_mem_erase hj)⟩
end MoulinUnaided.Adaptive
